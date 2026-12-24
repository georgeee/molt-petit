//! The **recursive certificate**: one cyclic plonky2 circuit whose step is the
//! verified fold step of `molt_petit` (`cert_step_k_be`, `cert_step_sched_be`,
//! `cert_step_lock_be`), the code `Rust/FoldStep.lean` proves against the
//! model's `GroundedCertK` / `GroundedCertSched` / `GroundedCertLock`.
//!
//! A proof at step `k` has the fold state after `k` blocks as its public
//! inputs: tip id (4 limbs), tip slot, tip height, tip signature (4 limbs),
//! the `n - 1` entry tail buffer, and the mode's extra state (the `n`
//! per-producer floors in mode 1, the generation `g` in mode 3, nothing in
//! mode 2), followed by the circuit's own verifier data. Each step verifies
//! the previous step's proof of the SAME circuit (or, at step 1, starts from
//! the genesis state, a circuit constant), runs the verified step on one block,
//! and exposes the next state.
//!
//! `n`, `q = quorum(n)` and `era` are circuit constants. With a
//! [`SigBinding`], each step also verifies:
//! - the block's hot signature subproof over `b.id` under `hot_pk`,
//! - the producer's cold-root delegation subproof binding `(slot % n, key_index, hot_pk)`
//!   under `cold_pk`, and
//! - that `cold_pk` is leaf `slot % n` in the committed [`ColdRootRegistry`] (whose
//!   root is a circuit constant),
//! and constrains `b.sig` to be the full [`bundle_digest`].
//! That is the `Signed b` premise of the fold statements.
//!
//! The block id is computed in-circuit via Poseidon hash over 32 elements:
//! slot, height, constant 1 for has_prev, the four prev limbs, constant 1
//! for has_parent_sig, the four previous tip_sig limbs, eight 32-bit
//! contents_hash witness halves (range-checked to 32 bits each, allowing
//! arbitrary u64 limbs >= p), and key_index. All inputs other than the
//! two constant-1 flags and contents_hash are split into 32-bit halves (lo
//! then hi) via `split_low_high(t, 32, 64)` and constrained to be canonical
//! (if hi == 2^32 - 1 then lo == 0).
//! Connecting the computed digest to the block id wire ensures that what the
//! signature signs is bound to the key version wire used in the step and
//! registry lookup.
//!
//! [`MpCircuit`] records witness values while it builds, so every step
//! rebuilds the circuit. The structure never depends on the values, and
//! [`FoldProver::step`] asserts that every rebuild has the same circuit digest.

use anyhow::{bail, ensure, Result};
use plonky2::field::types::{Field, PrimeField64};
use plonky2::gates::noop::NoopGate;
use plonky2::hash::hash_types::HashOut;
use plonky2::hash::merkle_proofs::{MerkleProof, MerkleProofTarget};
use plonky2::hash::merkle_tree::MerkleTree;
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData, CommonCircuitData, VerifierCircuitData};
use plonky2::plonk::circuit_data::VerifierCircuitTarget;
use plonky2::plonk::config::Hasher;
use plonky2::plonk::proof::{ProofWithPublicInputs, ProofWithPublicInputsTarget};
use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
use plonky2::recursion::dummy_circuit::cyclic_base_proof;

use molt_petit::{
    cert_next_floors_be, cert_next_tail_be, cert_step_k_be, cert_step_lock_be, cert_step_sched_be,
    BlockG, CertStateG, FloorsG, HashG, TailG, U64Backend,
};

pub use crate::poseidon_util::fold_block_id;
use crate::backend::CMP_BITS;
use crate::mp_circuit::{MNum, MpCircuit};
use molt_petit::BackendK as MpBackendK;
use crate::types::{C, D, F};

/// Which fold step the certificate runs.
#[derive(Clone, Copy, Debug)]
pub enum Mode {
    /// Mode 1: per-producer key floor (`GroundedCertK`).
    K,
    /// Mode 2: the schedule pin `slot / era <= key_index` (`GroundedCertSched`).
    Sched { era: u64 },
    /// Mode 3: no mixing against the threaded generation (`GroundedCertLock`).
    Lock,
}

/// One block as the fold sees it.
#[derive(Clone, Copy, Debug)]
pub struct FoldBlock {
    pub slot: u64,
    pub height: u64,
    pub prev: [u64; 4],
    pub id: [u64; 4],
    pub sig: [u64; 4],
    pub contents_hash: [u64; 4],
    pub key_index: u64,
}

/// The fold state (native): what a step's proof exposes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldState {
    pub tip_id: [u64; 4],
    pub tip_slot: u64,
    pub tip_height: u64,
    pub tip_sig: [u64; 4],
    /// `(flag, slot)`, oldest first, length `n - 1`.
    pub tail: Vec<(u64, u64)>,
    /// Mode 1: the `n` floors; mode 3: `[g]`; mode 2: empty.
    pub extra: Vec<u64>,
}

impl FoldState {
    /// The genesis state (the genesis block has slot 0, height 0).
    pub fn genesis(n: usize, mode: Mode, g: &FoldBlock, genesis_sig: [u64; 4]) -> Self {
        let mut tail = vec![(0u64, 0u64); n.saturating_sub(1)];
        if let Some(last) = tail.last_mut() {
            *last = (1, g.slot);
        }
        let extra = match mode {
            Mode::K => (0..n).map(|i| if i == 0 { g.key_index } else { 0 }).collect(),
            Mode::Sched { .. } => vec![],
            Mode::Lock => vec![g.key_index],
        };
        Self {
            tip_id: g.id,
            tip_slot: g.slot,
            tip_height: g.height,
            tip_sig: genesis_sig,
            tail,
            extra,
        }
    }

    /// Field encoding, in public-input order.
    pub fn to_fields(&self) -> Vec<F> {
        let mut v: Vec<u64> = self.tip_id.to_vec();
        v.push(self.tip_slot);
        v.push(self.tip_height);
        v.extend_from_slice(&self.tip_sig);
        for (f, s) in &self.tail {
            v.push(*f);
            v.push(*s);
        }
        v.extend(&self.extra);
        v.into_iter().map(F::from_canonical_u64).collect()
    }

    fn len_for(n: usize, mode: Mode) -> usize {
        10 + 2 * n.saturating_sub(1)
            + match mode {
                Mode::K => n,
                Mode::Sched { .. } => 0,
                Mode::Lock => 1,
            }
    }
}

fn hashg_u64(h: &[u64; 4]) -> HashG<u64> {
    HashG { a: h[0], b: h[1], c: h[2], d: h[3] }
}

fn tail_of(v: &[(u64, u64)]) -> TailG<u64> {
    let mut t = TailG::TNil;
    for (f, s) in v.iter().rev() {
        t = TailG::TCons(*f, *s, Box::new(t));
    }
    t
}

fn tail_vec(t: &TailG<u64>) -> Vec<(u64, u64)> {
    let mut out = vec![];
    let mut cur = t;
    while let TailG::TCons(f, s, tl) = cur {
        out.push((*f, *s));
        cur = tl;
    }
    out
}

fn floors_of(v: &[u64]) -> FloorsG<u64> {
    let mut fl = FloorsG::FNil;
    for x in v.iter().rev() {
        fl = FloorsG::FCons(*x, Box::new(fl));
    }
    fl
}

fn floors_vec(fl: &FloorsG<u64>) -> Vec<u64> {
    let mut out = vec![];
    let mut cur = fl;
    while let FloorsG::FCons(x, tl) = cur {
        out.push(*x);
        cur = tl;
    }
    out
}

/// Native mirror of the consensus fold step for tests and measurement,
/// running the same `molt_petit` functions at `U64Backend`: `Some(next)`
/// when the step accepts.
///
/// Unlike [`FoldProver::step`], this does **not** check block-id binding
/// against `fold_block_id`, 40-bit (`CMP_BITS`) scalar range bounds on
/// `slot`/`height`/`key_index`, or parameter/state shape preconditions
/// (`n > 0`, `era > 0`, `st.tail.len() == n - 1`, or `st.extra.len()`
/// matching `mode` — `Mode::K` with short `st.extra` fails open and
/// `Mode::Lock` indexes `st.extra[0]`).
pub fn native_step(n: u64, mode: Mode, st: &FoldState, b: &FoldBlock) -> Option<FoldState> {
    let be = U64Backend;
    let q = molt_petit::quorum(n);
    let cs = CertStateG { tip_id: hashg_u64(&st.tip_id), tip_slot: st.tip_slot, tip_height: st.tip_height, tail: tail_of(&st.tail) };
    let bg = BlockG { slot: b.slot, height: b.height, has_prev: true, prev: hashg_u64(&b.prev), id: hashg_u64(&b.id) };
    let (ok, extra) = match mode {
        Mode::K => {
            let fl = floors_of(&st.extra);
            let ok = cert_step_k_be(&be, n, q, &cs, &fl, &bg, b.key_index);
            (ok, floors_vec(&cert_next_floors_be(&be, n, &fl, &bg, b.key_index)))
        }
        Mode::Sched { era } => (cert_step_sched_be(&be, n, q, era, &cs, &bg, b.key_index), vec![]),
        Mode::Lock => (cert_step_lock_be(&be, n, q, &cs, st.extra[0], &bg, b.key_index), vec![b.key_index]),
    };
    if !ok {
        return None;
    }
    let tail = tail_vec(&cert_next_tail_be(&be, &cs.tail, b.slot));
    Some(FoldState { tip_id: b.id, tip_slot: b.slot, tip_height: b.height, tip_sig: b.sig, tail, extra })
}

/// `CommonCircuitData` for a cyclic circuit of `2^bits` gates: a recursive
/// verifier padded to that size (plonky2's own construction; the step
/// circuit is padded to the same size and must use only gates it contains).
fn common_data_for_recursion(bits: usize) -> CommonCircuitData<F, D> {
    let config = CircuitConfig::standard_recursion_config();
    let builder = CircuitBuilder::<F, D>::new(config);
    let data = builder.build::<C>();
    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::<F, D>::new(config);
    let proof = builder.add_virtual_proof_with_pis(&data.common);
    let verifier_data = builder.add_virtual_verifier_data(data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&proof, &verifier_data, &data.common);
    let data = builder.build::<C>();

    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::<F, D>::new(config);
    let proof = builder.add_virtual_proof_with_pis(&data.common);
    let verifier_data = builder.add_virtual_verifier_data(data.common.config.fri_config.cap_height);
    builder.verify_proof::<C>(&proof, &verifier_data, &data.common);
    while builder.num_gates() < 1 << bits {
        builder.add_gate(NoopGate, vec![]);
    }
    builder.build::<C>().common
}

pub const DELEG_DOMAIN_TAG: u64 = 0x4445_4C45_4700_0001;
pub const BUNDLE_DOMAIN_TAG: u64 = 0x4255_4E44_4C45_0001;
pub const CERT_DOMAIN_TAG: u64 = 0x4345_5254_0000_0001;
pub const KEY_FOR_DOMAIN_TAG: u64 = 0x4B45_5946_4F52_0001;

/// Domain-separated message signed by a producer's offline cold root to
/// delegate `hot_pk` for `(producer, key_index)`. Matches the circuit wire
/// layout in `FoldProver::build` bit-for-bit.
pub fn deleg_digest(producer: u64, key_index: u64, hot_pk: &[F]) -> [F; 4] {
    let mut inp = Vec::with_capacity(4 + hot_pk.len());
    inp.push(F::from_canonical_u64(DELEG_DOMAIN_TAG));
    inp.push(F::from_canonical_u64(producer));
    inp.push(F::from_canonical_u64(key_index & 0xffff_ffff));
    inp.push(F::from_canonical_u64(key_index >> 32));
    inp.extend_from_slice(hot_pk);
    PoseidonHash::hash_no_pad(&inp).elements
}

/// Deterministic 256-bit handle committing to the delegation and block signature
/// in a `SignatureBundle`, matching the in-circuit `sig_w` commitment.
pub fn bundle_digest(
    producer: u64,
    key_index: u64,
    hot_pk: &[F],
    deleg_sig_dig: [u64; 4],
    block_sig_dig: [u64; 4],
) -> [u64; 4] {
    let mut inp = Vec::with_capacity(12 + hot_pk.len());
    inp.push(F::from_canonical_u64(BUNDLE_DOMAIN_TAG));
    inp.push(F::from_canonical_u64(producer));
    inp.push(F::from_canonical_u64(key_index & 0xffff_ffff));
    inp.push(F::from_canonical_u64(key_index >> 32));
    inp.extend_from_slice(hot_pk);
    for limb in deleg_sig_dig {
        inp.push(F::from_canonical_u64(limb));
    }
    for limb in block_sig_dig {
        inp.push(F::from_canonical_u64(limb));
    }
    let d = PoseidonHash::hash_no_pad(&inp).elements;
    [
        d[0].to_canonical_u64(),
        d[1].to_canonical_u64(),
        d[2].to_canonical_u64(),
        d[3].to_canonical_u64(),
    ]
}

/// Ceremony cold-root registry: a Poseidon Merkle tree of depth `pbits` whose
/// `n` leaves (`0..n`) are the validators' offline cold-root public keys
/// (`cold_pks`). Unused leaves (`p >= n`) are zero-padded and unreachable
/// because every fold step proves `p = slot % n < n`.
pub struct ColdRootRegistry {
    pub tree: MerkleTree<F, PoseidonHash>,
    pub n: usize,
    pub pbits: usize,
    pub cold_pk_fe: usize,
}

impl ColdRootRegistry {
    pub fn new(cold_pks: &[Vec<F>]) -> Self {
        assert!(!cold_pks.is_empty(), "cold root registry must have n >= 1");
        let n = cold_pks.len();
        let cold_pk_fe = cold_pks[0].len();
        assert!(
            cold_pks.iter().all(|pk| pk.len() == cold_pk_fe),
            "all cold public keys must have equal length"
        );
        let pbits = (usize::BITS - (n.max(2) - 1).leading_zeros()) as usize;
        let leaves = (0..1usize << pbits)
            .map(|i| {
                if i < n {
                    cold_pks[i].clone()
                } else {
                    vec![F::ZERO; cold_pk_fe]
                }
            })
            .collect();
        Self { tree: MerkleTree::new(leaves, 0), n, pbits, cold_pk_fe }
    }

    pub fn root(&self) -> HashOut<F> {
        self.tree.cap.0[0]
    }

    pub fn path(&self, p: usize) -> MerkleProof<F, PoseidonHash> {
        assert!(p < self.n, "producer {p} out of range for registry size {}", self.n);
        self.tree.prove(p)
    }
}

/// What binds a fold step to block signatures and cold-root delegations:
/// verifier data for both the hot block signature circuit and the cold-root
/// delegation circuit, plus the ceremony's [`ColdRootRegistry`] Merkle root.
#[derive(Clone)]
pub struct SigBinding {
    pub sig_verifier: VerifierCircuitData<F, C, D>,
    pub deleg_verifier: VerifierCircuitData<F, C, D>,
    pub hot_pk_fe: usize,
    pub cold_pk_fe: usize,
    pub cold_roots_root: HashOut<F>,
    pub pbits: usize,
}

/// One block's signature evidence for the fold circuit: a hot signature subproof
/// over `b.id`, a cold-root delegation subproof binding `(slot % n, key_index, hot_pk)`,
/// and the Merkle authentication path for `cold_pk` at `slot % n`.
pub struct BlockSig {
    pub proof: ProofWithPublicInputs<F, C, D>,
    pub deleg_proof: ProofWithPublicInputs<F, C, D>,
    pub cold_path: MerkleProof<F, PoseidonHash>,
}

/// Drives the cyclic certificate: genesis, then one proof per block.
pub struct FoldProver {
    /// `None` only for structure tests: such a certificate says nothing about
    /// who signed.
    pub sig: Option<SigBinding>,
    pub n: usize,
    pub mode: Mode,
    genesis: FoldState,
    common: CommonCircuitData<F, D>,
    digest: Option<Vec<F>>,
    pub verifier_data: Option<VerifierCircuitData<F, C, D>>,
    /// Gate count of the step circuit before padding (for the bench).
    pub step_gates: usize,
    /// Wall-clock of the last step's circuit build and of its proof.
    pub last_build: std::time::Duration,
    pub last_prove: std::time::Duration,
}

impl FoldProver {
    /// Fix the recursion shape: the inner proof's `CommonCircuitData` must be
    /// the step circuit's own, and the step circuit contains the verifier for
    /// that shape. Start from a padded recursive verifier and rebuild until
    /// the shape is a fixed point.
    pub fn new(n: usize, mode: Mode, genesis_block: &FoldBlock, bits: usize, sig: Option<SigBinding>) -> Result<Self> {
        // The division gadget (`MpCircuit::divmod`) is sound only for divisors `0 < d < 2^20`
        // so that `q * d + r < 2^60` stays below the Goldilocks modulus; `n` and `era` are its divisors.
        ensure!(n > 0 && n < (1 << 20), "committee size n={} out of division gadget range (0, 2^20)", n);
        if let Mode::Sched { era } = mode {
            ensure!(era > 0 && era < (1 << 20), "era={} out of division gadget range (0, 2^20)", era);
        }
        ensure!(genesis_block.slot == 0, "genesis slot {} != 0", genesis_block.slot);
        ensure!(genesis_block.height == 0, "genesis height {} != 0", genesis_block.height);
        ensure!(genesis_block.prev == [0; 4], "genesis prev must be [0; 4]");
        ensure!(
            genesis_block.key_index < (1u64 << CMP_BITS),
            "genesis key_index {} >= 2^{CMP_BITS}",
            genesis_block.key_index
        );
        let p = crate::fold_crypto::GOLDILOCKS_ORDER;
        ensure!(
            genesis_block.id.iter().all(|&x| x < p),
            "genesis id contains non-canonical limb >= GOLDILOCKS_ORDER"
        );
        ensure!(
            genesis_block.sig.iter().all(|&x| x < p),
            "genesis sig contains non-canonical limb >= GOLDILOCKS_ORDER"
        );
        let expected_id = fold_block_id(
            0,
            0,
            false,
            [0; 4],
            false,
            [0; 4],
            genesis_block.contents_hash,
            genesis_block.key_index,
        );
        ensure!(
            genesis_block.id == expected_id,
            "genesis id does not match fold_block_id"
        );
        let mut fp = Self {
            sig,
            n,
            mode,
            genesis: FoldState::genesis(n, mode, genesis_block, genesis_block.sig),
            common: common_data_for_recursion(bits),
            digest: None,
            verifier_data: None,
            step_gates: 0,
            last_build: Default::default(),
            last_prove: Default::default(),
        };
        let g = fp.genesis.clone();
        let probe_ch = [0u64; 4];
        let probe_id = fold_block_id(g.tip_slot + 1, g.tip_height + 1, true, g.tip_id, true, g.tip_sig, probe_ch, 0);
        let probe = FoldBlock {
            slot: g.tip_slot + 1,
            height: g.tip_height + 1,
            prev: g.tip_id,
            id: probe_id,
            sig: [0u64; 4],
            contents_hash: probe_ch,
            key_index: 0,
        };
        for _ in 0..8 {
            let built = fp.build(&fp.common, &g, &probe, None)?;
            fp.step_gates = built.gates;
            if built.success {
                fp.verifier_data = Some(built.data.verifier_data());
                fp.digest = Some(built.data.verifier_only.circuit_digest.elements.to_vec());
                return Ok(fp);
            }
            fp.common = built.data.common;
        }
        bail!("recursion shape did not converge")
    }

    pub fn verifier_data(&self) -> &VerifierCircuitData<F, C, D> {
        self.verifier_data.as_ref().expect("verifier data initialized")
    }

    pub fn degree_bits(&self) -> usize {
        self.common.degree_bits()
    }

    pub fn genesis_state(&self) -> &FoldState {
        &self.genesis
    }

    /// Build the step circuit for `(prev, b)` and prove it. `inner` is the
    /// previous step's proof (`None` at the first step, which starts from the
    /// genesis constant). Returns the circuit data and the new proof.
    pub fn step(
        &mut self,
        prev: &FoldState,
        inner: Option<&ProofWithPublicInputs<F, C, D>>,
        b: &FoldBlock,
        sig: Option<&BlockSig>,
    ) -> Result<(CircuitData<F, C, D>, ProofWithPublicInputs<F, C, D>)> {
        ensure!(self.sig.is_some() == sig.is_some(), "signature evidence must match the binding");
        let t = std::time::Instant::now();
        let Built { data, pw, vd_t, cond, inner_t, success, .. } = self.build(&self.common, prev, b, sig)?;
        self.last_build = t.elapsed();
        ensure!(success, "step circuit does not have the recursion shape");
        let gen_f = self.genesis.to_fields();
        let mut pw = pw;
        let digest: Vec<F> = data.verifier_only.circuit_digest.elements.to_vec();
        match &self.digest {
            None => self.digest = Some(digest),
            Some(d) => ensure!(*d == digest, "step circuit changed between builds"),
        }
        // (6) Witness the recursion and prove.
        match inner {
            None => {
                pw.set_bool_target(cond, false)?;
                // The base case's public inputs are the genesis state.
                pw.set_proof_with_pis_target::<C, D>(
                    &inner_t,
                    &cyclic_base_proof(
                        &data.common,
                        &data.verifier_only,
                        gen_f.iter().copied().enumerate().collect(),
                    ),
                )?;
            }
            Some(p) => {
                pw.set_bool_target(cond, true)?;
                pw.set_proof_with_pis_target(&inner_t, p)?;
            }
        }
        pw.set_verifier_data_target(&vd_t, &data.verifier_only)?;
        let t = std::time::Instant::now();
        let proof = data.prove(pw)?;
        self.last_prove = t.elapsed();
        check_cyclic_proof_verifier_data(&proof, &data.verifier_only, &data.common)?;
        data.verify(proof.clone())?;
        Ok((data, proof))
    }

    /// Build the step circuit for `(prev, b)` against the inner shape `common`.
    /// With a binding, `sig` is the witness (`None` while fixing the shape:
    /// targets only, never proved).
    fn build(
        &self,
        common: &CommonCircuitData<F, D>,
        prev: &FoldState,
        b: &FoldBlock,
        sig: Option<&BlockSig>,
    ) -> Result<Built> {
        let mut common = common.clone();
        let n = self.n;
        let mode = self.mode;
        let slen = FoldState::len_for(n, mode);
        let be = MpCircuit::new();

        // (1) Public outputs first (connected to the computed next state below),
        // then the verifier data, then the inner proof target.
        let (outs, vd_t, cond, inner_t) = {
            let mut bl = be.b.borrow_mut();
            let outs: Vec<Target> = (0..slen).map(|_| bl.add_virtual_public_input()).collect();
            let vd_t = bl.add_verifier_data_public_inputs();
            common.num_public_inputs = bl.num_public_inputs();
            let cond = bl.add_virtual_bool_target_safe();
            let inner_t = bl.add_virtual_proof_with_pis(&common);
            (outs, vd_t, cond, inner_t)
        };

        // (2) The previous state: the inner proof's state, or the genesis.
        let gen_f = self.genesis.to_fields();
        let prev_f = prev.to_fields();
        let prev_m: Vec<MNum> = (0..slen)
            .map(|i| {
                let t = {
                    let mut bl = be.b.borrow_mut();
                    let g = bl.constant(gen_f[i]);
                    bl.select(cond, inner_t.public_inputs[i], g)
                };
                be.wrap(t, prev_f[i])
            })
            .collect();
        let tail_m: TailG<MNum> = {
            let mut t = TailG::TNil;
            for j in (0..n.saturating_sub(1)).rev() {
                t = TailG::TCons(prev_m[10 + 2 * j], prev_m[10 + 2 * j + 1], Box::new(t));
            }
            t
        };
        let st = CertStateG {
            tip_id: HashG { a: prev_m[0], b: prev_m[1], c: prev_m[2], d: prev_m[3] },
            tip_slot: prev_m[4],
            tip_height: prev_m[5],
            tail: tail_m,
        };
        let extra0 = 10 + 2 * n.saturating_sub(1);

        // (3) The block (prover's witness) and the circuit constants.
        let inp = |v: u64| be.input(F::from_canonical_u64(v));
        let bg = BlockG {
            slot: inp(b.slot),
            height: inp(b.height),
            has_prev: true,
            prev: HashG { a: inp(b.prev[0]), b: inp(b.prev[1]), c: inp(b.prev[2]), d: inp(b.prev[3]) },
            id: HashG { a: inp(b.id[0]), b: inp(b.id[1]), c: inp(b.id[2]), d: inp(b.id[3]) },
        };
        let sig_w = [
            inp(b.sig[0]),
            inp(b.sig[1]),
            inp(b.sig[2]),
            inp(b.sig[3]),
        ];
        let ki = inp(b.key_index);
        let ch_halves: [(MNum, MNum); 4] = b.contents_hash.map(|w| {
            (inp(w & 0xffff_ffff), inp(w >> 32))
        });
        // `lt` and `divmod` are sound below 2^CMP_BITS. Every number in the
        // step is built from these three, the hash limbs (compared only by
        // `eq`), small constants, and the previous step's outputs, which were
        // built the same way; so range-checking the block's scalars suffices.
        let ki_halves = {
            let mut bl = be.b.borrow_mut();
            for x in [&bg.slot, &bg.height, &ki] {
                bl.range_check(MpCircuit::target(x), CMP_BITS);
            }
            let split_canonical = |bl: &mut CircuitBuilder<F, D>, t: Target| -> [Target; 2] {
                let (lo, hi) = bl.split_low_high(t, 32, 64);
                let max_u32 = bl.constant(F::from_canonical_u64(0xffff_ffff));
                let is_max = bl.is_equal(hi, max_u32);
                let bad = bl.mul(is_max.target, lo);
                let zero = bl.zero();
                bl.connect(bad, zero);
                [lo, hi]
            };
            for limb in &sig_w {
                split_canonical(&mut bl, MpCircuit::target(limb));
            }
            let mut hash_targets = Vec::with_capacity(32);
            hash_targets.extend_from_slice(&split_canonical(&mut bl, MpCircuit::target(&bg.slot)));
            hash_targets.extend_from_slice(&split_canonical(&mut bl, MpCircuit::target(&bg.height)));
            hash_targets.push(bl.one());
            for limb in [&bg.prev.a, &bg.prev.b, &bg.prev.c, &bg.prev.d] {
                hash_targets.extend_from_slice(&split_canonical(&mut bl, MpCircuit::target(limb)));
            }
            hash_targets.push(bl.one());
            for limb in [&prev_m[6], &prev_m[7], &prev_m[8], &prev_m[9]] {
                hash_targets.extend_from_slice(&split_canonical(&mut bl, MpCircuit::target(limb)));
            }
            for (lo, hi) in &ch_halves {
                let lo_t = MpCircuit::target(lo);
                let hi_t = MpCircuit::target(hi);
                bl.range_check(lo_t, 32);
                bl.range_check(hi_t, 32);
                hash_targets.push(lo_t);
                hash_targets.push(hi_t);
            }
            let ki_halves = split_canonical(&mut bl, MpCircuit::target(&ki));
            hash_targets.extend_from_slice(&ki_halves);

            let computed_id = bl.hash_n_to_hash_no_pad::<PoseidonHash>(hash_targets);
            bl.connect(computed_id.elements[0], MpCircuit::target(&bg.id.a));
            bl.connect(computed_id.elements[1], MpCircuit::target(&bg.id.b));
            bl.connect(computed_id.elements[2], MpCircuit::target(&bg.id.c));
            bl.connect(computed_id.elements[3], MpCircuit::target(&bg.id.d));
            ki_halves
        };
        let n_m = be.constant(F::from_canonical_u64(n as u64));
        let q_m = be.constant(F::from_canonical_u64(molt_petit::quorum(n as u64)));

        // (3b) The block's signature + cold-root delegation:
        // verify hot sig subproof over b.id, verify cold delegation subproof over
        // deleg_digest(slot % n, key_index, hot_pk), check cold_pk against the
        // ColdRootRegistry at slot % n, and bind b.sig to bundle_digest.
        if let Some(sb) = &self.sig {
            let p = MpBackendK::rem(&be, bg.slot, n_m);
            let mut bl = be.b.borrow_mut();

            let st = bl.add_virtual_proof_with_pis(&sb.sig_verifier.common);
            let sig_vd = bl.constant_verifier_data(&sb.sig_verifier.verifier_only);
            bl.verify_proof::<C>(&st, &sig_vd, &sb.sig_verifier.common);
            let hot_pk = st.public_inputs[..sb.hot_pk_fe].to_vec();
            for (i, x) in [&bg.id.a, &bg.id.b, &bg.id.c, &bg.id.d].into_iter().enumerate() {
                bl.connect(st.public_inputs[sb.hot_pk_fe + i], MpCircuit::target(x));
            }
            let block_sig_dig = &st.public_inputs[sb.hot_pk_fe + 4..sb.hot_pk_fe + 8];

            let dt = bl.add_virtual_proof_with_pis(&sb.deleg_verifier.common);
            let deleg_vd = bl.constant_verifier_data(&sb.deleg_verifier.verifier_only);
            bl.verify_proof::<C>(&dt, &deleg_vd, &sb.deleg_verifier.common);
            let cold_pk = dt.public_inputs[..sb.cold_pk_fe].to_vec();
            let deleg_msg = &dt.public_inputs[sb.cold_pk_fe..sb.cold_pk_fe + 4];
            let deleg_sig_dig = &dt.public_inputs[sb.cold_pk_fe + 4..sb.cold_pk_fe + 8];

            let deleg_tag = bl.constant(F::from_canonical_u64(DELEG_DOMAIN_TAG));
            let mut deleg_inp = Vec::with_capacity(4 + sb.hot_pk_fe);
            deleg_inp.push(deleg_tag);
            deleg_inp.push(MpCircuit::target(&p));
            deleg_inp.push(ki_halves[0]);
            deleg_inp.push(ki_halves[1]);
            deleg_inp.extend_from_slice(&hot_pk);
            let expected_deleg = bl.hash_n_to_hash_no_pad::<PoseidonHash>(deleg_inp);
            for i in 0..4 {
                bl.connect(deleg_msg[i], expected_deleg.elements[i]);
            }

            let p_bits = bl.split_le(MpCircuit::target(&p), sb.pbits);
            let cold_path = MerkleProofTarget {
                siblings: (0..sb.pbits).map(|_| bl.add_virtual_hash()).collect(),
            };
            let cold_root = bl.constant_hash(sb.cold_roots_root);
            bl.verify_merkle_proof::<PoseidonHash>(cold_pk, &p_bits, cold_root, &cold_path);

            let bundle_tag = bl.constant(F::from_canonical_u64(BUNDLE_DOMAIN_TAG));
            let mut bundle_inp = Vec::with_capacity(12 + sb.hot_pk_fe);
            bundle_inp.push(bundle_tag);
            bundle_inp.push(MpCircuit::target(&p));
            bundle_inp.push(ki_halves[0]);
            bundle_inp.push(ki_halves[1]);
            bundle_inp.extend_from_slice(&hot_pk);
            bundle_inp.extend_from_slice(deleg_sig_dig);
            bundle_inp.extend_from_slice(block_sig_dig);
            let expected_bundle = bl.hash_n_to_hash_no_pad::<PoseidonHash>(bundle_inp);
            for (i, x) in sig_w.iter().enumerate() {
                bl.connect(expected_bundle.elements[i], MpCircuit::target(x));
            }

            if let Some(w) = sig {
                let mut pw = be.pw.borrow_mut();
                pw.set_proof_with_pis_target(&st, &w.proof)?;
                pw.set_proof_with_pis_target(&dt, &w.deleg_proof)?;
                ensure!(
                    w.cold_path.siblings.len() == cold_path.siblings.len(),
                    "cold registry path length"
                );
                for (t, h) in cold_path.siblings.iter().zip(&w.cold_path.siblings) {
                    pw.set_hash_target(*t, *h)?;
                }
            }
        }

        // (4) The verified step, executed as a circuit; then the next state.
        let mut next_extra: Vec<MNum> = vec![];
        let ok = match mode {
            Mode::K => {
                let fl = {
                    let mut f = FloorsG::FNil;
                    for i in (0..n).rev() {
                        f = FloorsG::FCons(prev_m[extra0 + i], Box::new(f));
                    }
                    f
                };
                let ok = cert_step_k_be(&be, n_m, q_m, &st, &fl, &bg, ki);
                let mut cur = cert_next_floors_be(&be, n_m, &fl, &bg, ki);
                while let FloorsG::FCons(x, tl) = cur {
                    next_extra.push(x);
                    cur = *tl;
                }
                ok
            }
            Mode::Sched { era } => {
                let era_m = be.constant(F::from_canonical_u64(era));
                cert_step_sched_be(&be, n_m, q_m, era_m, &st, &bg, ki)
            }
            Mode::Lock => {
                next_extra.push(ki);
                cert_step_lock_be(&be, n_m, q_m, &st, prev_m[extra0], &bg, ki)
            }
        };
        be.assert(ok);
        let next_tail = cert_next_tail_be(&be, &st.tail, bg.slot);
        let mut next: Vec<MNum> = vec![
            bg.id.a, bg.id.b, bg.id.c, bg.id.d,
            bg.slot, bg.height,
            sig_w[0], sig_w[1], sig_w[2], sig_w[3],
        ];
        let mut cur = next_tail;
        while let TailG::TCons(f, s, tl) = cur {
            next.push(f);
            next.push(s);
            cur = *tl;
        }
        next.extend(next_extra);
        ensure!(next.len() == slen, "state length {} != {}", next.len(), slen);

        // (5) Expose the next state; verify the inner proof (or a dummy).
        {
            let mut bl = be.b.borrow_mut();
            for (o, x) in outs.iter().zip(&next) {
                bl.connect(*o, MpCircuit::target(x));
            }
            bl.conditionally_verify_cyclic_proof_or_dummy::<C>(cond, &inner_t, &common)?;
        }
        let MpCircuit { b: bl, pw } = be;
        let bl = bl.into_inner();
        let gates = bl.num_gates();
        let (data, success) = bl.try_build_with_options::<C>(true);
        Ok(Built { data, pw: pw.into_inner(), vd_t, cond, inner_t, success, gates })
    }
}

struct Built {
    data: CircuitData<F, C, D>,
    pw: PartialWitness<F>,
    vd_t: VerifierCircuitTarget,
    cond: BoolTarget,
    inner_t: ProofWithPublicInputsTarget<D>,
    success: bool,
    gates: usize,
}


/// A demo chain: genesis at slot 0, then `len` blocks at slots 1, 2, ...,
/// each by key index `slot / n` (accepted by all three modes, with
/// `era = n` in mode 2). Ids are computed natively with `fold_block_id`.
pub fn demo_chain(n: usize, len: u64) -> (FoldBlock, Vec<FoldBlock>) {
    let contents_hash = [0u64; 4];
    let g_sig = [0u64; 4];
    let g = FoldBlock {
        slot: 0,
        height: 0,
        prev: [0; 4],
        id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], contents_hash, 0),
        sig: g_sig,
        contents_hash,
        key_index: 0,
    };
    let mut bs = Vec::with_capacity(len as usize);
    let mut prev = g.id;
    let mut prev_sig = g.sig;
    for s in 1..=len {
        let ki = s / n as u64;
        let sig = [s, 0, 0, 0];
        let id = fold_block_id(s, s, true, prev, true, prev_sig, contents_hash, ki);
        let b = FoldBlock {
            slot: s,
            height: s,
            prev,
            id,
            sig,
            contents_hash,
            key_index: ki,
        };
        prev = id;
        prev_sig = sig;
        bs.push(b);
    }
    (g, bs)
}

/// The client's view of a certificate state (`stateView` in
/// `Spec/RustBridge.lean`): tip id, slot, height, and the present tail slots
/// `s` with `tip_slot + 2 - n <= s`. This is what a decoder hands the client
/// as its `CertClaim` (tip fields, and tail blocks right in their slots).
pub fn state_view(n: usize, st: &FoldState) -> ([u64; 4], u64, u64, Vec<u64>) {
    let lo = (st.tip_slot + 2).saturating_sub(n as u64);
    let tail = st.tail.iter().filter(|(f, s)| *f == 1 && lo <= *s).map(|(_, s)| *s).collect();
    (st.tip_id, st.tip_slot, st.tip_height, tail)
}

/// The view of the claim the model derives from a history
/// (`claimView (modelClaimOf n G bs)`).
pub fn history_view(n: usize, g: &FoldBlock, bs: &[FoldBlock]) -> ([u64; 4], u64, u64, Vec<u64>) {
    let t = bs.last().unwrap_or(g);
    let lo = (t.slot + 2).saturating_sub(n as u64);
    let tail = std::iter::once(g).chain(bs).map(|b| b.slot).filter(|s| lo <= *s).collect();
    (t.id, t.slot, t.height, tail)
}

/// The state a certificate proof exposes, decoded.
pub fn exposed_state(n: usize, mode: Mode, proof: &ProofWithPublicInputs<F, C, D>) -> Result<FoldState> {
    let slen = FoldState::len_for(n, mode);
    if proof.public_inputs.len() < slen {
        bail!("short public inputs");
    }
    let v: Vec<u64> = proof.public_inputs[..slen].iter().map(|x| x.to_canonical_u64()).collect();
    let tl = n.saturating_sub(1);
    Ok(FoldState {
        tip_id: [v[0], v[1], v[2], v[3]],
        tip_slot: v[4],
        tip_height: v[5],
        tip_sig: [v[6], v[7], v[8], v[9]],
        tail: (0..tl).map(|j| (v[10 + 2 * j], v[11 + 2 * j])).collect(),
        extra: v[10 + 2 * tl..].to_vec(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Recursion shape used by the tests and the bench.
    pub const BITS: usize = 13;

    /// A chain of `len` blocks after genesis, slots 1, 2, ..., with key
    /// indices from `kis`.
    fn chain(kis: &[u64]) -> (FoldBlock, Vec<FoldBlock>) {
        let g_ch = [1, 11, 3, 0xabc];
        let g_sig = [100, 200, 300, 400];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut out = vec![];
        let mut prev = g.id;
        let mut parent_sig = g.sig;
        for (i, ki) in kis.iter().enumerate() {
            let slot = i as u64 + 1;
            let height = i as u64 + 1;
            let contents_hash = [slot * 7 + 1, height + 11, *ki + 3, 0xabc];
            let sig = [slot * 10 + 1, 2, 3, 4];
            let id = fold_block_id(slot, height, true, prev, true, parent_sig, contents_hash, *ki);
            let b = FoldBlock {
                slot,
                height,
                prev,
                id,
                sig,
                contents_hash,
                key_index: *ki,
            };
            prev = b.id;
            parent_sig = b.sig;
            out.push(b);
        }
        (g, out)
    }

    fn run(n: usize, mode: Mode, kis: &[u64]) {
        let (g, bs) = chain(kis);
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for b in &bs {
            let next = native_step(n as u64, mode, &st, b).expect("native fold accepts");
            let (_, p) = fp.step(&st, proof.as_ref(), b, None).expect("circuit step");
            assert_eq!(exposed_state(n, mode, &p).unwrap(), next, "circuit state == native state");
            let k = bs.iter().position(|x| x.slot == b.slot).unwrap();
            assert_eq!(state_view(n, &next), history_view(n, &g, &bs[..=k]), "stateView == claimView (modelClaimOf)");
            st = next;
            proof = Some(p);
        }
    }

    #[test]
    fn fold_k_matches_native() {
        // Floors: producer slot%3; key indices rise per producer.
        run(3, Mode::K, &[0, 1, 1, 2, 2]);
    }

    #[test]
    fn fold_sched_matches_native() {
        // era 2: slot/2 <= ki.
        run(3, Mode::Sched { era: 2 }, &[0, 1, 1, 2, 2]);
    }

    #[test]
    fn fold_lock_matches_native() {
        // n = 3: slots 1,2 share era 0 with genesis (g = 0), slot 3 moves to 1.
        run(3, Mode::Lock, &[0, 0, 1, 1, 1]);
    }

    fn fails<T>(f: impl FnOnce() -> Result<T>) -> bool {
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
            Ok(r) => r.is_err(),
            Err(_) => true,
        }
    }

    #[test]
    fn rejected_block_has_no_proof() {
        let (g, bs) = chain(&[0, 1]);
        let mode = Mode::Lock;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        // Key index 0 then 1 inside one n-era breaks lock-step (slots 1, 2 < 3).
        let st1 = native_step(3, mode, &st0, &bs[0]).unwrap();
        assert!(native_step(3, mode, &st1, &bs[1]).is_none());
        let (_, p1) = fp.step(&st0, None, &bs[0], None).unwrap();
        assert!(fails(|| fp.step(&st1, Some(&p1), &bs[1], None)));
    }

    /// Fold `kis` up to its last block, which the native fold rejects. Then make
    /// each `divmod` call in that block's step dishonest in turn, with the witness
    /// `(q + 1, r - d)` and every other constraint as built: proving must fail
    /// every time.
    fn dishonest_division_has_no_proof(n: usize, mode: Mode, kis: &[u64]) {
        use crate::mp_circuit::DIVMOD_TAMPER;
        let (g, bs) = chain(kis);
        let (good, last) = bs.split_at(bs.len() - 1);
        let bad = &last[0];
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        eprintln!("FOLD_SIZE n={} degree_bits={} step_gates={}", n, fp.degree_bits(), fp.step_gates);
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for b in good {
            let next = native_step(n as u64, mode, &st, b).expect("native fold accepts");
            let (_, p) = fp.step(&st, proof.as_ref(), b, None).expect("circuit step");
            st = next;
            proof = Some(p);
        }
        assert!(native_step(n as u64, mode, &st, bad).is_none(), "native fold rejects the last block");
        DIVMOD_TAMPER.with(|c| c.set((None, 0)));
        assert!(fails(|| fp.step(&st, proof.as_ref(), bad, None)), "honest witness proves a rejected block");
        let calls = DIVMOD_TAMPER.with(|c| c.get().1);
        assert!(calls > 0, "the rejected block's step makes no divmod call");
        for k in 0..calls {
            DIVMOD_TAMPER.with(|c| c.set((Some(k), 0)));
            let proved = !fails(|| fp.step(&st, proof.as_ref(), bad, None));
            DIVMOD_TAMPER.with(|c| c.set((None, 0)));
            assert!(!proved, "dishonest divmod witness at call {} of {} proves a rejected block", k, calls);
        }
    }

    #[test]
    fn dishonest_division_k_has_no_proof() {
        // Mode 1, n = 3: slot 1 (producer 1) raises its floor to 1; slot 4
        // (producer 1 again) signs under version 0, below that floor.
        dishonest_division_has_no_proof(3, Mode::K, &[1, 0, 0, 0]);
    }

    #[test]
    fn dishonest_division_lock_has_no_proof() {
        // Mode 3, n = 3: versions 0 then 1 inside one grid window (slots 1, 2).
        dishonest_division_has_no_proof(3, Mode::Lock, &[0, 1]);
    }

    #[test]
    fn dishonest_division_sched_has_no_proof() {
        // Mode 2, n = 3, era 2: slot 2 (generation 1) under version 2 is
        // accepted. The dishonest pair raises the generation to 2, which version
        // 2 still meets, so only the remainder range check can refuse it.
        use crate::mp_circuit::DIVMOD_TAMPER;
        let (n, mode) = (3usize, Mode::Sched { era: 2 });
        let (g, bs) = chain(&[0, 2]);
        let (good, last) = bs.split_at(bs.len() - 1);
        let blk = &last[0];
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for b in good {
            let next = native_step(n as u64, mode, &st, b).expect("native fold accepts");
            let (_, p) = fp.step(&st, proof.as_ref(), b, None).expect("circuit step");
            st = next;
            proof = Some(p);
        }
        assert!(native_step(n as u64, mode, &st, blk).is_some(), "native fold accepts the last block");
        DIVMOD_TAMPER.with(|c| c.set((None, 0)));
        assert!(!fails(|| fp.step(&st, proof.as_ref(), blk, None)), "honest witness does not prove an accepted block");
        let calls = DIVMOD_TAMPER.with(|c| c.get().1);
        assert!(calls > 0, "the Sched step makes no divmod call");
        for k in 0..calls {
            DIVMOD_TAMPER.with(|c| c.set((Some(k), 0)));
            let proved = !fails(|| fp.step(&st, proof.as_ref(), blk, None));
            DIVMOD_TAMPER.with(|c| c.set((None, 0)));
            assert!(!proved, "dishonest divmod witness at call {} of {} proves a Sched block", k, calls);
        }
    }

    #[test]
    fn forged_previous_state_has_no_proof() {
        let (g, bs) = chain(&[0, 0]);
        let mode = Mode::Sched { era: 4 };
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let st1 = native_step(3, mode, &st0, &bs[0]).unwrap();
        let (_, p1) = fp.step(&st0, None, &bs[0], None).unwrap();
        // Claim a different previous tip height than the inner proof exposes.
        let mut forged = st1.clone();
        forged.tip_height += 1;
        let mut b = bs[1];
        b.height += 1;
        b.id = fold_block_id(b.slot, b.height, true, b.prev, true, st1.tip_sig, b.contents_hash, b.key_index);
        assert!(native_step(3, mode, &forged, &b).is_some());
        assert!(fails(|| fp.step(&forged, Some(&p1), &b, None)));
    }

    /// Cold roots + hot keys per `(producer, key index)` using cold-root delegation.
    struct Keys {
        cold_keys: Vec<crate::xmss::Key>,
        hot_keys: std::collections::HashMap<(usize, u64), crate::xmss::Key>,
        vc: crate::xmss::VerifierCircuit,
        reg: ColdRootRegistry,
    }

    fn keys_with_kis(n: usize, kis: &[u64]) -> Keys {
        let p = crate::sphincs::Params::xmss("t", 2, 3);
        let cold_keys: Vec<_> = (0..n)
            .map(|pr| crate::xmss::Key::keygen(p.clone(), 50_000 + pr as u64))
            .collect();
        let cold_pks: Vec<Vec<F>> = cold_keys.iter().map(|k| k.public_key()).collect();
        let reg = ColdRootRegistry::new(&cold_pks);
        let mut hot_keys = std::collections::HashMap::new();
        for pr in 0..n {
            for &ki in kis {
                hot_keys.insert(
                    (pr, ki),
                    crate::xmss::Key::keygen(p.clone(), 1000 * pr as u64 + ki),
                );
            }
        }
        let vc = crate::xmss::VerifierCircuit::build(p);
        Keys { cold_keys, hot_keys, vc, reg }
    }

    fn keys(n: usize, kbits: usize) -> Keys {
        let kis: Vec<u64> = (0..(1u64 << kbits)).collect();
        keys_with_kis(n, &kis)
    }

    fn dig(id: [u64; 4]) -> [F; 4] {
        id.map(F::from_canonical_u64)
    }

    fn make_binding(k: &Keys) -> SigBinding {
        SigBinding {
            sig_verifier: k.vc.data.verifier_data(),
            deleg_verifier: k.vc.data.verifier_data(),
            hot_pk_fe: k.vc.p.pk_fe(),
            cold_pk_fe: k.vc.p.pk_fe(),
            cold_roots_root: k.reg.root(),
            pbits: k.reg.pbits,
        }
    }

    /// Signature + delegation evidence for `msg`, signed by hot key `(pr, ki)`
    /// delegated by `cold_pr`'s cold root for version `deleg_ki`.
    fn evidence_custom(
        k: &Keys,
        cold_pr: usize,
        deleg_ki: u64,
        hot_pr: usize,
        hot_ki: u64,
        msg: [u64; 4],
    ) -> (BlockSig, [u64; 4]) {
        let cold_key = &k.cold_keys[cold_pr];
        let hot_key = &k.hot_keys[&(hot_pr, hot_ki)];
        let hot_pk = hot_key.public_key();
        let dmsg = deleg_digest(cold_pr as u64, deleg_ki, &hot_pk);
        let dsig = cold_key.sign(&dmsg, deleg_ki % (1u64 << k.vc.p.sub_h));
        let dsig_dig = crate::xmss::sig_digest(&dsig, &k.vc.p);
        let deleg_proof = k.vc.prove(&cold_key.public_key(), &dmsg, &dsig).unwrap();

        let bsig = hot_key.sign(&dig(msg), 0);
        let bsig_dig = crate::xmss::sig_digest(&bsig, &k.vc.p);
        let proof = k.vc.prove(&hot_pk, &dig(msg), &bsig).unwrap();

        let bdig = bundle_digest(cold_pr as u64, deleg_ki, &hot_pk, dsig_dig, bsig_dig);
        (
            BlockSig {
                proof,
                deleg_proof,
                cold_path: k.reg.path(cold_pr),
            },
            bdig,
        )
    }

    /// Signature evidence for `b`, signed by key `(pr, ki)` over `msg`.
    fn evidence(k: &Keys, pr: usize, ki: u64, msg: [u64; 4]) -> (BlockSig, [u64; 4]) {
        evidence_custom(k, pr, ki, pr, ki, msg)
    }

    #[test]
    fn signed_fold_binds_signer_and_block() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g_sig = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut bs = Vec::new();
        let mut evs = Vec::new();
        let mut prev = g.id;
        let mut prev_sig = g.sig;
        for s in 1..=4u64 {
            let ki = s / n as u64;
            let pr = (s % n as u64) as usize;
            let id = fold_block_id(s, s, true, prev, true, prev_sig, g_ch, ki);
            let (ev, sdig) = evidence(&k, pr, ki, id);
            let b = FoldBlock {
                slot: s,
                height: s,
                prev,
                id,
                sig: sdig,
                contents_hash: g_ch,
                key_index: ki,
            };
            prev = b.id;
            prev_sig = b.sig;
            bs.push(b);
            evs.push(ev);
        }
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for (b, ev) in bs[..3].iter().zip(&evs[..3]) {
            let next = native_step(n as u64, mode, &st, b).unwrap();
            let (_, p) = fp.step(&st, proof.as_ref(), b, Some(ev)).expect("signed step");
            assert_eq!(exposed_state(n, mode, &p).unwrap(), next);
            st = next;
            proof = Some(p);
        }
        let b = bs[3];
        let pr = (b.slot % n as u64) as usize;
        assert!(native_step(n as u64, mode, &st, &b).is_some());
        // Signed by the producer's key at another index: no proof.
        let (wrong_key, _) = evidence(&k, pr, b.key_index + 1, b.id);
        assert!(fails(|| fp.step(&st, proof.as_ref(), &b, Some(&wrong_key))));
        // Signed by another producer's key at the right index: no proof.
        let (wrong_prod, _) = evidence(&k, (pr + 1) % n, b.key_index, b.id);
        assert!(fails(|| fp.step(&st, proof.as_ref(), &b, Some(&wrong_prod))));
        // The right key, over another message: no proof.
        let (wrong_msg, _) = evidence(&k, pr, b.key_index, [9, 9, 9, 9]);
        assert!(fails(|| fp.step(&st, proof.as_ref(), &b, Some(&wrong_msg))));
        // The right evidence: proof.
        let ok = &evs[3];
        fp.step(&st, proof.as_ref(), &b, Some(ok)).expect("signed step");
    }

    #[test]
    fn fold_block_ids_bound() {
        let (g, bs) = chain(&[0]);
        let mode = Mode::K;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let mut bad_b = bs[0];
        bad_b.id[0] ^= 1;
        assert!(fails(|| fp.step(&st0, None, &bad_b, None)));
    }

    #[test]
    fn fold_key_index_bound() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g_sig = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let honest_ki = 0;
        let forged_ki = honest_ki + 1;
        let pr = (1 % n as u64) as usize;
        let honest_id = fold_block_id(1, 1, true, g.id, true, g.sig, g_ch, honest_ki);
        let (honest_ev, honest_sdig) = evidence(&k, pr, honest_ki, honest_id);

        let honest_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id: honest_id,
            sig: honest_sdig,
            contents_hash: g_ch,
            key_index: honest_ki,
        };

        // Block whose id was hashed with honest_ki, but step ki is forged_ki
        let (forged_ev, forged_sdig) = evidence(&k, pr, forged_ki, honest_id);
        let forged_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id: honest_id,
            sig: forged_sdig,
            contents_hash: g_ch,
            key_index: forged_ki,
        };
        assert!(fails(|| fp.step(&st0, None, &forged_b, Some(&forged_ev))));

        // Honest block proves
        fp.step(&st0, None, &honest_b, Some(&honest_ev)).expect("honest signed step proves");
    }

    #[test]
    fn native_block_id_matches_circuit() {
        let (g, bs) = chain(&[0]);
        let mode = Mode::K;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let b = bs[0];
        let (_, p) = fp.step(&st0, None, &b, None).unwrap();
        let state = exposed_state(3, mode, &p).unwrap();
        let expected_id = fold_block_id(b.slot, b.height, true, b.prev, true, g.sig, b.contents_hash, b.key_index);
        assert_eq!(state.tip_id, expected_id, "circuit tip_id matches native fold_block_id");
        assert_eq!(state.tip_id, b.id, "circuit tip_id matches block id");
    }

    #[test]
    fn parent_sig_bound() {
        let (g, bs) = chain(&[0, 0]);
        let mode = Mode::K;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let (_, p0) = fp.step(&st0, None, &bs[0], None).unwrap();
        let st1 = exposed_state(3, mode, &p0).unwrap();

        // Block 1 with id hashed with wrong parent_sig
        let mut bad_b = bs[1];
        let mut wrong_parent_sig = st1.tip_sig;
        wrong_parent_sig[0] ^= 1;
        bad_b.id = fold_block_id(bad_b.slot, bad_b.height, true, bad_b.prev, true, wrong_parent_sig, bad_b.contents_hash, bad_b.key_index);

        assert!(fails(|| fp.step(&st1, Some(&p0), &bad_b, None)));

        // Honest block proves
        fp.step(&st1, Some(&p0), &bs[1], None).expect("honest block proves");
    }

    #[test]
    fn tip_sig_chained() {
        let (g, bs) = chain(&[0]);
        let mode = Mode::K;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let b = bs[0];
        let (_, p) = fp.step(&st0, None, &b, None).unwrap();
        let state = exposed_state(3, mode, &p).unwrap();
        assert_eq!(state.tip_sig, b.sig, "exposed tip_sig equals block sig");
    }

    #[test]
    fn sig_digest_bound() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g_sig = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let ki = 0;
        let pr = (1 % n as u64) as usize;
        let id = fold_block_id(1, 1, true, g.id, true, g.sig, g_ch, ki);
        let (ev, sdig) = evidence(&k, pr, ki, id);

        let honest_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id,
            sig: sdig,
            contents_hash: g_ch,
            key_index: ki,
        };

        // Block whose sig wire differs from signature subproof digest
        let mut forged_b = honest_b;
        forged_b.sig[0] ^= 1;
        assert!(fails(|| fp.step(&st0, None, &forged_b, Some(&ev))));

        // Honest block proves
        fp.step(&st0, None, &honest_b, Some(&ev)).expect("honest signed step proves");
    }

    #[test]
    fn wrong_key_index_fails_proving() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g_sig = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let declared_ki = 1u64;
        let signed_ki = 0u64;
        let pr = (1 % n as u64) as usize;
        let id = fold_block_id(1, 1, true, g.id, true, g.sig, g_ch, declared_ki);

        // Signature made under key version 0 while the block declares key_index = 1.
        let (wrong_ki_ev, wrong_ki_sdig) = evidence(&k, pr, signed_ki, id);
        let wrong_ki_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id,
            sig: wrong_ki_sdig,
            contents_hash: g_ch,
            key_index: declared_ki,
        };
        assert!(fails(|| fp.step(&st0, None, &wrong_ki_b, Some(&wrong_ki_ev))));

        // Matching signature version proves cleanly.
        let (ok_ev, ok_sdig) = evidence(&k, pr, declared_ki, id);
        let ok_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id,
            sig: ok_sdig,
            contents_hash: g_ch,
            key_index: declared_ki,
        };
        fp.step(&st0, None, &ok_b, Some(&ok_ev)).expect("matching key_index step proves");
    }

    #[test]
    fn division_divisor_bound_rejected() {
        let (g, _) = chain(&[]);
        assert!(FoldProver::new(1 << 20, Mode::K, &g, BITS, None).is_err());
        assert!(FoldProver::new(0, Mode::K, &g, BITS, None).is_err());
        assert!(FoldProver::new(3, Mode::Sched { era: 1 << 20 }, &g, BITS, None).is_err());
        assert!(FoldProver::new(3, Mode::Sched { era: 0 }, &g, BITS, None).is_err());
    }

    #[test]
    fn fold_contents_hash_above_goldilocks_prime() {
        const P: u64 = 0xFFFF_FFFF_0000_0001;
        let g_ch = [P, P + 1, u64::MAX, 0xFFFF_FFFF_FFFF_0000];
        let g_sig = [10, 20, 30, 40];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: g_sig,
            contents_hash: g_ch,
            key_index: 0,
        };
        let b1_ch = [u64::MAX, P, P + 42, u64::MAX - 1];
        let b1_sig = [11, 22, 33, 44];
        let b1 = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id: fold_block_id(1, 1, true, g.id, true, g_sig, b1_ch, 0),
            sig: b1_sig,
            contents_hash: b1_ch,
            key_index: 0,
        };
        let mode = Mode::K;
        let mut fp = FoldProver::new(3, mode, &g, BITS, None).expect("build prover");
        let st0 = fp.genesis_state().clone();
        let next = native_step(3, mode, &st0, &b1).expect("native accepts");
        let (_, proof) = fp.step(&st0, None, &b1, None).expect("fold step accepts contents_hash >= p");
        let exposed = exposed_state(3, mode, &proof).unwrap();
        assert_eq!(exposed, next);
        assert_eq!(exposed.tip_id, b1.id);
    }

    #[test]
    fn fold_contents_hash_no_modular_aliasing() {
        const P: u64 = 0xFFFF_FFFF_0000_0001;
        let (g, _) = chain(&[]);
        let real_ch = [P + 5, 0, 0, 0];
        let b1_id = fold_block_id(1, 1, true, g.id, true, g.sig, real_ch, 0);
        let mut aliased_b = FoldBlock {
            slot: 1,
            height: 1,
            prev: g.id,
            id: b1_id,
            sig: [1, 2, 3, 4],
            contents_hash: [5, 0, 0, 0],
            key_index: 0,
        };
        let mut fp = FoldProver::new(3, Mode::K, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        assert!(fails(|| fp.step(&st0, None, &aliased_b, None)));
        aliased_b.contents_hash = real_ch;
        fp.step(&st0, None, &aliased_b, None).expect("exact contents_hash proves");
    }

    #[test]
    fn delegation_wrong_cold_root_fails_proving() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let slot = 1u64;
        let pr = (slot % n as u64) as usize;
        let other_pr = (pr + 1) % n;
        let ki = 0u64;
        let id = fold_block_id(slot, 1, true, g.id, true, g.sig, g_ch, ki);

        // Cold key of `other_pr` signs the delegation for `(pr, ki)` using `other_pr`'s path: fails!
        let (bad_ev, bad_sdig) = evidence_custom(&k, other_pr, ki, pr, ki, id);
        let bad_b = FoldBlock { slot, height: 1, prev: g.id, id, sig: bad_sdig, contents_hash: g_ch, key_index: ki };
        assert!(fails(|| fp.step(&st0, None, &bad_b, Some(&bad_ev))));

        // Unregistered cold key signs delegation for `pr` using `pr`'s path: fails!
        let rogue_cold = crate::xmss::Key::keygen(k.vc.p.clone(), 999_999);
        let hot_key = &k.hot_keys[&(pr, ki)];
        let hot_pk = hot_key.public_key();
        let dmsg = deleg_digest(pr as u64, ki, &hot_pk);
        let dsig = rogue_cold.sign(&dmsg, 0);
        let dsig_dig = crate::xmss::sig_digest(&dsig, &k.vc.p);
        let rogue_deleg = k.vc.prove(&rogue_cold.public_key(), &dmsg, &dsig).unwrap();
        let bsig = hot_key.sign(&dig(id), 0);
        let bsig_dig = crate::xmss::sig_digest(&bsig, &k.vc.p);
        let rogue_ev = BlockSig {
            proof: k.vc.prove(&hot_pk, &dig(id), &bsig).unwrap(),
            deleg_proof: rogue_deleg,
            cold_path: k.reg.path(pr),
        };
        let rogue_sdig = bundle_digest(pr as u64, ki, &hot_pk, dsig_dig, bsig_dig);
        let rogue_b = FoldBlock { slot, height: 1, prev: g.id, id, sig: rogue_sdig, contents_hash: g_ch, key_index: ki };
        assert!(fails(|| fp.step(&st0, None, &rogue_b, Some(&rogue_ev))));

        let (ok_ev, ok_sdig) = evidence(&k, pr, ki, id);
        let ok_b = FoldBlock { slot, height: 1, prev: g.id, id, sig: ok_sdig, contents_hash: g_ch, key_index: ki };
        fp.step(&st0, None, &ok_b, Some(&ok_ev)).expect("valid cold delegation proves");
    }

    #[test]
    fn delegation_wrong_version_fails_proving() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let slot = 1u64;
        let pr = (slot % n as u64) as usize;
        let declared_ki = 1u64;
        let id = fold_block_id(slot, 1, true, g.id, true, g.sig, g_ch, declared_ki);

        // Hot key (pr, 0) was delegated for version 0, but block declares version 1: fails!
        let (wrong_ev, wrong_sdig) = evidence_custom(&k, pr, 0, pr, 0, id);
        let bad_b = FoldBlock { slot, height: 1, prev: g.id, id, sig: wrong_sdig, contents_hash: g_ch, key_index: declared_ki };
        assert!(fails(|| fp.step(&st0, None, &bad_b, Some(&wrong_ev))));
    }

    #[test]
    fn delegation_wrong_hot_pk_fails_proving() {
        let (n, kbits) = (3usize, 2usize);
        let k = keys(n, kbits);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();

        let slot = 1u64;
        let pr = (slot % n as u64) as usize;
        let ki = 0u64;
        let id = fold_block_id(slot, 1, true, g.id, true, g.sig, g_ch, ki);

        // Cold key delegates hot key A (pr, 0), but block sig subproof is signed by hot key B (pr, 1): fails!
        let hot_a = &k.hot_keys[&(pr, 0)];
        let hot_b = &k.hot_keys[&(pr, 1)];
        let dmsg = deleg_digest(pr as u64, ki, &hot_a.public_key());
        let dsig = k.cold_keys[pr].sign(&dmsg, 0);
        let dsig_dig = crate::xmss::sig_digest(&dsig, &k.vc.p);
        let deleg_proof = k.vc.prove(&k.cold_keys[pr].public_key(), &dmsg, &dsig).unwrap();

        let bsig = hot_b.sign(&dig(id), 0);
        let bsig_dig = crate::xmss::sig_digest(&bsig, &k.vc.p);
        let sig_proof = k.vc.prove(&hot_b.public_key(), &dig(id), &bsig).unwrap();

        let mixed_ev = BlockSig { proof: sig_proof, deleg_proof, cold_path: k.reg.path(pr) };
        let mixed_sdig = bundle_digest(pr as u64, ki, &hot_a.public_key(), dsig_dig, bsig_dig);
        let mixed_b = FoldBlock { slot, height: 1, prev: g.id, id, sig: mixed_sdig, contents_hash: g_ch, key_index: ki };
        assert!(fails(|| fp.step(&st0, None, &mixed_b, Some(&mixed_ev))));
    }

    #[test]
    fn delegation_large_key_index_succeeds() {
        let n = 3usize;
        let big_ki = 1_000_000u64;
        let k = keys_with_kis(n, &[big_ki]);
        let mode = Mode::Sched { era: 3 };
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(make_binding(&k))).unwrap();
        let st0 = fp.genesis_state().clone();
        let slot = 1u64;
        let pr = (slot % n as u64) as usize;
        let id = fold_block_id(slot, 1, true, g.id, true, g.sig, g_ch, big_ki);
        let (ev, sdig) = evidence(&k, pr, big_ki, id);
        let b = FoldBlock { slot, height: 1, prev: g.id, id, sig: sdig, contents_hash: g_ch, key_index: big_ki };
        let next = native_step(n as u64, mode, &st0, &b).unwrap();
        let (_, p1) = fp.step(&st0, None, &b, Some(&ev)).expect("large key_index delegates and proves");
        assert_eq!(exposed_state(n, mode, &p1).unwrap(), next);
    }

    #[test]
    fn delegation_sphincs_cold_root_xmss_hot_key() {
        let n = 3usize;
        let cold_p = crate::sphincs::Params::tiny();
        let hot_p = crate::sphincs::Params::xmss("t", 2, 3);
        let cold_keys: Vec<_> = (0..n)
            .map(|pr| crate::sphincs::Key::keygen(cold_p.clone(), 8000 + pr as u64))
            .collect();
        let cold_pks: Vec<Vec<F>> = cold_keys.iter().map(|k| k.public_key()).collect();
        let reg = ColdRootRegistry::new(&cold_pks);
        let cold_vc = crate::sphincs::VerifierCircuit::build(cold_p.clone());
        let hot_vc = crate::xmss::VerifierCircuit::build(hot_p.clone());

        let binding = SigBinding {
            sig_verifier: hot_vc.data.verifier_data(),
            deleg_verifier: cold_vc.data.verifier_data(),
            hot_pk_fe: hot_p.pk_fe(),
            cold_pk_fe: cold_p.pk_fe(),
            cold_roots_root: reg.root(),
            pbits: reg.pbits,
        };
        let mode = Mode::K;
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let mut fp = FoldProver::new(n, mode, &g, BITS, Some(binding)).unwrap();
        let st0 = fp.genesis_state().clone();

        let pr = 1usize;
        let ki = 5u64;
        let hot_key = crate::xmss::Key::keygen(hot_p.clone(), 9001);
        let hot_pk = hot_key.public_key();
        let dmsg = deleg_digest(pr as u64, ki, &hot_pk);
        let dsig = cold_keys[pr].sign(&dmsg);
        let dsig_dig = crate::sphincs::sig_digest(&dsig);
        let deleg_proof = cold_vc.prove(&cold_keys[pr].public_key(), &dmsg, &dsig).unwrap();

        let id = fold_block_id(1, 1, true, g.id, true, g.sig, g_ch, ki);
        let bsig = hot_key.sign(&dig(id), 0);
        let bsig_dig = crate::xmss::sig_digest(&bsig, &hot_p);
        let sig_proof = hot_vc.prove(&hot_pk, &dig(id), &bsig).unwrap();

        let ev = BlockSig { proof: sig_proof, deleg_proof, cold_path: reg.path(pr) };
        let sdig = bundle_digest(pr as u64, ki, &hot_pk, dsig_dig, bsig_dig);
        let b = FoldBlock { slot: 1, height: 1, prev: g.id, id, sig: sdig, contents_hash: g_ch, key_index: ki };
        let next = native_step(n as u64, mode, &st0, &b).unwrap();
        let (_, p1) = fp.step(&st0, None, &b, Some(&ev)).expect("heterogeneous cold SPHINCS+ + hot XMSS proves");
        assert_eq!(exposed_state(n, mode, &p1).unwrap(), next);
    }

    #[test]
    fn report_fold_step_gates_n7() {
        let n = 7usize;
        let g_ch = [0u64; 4];
        let g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [0; 4],
            contents_hash: g_ch,
            key_index: 0,
        };
        let modes = [
            ("mode1-K", Mode::K),
            ("mode2-Sched", Mode::Sched { era: n as u64 }),
            ("mode3-Lock", Mode::Lock),
        ];
        for (mlabel, mode) in modes {
            let fp = FoldProver::new(n, mode, &g, 12, None).unwrap();
            println!("FOLD_GATES unsigned-{mlabel}: gates={} degree=2^{}", fp.step_gates, fp.degree_bits());
        }

        let cold_p = crate::sphincs::Params::s128s();
        let cold_vc = crate::sphincs::VerifierCircuit::build(cold_p.clone());
        let cold_pks: Vec<Vec<F>> = (0..n)
            .map(|i| vec![F::from_canonical_u64(i as u64 + 1); cold_p.pk_fe()])
            .collect();
        let reg = ColdRootRegistry::new(&cold_pks);

        let xmss_p = crate::sphincs::Params::xmss("xmss-128 h10", 2, 10);
        let xmss_vc = crate::xmss::VerifierCircuit::build(xmss_p.clone());

        for (hlabel, hot_vd, hot_pk_fe) in [
            ("xmss128h10", xmss_vc.data.verifier_data(), xmss_p.pk_fe()),
            ("sphincs128s", cold_vc.data.verifier_data(), cold_p.pk_fe()),
        ] {
            let binding = SigBinding {
                sig_verifier: hot_vd,
                deleg_verifier: cold_vc.data.verifier_data(),
                hot_pk_fe,
                cold_pk_fe: cold_p.pk_fe(),
                cold_roots_root: reg.root(),
                pbits: reg.pbits,
            };
            for (mlabel, mode) in modes {
                let fp = FoldProver::new(n, mode, &g, 13, Some(binding.clone())).unwrap();
                println!(
                    "FOLD_GATES signed-{hlabel}-cold128s-{mlabel}: gates={} degree=2^{}",
                    fp.step_gates,
                    fp.degree_bits()
                );
            }
        }
    }

    #[test]
    fn review_c3_genesis_validation_rejects_bad_inputs() {
        let g_ch = [1u64, 2, 3, 4];
        let valid_g = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0),
            sig: [10, 20, 30, 40],
            contents_hash: g_ch,
            key_index: 0,
        };
        assert!(FoldProver::new(3, Mode::K, &valid_g, BITS, None).is_ok());

        // 1. Out-of-range key_index (P - 1 and 2^CMP_BITS)
        let p_minus_1 = crate::fold_crypto::GOLDILOCKS_ORDER - 1;
        let g_ki_pm1 = FoldBlock {
            key_index: p_minus_1,
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, p_minus_1),
            ..valid_g
        };
        let err = FoldProver::new(3, Mode::Lock, &g_ki_pm1, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis key_index"), "{err}");

        let ki_2_40 = 1u64 << CMP_BITS;
        let g_ki_2_40 = FoldBlock {
            key_index: ki_2_40,
            id: fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, ki_2_40),
            ..valid_g
        };
        let err = FoldProver::new(3, Mode::K, &g_ki_2_40, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis key_index"), "{err}");

        // 2. Non-zero slot (keeping valid_g.id so expected_id would otherwise match)
        let g_bad_slot = FoldBlock { slot: 1, ..valid_g };
        let err = FoldProver::new(3, Mode::K, &g_bad_slot, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis slot"), "{err}");

        // 3. Non-zero height (keeping valid_g.id so expected_id would otherwise match)
        let g_bad_height = FoldBlock { height: 5, ..valid_g };
        let err = FoldProver::new(3, Mode::K, &g_bad_height, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis height"), "{err}");

        // 4. Non-zero prev (keeping valid_g.id so expected_id would otherwise match)
        let g_bad_prev = FoldBlock { prev: [1, 0, 0, 0], ..valid_g };
        let err = FoldProver::new(3, Mode::K, &g_bad_prev, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis prev"), "{err}");

        // 5. Non-canonical sig limb
        let g_bad_sig = FoldBlock {
            sig: [crate::fold_crypto::GOLDILOCKS_ORDER, 0, 0, 0],
            ..valid_g
        };
        let err = FoldProver::new(3, Mode::K, &g_bad_sig, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis sig"), "{err}");

        // 6. Mismatched id and non-canonical id limb
        let mut g_bad_id = valid_g;
        g_bad_id.id[0] ^= 1;
        let err = FoldProver::new(3, Mode::K, &g_bad_id, BITS, None).err().unwrap();
        assert!(err.to_string().contains("fold_block_id"), "{err}");

        let g_noncanon_id = FoldBlock {
            id: [crate::fold_crypto::GOLDILOCKS_ORDER, 0, 0, 0],
            ..valid_g
        };
        let err = FoldProver::new(3, Mode::K, &g_noncanon_id, BITS, None).err().unwrap();
        assert!(err.to_string().contains("genesis id contains non-canonical"), "{err}");
    }

    fn mk_child_fold(parent: &FoldBlock, slot: u64, key_index: u64, tag: u64) -> FoldBlock {
        let height = parent.height + 1;
        let contents_hash = [slot * 7 + tag, height + 11, key_index + 3, 0xabc];
        let sig = [slot * 10 + tag, 2, 3, 4];
        let id = fold_block_id(slot, height, true, parent.id, true, parent.sig, contents_hash, key_index);
        FoldBlock {
            slot,
            height,
            prev: parent.id,
            id,
            sig,
            contents_hash,
            key_index,
        }
    }

    #[test]
    fn review2_density_fold() {
        let n = 3usize;
        let mode = Mode::K;
        let (g, bs) = chain(&[0, 0]);
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for b in &bs {
            let next = native_step(n as u64, mode, &st, b).expect("native prefix accepts");
            let (_, p) = fp.step(&st, proof.as_ref(), b, None).expect("circuit prefix accepts");
            st = next;
            proof = Some(p);
        }

        // Last block at slot 5 leaves windows [2, 5) and [3, 6) with count 1 < quorum(3) = 2.
        let bad = mk_child_fold(&bs[1], 5, 0, 1);
        assert!(native_step(n as u64, mode, &st, &bad).is_none());
        assert!(fp.build(&fp.common, &st, &bad, None).map(|b| b.success).unwrap_or(false));
        assert!(fails(|| fp.step(&st, proof.as_ref(), &bad, None)));

        // Control: slot 4 keeps every matured window dense.
        let good = mk_child_fold(&bs[1], 4, 0, 1);
        let next = native_step(n as u64, mode, &st, &good).expect("native control accepts");
        let (_, p_ok) = fp.step(&st, proof.as_ref(), &good, None).expect("circuit control proves");
        assert_eq!(exposed_state(n, mode, &p_ok).unwrap(), next);
    }

    #[test]
    fn review2_slot_order_fold() {
        let n = 3usize;
        let mode = Mode::K;
        let (g, _) = chain(&[]);
        let b1 = mk_child_fold(&g, 1, 0, 1);
        let b2 = mk_child_fold(&b1, 3, 0, 1);
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        let st0 = fp.genesis_state().clone();
        let st1 = native_step(n as u64, mode, &st0, &b1).expect("native b1");
        let (_, p1) = fp.step(&st0, None, &b1, None).expect("circuit b1");
        let st2 = native_step(n as u64, mode, &st1, &b2).expect("native b2");
        let (_, p2) = fp.step(&st1, Some(&p1), &b2, None).expect("circuit b2");

        // Equal slot (3 == 3) and earlier slot (2 < 3) break only slot_ok = (tip_slot < b.slot).
        for bad_slot in [3u64, 2] {
            let bad = mk_child_fold(&b2, bad_slot, 0, 2);
            assert!(native_step(n as u64, mode, &st2, &bad).is_none());
            assert!(fp.build(&fp.common, &st2, &bad, None).map(|b| b.success).unwrap_or(false));
            assert!(fails(|| fp.step(&st2, Some(&p2), &bad, None)));
        }

        // Control: slot 4 > 3 passes both native and circuit.
        let good = mk_child_fold(&b2, 4, 0, 2);
        let next = native_step(n as u64, mode, &st2, &good).expect("native control accepts");
        let (_, p_ok) = fp.step(&st2, Some(&p2), &good, None).expect("circuit control proves");
        assert_eq!(exposed_state(n, mode, &p_ok).unwrap(), next);
    }

    #[test]
    fn review2_sched_pin_fold() {
        let n = 3usize;
        let mode = Mode::Sched { era: 3 };
        let (g, bs) = chain(&[0, 0]);
        let mut fp = FoldProver::new(n, mode, &g, BITS, None).unwrap();
        let mut st = fp.genesis_state().clone();
        let mut proof = None;
        for b in &bs {
            let next = native_step(n as u64, mode, &st, b).expect("native prefix accepts");
            let (_, p) = fp.step(&st, proof.as_ref(), b, None).expect("circuit prefix accepts");
            st = next;
            proof = Some(p);
        }

        // Slot 3 with era 3 requires key_index >= 3 / 3 = 1; key_index = 0 breaks only the pin.
        let bad = mk_child_fold(&bs[1], 3, 0, 1);
        assert!(native_step(n as u64, mode, &st, &bad).is_none());
        assert!(fp.build(&fp.common, &st, &bad, None).map(|b| b.success).unwrap_or(false));
        assert!(fails(|| fp.step(&st, proof.as_ref(), &bad, None)));

        // Control: key_index = 1 >= 3 / 3 passes both native and circuit.
        let good = mk_child_fold(&bs[1], 3, 1, 1);
        let next = native_step(n as u64, mode, &st, &good).expect("native control accepts");
        let (_, p_ok) = fp.step(&st, proof.as_ref(), &good, None).expect("circuit control proves");
        assert_eq!(exposed_state(n, mode, &p_ok).unwrap(), next);
    }
}
