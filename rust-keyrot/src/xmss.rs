//! XMSS over Poseidon: a single Merkle tree of height `h` whose `2^h` leaves are
//! WOTS+ public keys. This is the *stateful, single-tree* hash-based signature —
//! exactly SPHINCS+ (`crate::sphincs`) with the FORS layer and the multi-layer
//! hypertree removed (`d = 1`, no FORS). It reuses the **same** Poseidon WOTS+,
//! Merkle, and tweakable `ADRS` / `pk_seed` gadgets as `sphincs`, plus
//! randomized `H_msg(R, pk_root, leaf, digest)` per RFC 8391 §4.1.9.
//!
//! Public key is `(pk_seed, pk_root)` (`2 * n_fe` elements).
//! Stateful: each leaf signs once (for microbenchmarking, `Key::sign` takes an
//! explicit leaf index; production signing uses [`crate::leaf_store::FileLeafStore`]).

use plonky2::field::types::{Field, PrimeField64};
use plonky2::hash::hash_types::HashOutTarget;
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use plonky2::plonk::config::Hasher;
use plonky2::plonk::proof::ProofWithPublicInputs;

use crate::sphincs::{
    add_dig, auth_path, build_subtree, cclimb, chf, cwots_pk_from_sig, domain_seed, hf,
    le_bits_to_target, merkle_climb, wots_pk_from_sig, wots_sign, Dig, Params, ADRS_TREE,
    TAG_KEYGEN_PK_SEED, TAG_KEYGEN_SK_PRF, TAG_KEYGEN_SK_SEED, TAG_XMSS_H_MSG, TAG_XMSS_PRF_MSG,
};
use crate::types::{C, D, F};

/// RFC 8391 §4.1.9 randomized message hash `H_msg(R, PK.root, idx, M)`.
fn xmss_h_msg(r: &[F], pk_root: &[F], leaf: u64, digest: &[F; 4], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(2 + r.len() + pk_root.len() + 4);
    v.push(F::from_canonical_u64(TAG_XMSS_H_MSG));
    v.extend_from_slice(r);
    v.extend_from_slice(pk_root);
    v.push(F::from_canonical_u64(leaf));
    v.extend_from_slice(digest);
    hf(&v, n_fe)
}

fn xmss_prf_msg(sk_prf: &[F], opt_rand: &[F], leaf: u64, digest: &[F; 4], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(2 + sk_prf.len() + opt_rand.len() + 4);
    v.push(F::from_canonical_u64(TAG_XMSS_PRF_MSG));
    v.extend_from_slice(sk_prf);
    v.extend_from_slice(opt_rand);
    v.push(F::from_canonical_u64(leaf));
    v.extend_from_slice(digest);
    hf(&v, n_fe)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub r: Dig,
    pub wots_sig: Vec<Dig>,
    pub auth: Vec<Dig>,
    pub leaf: u64,
}

pub struct Key {
    sk_seed: Dig,
    sk_prf: Dig,
    pk_seed: Dig,
    layers: Vec<Vec<Dig>>,
    pk_root: Dig,
    pub p: Params,
}

impl Key {
    /// Build the whole tree (all `2^h` WOTS+ leaves, in parallel) and keep it so
    /// signing is cheap. Feasible only for modest `h` — that is XMSS's nature.
    pub fn keygen(p: Params, seed_u64: u64) -> Self {
        let sk_seed = domain_seed(seed_u64, TAG_KEYGEN_SK_SEED, p.n_fe);
        let sk_prf = domain_seed(seed_u64, TAG_KEYGEN_SK_PRF, p.n_fe);
        let pk_seed = domain_seed(seed_u64, TAG_KEYGEN_PK_SEED, p.n_fe);
        let layers = build_subtree(&sk_seed, &pk_seed, 0, 0, &p);
        let pk_root = layers.last().unwrap()[0].clone();
        Self { sk_seed, sk_prf, pk_seed, layers, pk_root, p }
    }

    pub fn public_key(&self) -> Dig {
        let mut pk = Vec::with_capacity(self.p.pk_fe());
        pk.extend_from_slice(&self.pk_seed);
        pk.extend_from_slice(&self.pk_root);
        pk
    }

    pub fn sign(&self, digest: &[F; 4], leaf: u64) -> Sig {
        self.sign_randomized(digest, leaf, &self.pk_seed)
    }

    pub fn sign_randomized(&self, digest: &[F; 4], leaf: u64, opt_rand: &[F]) -> Sig {
        let p = &self.p;
        assert!(leaf < (1u64 << p.sub_h), "leaf {leaf} out of range for h={}", p.sub_h);
        let r = xmss_prf_msg(&self.sk_prf, opt_rand, leaf, digest, p.n_fe);
        let msg = xmss_h_msg(&r, &self.pk_root, leaf, digest, p.n_fe);
        let wots_sig = wots_sign(&self.sk_seed, &self.pk_seed, 0, 0, leaf, &msg, p);
        let auth = auth_path(&self.layers, leaf as usize);
        Sig { r, wots_sig, auth, leaf }
    }
}

/// Native verification (mirrors the in-circuit logic).
pub fn verify(pk: &[F], digest: &[F; 4], sig: &Sig, p: &Params) -> bool {
    if pk.len() != p.pk_fe()
        || sig.r.len() != p.n_fe
        || sig.wots_sig.len() != p.len
        || sig.auth.len() != p.sub_h
        || sig.leaf >= (1u64 << p.sub_h)
    {
        return false;
    }
    if sig.wots_sig.iter().any(|w| w.len() != p.n_fe)
        || sig.auth.iter().any(|a| a.len() != p.n_fe)
    {
        return false;
    }
    let (pk_seed, pk_root) = pk.split_at(p.n_fe);
    let msg = xmss_h_msg(&sig.r, pk_root, sig.leaf, digest, p.n_fe);
    let wpk = wots_pk_from_sig(pk_seed, 0, 0, sig.leaf, &sig.wots_sig, &msg, p);
    let root = merkle_climb(
        pk_seed,
        ADRS_TREE,
        0,
        0,
        0,
        None,
        wpk,
        &sig.auth,
        sig.leaf as usize,
        p.n_fe,
    );
    root == pk_root
}

// ===================== In-circuit verification =====================

pub struct SigTargets {
    pub r: Vec<Target>,
    pub wots_sig: Vec<Vec<Target>>,
    pub auth: Vec<Vec<Target>>,
    pub leaf_bits: Vec<BoolTarget>,
}

pub fn add_signature_targets(builder: &mut CircuitBuilder<F, D>, p: &Params) -> SigTargets {
    let n = p.n_fe;
    SigTargets {
        r: add_dig(builder, n),
        wots_sig: (0..p.len).map(|_| add_dig(builder, n)).collect(),
        auth: (0..p.sub_h).map(|_| add_dig(builder, n)).collect(),
        leaf_bits: (0..p.sub_h).map(|_| builder.add_virtual_bool_target_safe()).collect(),
    }
}

pub fn verify_signature(
    builder: &mut CircuitBuilder<F, D>,
    pk: &[Target],
    digest: HashOutTarget,
    s: &SigTargets,
    p: &Params,
) {
    assert_eq!(pk.len(), p.pk_fe(), "xmss::verify_signature expects pk_fe = 2*n_fe targets");
    let (pk_seed, pk_root) = pk.split_at(p.n_fe);
    let leaf_t = le_bits_to_target(builder, &s.leaf_bits);

    let mut msg_inp = Vec::with_capacity(2 + p.n_fe + p.n_fe + 4);
    msg_inp.push(builder.constant(F::from_canonical_u64(TAG_XMSS_H_MSG)));
    msg_inp.extend_from_slice(&s.r);
    msg_inp.extend_from_slice(pk_root);
    msg_inp.push(leaf_t);
    msg_inp.extend_from_slice(&digest.elements);
    let msg = chf(builder, msg_inp, p.n_fe);

    let zero = builder.zero();
    let wpk = cwots_pk_from_sig(builder, pk_seed, 0, zero, zero, leaf_t, &s.wots_sig, &msg, p);
    let cur = cclimb(
        builder,
        pk_seed,
        ADRS_TREE,
        0,
        zero,
        zero,
        zero,
        None,
        wpk,
        &s.auth,
        &s.leaf_bits,
        p.n_fe,
    );
    for i in 0..p.n_fe {
        builder.connect(cur[i], pk_root[i]);
    }
}

pub fn set_signature(pw: &mut PartialWitness<F>, s: &SigTargets, sig: &Sig) -> anyhow::Result<()> {
    let set = |pw: &mut PartialWitness<F>, t: &[Target], v: &[F]| -> anyhow::Result<()> {
        for (ti, vi) in t.iter().zip(v) {
            pw.set_target(*ti, *vi)?;
        }
        Ok(())
    };
    set(pw, &s.r, &sig.r)?;
    for i in 0..s.wots_sig.len() {
        set(pw, &s.wots_sig[i], &sig.wots_sig[i])?;
    }
    for i in 0..s.auth.len() {
        set(pw, &s.auth[i], &sig.auth[i])?;
    }
    for (j, b) in s.leaf_bits.iter().enumerate() {
        pw.set_bool_target(*b, (sig.leaf >> j) & 1 == 1)?;
    }
    Ok(())
}

pub fn sig_digest(sig: &Sig, p: &Params) -> [u64; 4] {
    let mut elements = Vec::new();
    elements.extend_from_slice(&sig.r);
    for w in &sig.wots_sig {
        elements.extend_from_slice(w);
    }
    for a in &sig.auth {
        elements.extend_from_slice(a);
    }
    for j in 0..p.sub_h {
        elements.push(F::from_canonical_u64((sig.leaf >> j) & 1));
    }
    let d = PoseidonHash::hash_no_pad(&elements).elements;
    [
        d[0].to_canonical_u64(),
        d[1].to_canonical_u64(),
        d[2].to_canonical_u64(),
        d[3].to_canonical_u64(),
    ]
}

pub struct VerifierCircuit {
    pub data: CircuitData<F, C, D>,
    pk: Vec<Target>,
    digest: [Target; 4],
    sig: SigTargets,
    pub p: Params,
    pub gates: usize,
}

impl VerifierCircuit {
    pub fn build(p: Params) -> Self {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let pk = builder.add_virtual_targets(p.pk_fe());
        let digest = [
            builder.add_virtual_target(),
            builder.add_virtual_target(),
            builder.add_virtual_target(),
            builder.add_virtual_target(),
        ];
        let sig = add_signature_targets(&mut builder, &p);
        verify_signature(&mut builder, &pk, HashOutTarget { elements: digest }, &sig, &p);
        let mut sig_targets = Vec::new();
        sig_targets.extend_from_slice(&sig.r);
        for w in &sig.wots_sig {
            sig_targets.extend_from_slice(w);
        }
        for a in &sig.auth {
            sig_targets.extend_from_slice(a);
        }
        for b in &sig.leaf_bits {
            sig_targets.push(b.target);
        }
        let sig_digest = builder.hash_n_to_hash_no_pad::<PoseidonHash>(sig_targets);
        builder.register_public_inputs(&pk);
        builder.register_public_inputs(&digest);
        builder.register_public_inputs(&sig_digest.elements);
        let gates = builder.num_gates();
        let data = builder.build::<C>();
        Self { data, pk, digest, sig, p, gates }
    }

    pub fn prove(
        &self,
        pk: &[F],
        digest: &[F; 4],
        sig: &Sig,
    ) -> anyhow::Result<ProofWithPublicInputs<F, C, D>> {
        anyhow::ensure!(pk.len() == self.p.pk_fe(), "pk length mismatch");
        let mut pw = PartialWitness::new();
        for (t, v) in self.pk.iter().zip(pk) {
            pw.set_target(*t, *v)?;
        }
        for i in 0..4 {
            pw.set_target(self.digest[i], digest[i])?;
        }
        set_signature(&mut pw, &self.sig, sig)?;
        self.data.prove(pw)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use plonky2::hash::poseidon::PoseidonHash;
    use plonky2::plonk::config::Hasher;

    fn digest(a: u64, b: u64) -> [F; 4] {
        PoseidonHash::hash_no_pad(&[F::from_canonical_u64(a), F::from_canonical_u64(b)]).elements
    }

    #[test]
    fn host_roundtrip() {
        let p = Params::xmss("xmss-test", 2, 4);
        let key = Key::keygen(p.clone(), 7);
        let pk = key.public_key();
        for leaf in 0..(1u64 << p.sub_h) {
            let d = digest(leaf, 99);
            let sig = key.sign(&d, leaf);
            assert!(verify(&pk, &d, &sig, &p), "valid (leaf={leaf})");
            assert!(!verify(&pk, &digest(leaf + 1000, 99), &sig, &p), "wrong message");
        }
    }

    #[test]
    fn circuit_roundtrip_tiny() {
        let p = Params::xmss("xmss-test", 2, 3);
        let key = Key::keygen(p.clone(), 11);
        let pk = key.public_key();
        let circ = VerifierCircuit::build(p.clone());
        let d = digest(2, 99);
        let sig = key.sign(&d, 2);
        let proof = circ.prove(&pk, &d, &sig).expect("prove");
        circ.data.verify(proof).expect("verify");
    }

    #[test]
    fn xmss_pk_seed_and_r_domain_separation() {
        let p = Params::xmss("xmss-test", 2, 3);
        let key = Key::keygen(p.clone(), 19);
        let pk = key.public_key();
        let circ = VerifierCircuit::build(p.clone());
        let d = digest(2, 99);
        let sig = key.sign(&d, 2);

        let mut bad_pk = pk.clone();
        bad_pk[0] += F::ONE;
        assert!(!verify(&bad_pk, &d, &sig, &p));
        let res_pk = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            circ.prove(&bad_pk, &d, &sig)
        }));
        assert!(!matches!(res_pk, Ok(Ok(_))));

        let mut bad_sig = sig.clone();
        bad_sig.r[0] += F::ONE;
        assert!(!verify(&pk, &d, &bad_sig, &p));
        let res_r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            circ.prove(&pk, &d, &bad_sig)
        }));
        assert!(!matches!(res_r, Ok(Ok(_))));
    }

    #[test]
    fn xmss_randomized_signing_both_verify() {
        let p = Params::xmss("xmss-test", 2, 3);
        let key = Key::keygen(p.clone(), 29);
        let pk = key.public_key();
        let circ = VerifierCircuit::build(p.clone());
        let d = digest(1, 55);
        let opt1 = vec![F::from_canonical_u64(10), F::from_canonical_u64(20)];
        let opt2 = vec![F::from_canonical_u64(30), F::from_canonical_u64(40)];
        let sig1 = key.sign_randomized(&d, 1, &opt1);
        let sig2 = key.sign_randomized(&d, 1, &opt2);
        assert_ne!(sig1.r, sig2.r);
        assert_ne!(sig_digest(&sig1, &p), sig_digest(&sig2, &p));
        assert!(verify(&pk, &d, &sig1, &p));
        assert!(verify(&pk, &d, &sig2, &p));
        let p1 = circ.prove(&pk, &d, &sig1).expect("prove sig1");
        let p2 = circ.prove(&pk, &d, &sig2).expect("prove sig2");
        circ.data.verify(p1).expect("verify sig1");
        circ.data.verify(p2).expect("verify sig2");
    }
}
