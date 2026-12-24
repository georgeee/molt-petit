//! Prototype role-separated [`molt_petit::CryptoD`] implementation backed by
//! the recursive fold circuit, cold-root delegation, persistent XMSS leaf
//! counters ([`crate::leaf_store::FileLeafStore`]), and serialized signature bundles:
//!
//! - [`ColdAuthority`]: offline per-validator cold root signing [`DelegationCert`]s.
//! - [`ValidatorSigner`]: online single-validator signer holding only its own hot
//!   key(s) + durable write-ahead leaf store (when hot scheme is XMSS).
//! - [`FoldVerifier`]: keyless light client verifying serialized [`SignatureBundle`]s
//!   and fold certificates under ceremony `cold_pks` and `cert_vd`.
//! - [`FoldEvidenceBuilder`]: keyless fold witness builder proving hot/cold
//!   signature subproofs (with per-era delegation proof caching) from serialized
//!   or in-memory bundles.

use std::cell::RefCell;
use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use anyhow::{bail, ensure, Context, Result};
use plonky2::field::types::{Field, PrimeField64};
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::plonk::circuit_data::VerifierCircuitData;
use plonky2::plonk::config::Hasher;
use plonky2::plonk::proof::ProofWithPublicInputs;
use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;

use molt_petit::{
    claim_of_state, hash_eq, Block, CertClaim, CertStateG, CertifiedChain, Crypto, CryptoD,
    CryptoK, FloorList, FloorsG, Hash, HashG, SelectMode, TailG, WireCertifiedChain,
    WireSignedChain,
};

use crate::backend::CMP_BITS;
use crate::fold_circuit::{
    bundle_digest, deleg_digest, exposed_state, BlockSig, ColdRootRegistry, FoldBlock, Mode,
    SigBinding, CERT_DOMAIN_TAG, KEY_FOR_DOMAIN_TAG,
};
use crate::leaf_store::{FileLeafStore, StatefulXmssKey};
use crate::poseidon_util::fold_block_id;
use crate::sphincs::{self, Params};
use crate::types::{C, D, F};
use crate::xmss;

/// A 256-bit hash key for internal lookup tables.
pub type HKey = (u64, u64, u64, u64);

pub const GOLDILOCKS_ORDER: u64 = 0xFFFF_FFFF_0000_0001;

const BUNDLE_WIRE_MAGIC: &[u8; 6] = b"MPSB01";
const DELEG_WIRE_MAGIC: &[u8; 6] = b"MPDC01";

#[inline]
pub fn hkey(h: &Hash) -> HKey {
    (h.a, h.b, h.c, h.d)
}

#[inline]
pub fn hkey_raw(h: &[u64; 4]) -> HKey {
    (h[0], h[1], h[2], h[3])
}

/// Deterministic 256-bit handle for a serialized fold certificate proof.
///
/// Domain-separated from [`SignatureBundle::handle`] (`BUNDLE_DOMAIN_TAG`)
/// via `CERT_DOMAIN_TAG` and encodes `bytes.len()` unambiguously in 32-bit
/// halves before the 4-byte little-endian payload chunks.
pub fn cert_handle(bytes: &[u8]) -> Hash {
    let len = bytes.len() as u64;
    let mut inp = Vec::with_capacity(3 + bytes.len().div_ceil(4));
    inp.push(F::from_canonical_u64(CERT_DOMAIN_TAG));
    inp.push(F::from_canonical_u64(len & 0xffff_ffff));
    inp.push(F::from_canonical_u64(len >> 32));
    for chunk in bytes.chunks(4) {
        let mut arr = [0u8; 4];
        arr[..chunk.len()].copy_from_slice(chunk);
        inp.push(F::from_canonical_u64(u32::from_le_bytes(arr) as u64));
    }
    let d = PoseidonHash::hash_no_pad(&inp).elements;
    Hash {
        a: d[0].to_canonical_u64(),
        b: d[1].to_canonical_u64(),
        c: d[2].to_canonical_u64(),
        d: d[3].to_canonical_u64(),
    }
}

fn select_mode_for(mode: Mode) -> SelectMode {
    match mode {
        Mode::K => SelectMode::KeyMono,
        Mode::Sched { era } => SelectMode::Sched(era),
        Mode::Lock => SelectMode::Lock,
    }
}

/// Convert a 4-limb [`Hash`] into an `n_fe`-element field vector.
/// Returns `None` if `n_fe > 4` or any limb is non-canonical (>= Goldilocks modulus).
pub fn hash_to_pk(h: &Hash, n_fe: usize) -> Option<Vec<F>> {
    let limbs = [h.a, h.b, h.c, h.d];
    if n_fe > limbs.len() {
        return None;
    }
    let mut out = Vec::with_capacity(n_fe);
    for &x in &limbs[..n_fe] {
        if x >= GOLDILOCKS_ORDER {
            return None;
        }
        out.push(F::from_canonical_u64(x));
    }
    Some(out)
}

/// Convert an `n_fe`-element field vector (up to 4 elements) into a [`Hash`].
pub fn pk_to_hash(pk: &[F]) -> Hash {
    let mut limbs = [0u64; 4];
    for (i, f) in pk.iter().enumerate().take(4) {
        limbs[i] = f.to_canonical_u64();
    }
    Hash {
        a: limbs[0],
        b: limbs[1],
        c: limbs[2],
        d: limbs[3],
    }
}

/// Convert a tail buffer slice into [`TailG`] (oldest entry first).
pub fn tail_of(v: &[(u64, u64)]) -> TailG<u64> {
    let mut t = TailG::TNil;
    for (f, s) in v.iter().rev() {
        t = TailG::TCons(*f, *s, Box::new(t));
    }
    t
}

/// Convert a floor list slice into [`FloorsG`] (producer 0 first).
pub fn floors_of(v: &[u64]) -> FloorsG<u64> {
    let mut fl = FloorsG::FNil;
    for x in v.iter().rev() {
        fl = FloorsG::FCons(*x, Box::new(fl));
    }
    fl
}

/// Convert [`FloorsG`] into consensus [`FloorList`].
pub fn floors_of_state(i: u64, fl: &FloorsG<u64>) -> FloorList {
    match fl {
        FloorsG::FNil => FloorList::FNil,
        FloorsG::FCons(f, tl) => FloorList::FCons(i, *f, Box::new(floors_of_state(i + 1, tl))),
    }
}

/// Supported signature schemes for hot block keys and offline cold roots.
#[derive(Clone)]
pub enum SigScheme {
    Xmss(Params),
    Sphincs(Params),
}

impl SigScheme {
    pub fn params(&self) -> &Params {
        match self {
            SigScheme::Xmss(p) | SigScheme::Sphincs(p) => p,
        }
    }

    pub fn n_fe(&self) -> usize {
        self.params().n_fe
    }

    pub fn pk_fe(&self) -> usize {
        self.params().pk_fe()
    }

    fn tag(&self) -> u8 {
        match self {
            SigScheme::Xmss(_) => 0x01,
            SigScheme::Sphincs(_) => 0x02,
        }
    }

    pub fn verify_native(&self, pk: &[F], digest: &[F; 4], sig: &RawSig) -> bool {
        match (self, sig) {
            (SigScheme::Xmss(p), RawSig::Xmss(s)) => xmss::verify(pk, digest, s, p),
            (SigScheme::Sphincs(p), RawSig::Sphincs(s)) => sphincs::verify(pk, digest, s, p),
            _ => false,
        }
    }

    pub fn build_verifier_circuit(&self) -> SchemeVerifierCircuit {
        match self {
            SigScheme::Xmss(p) => SchemeVerifierCircuit::Xmss(xmss::VerifierCircuit::build(p.clone())),
            SigScheme::Sphincs(p) => {
                SchemeVerifierCircuit::Sphincs(sphincs::VerifierCircuit::build(p.clone()))
            }
        }
    }
}

/// Built plonky2 signature verifier circuit for either XMSS or SPHINCS+.
pub enum SchemeVerifierCircuit {
    Xmss(xmss::VerifierCircuit),
    Sphincs(sphincs::VerifierCircuit),
}

impl SchemeVerifierCircuit {
    pub fn verifier_data(&self) -> VerifierCircuitData<F, C, D> {
        match self {
            SchemeVerifierCircuit::Xmss(vc) => vc.data.verifier_data(),
            SchemeVerifierCircuit::Sphincs(vc) => vc.data.verifier_data(),
        }
    }

    pub fn prove(
        &self,
        pk: &[F],
        digest: &[F; 4],
        sig: &RawSig,
    ) -> Result<ProofWithPublicInputs<F, C, D>> {
        match (self, sig) {
            (SchemeVerifierCircuit::Xmss(vc), RawSig::Xmss(s)) => vc.prove(pk, digest, s),
            (SchemeVerifierCircuit::Sphincs(vc), RawSig::Sphincs(s)) => vc.prove(pk, digest, s),
            _ => bail!("signature scheme mismatch while proving signature subproof"),
        }
    }
}

/// Raw concrete signature material (XMSS or SPHINCS+).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawSig {
    Xmss(xmss::Sig),
    Sphincs(sphincs::Sig),
}

impl RawSig {
    pub fn sig_digest(&self, scheme: &SigScheme) -> Result<[u64; 4]> {
        match (self, scheme) {
            (RawSig::Xmss(s), SigScheme::Xmss(p)) => Ok(xmss::sig_digest(s, p)),
            (RawSig::Sphincs(s), SigScheme::Sphincs(_)) => Ok(sphincs::sig_digest(s)),
            _ => bail!("signature does not match scheme"),
        }
    }

    fn encode_into(&self, buf: &mut Vec<u8>) {
        match self {
            RawSig::Xmss(s) => {
                buf.push(0x01);
                write_dig(buf, &s.r);
                buf.extend_from_slice(&s.leaf.to_le_bytes());
                for d in &s.wots_sig {
                    write_dig(buf, d);
                }
                for a in &s.auth {
                    write_dig(buf, a);
                }
            }
            RawSig::Sphincs(s) => {
                buf.push(0x02);
                write_dig(buf, &s.r);
                for sk in &s.fors_sk {
                    write_dig(buf, sk);
                }
                for tree in &s.fors_auth {
                    for node in tree {
                        write_dig(buf, node);
                    }
                }
                for layer in &s.wots_sig {
                    for d in layer {
                        write_dig(buf, d);
                    }
                }
                for layer in &s.hyper_auth {
                    for node in layer {
                        write_dig(buf, node);
                    }
                }
            }
        }
    }

    fn decode_from(r: &mut ByteReader<'_>, scheme: &SigScheme) -> Result<Self> {
        let tag = r.read_u8()?;
        ensure!(
            tag == scheme.tag(),
            "signature scheme tag mismatch: expected {}, got {tag}",
            scheme.tag()
        );
        match scheme {
            SigScheme::Xmss(p) => {
                let rand = r.read_dig(p.n_fe)?;
                let leaf = r.read_u64()?;
                ensure!(
                    leaf < (1u64 << p.sub_h),
                    "XMSS leaf {leaf} out of range for h={}",
                    p.sub_h
                );
                let mut wots_sig = Vec::with_capacity(p.len);
                for _ in 0..p.len {
                    wots_sig.push(r.read_dig(p.n_fe)?);
                }
                let mut auth = Vec::with_capacity(p.sub_h);
                for _ in 0..p.sub_h {
                    auth.push(r.read_dig(p.n_fe)?);
                }
                Ok(RawSig::Xmss(xmss::Sig {
                    r: rand,
                    wots_sig,
                    auth,
                    leaf,
                }))
            }
            SigScheme::Sphincs(p) => {
                let rand = r.read_dig(p.n_fe)?;
                let mut fors_sk = Vec::with_capacity(p.k);
                for _ in 0..p.k {
                    fors_sk.push(r.read_dig(p.n_fe)?);
                }
                let mut fors_auth = Vec::with_capacity(p.k);
                for _ in 0..p.k {
                    let mut tree = Vec::with_capacity(p.a);
                    for _ in 0..p.a {
                        tree.push(r.read_dig(p.n_fe)?);
                    }
                    fors_auth.push(tree);
                }
                let mut wots_sig = Vec::with_capacity(p.d);
                for _ in 0..p.d {
                    let mut layer = Vec::with_capacity(p.len);
                    for _ in 0..p.len {
                        layer.push(r.read_dig(p.n_fe)?);
                    }
                    wots_sig.push(layer);
                }
                let mut hyper_auth = Vec::with_capacity(p.d);
                for _ in 0..p.d {
                    let mut layer = Vec::with_capacity(p.sub_h);
                    for _ in 0..p.sub_h {
                        layer.push(r.read_dig(p.n_fe)?);
                    }
                    hyper_auth.push(layer);
                }
                Ok(RawSig::Sphincs(sphincs::Sig {
                    r: rand,
                    fors_sk,
                    fors_auth,
                    wots_sig,
                    hyper_auth,
                }))
            }
        }
    }
}

fn write_dig(buf: &mut Vec<u8>, dig: &[F]) {
    for f in dig {
        buf.extend_from_slice(&f.to_canonical_u64().to_le_bytes());
    }
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .context("wire buffer length overflow")?;
        ensure!(end <= self.bytes.len(), "unexpected EOF decoding wire bytes");
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8> {
        Ok(self.read_bytes(1)?[0])
    }

    fn read_u64(&mut self) -> Result<u64> {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(self.read_bytes(8)?);
        Ok(u64::from_le_bytes(arr))
    }

    fn read_field(&mut self) -> Result<F> {
        let v = self.read_u64()?;
        ensure!(
            v < GOLDILOCKS_ORDER,
            "non-canonical Goldilocks element {v:#x} in wire bytes"
        );
        Ok(F::from_canonical_u64(v))
    }

    fn read_dig(&mut self, n: usize) -> Result<Vec<F>> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_field()?);
        }
        Ok(out)
    }

    fn finish(self) -> Result<()> {
        ensure!(
            self.pos == self.bytes.len(),
            "trailing {} byte(s) in wire payload",
            self.bytes.len() - self.pos
        );
        Ok(())
    }
}

/// Cold-root delegation certificate binding `(producer, key_index, hot_pk)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationCert {
    pub producer: u64,
    pub key_index: u64,
    pub hot_pk: Vec<F>,
    pub cold_sig: RawSig,
}

impl DelegationCert {
    pub fn verify(&self, cold_pk: &[F], cold_scheme: &SigScheme, hot_scheme: &SigScheme) -> bool {
        if self.producer >= GOLDILOCKS_ORDER || self.key_index >= GOLDILOCKS_ORDER {
            return false;
        }
        if self.hot_pk.len() != hot_scheme.pk_fe() || cold_pk.len() != cold_scheme.pk_fe() {
            return false;
        }
        let dmsg = deleg_digest(self.producer, self.key_index, &self.hot_pk);
        cold_scheme.verify_native(cold_pk, &dmsg, &self.cold_sig)
    }

    fn encode_into(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.producer.to_le_bytes());
        buf.extend_from_slice(&self.key_index.to_le_bytes());
        write_dig(buf, &self.hot_pk);
        self.cold_sig.encode_into(buf);
    }

    fn decode_from(
        r: &mut ByteReader<'_>,
        cold_scheme: &SigScheme,
        hot_scheme: &SigScheme,
    ) -> Result<Self> {
        let producer = r.read_u64()?;
        let key_index = r.read_u64()?;
        ensure!(producer < GOLDILOCKS_ORDER, "non-canonical producer index {producer:#x} in DelegationCert");
        ensure!(key_index < GOLDILOCKS_ORDER, "non-canonical key index {key_index:#x} in DelegationCert");
        let hot_pk = r.read_dig(hot_scheme.pk_fe())?;
        let cold_sig = RawSig::decode_from(r, cold_scheme)?;
        Ok(Self {
            producer,
            key_index,
            hot_pk,
            cold_sig,
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.extend_from_slice(DELEG_WIRE_MAGIC);
        self.encode_into(&mut buf);
        buf
    }

    pub fn from_bytes(bytes: &[u8], cold_scheme: &SigScheme, hot_scheme: &SigScheme) -> Result<Self> {
        let mut r = ByteReader::new(bytes);
        ensure!(r.read_bytes(6)? == DELEG_WIRE_MAGIC, "invalid DelegationCert magic");
        let cert = Self::decode_from(&mut r, cold_scheme, hot_scheme)?;
        r.finish()?;
        Ok(cert)
    }
}

/// Complete serialized block-signature bundle shipped across nodes/clients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureBundle {
    pub delegation: DelegationCert,
    pub block_sig: RawSig,
}

impl SignatureBundle {
    /// Deterministic 256-bit handle stored in `SignedChain` and `FoldState::tip_sig`.
    pub fn handle(&self, cold_scheme: &SigScheme, hot_scheme: &SigScheme) -> Result<Hash> {
        ensure!(
            self.delegation.hot_pk.len() == hot_scheme.pk_fe(),
            "hot_pk width mismatch"
        );
        let deleg_sig_dig = self.delegation.cold_sig.sig_digest(cold_scheme)?;
        let block_sig_dig = self.block_sig.sig_digest(hot_scheme)?;
        let d = bundle_digest(
            self.delegation.producer,
            self.delegation.key_index,
            &self.delegation.hot_pk,
            deleg_sig_dig,
            block_sig_dig,
        );
        Ok(Hash {
            a: d[0],
            b: d[1],
            c: d[2],
            d: d[3],
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.extend_from_slice(BUNDLE_WIRE_MAGIC);
        self.delegation.encode_into(&mut buf);
        self.block_sig.encode_into(&mut buf);
        buf
    }

    pub fn from_bytes(bytes: &[u8], cold_scheme: &SigScheme, hot_scheme: &SigScheme) -> Result<Self> {
        let mut r = ByteReader::new(bytes);
        ensure!(
            r.read_bytes(6)? == BUNDLE_WIRE_MAGIC,
            "invalid SignatureBundle magic"
        );
        let delegation = DelegationCert::decode_from(&mut r, cold_scheme, hot_scheme)?;
        let block_sig = RawSig::decode_from(&mut r, hot_scheme)?;
        r.finish()?;
        Ok(Self {
            delegation,
            block_sig,
        })
    }
}

/// Secret signing key for either XMSS or SPHINCS+.
pub enum SignKey {
    Xmss(xmss::Key),
    Sphincs(sphincs::Key),
}

impl SignKey {
    pub fn public_key(&self) -> Vec<F> {
        match self {
            SignKey::Xmss(k) => k.public_key(),
            SignKey::Sphincs(k) => k.public_key(),
        }
    }
}

enum ColdKeyInner {
    Sphincs(sphincs::Key),
    Xmss(StatefulXmssKey),
}

/// Offline per-validator cold-root authority (holds ONLY one validator's cold key).
pub struct ColdAuthority {
    producer: u64,
    cold_key: ColdKeyInner,
    cold_scheme: SigScheme,
    hot_scheme: SigScheme,
}

impl ColdAuthority {
    pub fn new_sphincs(producer: u64, key: sphincs::Key, hot_scheme: SigScheme) -> Self {
        let cold_scheme = SigScheme::Sphincs(key.p.clone());
        Self {
            producer,
            cold_key: ColdKeyInner::Sphincs(key),
            cold_scheme,
            hot_scheme,
        }
    }

    pub fn new_xmss(
        producer: u64,
        key: xmss::Key,
        hot_scheme: SigScheme,
        state_path: impl AsRef<Path>,
    ) -> Result<Self> {
        let cold_scheme = SigScheme::Xmss(key.p.clone());
        let store = FileLeafStore::open(state_path, producer)?;
        let stateful = StatefulXmssKey::new(key, u64::MAX, store)?;
        Ok(Self {
            producer,
            cold_key: ColdKeyInner::Xmss(stateful),
            cold_scheme,
            hot_scheme,
        })
    }

    pub fn producer(&self) -> u64 {
        self.producer
    }

    pub fn cold_scheme(&self) -> &SigScheme {
        &self.cold_scheme
    }

    pub fn hot_scheme(&self) -> &SigScheme {
        &self.hot_scheme
    }

    pub fn public_key(&self) -> Vec<F> {
        match &self.cold_key {
            ColdKeyInner::Sphincs(k) => k.public_key(),
            ColdKeyInner::Xmss(k) => k.public_key(),
        }
    }

    pub fn delegate(&self, key_index: u64, hot_pk: &[F]) -> Result<DelegationCert> {
        ensure!(
            self.producer < GOLDILOCKS_ORDER,
            "non-canonical producer index {:#x} in ColdAuthority",
            self.producer
        );
        ensure!(
            key_index < GOLDILOCKS_ORDER,
            "non-canonical key index {key_index:#x} in ColdAuthority::delegate"
        );
        ensure!(
            hot_pk.len() == self.hot_scheme.pk_fe(),
            "hot_pk length {} != expected {}",
            hot_pk.len(),
            self.hot_scheme.pk_fe()
        );
        let dmsg = deleg_digest(self.producer, key_index, hot_pk);
        let cold_sig = match &self.cold_key {
            ColdKeyInner::Sphincs(k) => RawSig::Sphincs(k.sign(&dmsg)),
            ColdKeyInner::Xmss(k) => RawSig::Xmss(k.sign(&dmsg)?),
        };
        Ok(DelegationCert {
            producer: self.producer,
            key_index,
            hot_pk: hot_pk.to_vec(),
            cold_sig,
        })
    }
}

/// Verifier-only [`CryptoD`] light client holding ZERO secret keys.
pub struct FoldVerifier {
    n: u64,
    mode: Mode,
    select_mode: SelectMode,
    cold_scheme: SigScheme,
    hot_scheme: SigScheme,
    cold_pks: Vec<Vec<F>>,
    /// Authoritative fold verifier data used by `cert_verify`; must not change after setup.
    pub cert_vd: VerifierCircuitData<F, C, D>,
    sigs: RefCell<HashMap<HKey, SignatureBundle>>,
    certs: RefCell<HashMap<HKey, ProofWithPublicInputs<F, C, D>>>,
}

impl FoldVerifier {
    pub fn new(
        n: u64,
        mode: Mode,
        cold_scheme: SigScheme,
        hot_scheme: SigScheme,
        cold_pks: Vec<Vec<F>>,
        cert_vd: VerifierCircuitData<F, C, D>,
    ) -> Result<Self> {
        ensure!(n > 0, "committee cannot be empty");
        ensure!(cold_pks.len() == n as usize, "cold_pks length must equal committee size n");
        for (i, pk) in cold_pks.iter().enumerate() {
            ensure!(
                pk.len() == cold_scheme.pk_fe(),
                "cold_pks[{i}] length {} != expected {}",
                pk.len(),
                cold_scheme.pk_fe()
            );
        }
        Ok(Self {
            n,
            mode,
            select_mode: select_mode_for(mode),
            cold_scheme,
            hot_scheme,
            cold_pks,
            cert_vd,
            sigs: RefCell::new(HashMap::new()),
            certs: RefCell::new(HashMap::new()),
        })
    }

    /// Construct a verifier that runs mode-free (`SelectMode::Plain`) wire
    /// validation and selection while decoding certificates produced under `cert_mode`.
    pub fn new_plain(
        n: u64,
        cert_mode: Mode,
        cold_scheme: SigScheme,
        hot_scheme: SigScheme,
        cold_pks: Vec<Vec<F>>,
        cert_vd: VerifierCircuitData<F, C, D>,
    ) -> Result<Self> {
        let mut v = Self::new(n, cert_mode, cold_scheme, hot_scheme, cold_pks, cert_vd)?;
        v.select_mode = SelectMode::Plain;
        Ok(v)
    }

    pub fn n(&self) -> u64 {
        self.n
    }

    pub fn mode(&self) -> Mode {
        self.mode
    }

    pub fn select_mode(&self) -> &SelectMode {
        &self.select_mode
    }

    pub fn cold_scheme(&self) -> &SigScheme {
        &self.cold_scheme
    }

    pub fn hot_scheme(&self) -> &SigScheme {
        &self.hot_scheme
    }

    pub fn cold_pks(&self) -> &[Vec<F>] {
        &self.cold_pks
    }

    pub fn verifier_data(&self) -> &VerifierCircuitData<F, C, D> {
        &self.cert_vd
    }

    /// Deserialize a received [`SignatureBundle`], recompute its handle, store it,
    /// and return the computed handle.
    pub fn import_sig_bytes(&self, bytes: &[u8]) -> Result<Hash> {
        let bundle = SignatureBundle::from_bytes(bytes, &self.cold_scheme, &self.hot_scheme)?;
        let handle = bundle.handle(&self.cold_scheme, &self.hot_scheme)?;
        self.sigs.borrow_mut().insert(hkey(&handle), bundle);
        Ok(handle)
    }

    /// Deserialize a received [`SignatureBundle`], assert its recomputed handle
    /// equals `expected`, and store it.
    pub fn import_sig_bytes_for_handle(&self, expected: &Hash, bytes: &[u8]) -> Result<()> {
        let bundle = SignatureBundle::from_bytes(bytes, &self.cold_scheme, &self.hot_scheme)?;
        let actual = bundle.handle(&self.cold_scheme, &self.hot_scheme)?;
        ensure!(
            hash_eq(&actual, expected),
            "signature bundle digest mismatch: received handle differs from expected"
        );
        self.sigs.borrow_mut().insert(hkey(&actual), bundle);
        Ok(())
    }

    /// Deserialize a received fold certificate proof, compute its handle with
    /// [`cert_handle`], store it, and return the computed handle.
    ///
    /// Note: `cert_verify` still checks proof validity under `self.cert_vd`.
    pub fn import_cert_bytes(&self, bytes: &[u8]) -> Result<Hash> {
        let proof =
            ProofWithPublicInputs::<F, C, D>::from_bytes(bytes.to_vec(), &self.cert_vd.common)?;
        let canonical = proof.to_bytes();
        ensure!(
            canonical == bytes,
            "non-canonical serialized certificate bytes"
        );
        let handle = cert_handle(&canonical);
        self.certs.borrow_mut().insert(hkey(&handle), proof);
        Ok(handle)
    }

    /// Deserialize a received fold certificate proof, assert its recomputed
    /// handle equals `expected`, and store it.
    pub fn import_cert_bytes_for_handle(&self, expected: &Hash, bytes: &[u8]) -> Result<()> {
        let proof =
            ProofWithPublicInputs::<F, C, D>::from_bytes(bytes.to_vec(), &self.cert_vd.common)?;
        let canonical = proof.to_bytes();
        ensure!(
            canonical == bytes,
            "non-canonical serialized certificate bytes"
        );
        let actual = cert_handle(&canonical);
        ensure!(
            hash_eq(&actual, expected),
            "certificate digest mismatch: received handle differs from expected"
        );
        self.certs.borrow_mut().insert(hkey(&actual), proof);
        Ok(())
    }

    /// Register a fold proof under its content-derived [`cert_handle`] and return it.
    pub fn register_cert(&self, proof: ProofWithPublicInputs<F, C, D>) -> Hash {
        let handle = cert_handle(&proof.to_bytes());
        self.certs.borrow_mut().insert(hkey(&handle), proof);
        handle
    }

    /// Register a fold proof with explicit verifier data check and return its
    /// content-derived [`cert_handle`].
    pub fn register_cert_with_vd(
        &self,
        proof: ProofWithPublicInputs<F, C, D>,
        vd: &VerifierCircuitData<F, C, D>,
    ) -> Result<Hash> {
        ensure!(
            self.cert_vd.verifier_only.circuit_digest == vd.verifier_only.circuit_digest
                && self.cert_vd.verifier_only.constants_sigmas_cap
                    == vd.verifier_only.constants_sigmas_cap
                && self.cert_vd.common == vd.common,
            "verifier data substitution rejected: vd does not match fixed fold circuit"
        );
        Ok(self.register_cert(proof))
    }

    /// Recommended entry point for validating a received wire suffix against a
    /// registered certificate.
    ///
    /// Takes `n`, the mode, and `era` (for `Mode::Sched`) from `self` so the
    /// caller cannot mix a verifier of one mode or era with a mismatched
    /// `validate_deployed_*_wire` function.
    pub fn validate_wire(
        &self,
        now: u64,
        delta: u64,
        lead: u64,
        cert: &Hash,
        suffix: &WireSignedChain,
    ) -> bool {
        match self.select_mode {
            SelectMode::Plain => {
                molt_petit::validate_deployed_wire(self.n, now, delta, lead, self, cert, suffix)
            }
            SelectMode::KeyMono => {
                molt_petit::validate_deployed_k_wire(self.n, now, delta, lead, self, cert, suffix)
            }
            SelectMode::Sched(era) => molt_petit::validate_deployed_sched_wire(
                self.n, era, now, delta, lead, self, cert, suffix,
            ),
            SelectMode::Lock => {
                molt_petit::validate_deployed_lock_wire(self.n, now, delta, lead, self, cert, suffix)
            }
        }
    }

    /// Recommended entry point for deployed certified chain selection on wire
    /// candidates.
    ///
    /// Takes `n` and the [`SelectMode`] (including `era` for `Mode::Sched`)
    /// from `self` so the caller cannot mismatch them.
    pub fn select_wire(
        &self,
        delta: u64,
        now: u64,
        cur: CertifiedChain,
        cand: WireCertifiedChain,
    ) -> CertifiedChain {
        molt_petit::select_deployed_wire(
            self.n,
            delta,
            now,
            &self.select_mode,
            self,
            cur,
            cand,
        )
    }

    pub fn get_sig(&self, handle: &Hash) -> Option<SignatureBundle> {
        self.sigs.borrow().get(&hkey(handle)).cloned()
    }

    pub fn get_cert(&self, handle: &Hash) -> Option<ProofWithPublicInputs<F, C, D>> {
        self.certs.borrow().get(&hkey(handle)).cloned()
    }

    /// Convert a consensus [`Block`] and its signature [`Hash`] to a [`FoldBlock`].
    pub fn to_fold_block(&self, b: &Block, sig: &Hash) -> FoldBlock {
        FoldBlock {
            slot: b.slot,
            height: b.height,
            prev: match b.prev {
                Some(p) => [p.a, p.b, p.c, p.d],
                None => [0; 4],
            },
            id: [b.id.a, b.id.b, b.id.c, b.id.d],
            sig: [sig.a, sig.b, sig.c, sig.d],
            contents_hash: [
                b.contents_hash.a,
                b.contents_hash.b,
                b.contents_hash.c,
                b.contents_hash.d,
            ],
            key_index: b.key_index,
        }
    }
}

impl Crypto for FoldVerifier {
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool {
        // The fold circuit range-checks key versions below 2^CMP_BITS. Accepting
        // a larger one here would end compaction for the chain.
        if b.key_index >= 1u64 << CMP_BITS {
            return false;
        }
        let table = self.sigs.borrow();
        let Some(bundle) = table.get(&hkey(sig)) else {
            return false;
        };
        let Ok(recomputed) = bundle.handle(&self.cold_scheme, &self.hot_scheme) else {
            return false;
        };
        if !hash_eq(&recomputed, sig) {
            return false;
        }
        if bundle.delegation.producer >= self.n || bundle.delegation.key_index != b.key_index {
            return false;
        }
        let expected_key = self.key_for(bundle.delegation.producer, bundle.delegation.key_index);
        if !hash_eq(key, &expected_key) {
            return false;
        }
        let b_limbs = [b.id.a, b.id.b, b.id.c, b.id.d];
        if b_limbs.iter().any(|&x| x >= GOLDILOCKS_ORDER) {
            return false;
        }
        let cold_pk = &self.cold_pks[bundle.delegation.producer as usize];
        if !bundle
            .delegation
            .verify(cold_pk, &self.cold_scheme, &self.hot_scheme)
        {
            return false;
        }
        let msg = b_limbs.map(F::from_canonical_u64);
        self.hot_scheme
            .verify_native(&bundle.delegation.hot_pk, &msg, &bundle.block_sig)
    }

    fn key_for(&self, i: u64, j: u64) -> Hash {
        let pr = i as usize;
        if pr < self.cold_pks.len() {
            let mut inp = Vec::with_capacity(4 + self.cold_pks[pr].len());
            inp.push(F::from_canonical_u64(KEY_FOR_DOMAIN_TAG));
            inp.push(F::from_canonical_u64(i));
            inp.push(F::from_canonical_u64(j & 0xffff_ffff));
            inp.push(F::from_canonical_u64(j >> 32));
            inp.extend_from_slice(&self.cold_pks[pr]);
            let d = PoseidonHash::hash_no_pad(&inp).elements;
            Hash {
                a: d[0].to_canonical_u64(),
                b: d[1].to_canonical_u64(),
                c: d[2].to_canonical_u64(),
                d: d[3].to_canonical_u64(),
            }
        } else {
            Hash { a: 0, b: 0, c: 0, d: 0 }
        }
    }

    fn sign(&self, _sk: &Hash, _b: &Block) -> Hash {
        panic!("FoldVerifier holds no secret keys and cannot sign");
    }

    fn cert_verify(&self, cert: &Hash) -> bool {
        let certs = self.certs.borrow();
        let Some(proof) = certs.get(&hkey(cert)) else {
            return false;
        };
        check_cyclic_proof_verifier_data(
            proof,
            &self.cert_vd.verifier_only,
            &self.cert_vd.common,
        )
        .is_ok()
            && self.cert_vd.verify(proof.clone()).is_ok()
    }

    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        let st = self.cert_state(cert);
        claim_of_state(self.n, &st)
    }
}

impl CryptoK for FoldVerifier {
    fn cert_floors(&self, cert: &Hash) -> FloorList {
        floors_of_state(0, &self.cert_floors_state(cert))
    }
}

impl CryptoD for FoldVerifier {
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        prev: Option<Hash>,
        parent_sig: Option<Hash>,
        contents_hash: &Hash,
        key_index: u64,
    ) -> Hash {
        let prev_raw = match prev {
            Some(p) => [p.a, p.b, p.c, p.d],
            None => [0; 4],
        };
        let psig_raw = match parent_sig {
            Some(s) => [s.a, s.b, s.c, s.d],
            None => [0; 4],
        };
        let ch_raw = [
            contents_hash.a,
            contents_hash.b,
            contents_hash.c,
            contents_hash.d,
        ];
        let id_raw = fold_block_id(
            slot,
            height,
            prev.is_some(),
            prev_raw,
            parent_sig.is_some(),
            psig_raw,
            ch_raw,
            key_index,
        );
        Hash {
            a: id_raw[0],
            b: id_raw[1],
            c: id_raw[2],
            d: id_raw[3],
        }
    }

    fn cert_tip_sig(&self, cert: &Hash) -> Hash {
        let certs = self.certs.borrow();
        let Some(proof) = certs.get(&hkey(cert)) else {
            return Hash { a: 0, b: 0, c: 0, d: 0 };
        };
        match exposed_state(self.n as usize, self.mode, proof) {
            Ok(st) => Hash {
                a: st.tip_sig[0],
                b: st.tip_sig[1],
                c: st.tip_sig[2],
                d: st.tip_sig[3],
            },
            Err(_) => Hash { a: 0, b: 0, c: 0, d: 0 },
        }
    }

    fn cert_state(&self, cert: &Hash) -> CertStateG<u64> {
        let certs = self.certs.borrow();
        let Some(proof) = certs.get(&hkey(cert)) else {
            return CertStateG {
                tip_id: HashG { a: 0, b: 0, c: 0, d: 0 },
                tip_slot: 0,
                tip_height: 0,
                tail: TailG::TNil,
            };
        };
        match exposed_state(self.n as usize, self.mode, proof) {
            Ok(st) => CertStateG {
                tip_id: HashG {
                    a: st.tip_id[0],
                    b: st.tip_id[1],
                    c: st.tip_id[2],
                    d: st.tip_id[3],
                },
                tip_slot: st.tip_slot,
                tip_height: st.tip_height,
                tail: tail_of(&st.tail),
            },
            Err(_) => CertStateG {
                tip_id: HashG { a: 0, b: 0, c: 0, d: 0 },
                tip_slot: 0,
                tip_height: 0,
                tail: TailG::TNil,
            },
        }
    }

    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64> {
        let certs = self.certs.borrow();
        let Some(proof) = certs.get(&hkey(cert)) else {
            return FloorsG::FNil;
        };
        match exposed_state(self.n as usize, self.mode, proof) {
            Ok(st) => match self.mode {
                Mode::K => floors_of(&st.extra),
                _ => FloorsG::FNil,
            },
            Err(_) => FloorsG::FNil,
        }
    }

    fn cert_gen(&self, cert: &Hash) -> u64 {
        let certs = self.certs.borrow();
        let Some(proof) = certs.get(&hkey(cert)) else {
            return u64::MAX;
        };
        match exposed_state(self.n as usize, self.mode, proof) {
            Ok(st) => match self.mode {
                Mode::Lock => st.extra.first().copied().unwrap_or(u64::MAX),
                _ => u64::MAX,
            },
            Err(_) => u64::MAX,
        }
    }
}

enum HotSignerKey {
    Xmss(StatefulXmssKey),
    Sphincs(sphincs::Key),
}

struct HotKeyEntry {
    key: HotSignerKey,
    deleg: DelegationCert,
}

/// Single-validator online signer holding ONLY its own hot key(s) and
/// durable XMSS leaf counter store.
pub struct ValidatorSigner {
    my_producer: u64,
    verifier: FoldVerifier,
    leaf_store: Option<Arc<FileLeafStore>>,
    hot_keys: HashMap<u64, HotKeyEntry>,
}

impl ValidatorSigner {
    /// Construct an XMSS-based validator signer with mandatory persistent leaf store.
    pub fn new_xmss(
        my_producer: u64,
        verifier: FoldVerifier,
        state_path: impl AsRef<Path>,
    ) -> Result<Self> {
        ensure!(
            my_producer < verifier.n(),
            "producer index {} out of range (committee size {})",
            my_producer,
            verifier.n()
        );
        ensure!(
            matches!(verifier.hot_scheme(), SigScheme::Xmss(_)),
            "ValidatorSigner::new_xmss requires SigScheme::Xmss hot scheme"
        );
        let leaf_store = Some(FileLeafStore::open(state_path, my_producer)?);
        Ok(Self {
            my_producer,
            verifier,
            leaf_store,
            hot_keys: HashMap::new(),
        })
    }

    /// Construct a stateless SPHINCS+-based validator signer.
    pub fn new_sphincs(my_producer: u64, verifier: FoldVerifier) -> Result<Self> {
        ensure!(
            my_producer < verifier.n(),
            "producer index {} out of range (committee size {})",
            my_producer,
            verifier.n()
        );
        ensure!(
            matches!(verifier.hot_scheme(), SigScheme::Sphincs(_)),
            "ValidatorSigner::new_sphincs requires SigScheme::Sphincs hot scheme"
        );
        Ok(Self {
            my_producer,
            verifier,
            leaf_store: None,
            hot_keys: HashMap::new(),
        })
    }

    /// Install a hot key and its cold-root [`DelegationCert`] after validating
    /// delegation authenticity and key binding.
    pub fn install_hot_key(&mut self, key_index: u64, key: SignKey, deleg: DelegationCert) -> Result<()> {
        ensure!(
            deleg.producer == self.my_producer,
            "delegation producer {} != signer producer {}",
            deleg.producer,
            self.my_producer
        );
        ensure!(
            deleg.key_index == key_index,
            "delegation key_index {} != installed {}",
            deleg.key_index,
            key_index
        );
        ensure!(
            deleg.hot_pk == key.public_key(),
            "delegation hot_pk does not match signing key"
        );
        let cold_pk = &self.verifier.cold_pks()[self.my_producer as usize];
        ensure!(
            deleg.verify(cold_pk, self.verifier.cold_scheme(), self.verifier.hot_scheme()),
            "delegation certificate failed verification under producer cold root"
        );
        let hot_key = match (key, self.verifier.hot_scheme()) {
            (SignKey::Xmss(k), SigScheme::Xmss(_)) => {
                let store = self
                    .leaf_store
                    .as_ref()
                    .context("XMSS signer missing persistent FileLeafStore")?;
                HotSignerKey::Xmss(StatefulXmssKey::new(k, key_index, store.clone())?)
            }
            (SignKey::Sphincs(k), SigScheme::Sphincs(_)) => HotSignerKey::Sphincs(k),
            _ => bail!("hot signing key scheme does not match verifier hot_scheme"),
        };
        self.hot_keys.insert(
            key_index,
            HotKeyEntry {
                key: hot_key,
                deleg,
            },
        );
        Ok(())
    }

    pub fn producer(&self) -> u64 {
        self.my_producer
    }

    pub fn verifier(&self) -> &FoldVerifier {
        &self.verifier
    }

    pub fn verifier_mut(&mut self) -> &mut FoldVerifier {
        &mut self.verifier
    }

    pub fn sk_for(&self, producer: u64) -> Hash {
        Hash {
            a: producer,
            b: 0,
            c: 0,
            d: 0,
        }
    }

    pub fn export_sig_bytes(&self, handle: &Hash) -> Option<Vec<u8>> {
        self.verifier.get_sig(handle).map(|b| b.to_bytes())
    }

    pub fn get_sig(&self, handle: &Hash) -> Option<SignatureBundle> {
        self.verifier.get_sig(handle)
    }

    pub fn register_cert(&self, proof: ProofWithPublicInputs<F, C, D>) -> Hash {
        self.verifier.register_cert(proof)
    }

    pub fn register_cert_with_vd(
        &self,
        proof: ProofWithPublicInputs<F, C, D>,
        vd: &VerifierCircuitData<F, C, D>,
    ) -> Result<Hash> {
        self.verifier.register_cert_with_vd(proof, vd)
    }

    pub fn import_sig_bytes(&self, bytes: &[u8]) -> Result<Hash> {
        self.verifier.import_sig_bytes(bytes)
    }

    pub fn import_sig_bytes_for_handle(&self, expected: &Hash, bytes: &[u8]) -> Result<()> {
        self.verifier.import_sig_bytes_for_handle(expected, bytes)
    }

    pub fn import_cert_bytes(&self, bytes: &[u8]) -> Result<Hash> {
        self.verifier.import_cert_bytes(bytes)
    }

    pub fn import_cert_bytes_for_handle(&self, expected: &Hash, bytes: &[u8]) -> Result<()> {
        self.verifier.import_cert_bytes_for_handle(expected, bytes)
    }

    /// Recommended entry point for validating a received wire suffix against a
    /// registered certificate using this signer's verifier mode.
    pub fn validate_wire(
        &self,
        now: u64,
        delta: u64,
        lead: u64,
        cert: &Hash,
        suffix: &WireSignedChain,
    ) -> bool {
        self.verifier.validate_wire(now, delta, lead, cert, suffix)
    }

    /// Recommended entry point for deployed certified chain selection using
    /// this signer's verifier mode.
    pub fn select_wire(
        &self,
        delta: u64,
        now: u64,
        cur: CertifiedChain,
        cand: WireCertifiedChain,
    ) -> CertifiedChain {
        self.verifier.select_wire(delta, now, cur, cand)
    }
}

impl Crypto for ValidatorSigner {
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool {
        self.verifier.verify(key, b, sig)
    }

    fn key_for(&self, i: u64, j: u64) -> Hash {
        self.verifier.key_for(i, j)
    }

    fn sign(&self, sk: &Hash, b: &Block) -> Hash {
        assert_eq!(
            sk.a, self.my_producer,
            "producer index {} in sk.a does not match signer producer {}",
            sk.a, self.my_producer
        );
        let entry = self
            .hot_keys
            .get(&b.key_index)
            .unwrap_or_else(|| {
                panic!(
                    "no hot key installed for producer {} at key_index {}",
                    self.my_producer, b.key_index
                )
            });
        let b_limbs = [b.id.a, b.id.b, b.id.c, b.id.d];
        assert!(
            b_limbs.iter().all(|&x| x < GOLDILOCKS_ORDER),
            "block id contains non-canonical limb >= GOLDILOCKS_ORDER"
        );
        let msg = b_limbs.map(F::from_canonical_u64);
        let block_sig = match &entry.key {
            HotSignerKey::Xmss(sk) => {
                RawSig::Xmss(sk.sign(&msg).expect("persist XMSS leaf and sign"))
            }
            HotSignerKey::Sphincs(sk) => RawSig::Sphincs(sk.sign(&msg)),
        };
        let bundle = SignatureBundle {
            delegation: entry.deleg.clone(),
            block_sig,
        };
        let handle = bundle
            .handle(self.verifier.cold_scheme(), self.verifier.hot_scheme())
            .expect("compute bundle handle");
        self.verifier
            .sigs
            .borrow_mut()
            .insert(hkey(&handle), bundle);
        handle
    }

    fn cert_verify(&self, cert: &Hash) -> bool {
        self.verifier.cert_verify(cert)
    }

    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        self.verifier.cert_claim(cert)
    }
}

impl CryptoK for ValidatorSigner {
    fn cert_floors(&self, cert: &Hash) -> FloorList {
        self.verifier.cert_floors(cert)
    }
}

impl CryptoD for ValidatorSigner {
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        prev: Option<Hash>,
        parent_sig: Option<Hash>,
        contents_hash: &Hash,
        key_index: u64,
    ) -> Hash {
        self.verifier
            .block_id(slot, height, prev, parent_sig, contents_hash, key_index)
    }

    fn cert_tip_sig(&self, cert: &Hash) -> Hash {
        self.verifier.cert_tip_sig(cert)
    }

    fn cert_state(&self, cert: &Hash) -> CertStateG<u64> {
        self.verifier.cert_state(cert)
    }

    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64> {
        self.verifier.cert_floors_state(cert)
    }

    fn cert_gen(&self, cert: &Hash) -> u64 {
        self.verifier.cert_gen(cert)
    }
}

/// Keyless builder of [`BlockSig`] fold evidence from received [`SignatureBundle`]s.
/// Caches each `(producer, key_index, deleg_sig_digest)` cold delegation subproof.
pub struct FoldEvidenceBuilder {
    cold_registry: ColdRootRegistry,
    cold_pks: Vec<Vec<F>>,
    cold_scheme: SigScheme,
    hot_scheme: SigScheme,
    hot_vc: SchemeVerifierCircuit,
    cold_vc: SchemeVerifierCircuit,
    deleg_cache: RefCell<HashMap<(u64, u64, HKey), ProofWithPublicInputs<F, C, D>>>,
}

impl FoldEvidenceBuilder {
    pub fn new(cold_scheme: SigScheme, hot_scheme: SigScheme, cold_pks: Vec<Vec<F>>) -> Result<Self> {
        ensure!(!cold_pks.is_empty(), "committee cannot be empty");
        for (i, pk) in cold_pks.iter().enumerate() {
            ensure!(
                pk.len() == cold_scheme.pk_fe(),
                "cold_pks[{i}] length {} != expected {}",
                pk.len(),
                cold_scheme.pk_fe()
            );
        }
        let cold_registry = ColdRootRegistry::new(&cold_pks);
        let hot_vc = hot_scheme.build_verifier_circuit();
        let cold_vc = cold_scheme.build_verifier_circuit();
        Ok(Self {
            cold_registry,
            cold_pks,
            cold_scheme,
            hot_scheme,
            hot_vc,
            cold_vc,
            deleg_cache: RefCell::new(HashMap::new()),
        })
    }

    pub fn sig_binding(&self) -> SigBinding {
        SigBinding {
            sig_verifier: self.hot_vc.verifier_data(),
            deleg_verifier: self.cold_vc.verifier_data(),
            hot_pk_fe: self.hot_scheme.pk_fe(),
            cold_pk_fe: self.cold_scheme.pk_fe(),
            cold_roots_root: self.cold_registry.root(),
            pbits: self.cold_registry.pbits,
        }
    }

    pub fn cold_registry(&self) -> &ColdRootRegistry {
        &self.cold_registry
    }

    pub fn deleg_cache_len(&self) -> usize {
        self.deleg_cache.borrow().len()
    }

    pub fn deleg_proof_for(&self, deleg: &DelegationCert) -> Result<ProofWithPublicInputs<F, C, D>> {
        let pr = deleg.producer as usize;
        ensure!(pr < self.cold_pks.len(), "delegation producer {} out of range", deleg.producer);
        let cold_pk = &self.cold_pks[pr];
        ensure!(
            deleg.verify(cold_pk, &self.cold_scheme, &self.hot_scheme),
            "delegation failed native verification"
        );
        let dsig_dig = deleg.cold_sig.sig_digest(&self.cold_scheme)?;
        let cache_key = (deleg.producer, deleg.key_index, hkey_raw(&dsig_dig));
        if let Some(cached) = self.deleg_cache.borrow().get(&cache_key) {
            return Ok(cached.clone());
        }
        let dmsg = deleg_digest(deleg.producer, deleg.key_index, &deleg.hot_pk);
        let proof = self.cold_vc.prove(cold_pk, &dmsg, &deleg.cold_sig)?;
        self.deleg_cache.borrow_mut().insert(cache_key, proof.clone());
        Ok(proof)
    }

    /// Prove only the hot signature subproof for `b_id` (`[u64; 4]`) using
    /// the already verified/parsed [`SignatureBundle`].
    pub fn hot_subproof(
        &self,
        b_id: [u64; 4],
        bundle: &SignatureBundle,
    ) -> Result<ProofWithPublicInputs<F, C, D>> {
        ensure!(
            b_id.iter().all(|&x| x < GOLDILOCKS_ORDER),
            "block id contains non-canonical limb"
        );
        let msg = b_id.map(F::from_canonical_u64);
        self.hot_vc
            .prove(&bundle.delegation.hot_pk, &msg, &bundle.block_sig)
    }

    pub fn block_sig(&self, b: &Block, bundle: &SignatureBundle) -> Result<BlockSig> {
        let n = self.cold_pks.len() as u64;
        let expected_pr = b.slot % n;
        ensure!(
            bundle.delegation.producer == expected_pr,
            "bundle producer {} != slot % n ({})",
            bundle.delegation.producer,
            expected_pr
        );
        ensure!(
            bundle.delegation.key_index == b.key_index,
            "bundle key_index {} != block key_index {}",
            bundle.delegation.key_index,
            b.key_index
        );
        let proof = self.hot_subproof([b.id.a, b.id.b, b.id.c, b.id.d], bundle)?;
        let deleg_proof = self.deleg_proof_for(&bundle.delegation)?;
        let cold_path = self.cold_registry.path(expected_pr as usize);
        Ok(BlockSig {
            proof,
            deleg_proof,
            cold_path,
        })
    }

    pub fn block_sig_from_bytes(&self, b: &Block, bytes: &[u8]) -> Result<BlockSig> {
        let bundle = SignatureBundle::from_bytes(bytes, &self.cold_scheme, &self.hot_scheme)?;
        self.block_sig(b, &bundle)
    }

    pub fn fold_block_sig(&self, b: &FoldBlock, bundle: &SignatureBundle) -> Result<BlockSig> {
        let n = self.cold_pks.len() as u64;
        let expected_pr = b.slot % n;
        ensure!(bundle.delegation.producer == expected_pr);
        ensure!(bundle.delegation.key_index == b.key_index);
        let proof = self.hot_subproof(b.id, bundle)?;
        let deleg_proof = self.deleg_proof_for(&bundle.delegation)?;
        let cold_path = self.cold_registry.path(expected_pr as usize);
        Ok(BlockSig {
            proof,
            deleg_proof,
            cold_path,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fold_circuit::FoldProver;
    use molt_petit::{producer_for_slot, CertifiedChain, SignedChain};
    use plonky2::plonk::circuit_builder::CircuitBuilder;
    use plonky2::plonk::circuit_data::CircuitConfig;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    const BITS: usize = 13;
    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "molt_petit_fold_crypto_{}_{}_{}",
            tag,
            std::process::id(),
            seq
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn dummy_vd() -> VerifierCircuitData<F, C, D> {
        let builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        builder.build::<C>().verifier_data()
    }

    struct Cluster {
        _dir: PathBuf,
        cold_scheme: SigScheme,
        hot_scheme: SigScheme,
        #[allow(dead_code)]
        cold_auths: Vec<ColdAuthority>,
        cold_pks: Vec<Vec<F>>,
        signers: Vec<ValidatorSigner>,
    }

    fn make_xmss_cluster(
        tag: &str,
        n: u64,
        mode: Mode,
        kis: &[u64],
        cert_vd: VerifierCircuitData<F, C, D>,
    ) -> Cluster {
        let dir = temp_dir(tag);
        let p = Params::xmss("t", 2, 3);
        let cold_scheme = SigScheme::Xmss(p.clone());
        let hot_scheme = SigScheme::Xmss(p.clone());
        let cold_auths: Vec<ColdAuthority> = (0..n)
            .map(|pr| {
                let k = xmss::Key::keygen(p.clone(), 50_000 + pr);
                ColdAuthority::new_xmss(
                    pr,
                    k,
                    hot_scheme.clone(),
                    dir.join(format!("cold_{pr}.bin")),
                )
                .unwrap()
            })
            .collect();
        let cold_pks: Vec<Vec<F>> = cold_auths.iter().map(|a| a.public_key()).collect();
        let mut signers = Vec::with_capacity(n as usize);
        for pr in 0..n {
            let v = FoldVerifier::new(
                n,
                mode,
                cold_scheme.clone(),
                hot_scheme.clone(),
                cold_pks.clone(),
                cert_vd.clone(),
            )
            .unwrap();
            let mut signer =
                ValidatorSigner::new_xmss(pr, v, dir.join(format!("hot_{pr}.bin"))).unwrap();
            for &ki in kis {
                let hk = xmss::Key::keygen(p.clone(), 1000 * pr + ki);
                let deleg = cold_auths[pr as usize].delegate(ki, &hk.public_key()).unwrap();
                signer.install_hot_key(ki, SignKey::Xmss(hk), deleg).unwrap();
            }
            signers.push(signer);
        }
        Cluster {
            _dir: dir,
            cold_scheme,
            hot_scheme,
            cold_auths,
            cold_pks,
            signers,
        }
    }

    #[test]
    fn test_fold_crypto_keys_and_sigs() {
        let n = 3u64;
        let mode = Mode::Sched { era: 3 };
        let cl = make_xmss_cluster("keys_sigs", n, mode, &[0, 1, 2, 3], dummy_vd());
        let verifier = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            dummy_vd(),
        )
        .unwrap();

        let b = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 11, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        let pr = producer_for_slot(n, b.slot);
        let key = verifier.key_for(pr, b.key_index);
        let signer = &cl.signers[pr as usize];
        let sig = signer.sign(&signer.sk_for(pr), &b);

        // Ship serialized signature to the keyless verifier
        let sig_bytes = signer.export_sig_bytes(&sig).unwrap();
        verifier.import_sig_bytes_for_handle(&sig, &sig_bytes).unwrap();

        // Valid signature verifies on both signer and keyless verifier
        assert!(signer.verify(&key, &b, &sig));
        assert!(verifier.verify(&key, &b, &sig));

        // Wrong block fails
        let b_bad = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 99, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        assert!(!verifier.verify(&key, &b_bad, &sig));

        // Wrong key fails
        let wrong_key = verifier.key_for((pr + 1) % n, b.key_index);
        assert!(!verifier.verify(&wrong_key, &b, &sig));

        // Unknown signature handle fails
        let unknown_sig = Hash { a: 0xbad, b: 0xbad, c: 0, d: 0 };
        assert!(!verifier.verify(&key, &b, &unknown_sig));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn test_fold_crypto_block_id() {
        let dir = temp_dir("block_id");
        let p = Params::xmss("t", 2, 3);
        let cold_pks: Vec<Vec<F>> = (0..3)
            .map(|i| vec![F::from_canonical_u64(i + 1); p.pk_fe()])
            .collect();
        let verifier = FoldVerifier::new(
            3,
            Mode::Sched { era: 3 },
            SigScheme::Xmss(p.clone()),
            SigScheme::Xmss(p),
            cold_pks,
            dummy_vd(),
        )
        .unwrap();
        let ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let prev = Hash { a: 10, b: 20, c: 30, d: 40 };
        let psig = Hash { a: 100, b: 200, c: 300, d: 400 };

        let id_genesis = verifier.block_id(0, 0, None, None, &ch, 0);
        let expected_genesis = fold_block_id(0, 0, false, [0; 4], false, [0; 4], [1, 2, 3, 4], 0);
        assert_eq!([id_genesis.a, id_genesis.b, id_genesis.c, id_genesis.d], expected_genesis);

        let id_succ = verifier.block_id(1, 1, Some(prev), Some(psig), &ch, 1);
        let expected_succ = fold_block_id(
            1,
            1,
            true,
            [10, 20, 30, 40],
            true,
            [100, 200, 300, 400],
            [1, 2, 3, 4],
            1,
        );
        assert_eq!([id_succ.a, id_succ.b, id_succ.c, id_succ.d], expected_succ);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[should_panic(expected = "does not match signer producer")]
    fn test_sign_out_of_range_sk_panics() {
        let cl = make_xmss_cluster("bad_sk", 3, Mode::Sched { era: 3 }, &[0], dummy_vd());
        let b = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 11, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        let bad_sk = Hash { a: 99, b: 0, c: 0, d: 0 };
        cl.signers[0].sign(&bad_sk, &b);
    }

    #[test]
    fn test_out_of_range_producer_and_wrong_signer_rejected() {
        let cl = make_xmss_cluster("oob_prod", 3, Mode::Sched { era: 3 }, &[0], dummy_vd());
        let v = FoldVerifier::new(
            3,
            Mode::Sched { era: 3 },
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            dummy_vd(),
        )
        .unwrap();
        assert!(ValidatorSigner::new_xmss(99, v, cl._dir.join("oob.bin")).is_err());
        let b = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 11, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        let other_sk = cl.signers[0].sk_for(1);
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            cl.signers[0].sign(&other_sk, &b);
        }));
        assert!(res.is_err(), "signing with another validator's sk must panic");
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn test_oob_guard_new_xmss() {
        let dir = temp_dir("oob_xmss");
        let n = 3u64;
        let xp = Params::xmss("t", 2, 3);
        let x_cold_pks: Vec<Vec<F>> = (0..n)
            .map(|i| xmss::Key::keygen(xp.clone(), 400 + i).public_key())
            .collect();
        let xv = FoldVerifier::new(
            n,
            Mode::Sched { era: 3 },
            SigScheme::Xmss(xp.clone()),
            SigScheme::Xmss(xp),
            x_cold_pks,
            dummy_vd(),
        )
        .unwrap();
        let err = ValidatorSigner::new_xmss(n, xv, dir.join("oob_xmss.bin"))
            .err()
            .expect("new_xmss must reject my_producer >= n");
        assert!(err.to_string().contains("out of range"), "unexpected error: {err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_oob_guard_new_sphincs() {
        let n = 3u64;
        let sp = Params::tiny();
        let s_cold_pks: Vec<Vec<F>> = (0..n)
            .map(|i| sphincs::Key::keygen(sp.clone(), 500 + i).public_key())
            .collect();
        let sv = FoldVerifier::new(
            n,
            Mode::Sched { era: 3 },
            SigScheme::Sphincs(sp.clone()),
            SigScheme::Sphincs(sp),
            s_cold_pks,
            dummy_vd(),
        )
        .unwrap();
        let err = ValidatorSigner::new_sphincs(n, sv)
            .err()
            .expect("new_sphincs must reject my_producer >= n");
        assert!(err.to_string().contains("out of range"), "unexpected error: {err}");
    }

    #[test]
    fn test_oob_guard_deleg_proof_for() {
        let n = 3u64;
        let xp = Params::xmss("t", 2, 3);
        let x_cold_pks: Vec<Vec<F>> = (0..n)
            .map(|i| xmss::Key::keygen(xp.clone(), 400 + i).public_key())
            .collect();
        let evb = FoldEvidenceBuilder::new(
            SigScheme::Xmss(xp.clone()),
            SigScheme::Xmss(xp.clone()),
            x_cold_pks,
        )
        .unwrap();
        let rogue_cold = xmss::Key::keygen(xp.clone(), 999);
        let hot_pk = xmss::Key::keygen(xp.clone(), 888).public_key();
        let dmsg = deleg_digest(n, 0, &hot_pk);
        let dsig = rogue_cold.sign(&dmsg, 0);
        let oob_deleg = DelegationCert {
            producer: n,
            key_index: 0,
            hot_pk,
            cold_sig: RawSig::Xmss(dsig),
        };
        let err = evb
            .deleg_proof_for(&oob_deleg)
            .err()
            .expect("deleg_proof_for must reject producer >= committee size");
        assert!(err.to_string().contains("out of range"), "unexpected error: {err}");
    }

    #[test]
    fn test_xmss_leaf_counter_increments_and_panics_on_exhaustion() {
        let cl = make_xmss_cluster("exhaust", 3, Mode::Sched { era: 3 }, &[0], dummy_vd());
        let pr = 0u64;
        let ki = 0u64;
        let signer = &cl.signers[pr as usize];
        let sk = signer.sk_for(pr);
        let max_leaves = 1u64 << cl.hot_scheme.params().sub_h;

        let mut sig_handles = Vec::new();
        for i in 0..max_leaves {
            let b = Block {
                slot: i * 3,
                height: i + 1,
                prev: None,
                id: Hash { a: i + 1, b: 0, c: 0, d: 0 },
                contents_hash: Hash { a: 0, b: 0, c: 0, d: 0 },
                key_index: ki,
            };
            let sig = signer.sign(&sk, &b);
            let bundle = signer.get_sig(&sig).expect("signature stored");
            let RawSig::Xmss(raw_sig) = bundle.block_sig else {
                panic!("expected XMSS sig");
            };
            assert_eq!(raw_sig.leaf, i);
            assert!(signer.verify(&signer.key_for(pr, ki), &b, &sig));
            sig_handles.push(sig);
        }

        for i in 0..sig_handles.len() {
            for j in (i + 1)..sig_handles.len() {
                assert!(!hash_eq(&sig_handles[i], &sig_handles[j]));
            }
        }

        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let b = Block {
                slot: max_leaves * 3,
                height: max_leaves + 1,
                prev: None,
                id: Hash { a: 999, b: 0, c: 0, d: 0 },
                contents_hash: Hash { a: 0, b: 0, c: 0, d: 0 },
                key_index: ki,
            };
            signer.sign(&sk, &b);
        }));
        assert!(res.is_err(), "signing after leaf exhaustion must panic");
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn verify_rejects_key_versions_the_circuit_cannot_cover() {
        let limit = 1u64 << CMP_BITS;
        let n = 3;
        let cl = make_xmss_cluster("ki_limit", n, Mode::K, &[limit - 1, limit], dummy_vd());
        let pr = producer_for_slot(n, 1);
        let signer = &cl.signers[pr as usize];
        for (ki, accepted) in [(limit - 1, true), (limit, false)] {
            let b = Block {
                slot: 1,
                height: 1,
                prev: None,
                id: Hash { a: 11, b: 22, c: 33, d: 44 },
                contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
                key_index: ki,
            };
            let sig = signer.sign(&signer.sk_for(pr), &b);
            assert_eq!(signer.verify(&signer.key_for(pr, ki), &b, &sig), accepted, "key version {ki}");
        }
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn test_hash_to_pk_rejects_non_canonical() {
        let cl = make_xmss_cluster("noncanon", 3, Mode::Sched { era: 3 }, &[0], dummy_vd());
        let b = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 11, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        let pr = producer_for_slot(3, b.slot);
        let signer = &cl.signers[pr as usize];
        let sig = signer.sign(&signer.sk_for(pr), &b);

        assert!(hash_to_pk(&Hash { a: GOLDILOCKS_ORDER, b: 0, c: 0, d: 0 }, 4).is_none());

        let non_canonical_key = Hash {
            a: GOLDILOCKS_ORDER,
            b: 0,
            c: 0,
            d: 0,
        };
        assert!(!signer.verify(&non_canonical_key, &b, &sig));

        let non_canonical_key2 = Hash {
            a: u64::MAX,
            b: 0,
            c: 0,
            d: 0,
        };
        assert!(!signer.verify(&non_canonical_key2, &b, &sig));

        let b_non_canonical = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: u64::MAX, b: 22, c: 33, d: 44 },
            contents_hash: Hash { a: 1, b: 2, c: 3, d: 4 },
            key_index: 0,
        };
        assert!(!signer.verify(&signer.key_for(pr, 0), &b_non_canonical, &sig));
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn test_cert_verify_rejects_proof_from_different_circuit() {
        let n = 3u64;
        let mode = Mode::Sched { era: 3 };
        let mut cl = make_xmss_cluster("diff_circ", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = [1u64, 2, 3, 4];
        let g_id = fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch, 0);
        let g_fold = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: g_id,
            sig: [100, 200, 300, 400],
            contents_hash: g_ch,
            key_index: 0,
        };
        let fp_honest = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding.clone())).unwrap();
        let verifier = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            fp_honest.verifier_data().clone(),
        )
        .unwrap();

        let g_ch_bad = [9999u64, 2, 3, 4];
        let g_id_bad = fold_block_id(0, 0, false, [0; 4], false, [0; 4], g_ch_bad, 0);
        let g_fold_bad = FoldBlock {
            slot: 0,
            height: 0,
            prev: [0; 4],
            id: g_id_bad,
            sig: [100, 200, 300, 400],
            contents_hash: g_ch_bad,
            key_index: 0,
        };
        let mut fp_bad = FoldProver::new(n as usize, mode, &g_fold_bad, BITS, Some(binding)).unwrap();
        let st0_bad = fp_bad.genesis_state().clone();

        let b1_bad_id = fold_block_id(1, 1, true, g_id_bad, true, [100, 200, 300, 400], [11, 22, 33, 44], 0);
        let b1_bad = Block {
            slot: 1,
            height: 1,
            prev: Some(Hash { a: g_id_bad[0], b: g_id_bad[1], c: g_id_bad[2], d: g_id_bad[3] }),
            id: Hash { a: b1_bad_id[0], b: b1_bad_id[1], c: b1_bad_id[2], d: b1_bad_id[3] },
            contents_hash: Hash { a: 11, b: 22, c: 33, d: 44 },
            key_index: 0,
        };
        let pr1 = producer_for_slot(n, 1) as usize;
        let b1_sig = cl.signers[pr1].sign(&cl.signers[pr1].sk_for(pr1 as u64), &b1_bad);
        let b1_bytes = cl.signers[pr1].export_sig_bytes(&b1_sig).unwrap();
        let b1_bad_fold = verifier.to_fold_block(&b1_bad, &b1_sig);
        let b1_ev = ev_builder.block_sig_from_bytes(&b1_bad, &b1_bytes).unwrap();
        let (bad_data, bad_proof) = fp_bad.step(&st0_bad, None, &b1_bad_fold, Some(&b1_ev)).unwrap();

        let bad_handle = verifier.import_cert_bytes(&bad_proof.to_bytes()).unwrap();
        assert!(!verifier.cert_verify(&bad_handle));
        assert!(verifier
            .register_cert_with_vd(bad_proof, &bad_data.verifier_data())
            .is_err());

        // Avoid unused mut warning
        cl.signers[0].verifier_mut();
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn fold_crypto_end_to_end() {
        let n = 3u64;
        let mode = Mode::Sched { era: 3 };
        let mut cl = make_xmss_cluster("e2e", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        // Genesis signed by producer 0
        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_ki = 0u64;
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, g_ki);
        let g = Block {
            slot: 0,
            height: 0,
            prev: None,
            id: g_id,
            contents_hash: g_ch,
            key_index: g_ki,
        };
        let g_pr = producer_for_slot(n, 0) as usize;
        let g_sig = cl.signers[g_pr].sign(&cl.signers[g_pr].sk_for(g_pr as u64), &g);
        assert!(cl.signers[g_pr].verify(&cl.signers[g_pr].key_for(g_pr as u64, g_ki), &g, &g_sig));
        let g_fold = cl.signers[g_pr].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        // Keyless client verifier holding NO secret keys
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, ki: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, ki);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: ki };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_block(1, 0, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, 0, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let (b3, b3_sig, b3_bytes) = make_block(3, 0, b2.id, b2_sig, Hash { a: 99, b: 88, c: 77, d: 66 }, &cl.signers);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();

        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (cdata2, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_bytes = p2.to_bytes();
        let cert_handle = client.import_cert_bytes(&cert_bytes).unwrap();
        let reg_handle = client
            .register_cert_with_vd(p2.clone(), &cdata2.verifier_data())
            .unwrap();
        assert!(hash_eq(&reg_handle, &cert_handle));

        // Ship ONLY serialized b3 signature to keyless client
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        assert!(hash_eq(&client.cert_tip_sig(&cert_handle), &b2_sig));
        let cert_st = client.cert_state(&cert_handle);
        assert_eq!(cert_st.tip_slot, 2);
        assert_eq!(cert_st.tip_height, 2);
        assert_eq!(
            [cert_st.tip_id.a, cert_st.tip_id.b, cert_st.tip_id.c, cert_st.tip_id.d],
            [b2.id.a, b2.id.b, b2.id.c, b2.id.d]
        );
        assert!(client.cert_verify(&cert_handle));

        let b3_ch = b3.contents_hash;
        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        let now = 3u64;
        let delta = 10u64;
        assert!(molt_petit::validate_deployed_wire(n, now, delta, delta, &client, &cert_handle, &wire_suffix));

        // Negative checks on keyless client:
        // 4a. Wrong parent_sig on suffix block
        let wrong_psig = Hash { a: 9999, b: 8888, c: 7777, d: 6666 };
        let b3_pr = producer_for_slot(n, 3) as usize;
        let bad_b3_id = client.block_id(3, 3, Some(b2.id), Some(wrong_psig), &b3_ch, 0);
        let bad_b3 = Block {
            slot: 3,
            height: 3,
            prev: Some(b2.id),
            id: bad_b3_id,
            contents_hash: b3_ch,
            key_index: 0,
        };
        let bad_b3_sig = cl.signers[b3_pr].sign(&cl.signers[b3_pr].sk_for(b3_pr as u64), &bad_b3);
        let bad_b3_bytes = cl.signers[b3_pr].export_sig_bytes(&bad_b3_sig).unwrap();
        client.import_sig_bytes_for_handle(&bad_b3_sig, &bad_b3_bytes).unwrap();
        let bad_suffix = SignedChain::SCons(bad_b3, bad_b3_sig, Box::new(SignedChain::SNil));
        let bad_wire_suffix = crate::to_wire_signed_chain(&bad_suffix);
        assert!(!molt_petit::validate_deployed_wire(n, now, delta, delta, &client, &cert_handle, &bad_wire_suffix));

        // 4b. Late now
        assert!(!molt_petit::validate_deployed_wire(n, 100, delta, delta, &client, &cert_handle, &wire_suffix));

        // 5. Call produce_block_deployed on producer 1's own ValidatorSigner, then verify on keyless client!
        let at_slot = 4u64;
        let me = producer_for_slot(n, at_slot); // 1
        let signer_cert_handle = cl.signers[me as usize].import_cert_bytes(&cert_bytes).unwrap();
        assert!(hash_eq(&signer_cert_handle, &cert_handle));
        cl.signers[me as usize].import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();
        let b4_ch = Hash { a: 111, b: 222, c: 333, d: 444 };
        let cc = molt_petit::produce_block_deployed(
            n,
            me,
            at_slot,
            delta,
            delta,
            b4_ch,
            0,
            cl.signers[me as usize].sk_for(me),
            &cl.signers[me as usize],
            cert_handle,
            suffix,
        );
        match cc {
            CertifiedChain::CC(c, s) => {
                assert!(hash_eq(&c, &cert_handle));
                let mut cur = &s;
                while let SignedChain::SCons(_, sig_h, tl) = cur {
                    if let Some(bytes) = cl.signers[me as usize].export_sig_bytes(sig_h) {
                        client.import_sig_bytes_for_handle(sig_h, &bytes).unwrap();
                    }
                    cur = tl;
                }
                let wire_s = crate::to_wire_signed_chain(&s);
                assert!(molt_petit::validate_deployed_wire(n, at_slot, delta, delta, &client, &c, &wire_s));
            }
            CertifiedChain::Invalid => panic!("produce_block_deployed produced Invalid"),
        }
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn fold_crypto_end_to_end_sched() {
        let n = 3u64;
        let era = 3u64;
        let mode = Mode::Sched { era };
        let mut cl = make_xmss_cluster("e2e_sched", n, mode, &[0, 1], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, ki: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, ki);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: ki };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        // Sched-correct key indices: ki = slot / era
        let (b1, b1_sig, b1_bytes) = make_block(1, 1 / era, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, 2 / era, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let b3_ch = Hash { a: 99, b: 88, c: 77, d: 66 };
        let (b3, b3_sig, b3_bytes) = make_block(3, 3 / era, b2.id, b2_sig, b3_ch, &cl.signers); // ki = 1

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_handle = client.import_cert_bytes(&p2.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_sched_wire(n, era, 3, 10, 10, &client, &cert_handle, &wire_suffix));

        // Negative: same b3 at slot 3 signed with ki = 0 (< 3 / 3 = 1) passes mode-free
        // validate_deployed_wire but MUST fail validate_deployed_sched_wire.
        let (b3_stale, b3_stale_sig, b3_stale_bytes) = make_block(3, 0, b2.id, b2_sig, b3_ch, &cl.signers);
        client.import_sig_bytes_for_handle(&b3_stale_sig, &b3_stale_bytes).unwrap();
        let stale_suffix = SignedChain::SCons(b3_stale, b3_stale_sig, Box::new(SignedChain::SNil));
        let wire_stale_suffix = crate::to_wire_signed_chain(&stale_suffix);
        assert!(molt_petit::validate_deployed_wire(n, 3, 10, 10, &client, &cert_handle, &wire_stale_suffix));
        assert!(!molt_petit::validate_deployed_sched_wire(n, era, 3, 10, 10, &client, &cert_handle, &wire_stale_suffix));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn keyless_verifier_rejects_tampered_serialized_sig() {
        let n = 3u64;
        let mode = Mode::K;
        let cl = make_xmss_cluster("tamper", n, mode, &[0], dummy_vd());
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            dummy_vd(),
        )
        .unwrap();

        let b = Block {
            slot: 1,
            height: 1,
            prev: None,
            id: Hash { a: 12, b: 34, c: 56, d: 78 },
            contents_hash: Hash { a: 9, b: 8, c: 7, d: 6 },
            key_index: 0,
        };
        let pr = producer_for_slot(n, b.slot);
        let key = client.key_for(pr, 0);
        let sig = cl.signers[pr as usize].sign(&cl.signers[pr as usize].sk_for(pr), &b);
        let orig_bytes = cl.signers[pr as usize].export_sig_bytes(&sig).unwrap();

        // Tamper a signature payload field element (XOR bit inside WOTS+ area)
        let mut tampered = orig_bytes.clone();
        let idx = orig_bytes.len() - 16;
        tampered[idx] ^= 0x01;

        assert!(client.import_sig_bytes_for_handle(&sig, &tampered).is_err());

        // Even if imported without checking handle, original sig handle fails lookup
        // and tampered handle fails cryptographic verification!
        if let Ok(tampered_handle) = client.import_sig_bytes(&tampered) {
            assert!(!hash_eq(&tampered_handle, &sig));
            assert!(!client.verify(&key, &b, &sig));
            assert!(!client.verify(&key, &b, &tampered_handle));
        }

        // Importing authentic bytes succeeds and verifies
        let imported = client.import_sig_bytes(&orig_bytes).unwrap();
        assert!(hash_eq(&imported, &sig));
        assert!(client.verify(&key, &b, &imported));
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    #[should_panic(expected = "FoldVerifier holds no secret keys")]
    fn keyless_verifier_sign_panics() {
        let cl = make_xmss_cluster("ver_nopanic", 3, Mode::K, &[0], dummy_vd());
        let client = FoldVerifier::new(
            3,
            Mode::K,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            dummy_vd(),
        )
        .unwrap();
        let b = Block {
            slot: 0,
            height: 0,
            prev: None,
            id: Hash { a: 1, b: 2, c: 3, d: 4 },
            contents_hash: Hash { a: 0, b: 0, c: 0, d: 0 },
            key_index: 0,
        };
        let _ = std::fs::remove_dir_all(&cl._dir);
        client.sign(&Hash { a: 0, b: 0, c: 0, d: 0 }, &b);
    }

    #[test]
    fn e2e_contents_hash_ge_prime_verifies() {
        const P: u64 = GOLDILOCKS_ORDER;
        let n = 3u64;
        let mode = Mode::K;
        let mut cl = make_xmss_cluster("ge_prime", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();

        let big_ch = Hash {
            a: P,
            b: P + 1,
            c: u64::MAX,
            d: 0xFFFF_FFFF_FFFF_0000,
        };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &big_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: big_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            fp.verifier_data().clone(),
        )
        .unwrap();

        let b1_id = client.block_id(1, 1, Some(g.id), Some(g_sig), &big_ch, 0);
        let b1 = Block { slot: 1, height: 1, prev: Some(g.id), id: b1_id, contents_hash: big_ch, key_index: 0 };
        let b1_sig = cl.signers[1].sign(&cl.signers[1].sk_for(1), &b1);
        let b1_bytes = cl.signers[1].export_sig_bytes(&b1_sig).unwrap();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let st0 = fp.genesis_state().clone();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();

        let b2_id = client.block_id(2, 2, Some(b1.id), Some(b1_sig), &big_ch, 0);
        let b2 = Block { slot: 2, height: 2, prev: Some(b1.id), id: b2_id, contents_hash: big_ch, key_index: 0 };
        let b2_sig = cl.signers[2].sign(&cl.signers[2].sk_for(2), &b2);
        let b2_bytes = cl.signers[2].export_sig_bytes(&b2_sig).unwrap();

        let cert_handle = client.import_cert_bytes(&p1.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b2_sig, &b2_bytes).unwrap();
        let suffix = SignedChain::SCons(b2, b2_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_k_wire(n, 2, 10, 10, &client, &cert_handle, &wire_suffix));

        cl.signers[0].verifier_mut();
        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn validator_restart_never_reuses_xmss_leaf() {
        let dir = temp_dir("restart_xmss");
        let state_path = dir.join("hot_0.bin");
        let p = Params::xmss("t", 2, 3);
        let cold_scheme = SigScheme::Xmss(p.clone());
        let hot_scheme = SigScheme::Xmss(p.clone());
        let cold_auth = ColdAuthority::new_xmss(
            0,
            xmss::Key::keygen(p.clone(), 555),
            hot_scheme.clone(),
            dir.join("cold_0.bin"),
        )
        .unwrap();
        let cold_pks = vec![cold_auth.public_key()];
        let hot_pk = xmss::Key::keygen(p.clone(), 666).public_key();
        let deleg = cold_auth.delegate(0, &hot_pk).unwrap();

        let b = |slot: u64| Block {
            slot,
            height: slot,
            prev: None,
            id: Hash { a: slot + 1, b: 0, c: 0, d: 0 },
            contents_hash: Hash { a: 0, b: 0, c: 0, d: 0 },
            key_index: 0,
        };

        let mut exported = Vec::new();
        {
            let v = FoldVerifier::new(1, Mode::K, cold_scheme.clone(), hot_scheme.clone(), cold_pks.clone(), dummy_vd()).unwrap();
            let mut signer = ValidatorSigner::new_xmss(0, v, &state_path).unwrap();
            signer.install_hot_key(0, SignKey::Xmss(xmss::Key::keygen(p.clone(), 666)), deleg.clone()).unwrap();
            for s in 0..3u64 {
                let h = signer.sign(&signer.sk_for(0), &b(s));
                let RawSig::Xmss(xs) = signer.get_sig(&h).unwrap().block_sig else { panic!() };
                assert_eq!(xs.leaf, s);
                exported.push((s, h, signer.export_sig_bytes(&h).unwrap()));
            }
        }
        {
            let v = FoldVerifier::new(1, Mode::K, cold_scheme.clone(), hot_scheme.clone(), cold_pks.clone(), dummy_vd()).unwrap();
            let mut signer = ValidatorSigner::new_xmss(0, v, &state_path).unwrap();
            signer.install_hot_key(0, SignKey::Xmss(xmss::Key::keygen(p.clone(), 666)), deleg).unwrap();
            for s in 3..5u64 {
                let h = signer.sign(&signer.sk_for(0), &b(s));
                let RawSig::Xmss(xs) = signer.get_sig(&h).unwrap().block_sig else { panic!() };
                assert_eq!(xs.leaf, s);
                exported.push((s, h, signer.export_sig_bytes(&h).unwrap()));
            }
        }

        let client = FoldVerifier::new(1, Mode::K, cold_scheme, hot_scheme, cold_pks, dummy_vd()).unwrap();
        let pk_h = client.key_for(0, 0);
        for (s, h, bytes) in exported {
            client.import_sig_bytes_for_handle(&h, &bytes).unwrap();
            assert!(client.verify(&pk_h, &b(s), &h));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn future_ok_boundaries() {
        assert!(molt_petit::future_ok(5, 2, 3));
        assert!(molt_petit::future_ok(5, 2, 5));
        assert!(molt_petit::future_ok(5, 2, 7));
        assert!(!molt_petit::future_ok(5, 2, 8));
        assert!(molt_petit::future_ok(0, u64::MAX, u64::MAX));
        assert!(molt_petit::future_ok(u64::MAX, 0, u64::MAX));
        assert!(!molt_petit::future_ok(0, 0, u64::MAX));
    }

    #[test]
    fn future_tip_rejected_mode_free() {
        let n = 3u64;
        let mode = Mode::Sched { era: 3 };
        let mut cl = make_xmss_cluster("future_mf", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, 0);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: 0 };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_block(1, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let (b3, b3_sig, b3_bytes) = make_block(3, b2.id, b2_sig, Hash { a: 99, b: 88, c: 77, d: 66 }, &cl.signers);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_handle = client.import_cert_bytes(&p2.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_wire(n, 3, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(molt_petit::validate_deployed_wire(n, 2, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(!molt_petit::validate_deployed_wire(n, 1, 10, 1, &client, &cert_handle, &wire_suffix));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn future_tip_rejected_k() {
        let n = 3u64;
        let mode = Mode::K;
        let cl = make_xmss_cluster("future_k", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();

        let ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            fp.verifier_data().clone(),
        )
        .unwrap();

        let b1_id = client.block_id(1, 1, Some(g.id), Some(g_sig), &ch, 0);
        let b1 = Block { slot: 1, height: 1, prev: Some(g.id), id: b1_id, contents_hash: ch, key_index: 0 };
        let b1_sig = cl.signers[1].sign(&cl.signers[1].sk_for(1), &b1);
        let b1_bytes = cl.signers[1].export_sig_bytes(&b1_sig).unwrap();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let st0 = fp.genesis_state().clone();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();

        let b2_id = client.block_id(2, 2, Some(b1.id), Some(b1_sig), &ch, 0);
        let b2 = Block { slot: 2, height: 2, prev: Some(b1.id), id: b2_id, contents_hash: ch, key_index: 0 };
        let b2_sig = cl.signers[2].sign(&cl.signers[2].sk_for(2), &b2);
        let b2_bytes = cl.signers[2].export_sig_bytes(&b2_sig).unwrap();

        let cert_handle = client.import_cert_bytes(&p1.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b2_sig, &b2_bytes).unwrap();
        let suffix = SignedChain::SCons(b2, b2_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);

        assert!(molt_petit::validate_deployed_k_wire(n, 2, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(molt_petit::validate_deployed_k_wire(n, 1, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(!molt_petit::validate_deployed_k_wire(n, 0, 10, 1, &client, &cert_handle, &wire_suffix));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn future_tip_rejected_sched() {
        let n = 3u64;
        let era = 3u64;
        let mode = Mode::Sched { era };
        let mut cl = make_xmss_cluster("future_sched", n, mode, &[0, 1], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, ki: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, ki);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: ki };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_block(1, 1 / era, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, 2 / era, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let (b3, b3_sig, b3_bytes) = make_block(3, 3 / era, b2.id, b2_sig, Hash { a: 99, b: 88, c: 77, d: 66 }, &cl.signers);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_handle = client.import_cert_bytes(&p2.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_sched_wire(n, era, 3, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(molt_petit::validate_deployed_sched_wire(n, era, 2, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(!molt_petit::validate_deployed_sched_wire(n, era, 1, 10, 1, &client, &cert_handle, &wire_suffix));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn future_tip_rejected_lock() {
        let n = 3u64;
        let mode = Mode::Lock;
        let mut cl = make_xmss_cluster("future_lock", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, 0);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: 0 };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_block(1, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let (b3, b3_sig, b3_bytes) = make_block(3, b2.id, b2_sig, Hash { a: 99, b: 88, c: 77, d: 66 }, &cl.signers);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_handle = client.import_cert_bytes(&p2.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_lock_wire(n, 3, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(molt_petit::validate_deployed_lock_wire(n, 2, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(!molt_petit::validate_deployed_lock_wire(n, 1, 10, 1, &client, &cert_handle, &wire_suffix));

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn deleg_decode_rejects_non_canonical() {
        let cl = make_xmss_cluster("deleg_canon", 1, Mode::K, &[0], dummy_vd());
        let hk = xmss::Key::keygen(Params::xmss("t", 2, 3), 999);
        let valid = cl.cold_auths[0].delegate(0, &hk.public_key()).unwrap();

        let mut bad_producer = valid.clone();
        bad_producer.producer = GOLDILOCKS_ORDER;
        assert!(DelegationCert::from_bytes(&bad_producer.to_bytes(), &cl.cold_scheme, &cl.hot_scheme).is_err());

        let mut bad_ki = valid.clone();
        bad_ki.key_index = GOLDILOCKS_ORDER;
        assert!(DelegationCert::from_bytes(&bad_ki.to_bytes(), &cl.cold_scheme, &cl.hot_scheme).is_err());

        let mut max_producer = valid.clone();
        max_producer.producer = GOLDILOCKS_ORDER - 1;
        assert!(DelegationCert::from_bytes(&max_producer.to_bytes(), &cl.cold_scheme, &cl.hot_scheme).is_ok());

        let mut max_ki = valid;
        max_ki.key_index = GOLDILOCKS_ORDER - 1;
        assert!(DelegationCert::from_bytes(&max_ki.to_bytes(), &cl.cold_scheme, &cl.hot_scheme).is_ok());

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn review_c5_sched_verifier_rejected_by_validate_deployed_lock_wire() {
        let n = 3u64;
        let era = 3u64;
        let mode = Mode::Sched { era };
        let mut cl = make_xmss_cluster("c5_sched_lock", n, mode, &[0, 1], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();
        let binding = ev_builder.sig_binding();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(binding)).unwrap();
        let cert_vd = fp.verifier_data().clone();
        for s in &mut cl.signers {
            s.verifier_mut().cert_vd = cert_vd.clone();
        }
        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();

        let make_block = |slot: u64, ki: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, ki);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: ki };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_block(1, 0, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
        let (b2, b2_sig, b2_bytes) = make_block(2, 0, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
        let (b3, b3_sig, b3_bytes) = make_block(3, 1, b2.id, b2_sig, Hash { a: 99, b: 88, c: 77, d: 66 }, &cl.signers);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &client.to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &client.to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let cert_handle = client.import_cert_bytes(&p2.to_bytes()).unwrap();
        client.import_sig_bytes_for_handle(&b3_sig, &b3_bytes).unwrap();

        let suffix = SignedChain::SCons(b3, b3_sig, Box::new(SignedChain::SNil));
        let wire_suffix = crate::to_wire_signed_chain(&suffix);
        assert!(molt_petit::validate_deployed_sched_wire(n, era, 3, 10, 1, &client, &cert_handle, &wire_suffix));
        assert!(!molt_petit::validate_deployed_lock_wire(n, 3, 10, 1, &client, &cert_handle, &wire_suffix));
        assert_eq!(client.cert_gen(&Hash { a: 99, b: 99, c: 99, d: 99 }), u64::MAX);

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn review_c8_hash_to_pk_rejects_oversized_n_fe() {
        let h = Hash { a: 1, b: 2, c: 3, d: 4 };
        assert_eq!(hash_to_pk(&h, 4).map(|v| v.len()), Some(4));
        assert!(hash_to_pk(&h, 5).is_none());
        assert!(hash_to_pk(&h, 8).is_none());
    }

    #[test]
    fn review_c8_fold_verifier_rejects_empty_committee() {
        let p = Params::tiny();
        let pk_fe = p.pk_fe();
        let scheme = SigScheme::Sphincs(p);
        assert!(FoldVerifier::new(
            1,
            Mode::K,
            scheme.clone(),
            scheme.clone(),
            vec![vec![F::ZERO; pk_fe]],
            dummy_vd(),
        )
        .is_ok());
        let err = FoldVerifier::new(0, Mode::K, scheme.clone(), scheme, vec![], dummy_vd())
            .err()
            .unwrap();
        assert!(err.to_string().contains("committee cannot be empty"), "{err}");
    }

    #[test]
    fn review_c8_delegate_and_verify_reject_non_canonical() {
        let p = Params::tiny();
        let cold_k1 = crate::sphincs::Key::keygen(p.clone(), 1);
        let cold_k1_raw = crate::sphincs::Key::keygen(p.clone(), 1);
        let cold_k2 = crate::sphincs::Key::keygen(p.clone(), 3);
        let hk = crate::sphincs::Key::keygen(p.clone(), 2);
        let cold_auth = ColdAuthority::new_sphincs(0, cold_k1, SigScheme::Sphincs(p.clone()));
        assert!(cold_auth.delegate(GOLDILOCKS_ORDER, &hk.public_key()).is_err());

        let bad_prod_auth = ColdAuthority::new_sphincs(GOLDILOCKS_ORDER, cold_k2, SigScheme::Sphincs(p));
        assert!(bad_prod_auth.delegate(0, &hk.public_key()).is_err());

        let valid = cold_auth.delegate(0, &hk.public_key()).unwrap();
        assert!(valid.verify(&cold_auth.public_key(), cold_auth.cold_scheme(), cold_auth.hot_scheme()));

        let mut bad_p = valid.clone();
        bad_p.producer = GOLDILOCKS_ORDER;
        assert!(!bad_p.verify(&cold_auth.public_key(), cold_auth.cold_scheme(), cold_auth.hot_scheme()));

        // Sign the non-canonical key_index digest genuinely so verify_native would succeed
        // without the key_index >= GOLDILOCKS_ORDER guard in DelegationCert::verify.
        let bad_k_msg = deleg_digest(0, GOLDILOCKS_ORDER, &hk.public_key());
        let bad_k = DelegationCert {
            producer: 0,
            key_index: GOLDILOCKS_ORDER,
            hot_pk: hk.public_key(),
            cold_sig: RawSig::Sphincs(cold_k1_raw.sign(&bad_k_msg)),
        };
        assert!(!bad_k.verify(&cold_auth.public_key(), cold_auth.cold_scheme(), cold_auth.hot_scheme()));
    }

    #[test]
    fn cert_handle_content_addressed_and_isolated() {
        assert_ne!(CERT_DOMAIN_TAG, crate::fold_circuit::BUNDLE_DOMAIN_TAG);
        assert_ne!(hkey(&cert_handle(&[])), hkey(&cert_handle(&[0])));
        assert_ne!(hkey(&cert_handle(&[1, 2, 3])), hkey(&cert_handle(&[1, 2, 3, 0])));
        // The exact preimage: domain tag, length (low, high), 4-byte little-endian chunks.
        let d = PoseidonHash::hash_no_pad(&[
            F::from_canonical_u64(CERT_DOMAIN_TAG),
            F::from_canonical_u64(5),
            F::ZERO,
            F::from_canonical_u64(0x0403_0201),
            F::from_canonical_u64(5),
        ])
        .elements;
        assert_eq!(hkey(&cert_handle(&[1, 2, 3, 4, 5])), hkey(&crate::poseidon_util::digest_to_hash(d)));

        let n = 1u64;
        let mode = Mode::K;
        let mut cl = make_xmss_cluster("cert_handle_inv", n, mode, &[0], dummy_vd());
        let ev_builder = FoldEvidenceBuilder::new(
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
        )
        .unwrap();

        let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
        let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
        let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
        let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
        let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

        let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
        let cert_vd = fp.verifier_data().clone();
        cl.signers[0].verifier_mut().cert_vd = cert_vd.clone();

        let make_b = |slot: u64, prev: Hash, prev_sig: Hash, ch: Hash, signer: &ValidatorSigner| -> (Block, Hash, Vec<u8>) {
            let id = signer.block_id(slot, slot, Some(prev), Some(prev_sig), &ch, 0);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: 0 };
            let sig = signer.sign(&signer.sk_for(0), &b);
            let bytes = signer.export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        let (b1, b1_sig, b1_bytes) = make_b(1, g.id, g_sig, Hash { a: 10, b: 20, c: 30, d: 40 }, &cl.signers[0]);
        let (b2, b2_sig, b2_bytes) = make_b(2, b1.id, b1_sig, Hash { a: 50, b: 60, c: 70, d: 80 }, &cl.signers[0]);

        let st0 = fp.genesis_state().clone();
        let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
        let (_, p1) = fp.step(&st0, None, &cl.signers[0].verifier().to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
        let st1 = exposed_state(n as usize, mode, &p1).unwrap();
        let b2_ev = ev_builder.block_sig_from_bytes(&b2, &b2_bytes).unwrap();
        let (_, p2) = fp.step(&st1, Some(&p1), &cl.signers[0].verifier().to_fold_block(&b2, &b2_sig), Some(&b2_ev)).unwrap();

        let p1_bytes = p1.to_bytes();
        let p2_bytes = p2.to_bytes();

        let client = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd.clone(),
        )
        .unwrap();

        // Import vs register agreement on FoldVerifier and ValidatorSigner.
        let h1_import = client.import_cert_bytes(&p1_bytes).unwrap();
        let h1_reg = client.register_cert(p1.clone());
        let h1_reg_vd = client.register_cert_with_vd(p1.clone(), &cert_vd).unwrap();
        let h1_signer_imp = cl.signers[0].import_cert_bytes(&p1_bytes).unwrap();
        let h1_signer_reg = cl.signers[0].register_cert(p1.clone());
        let h1_signer_vd = cl.signers[0].register_cert_with_vd(p1.clone(), &cert_vd).unwrap();
        let expected_h1 = cert_handle(&p1_bytes);
        for h in [h1_import, h1_reg, h1_reg_vd, h1_signer_imp, h1_signer_reg, h1_signer_vd] {
            assert!(hash_eq(&h, &expected_h1));
        }

        // Bytes that decode to the same proof but are not its canonical form are refused.
        let mut long = p1_bytes.clone();
        long.push(0);
        assert_eq!(
            ProofWithPublicInputs::<F, C, D>::from_bytes(long.clone(), &cert_vd.common).unwrap(),
            p1
        );
        for err in [
            client.import_cert_bytes(&long).err().unwrap(),
            client.import_cert_bytes_for_handle(&expected_h1, &long).err().unwrap(),
            client.import_cert_bytes_for_handle(&cert_handle(&long), &long).err().unwrap(),
        ] {
            assert!(err.to_string().contains("non-canonical"), "{err}");
        }

        // Second distinct certificate gets a distinct slot and leaves the first unchanged and usable.
        let h2 = client.import_cert_bytes(&p2_bytes).unwrap();
        assert!(!hash_eq(&h1_import, &h2), "two different certs must never share a slot");
        assert!(client.cert_verify(&h1_import));
        assert!(client.cert_verify(&h2));
        assert_eq!(client.cert_state(&h1_import).tip_slot, 1);
        assert_eq!(client.cert_state(&h2).tip_slot, 2);
        assert_eq!(client.get_cert(&h1_import), Some(p1));
        assert_eq!(client.get_cert(&h2), Some(p2.clone()));

        // Wrong expected handle is refused and stores nothing.
        let wrong_handle = Hash { a: 0xdead, b: 0xbeef, c: 0, d: 1 };
        let fresh = FoldVerifier::new(
            n,
            mode,
            cl.cold_scheme.clone(),
            cl.hot_scheme.clone(),
            cl.cold_pks.clone(),
            cert_vd,
        )
        .unwrap();
        assert!(fresh.import_cert_bytes_for_handle(&wrong_handle, &p2_bytes).is_err());
        assert!(fresh.get_cert(&wrong_handle).is_none());
        assert!(fresh.get_cert(&h2).is_none());

        // Refusing a mismatch against an already-populated slot leaves the existing cert intact.
        assert!(client.import_cert_bytes_for_handle(&h1_import, &p2_bytes).is_err());
        assert_eq!(client.cert_state(&h1_import).tip_slot, 1);

        // Matching expected handle succeeds on both FoldVerifier and ValidatorSigner.
        assert!(fresh.import_cert_bytes_for_handle(&h2, &p2_bytes).is_ok());
        assert!(fresh.cert_verify(&h2));
        assert!(cl.signers[0].import_cert_bytes_for_handle(&h2, &p2_bytes).is_ok());

        let _ = std::fs::remove_dir_all(&cl._dir);
    }

    #[test]
    fn validate_wire_and_select_wire_all_four_modes() {
        let make_wire_sfx = |b: &Block, sig: Hash| -> WireSignedChain {
            let b_copy = Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            };
            crate::to_wire_signed_chain(&SignedChain::SCons(b_copy, sig, Box::new(SignedChain::SNil)))
        };
        let make_block = |n: u64, slot: u64, ki: u64, prev: Hash, prev_sig: Hash, ch: Hash, signers: &[ValidatorSigner]| -> (Block, Hash, Vec<u8>) {
            let id = signers[0].block_id(slot, slot, Some(prev), Some(prev_sig), &ch, ki);
            let b = Block { slot, height: slot, prev: Some(prev), id, contents_hash: ch, key_index: ki };
            let pr = producer_for_slot(n, slot) as usize;
            let sig = signers[pr].sign(&signers[pr].sk_for(pr as u64), &b);
            let bytes = signers[pr].export_sig_bytes(&sig).unwrap();
            (b, sig, bytes)
        };

        // --- Modes 2 (Sched) and 0 (Plain) sharing the same Sched proof ---
        {
            let n = 3u64;
            // era != n, and slot 2 is in a different era than under era = n, so a mix-up shows.
            let era = 2u64;
            let mode = Mode::Sched { era };
            let mut cl = make_xmss_cluster("vw_sched_plain", n, mode, &[0, 1], dummy_vd());
            let ev_builder = FoldEvidenceBuilder::new(
                cl.cold_scheme.clone(),
                cl.hot_scheme.clone(),
                cl.cold_pks.clone(),
            )
            .unwrap();
            let g_ch = Hash { a: 1, b: 2, c: 3, d: 4 };
            let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
            let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
            let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
            let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

            let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
            let cert_vd = fp.verifier_data().clone();
            for s in &mut cl.signers {
                s.verifier_mut().cert_vd = cert_vd.clone();
            }

            let (b1, b1_sig, b1_bytes) = make_block(n, 1, 0, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
            let (b2_good, b2_good_sig, b2_good_bytes) = make_block(n, 2, 1, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
            let (b2_bad_sched, b2_bad_sig, b2_bad_bytes) = make_block(n, 2, 0, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);

            let st0 = fp.genesis_state().clone();
            let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
            let (_, p1) = fp.step(&st0, None, &cl.signers[0].verifier().to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
            let p1_bytes = p1.to_bytes();

            let sched_v = FoldVerifier::new(n, mode, cl.cold_scheme.clone(), cl.hot_scheme.clone(), cl.cold_pks.clone(), cert_vd.clone()).unwrap();
            let plain_v = FoldVerifier::new_plain(n, mode, cl.cold_scheme.clone(), cl.hot_scheme.clone(), cl.cold_pks.clone(), cert_vd.clone()).unwrap();
            let plain_signer = ValidatorSigner::new_xmss(
                0,
                FoldVerifier::new_plain(n, mode, cl.cold_scheme.clone(), cl.hot_scheme.clone(), cl.cold_pks.clone(), cert_vd).unwrap(),
                cl._dir.join("plain_signer.bin"),
            )
            .unwrap();

            let cert_h = sched_v.import_cert_bytes(&p1_bytes).unwrap();
            assert!(hash_eq(&cert_h, &plain_v.import_cert_bytes(&p1_bytes).unwrap()));
            assert!(hash_eq(&cert_h, &plain_signer.import_cert_bytes(&p1_bytes).unwrap()));
            assert!(hash_eq(&cert_h, &cl.signers[0].import_cert_bytes(&p1_bytes).unwrap()));

            for (sig_h, bytes) in [(b2_good_sig, &b2_good_bytes), (b2_bad_sig, &b2_bad_bytes)] {
                sched_v.import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
                plain_v.import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
                plain_signer.import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
                cl.signers[0].import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
            }

            let wire_good = make_wire_sfx(&b2_good, b2_good_sig);
            let wire_bad_sched = make_wire_sfx(&b2_bad_sched, b2_bad_sig);

            // Plain: accepts wire_good (and even wire_bad_sched); rejects future-tip chain breaking Plain's rule.
            let plain_good = plain_v.validate_wire(2, 10, 1, &cert_h, &wire_good);
            assert!(plain_good);
            assert_eq!(plain_good, molt_petit::validate_deployed_wire(n, 2, 10, 1, &plain_v, &cert_h, &wire_good));
            assert_eq!(plain_signer.validate_wire(2, 10, 1, &cert_h, &wire_good), plain_good);
            let plain_bad = plain_v.validate_wire(0, 10, 1, &cert_h, &wire_good);
            assert!(!plain_bad);
            assert_eq!(plain_bad, molt_petit::validate_deployed_wire(n, 0, 10, 1, &plain_v, &cert_h, &wire_good));
            assert_eq!(plain_signer.validate_wire(0, 10, 1, &cert_h, &wire_good), plain_bad);
            assert!(matches!(
                plain_signer.select_wire(10, 2, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_good, b2_good_sig))),
                CertifiedChain::CC(_, _)
            ));
            assert!(matches!(
                plain_v.select_wire(10, 2, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_good, b2_good_sig))),
                CertifiedChain::CC(_, _)
            ));
            let sel_plain_bad = plain_v.select_wire(10, 0, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_good, b2_good_sig)));
            assert!(matches!(sel_plain_bad, CertifiedChain::Invalid));

            // Sched: accepts wire_good, rejects wire_bad_sched (which Plain accepted!).
            assert!(plain_v.validate_wire(2, 10, 1, &cert_h, &wire_bad_sched), "bad_sched must break ONLY Sched's rule");
            let sched_good = sched_v.validate_wire(2, 10, 1, &cert_h, &wire_good);
            assert!(sched_good);
            assert_eq!(sched_good, molt_petit::validate_deployed_sched_wire(n, era, 2, 10, 1, &sched_v, &cert_h, &wire_good));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_good), sched_good);

            let sched_bad = sched_v.validate_wire(2, 10, 1, &cert_h, &wire_bad_sched);
            assert!(!sched_bad);
            assert_eq!(sched_bad, molt_petit::validate_deployed_sched_wire(n, era, 2, 10, 1, &sched_v, &cert_h, &wire_bad_sched));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_bad_sched), sched_bad);

            let sel_sched_bad = sched_v.select_wire(10, 2, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_bad_sched, b2_bad_sig)));
            let sel_sched_direct = molt_petit::select_deployed_wire(n, 10, 2, &SelectMode::Sched(era), &sched_v, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_bad_sched, b2_bad_sig)));
            assert!(matches!(sel_sched_bad, CertifiedChain::Invalid));
            assert!(matches!(sel_sched_direct, CertifiedChain::Invalid));

            let _ = std::fs::remove_dir_all(&cl._dir);
        }

        // --- Mode 1 (KeyMono) ---
        {
            let n = 1u64;
            let mode = Mode::K;
            let mut cl = make_xmss_cluster("vw_k", n, mode, &[0, 1], dummy_vd());
            let ev_builder = FoldEvidenceBuilder::new(
                cl.cold_scheme.clone(),
                cl.hot_scheme.clone(),
                cl.cold_pks.clone(),
            )
            .unwrap();
            let g_ch = Hash { a: 2, b: 3, c: 4, d: 5 };
            let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
            let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
            let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
            let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

            let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
            let cert_vd = fp.verifier_data().clone();
            cl.signers[0].verifier_mut().cert_vd = cert_vd.clone();

            // b1 raises producer 0's floor to 1.
            let (b1, b1_sig, b1_bytes) = make_block(n, 1, 1, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
            let (b2_good, b2_good_sig, b2_good_bytes) = make_block(n, 2, 1, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
            let (b2_bad_k, b2_bad_sig, b2_bad_bytes) = make_block(n, 2, 0, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);

            let st0 = fp.genesis_state().clone();
            let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
            let (_, p1) = fp.step(&st0, None, &cl.signers[0].verifier().to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
            let p1_bytes = p1.to_bytes();

            let k_v = FoldVerifier::new(n, mode, cl.cold_scheme.clone(), cl.hot_scheme.clone(), cl.cold_pks.clone(), cert_vd).unwrap();
            let cert_h = k_v.import_cert_bytes(&p1_bytes).unwrap();
            cl.signers[0].import_cert_bytes(&p1_bytes).unwrap();

            for (sig_h, bytes) in [(b2_good_sig, &b2_good_bytes), (b2_bad_sig, &b2_bad_bytes)] {
                k_v.import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
                cl.signers[0].import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
            }

            let wire_good = make_wire_sfx(&b2_good, b2_good_sig);
            let wire_bad_k = make_wire_sfx(&b2_bad_k, b2_bad_sig);

            assert!(molt_petit::validate_deployed_wire(n, 2, 10, 1, &k_v, &cert_h, &wire_bad_k), "bad_k must break ONLY KeyMono's rule");
            let k_good = k_v.validate_wire(2, 10, 1, &cert_h, &wire_good);
            assert!(k_good);
            assert_eq!(k_good, molt_petit::validate_deployed_k_wire(n, 2, 10, 1, &k_v, &cert_h, &wire_good));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_good), k_good);

            let k_bad = k_v.validate_wire(2, 10, 1, &cert_h, &wire_bad_k);
            assert!(!k_bad);
            assert_eq!(k_bad, molt_petit::validate_deployed_k_wire(n, 2, 10, 1, &k_v, &cert_h, &wire_bad_k));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_bad_k), k_bad);

            let sel_k_bad = k_v.select_wire(10, 2, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_bad_k, b2_bad_sig)));
            assert!(matches!(sel_k_bad, CertifiedChain::Invalid));

            let _ = std::fs::remove_dir_all(&cl._dir);
        }

        // --- Mode 3 (Lock) ---
        {
            let n = 3u64;
            let mode = Mode::Lock;
            let mut cl = make_xmss_cluster("vw_lock", n, mode, &[0, 1], dummy_vd());
            let ev_builder = FoldEvidenceBuilder::new(
                cl.cold_scheme.clone(),
                cl.hot_scheme.clone(),
                cl.cold_pks.clone(),
            )
            .unwrap();
            let g_ch = Hash { a: 3, b: 4, c: 5, d: 6 };
            let g_id = cl.signers[0].block_id(0, 0, None, None, &g_ch, 0);
            let g = Block { slot: 0, height: 0, prev: None, id: g_id, contents_hash: g_ch, key_index: 0 };
            let g_sig = cl.signers[0].sign(&cl.signers[0].sk_for(0), &g);
            let g_fold = cl.signers[0].verifier().to_fold_block(&g, &g_sig);

            let mut fp = FoldProver::new(n as usize, mode, &g_fold, BITS, Some(ev_builder.sig_binding())).unwrap();
            let cert_vd = fp.verifier_data().clone();
            for s in &mut cl.signers {
                s.verifier_mut().cert_vd = cert_vd.clone();
            }

            // p1 at slot 1 (grid window 1/3 = 0, generation g = 0).
            let (b1, b1_sig, b1_bytes) = make_block(n, 1, 0, g_id, g_sig, Hash { a: 11, b: 22, c: 33, d: 44 }, &cl.signers);
            // b2 at slot 2 is in the SAME grid window (2/3 = 0 == 1/3): ki = 0 is valid, ki = 1 mixes generation.
            let (b2_good, b2_good_sig, b2_good_bytes) = make_block(n, 2, 0, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);
            let (b2_bad_lock, b2_bad_sig, b2_bad_bytes) = make_block(n, 2, 1, b1.id, b1_sig, Hash { a: 55, b: 66, c: 77, d: 88 }, &cl.signers);

            let st0 = fp.genesis_state().clone();
            let b1_ev = ev_builder.block_sig_from_bytes(&b1, &b1_bytes).unwrap();
            let (_, p1) = fp.step(&st0, None, &cl.signers[0].verifier().to_fold_block(&b1, &b1_sig), Some(&b1_ev)).unwrap();
            let p1_bytes = p1.to_bytes();

            let lock_v = FoldVerifier::new(n, mode, cl.cold_scheme.clone(), cl.hot_scheme.clone(), cl.cold_pks.clone(), cert_vd).unwrap();
            let cert_h = lock_v.import_cert_bytes(&p1_bytes).unwrap();
            cl.signers[0].import_cert_bytes(&p1_bytes).unwrap();

            for (sig_h, bytes) in [(b2_good_sig, &b2_good_bytes), (b2_bad_sig, &b2_bad_bytes)] {
                lock_v.import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
                cl.signers[0].import_sig_bytes_for_handle(&sig_h, bytes).unwrap();
            }

            let wire_good = make_wire_sfx(&b2_good, b2_good_sig);
            let wire_bad_lock = make_wire_sfx(&b2_bad_lock, b2_bad_sig);

            assert!(molt_petit::validate_deployed_wire(n, 2, 10, 1, &lock_v, &cert_h, &wire_bad_lock), "bad_lock must break ONLY Lock's rule");
            let lock_good = lock_v.validate_wire(2, 10, 1, &cert_h, &wire_good);
            assert!(lock_good);
            assert_eq!(lock_good, molt_petit::validate_deployed_lock_wire(n, 2, 10, 1, &lock_v, &cert_h, &wire_good));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_good), lock_good);

            let lock_bad = lock_v.validate_wire(2, 10, 1, &cert_h, &wire_bad_lock);
            assert!(!lock_bad);
            assert_eq!(lock_bad, molt_petit::validate_deployed_lock_wire(n, 2, 10, 1, &lock_v, &cert_h, &wire_bad_lock));
            assert_eq!(cl.signers[0].validate_wire(2, 10, 1, &cert_h, &wire_bad_lock), lock_bad);

            let sel_lock_bad = lock_v.select_wire(10, 2, CertifiedChain::Invalid, WireCertifiedChain::WCC(cert_h, make_wire_sfx(&b2_bad_lock, b2_bad_sig)));
            assert!(matches!(sel_lock_bad, CertifiedChain::Invalid));

            let _ = std::fs::remove_dir_all(&cl._dir);
        }
    }
}
