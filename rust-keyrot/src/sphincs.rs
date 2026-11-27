//! Production-shaped SPHINCS+ over Poseidon, parameterised by the NIST sets and
//! the security level (node width `n_fe` field elements: 2 = 128-bit, 4 = 256-bit).
//!
//! Real composite construction: WOTS+ chains, FORS few-time trees, and a
//! `d`-layer hypertree of XMSS subtrees generated **on the fly** while signing
//! (so keygen builds only the top subtree, never all `2^h` leaves). Signing is
//! parallelised with rayon.
//!
//! Security structure follows FIPS 205 "simple" over Poseidon:
//! - Public key is `(pk_seed, pk_root)` (`pk_fe = 2 * n_fe` field elements).
//! - Every tweakable hash `F`, `H`, `T_l`, and `PRF` binds `(pk_seed, ADRS)`,
//!   where `ADRS` is canonically packed into 2 Goldilocks elements (`< 2^58` and
//!   `< 2^62`).
//! - Message hashing `H_msg(R, pk_seed, pk_root, digest)` uses per-signature
//!   randomizer `R` (`n_fe` elements) derived via `PRF_msg(sk_prf, opt_rand, digest)`.
//! - Note: Underlying hash is Poseidon over Goldilocks (not SHA-256/SHAKE-256).

use plonky2::field::types::{Field, PrimeField64};
use plonky2::hash::hash_types::HashOutTarget;
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use plonky2::plonk::config::Hasher;
use plonky2::plonk::proof::ProofWithPublicInputs;
use rayon::prelude::*;

use crate::types::{C, D, F};

/// A node: `n_fe` Goldilocks elements (`n_fe*64`-bit hash output).
pub type Dig = Vec<F>;

pub(crate) const ADRS_WOTS_HASH: u64 = 0;
pub(crate) const ADRS_WOTS_PK: u64 = 1;
pub(crate) const ADRS_TREE: u64 = 2;
pub(crate) const ADRS_FORS_TREE: u64 = 3;
pub(crate) const ADRS_FORS_ROOTS: u64 = 4;
pub(crate) const ADRS_WOTS_PRF: u64 = 5;
pub(crate) const ADRS_FORS_PRF: u64 = 6;

const TAG_H_MSG: u64 = 0x5350_4849_4E43_5301;
const TAG_PRF_MSG: u64 = 0x5350_4849_4E43_5302;
const TAG_PRF: u64 = 0x5350_4849_4E43_5303;
pub(crate) const TAG_KEYGEN_SK_SEED: u64 = 0x1111;
pub(crate) const TAG_KEYGEN_SK_PRF: u64 = 0x2222;
pub(crate) const TAG_KEYGEN_PK_SEED: u64 = 0x3333;
pub(crate) const TAG_XMSS_H_MSG: u64 = 0x584D_5353_0000_0001;
pub(crate) const TAG_XMSS_PRF_MSG: u64 = 0x584D_5353_0000_0002;

#[derive(Clone)]
pub struct Params {
    pub name: &'static str,
    pub n_fe: usize, // field elements per hash output (2=128-bit, 4=256-bit)
    pub w: usize,
    pub len1: usize,
    pub len2: usize,
    pub len: usize,
    pub k: usize,
    pub a: usize,
    pub d: usize,
    pub sub_h: usize,
}

impl Params {
    fn make(name: &'static str, n_fe: usize, k: usize, a: usize, d: usize, sub_h: usize) -> Self {
        let w = 16;
        let len1 = 16 * n_fe; // base-16 digits of the n_fe-element WOTS message
        let len2 = 3; // checksum digits (len1*(w-1) < 16^3 for our sizes)
        Self { name, n_fe, w, len1, len2, len: len1 + len2, k, a, d, sub_h }
    }
    /// NIST SLH-DSA-128s.
    pub fn s128s() -> Self { Self::make("128s", 2, 14, 12, 7, 9) }
    /// NIST SLH-DSA-128f.
    pub fn s128f() -> Self { Self::make("128f", 2, 33, 6, 22, 3) }
    /// NIST SLH-DSA-256s.
    pub fn s256s() -> Self { Self::make("256s", 4, 22, 14, 8, 8) }
    /// NIST SLH-DSA-256f.
    pub fn s256f() -> Self { Self::make("256f", 4, 35, 9, 17, 4) }
    /// Tiny set for fast unit tests.
    pub fn tiny() -> Self { Self::make("tiny", 2, 3, 3, 2, 2) }

    /// Parameters for a standalone **XMSS** (single Merkle tree of WOTS+ leaves,
    /// no FORS, one hypertree layer of height `h`). Reuses the same WOTS+ /
    /// Merkle machinery; `k = a = 0`, `d = 1`, `sub_h = h`. Used by `crate::xmss`.
    pub fn xmss(name: &'static str, n_fe: usize, h: usize) -> Self {
        Self::make(name, n_fe, 0, 0, 1, h)
    }

    pub fn h(&self) -> usize { self.d * self.sub_h }
    /// Public key length in field elements: `(pk_seed, pk_root)`.
    pub fn pk_fe(&self) -> usize { 2 * self.n_fe }
    /// Number of FORS message-digest elements needed for k*a bits.
    fn md_fe(&self) -> usize { (self.k * self.a + 63) / 64 }
}

// ---------- hashing & canonical ADRS (host) ----------
pub(crate) fn hf(xs: &[F], n_fe: usize) -> Dig {
    PoseidonHash::hash_no_pad(xs).elements[..n_fe].to_vec()
}

pub(crate) fn domain_seed(seed_u64: u64, tag: u64, n_fe: usize) -> Dig {
    hf(&[F::from_canonical_u64(tag), F::from_canonical_u64(seed_u64)], n_fe)
}

#[inline]
pub(crate) fn pack_adrs(
    adrs_type: u64,
    layer: u64,
    tree: u64,
    keypair: u64,
    chain_or_height: u64,
    hash_or_index: u64,
) -> [F; 2] {
    debug_assert!(adrs_type < 8);
    debug_assert!(layer < 32);
    debug_assert!(chain_or_height < 128);
    debug_assert!(keypair < (1u64 << 20));
    debug_assert!(hash_or_index < (1u64 << 21));
    let adrs0 = F::from_canonical_u64(tree & ((1u64 << 58) - 1));
    let adrs1 = F::from_canonical_u64(
        adrs_type
            | (layer << 3)
            | (chain_or_height << 8)
            | (keypair << 15)
            | (hash_or_index << 35)
            | ((tree >> 58) << 56),
    );
    [adrs0, adrs1]
}

fn f1(pk_seed: &[F], adrs: [F; 2], x: &[F], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + x.len());
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    v.extend_from_slice(x);
    hf(&v, n_fe)
}

fn node(pk_seed: &[F], adrs: [F; 2], a: &[F], b: &[F], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + a.len() + b.len());
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    hf(&v, n_fe)
}

fn thash(pk_seed: &[F], adrs: [F; 2], xs: &[Dig], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + xs.len() * n_fe);
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    for x in xs {
        v.extend_from_slice(x);
    }
    hf(&v, n_fe)
}

fn prf(sk_seed: &[F], pk_seed: &[F], adrs: [F; 2], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(1 + pk_seed.len() + 2 + sk_seed.len());
    v.push(F::from_canonical_u64(TAG_PRF));
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    v.extend_from_slice(sk_seed);
    hf(&v, n_fe)
}

fn prf_msg(sk_prf: &[F], opt_rand: &[F], digest: &[F; 4], n_fe: usize) -> Dig {
    let mut v = Vec::with_capacity(1 + sk_prf.len() + opt_rand.len() + 4);
    v.push(F::from_canonical_u64(TAG_PRF_MSG));
    v.extend_from_slice(sk_prf);
    v.extend_from_slice(opt_rand);
    v.extend_from_slice(digest);
    hf(&v, n_fe)
}

fn h_msg(r: &[F], pk_seed: &[F], pk_root: &[F], digest: &[F; 4], count: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(count + 4);
    let mut chunk = 0u64;
    while out.len() < count {
        let mut inp = Vec::with_capacity(2 + r.len() + pk_seed.len() + pk_root.len() + 4);
        inp.push(F::from_canonical_u64(TAG_H_MSG));
        inp.extend_from_slice(r);
        inp.extend_from_slice(pk_seed);
        inp.extend_from_slice(pk_root);
        inp.extend_from_slice(digest);
        inp.push(F::from_canonical_u64(chunk));
        out.extend_from_slice(&PoseidonHash::hash_no_pad(&inp).elements);
        chunk += 1;
    }
    out.truncate(count);
    out
}

fn h_msg_indices(
    r: &[F],
    pk_seed: &[F],
    pk_root: &[F],
    digest: &[F; 4],
    p: &Params,
) -> (Vec<usize>, u128) {
    let md_fe = p.md_fe();
    let out = h_msg(r, pk_seed, pk_root, digest, md_fe + 2);
    let md = &out[..md_fe];
    let bit = |b: usize| (md[b / 64].to_canonical_u64() >> (b % 64)) & 1;
    let fors_idx = (0..p.k)
        .map(|t| (0..p.a).fold(0usize, |acc, j| acc | ((bit(t * p.a + j) as usize) << j)))
        .collect();
    let v = (out[md_fe].to_canonical_u64() as u128)
        | ((out[md_fe + 1].to_canonical_u64() as u128) << 64);
    let idx = if p.h() == 128 { v } else { v & ((1u128 << p.h()) - 1) };
    (fors_idx, idx)
}

fn chain(
    pk_seed: &[F],
    layer: u64,
    tree: u64,
    leaf: u64,
    chain_idx: u64,
    start_step: usize,
    steps: usize,
    mut x: Dig,
    n_fe: usize,
) -> Dig {
    for s in start_step..(start_step + steps) {
        let adrs = pack_adrs(ADRS_WOTS_HASH, layer, tree, leaf, chain_idx, s as u64);
        x = f1(pk_seed, adrs, &x, n_fe);
    }
    x
}

// ---------- WOTS+ ----------
fn wots_digits(msg: &[F], p: &Params) -> Vec<usize> {
    let mut d = Vec::with_capacity(p.len);
    for limb in msg {
        let v = limb.to_canonical_u64();
        for nib in 0..16 {
            d.push(((v >> (4 * nib)) & 0xF) as usize);
        }
    }
    let csum: usize = d.iter().map(|&x| (p.w - 1) - x).sum();
    for nib in 0..p.len2 {
        d.push((csum >> (4 * nib)) & 0xF);
    }
    d
}

fn wots_sk(sk_seed: &[F], pk_seed: &[F], layer: u64, tree: u64, leaf: u64, i: u64, n_fe: usize) -> Dig {
    let adrs = pack_adrs(ADRS_WOTS_PRF, layer, tree, leaf, i, 0);
    prf(sk_seed, pk_seed, adrs, n_fe)
}

fn wots_pk(sk_seed: &[F], pk_seed: &[F], layer: u64, tree: u64, leaf: u64, p: &Params) -> Dig {
    let tops: Vec<Dig> = (0..p.len as u64)
        .map(|i| {
            let sk = wots_sk(sk_seed, pk_seed, layer, tree, leaf, i, p.n_fe);
            chain(pk_seed, layer, tree, leaf, i, 0, p.w - 1, sk, p.n_fe)
        })
        .collect();
    thash(pk_seed, pack_adrs(ADRS_WOTS_PK, layer, tree, leaf, 0, 0), &tops, p.n_fe)
}

pub(crate) fn wots_sign(
    sk_seed: &[F],
    pk_seed: &[F],
    layer: u64,
    tree: u64,
    leaf: u64,
    msg: &[F],
    p: &Params,
) -> Vec<Dig> {
    let digits = wots_digits(msg, p);
    (0..p.len as u64)
        .map(|i| {
            let sk = wots_sk(sk_seed, pk_seed, layer, tree, leaf, i, p.n_fe);
            chain(pk_seed, layer, tree, leaf, i, 0, digits[i as usize], sk, p.n_fe)
        })
        .collect()
}

pub(crate) fn wots_pk_from_sig(
    pk_seed: &[F],
    layer: u64,
    tree: u64,
    leaf: u64,
    sig: &[Dig],
    msg: &[F],
    p: &Params,
) -> Dig {
    let digits = wots_digits(msg, p);
    let tops: Vec<Dig> = (0..p.len)
        .map(|i| {
            chain(
                pk_seed,
                layer,
                tree,
                leaf,
                i as u64,
                digits[i],
                (p.w - 1) - digits[i],
                sig[i].clone(),
                p.n_fe,
            )
        })
        .collect();
    thash(pk_seed, pack_adrs(ADRS_WOTS_PK, layer, tree, leaf, 0, 0), &tops, p.n_fe)
}

// ---------- Merkle ----------
fn build_tree(
    leaves: Vec<Dig>,
    pk_seed: &[F],
    adrs_type: u64,
    layer: u64,
    tree: u64,
    keypair: u64,
    fors_offset: Option<(usize, usize)>,
    n_fe: usize,
) -> Vec<Vec<Dig>> {
    let mut layers = vec![leaves];
    let mut lvl = 0usize;
    while layers.last().unwrap().len() > 1 {
        let prev = layers.last().unwrap();
        let next: Vec<Dig> = prev
            .chunks(2)
            .enumerate()
            .map(|(pos, c)| {
                let idx_val = match fors_offset {
                    Some((t, a)) => ((t as u64) << (a - (lvl + 1))) + pos as u64,
                    None => pos as u64,
                };
                let adrs = pack_adrs(adrs_type, layer, tree, keypair, (lvl + 1) as u64, idx_val);
                node(pk_seed, adrs, &c[0], &c[1], n_fe)
            })
            .collect();
        layers.push(next);
        lvl += 1;
    }
    layers
}

pub(crate) fn auth_path(layers: &[Vec<Dig>], mut idx: usize) -> Vec<Dig> {
    let mut path = Vec::with_capacity(layers.len() - 1);
    for level in &layers[..layers.len() - 1] {
        path.push(level[idx ^ 1].clone());
        idx >>= 1;
    }
    path
}

pub(crate) fn merkle_climb(
    pk_seed: &[F],
    adrs_type: u64,
    layer: u64,
    tree: u64,
    keypair: u64,
    fors_offset: Option<(usize, usize)>,
    mut cur: Dig,
    auth: &[Dig],
    mut idx: usize,
    n_fe: usize,
) -> Dig {
    for (lvl, sib) in auth.iter().enumerate() {
        let parent_idx = (idx >> 1) as u64;
        let idx_val = match fors_offset {
            Some((t, a)) => ((t as u64) << (a - (lvl + 1))) + parent_idx,
            None => parent_idx,
        };
        let adrs = pack_adrs(adrs_type, layer, tree, keypair, (lvl + 1) as u64, idx_val);
        cur = if idx & 1 == 0 {
            node(pk_seed, adrs, &cur, sib, n_fe)
        } else {
            node(pk_seed, adrs, sib, &cur, n_fe)
        };
        idx >>= 1;
    }
    cur
}

/// Build a hypertree subtree on the fly (leaf WOTS keys in parallel).
pub(crate) fn build_subtree(
    sk_seed: &[F],
    pk_seed: &[F],
    layer: u64,
    tree: u64,
    p: &Params,
) -> Vec<Vec<Dig>> {
    let leaves: Vec<Dig> = (0..(1u64 << p.sub_h))
        .into_par_iter()
        .map(|leaf| wots_pk(sk_seed, pk_seed, layer, tree, leaf, p))
        .collect();
    build_tree(leaves, pk_seed, ADRS_TREE, layer, tree, 0, None, p.n_fe)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub r: Dig,
    pub fors_sk: Vec<Dig>,
    pub fors_auth: Vec<Vec<Dig>>,
    pub wots_sig: Vec<Vec<Dig>>,
    pub hyper_auth: Vec<Vec<Dig>>,
}

pub struct Key {
    sk_seed: Dig,
    sk_prf: Dig,
    pk_seed: Dig,
    pk_root: Dig,
    pub p: Params,
}

impl Key {
    pub fn keygen(p: Params, seed_u64: u64) -> Self {
        let sk_seed = domain_seed(seed_u64, TAG_KEYGEN_SK_SEED, p.n_fe);
        let sk_prf = domain_seed(seed_u64, TAG_KEYGEN_SK_PRF, p.n_fe);
        let pk_seed = domain_seed(seed_u64, TAG_KEYGEN_PK_SEED, p.n_fe);
        let top = build_subtree(&sk_seed, &pk_seed, (p.d - 1) as u64, 0, &p);
        let pk_root = top.last().unwrap()[0].clone();
        Self { sk_seed, sk_prf, pk_seed, pk_root, p }
    }

    pub fn public_key(&self) -> Dig {
        let mut pk = Vec::with_capacity(self.p.pk_fe());
        pk.extend_from_slice(&self.pk_seed);
        pk.extend_from_slice(&self.pk_root);
        pk
    }

    pub fn sign(&self, digest: &[F; 4]) -> Sig {
        self.sign_randomized(digest, &self.pk_seed)
    }

    pub fn sign_randomized(&self, digest: &[F; 4], opt_rand: &[F]) -> Sig {
        let p = &self.p;
        let r = prf_msg(&self.sk_prf, opt_rand, digest, p.n_fe);
        let (fors_idx, idx) = h_msg_indices(&r, &self.pk_seed, &self.pk_root, digest, p);
        let fors_leaf = (idx & ((1u128 << p.sub_h) - 1)) as u64;
        let fors_tree = (idx >> p.sub_h) as u64;

        // FORS keypair `(fors_tree, fors_leaf)`: build each tree's leaves in parallel.
        let fors: Vec<(Dig, Vec<Dig>, Dig)> = (0..p.k)
            .into_par_iter()
            .map(|t| {
                let leaves: Vec<Dig> = (0..(1u64 << p.a))
                    .into_par_iter()
                    .map(|l| {
                        let idx_val = ((t as u64) << p.a) + l;
                        let sk_adrs = pack_adrs(ADRS_FORS_PRF, 0, fors_tree, fors_leaf, 0, idx_val);
                        let sk = prf(&self.sk_seed, &self.pk_seed, sk_adrs, p.n_fe);
                        let leaf_adrs = pack_adrs(ADRS_FORS_TREE, 0, fors_tree, fors_leaf, 0, idx_val);
                        f1(&self.pk_seed, leaf_adrs, &sk, p.n_fe)
                    })
                    .collect();
                let layers = build_tree(
                    leaves,
                    &self.pk_seed,
                    ADRS_FORS_TREE,
                    0,
                    fors_tree,
                    fors_leaf,
                    Some((t, p.a)),
                    p.n_fe,
                );
                let root = layers.last().unwrap()[0].clone();
                let auth = auth_path(&layers, fors_idx[t]);
                let sk_adrs = pack_adrs(
                    ADRS_FORS_PRF,
                    0,
                    fors_tree,
                    fors_leaf,
                    0,
                    ((t as u64) << p.a) + fors_idx[t] as u64,
                );
                let sk = prf(&self.sk_seed, &self.pk_seed, sk_adrs, p.n_fe);
                (sk, auth, root)
            })
            .collect();
        let fors_sk: Vec<Dig> = fors.iter().map(|x| x.0.clone()).collect();
        let fors_auth: Vec<Vec<Dig>> = fors.iter().map(|x| x.1.clone()).collect();
        let roots: Vec<Dig> = fors.iter().map(|x| x.2.clone()).collect();
        let fors_pk = thash(
            &self.pk_seed,
            pack_adrs(ADRS_FORS_ROOTS, 0, fors_tree, fors_leaf, 0, 0),
            &roots,
            p.n_fe,
        );

        // Hypertree: build all subtrees (parallel leaves), get roots + auth paths.
        let mask = (1u128 << p.sub_h) - 1;
        let subtrees: Vec<(Vec<Vec<Dig>>, u64, u64)> = (0..p.d)
            .map(|j| {
                let leaf = ((idx >> (j * p.sub_h)) & mask) as u64;
                let tree = (idx >> ((j + 1) * p.sub_h)) as u64;
                let layers = build_subtree(&self.sk_seed, &self.pk_seed, j as u64, tree, p);
                (layers, leaf, tree)
            })
            .collect();

        // Value WOTS-signed at each layer: fors_pk, then each subtree root.
        let mut cur_vals = Vec::with_capacity(p.d);
        let mut cur = fors_pk;
        for (layers, _, _) in &subtrees {
            cur_vals.push(cur.clone());
            cur = layers.last().unwrap()[0].clone();
        }

        let wots_sig: Vec<Vec<Dig>> = (0..p.d)
            .into_par_iter()
            .map(|j| {
                let (_, leaf, tree) = &subtrees[j];
                wots_sign(&self.sk_seed, &self.pk_seed, j as u64, *tree, *leaf, &cur_vals[j], p)
            })
            .collect();
        let hyper_auth: Vec<Vec<Dig>> = (0..p.d)
            .map(|j| auth_path(&subtrees[j].0, subtrees[j].1 as usize))
            .collect();

        Sig { r, fors_sk, fors_auth, wots_sig, hyper_auth }
    }
}

/// Native verification (mirrors the in-circuit logic).
pub fn verify(pk: &[F], digest: &[F; 4], sig: &Sig, p: &Params) -> bool {
    if pk.len() != p.pk_fe()
        || sig.r.len() != p.n_fe
        || sig.fors_sk.len() != p.k
        || sig.fors_auth.len() != p.k
        || sig.wots_sig.len() != p.d
        || sig.hyper_auth.len() != p.d
    {
        return false;
    }
    if sig.fors_sk.iter().any(|x| x.len() != p.n_fe)
        || sig.fors_auth.iter().any(|tree| tree.len() != p.a || tree.iter().any(|n| n.len() != p.n_fe))
        || sig.wots_sig.iter().any(|layer| layer.len() != p.len || layer.iter().any(|n| n.len() != p.n_fe))
        || sig.hyper_auth.iter().any(|layer| layer.len() != p.sub_h || layer.iter().any(|n| n.len() != p.n_fe))
    {
        return false;
    }

    let (pk_seed, pk_root) = pk.split_at(p.n_fe);
    let (fors_idx, idx) = h_msg_indices(&sig.r, pk_seed, pk_root, digest, p);
    let fors_leaf = (idx & ((1u128 << p.sub_h) - 1)) as u64;
    let fors_tree = (idx >> p.sub_h) as u64;

    let roots: Vec<Dig> = (0..p.k)
        .map(|t| {
            let leaf_adrs = pack_adrs(
                ADRS_FORS_TREE,
                0,
                fors_tree,
                fors_leaf,
                0,
                ((t as u64) << p.a) + fors_idx[t] as u64,
            );
            let leaf = f1(pk_seed, leaf_adrs, &sig.fors_sk[t], p.n_fe);
            merkle_climb(
                pk_seed,
                ADRS_FORS_TREE,
                0,
                fors_tree,
                fors_leaf,
                Some((t, p.a)),
                leaf,
                &sig.fors_auth[t],
                fors_idx[t],
                p.n_fe,
            )
        })
        .collect();
    let mut cur = thash(
        pk_seed,
        pack_adrs(ADRS_FORS_ROOTS, 0, fors_tree, fors_leaf, 0, 0),
        &roots,
        p.n_fe,
    );

    let mask = (1u128 << p.sub_h) - 1;
    for j in 0..p.d {
        let leaf = ((idx >> (j * p.sub_h)) & mask) as u64;
        let tree = (idx >> ((j + 1) * p.sub_h)) as u64;
        let wpk = wots_pk_from_sig(pk_seed, j as u64, tree, leaf, &sig.wots_sig[j], &cur, p);
        cur = merkle_climb(
            pk_seed,
            ADRS_TREE,
            j as u64,
            tree,
            0,
            None,
            wpk,
            &sig.hyper_auth[j],
            leaf as usize,
            p.n_fe,
        );
    }
    cur == pk_root
}

// ===================== In-circuit verification =====================

pub struct SigTargets {
    pub r: Vec<Target>,
    pub fors_sk: Vec<Vec<Target>>,
    pub fors_auth: Vec<Vec<Vec<Target>>>,
    pub wots_sig: Vec<Vec<Vec<Target>>>,
    pub hyper_auth: Vec<Vec<Vec<Target>>>,
}

pub(crate) fn add_dig(builder: &mut CircuitBuilder<F, D>, n: usize) -> Vec<Target> {
    builder.add_virtual_targets(n)
}

pub fn add_signature_targets(builder: &mut CircuitBuilder<F, D>, p: &Params) -> SigTargets {
    let n = p.n_fe;
    SigTargets {
        r: add_dig(builder, n),
        fors_sk: (0..p.k).map(|_| add_dig(builder, n)).collect(),
        fors_auth: (0..p.k).map(|_| (0..p.a).map(|_| add_dig(builder, n)).collect()).collect(),
        wots_sig: (0..p.d).map(|_| (0..p.len).map(|_| add_dig(builder, n)).collect()).collect(),
        hyper_auth: (0..p.d).map(|_| (0..p.sub_h).map(|_| add_dig(builder, n)).collect()).collect(),
    }
}

pub(crate) fn chf(builder: &mut CircuitBuilder<F, D>, xs: Vec<Target>, n: usize) -> Vec<Target> {
    builder.hash_n_to_hash_no_pad::<PoseidonHash>(xs).elements[..n].to_vec()
}

pub(crate) fn le_bits_to_target(builder: &mut CircuitBuilder<F, D>, bits: &[BoolTarget]) -> Target {
    if bits.is_empty() {
        return builder.zero();
    }
    debug_assert!(bits.len() <= 58);
    let mut acc = builder.zero();
    for (j, b) in bits.iter().enumerate() {
        acc = builder.mul_const_add(F::from_canonical_u64(1u64 << j), b.target, acc);
    }
    acc
}

fn split_tree_bits(builder: &mut CircuitBuilder<F, D>, tree_bits: &[BoolTarget]) -> (Target, Target) {
    let lo_len = tree_bits.len().min(58);
    let tree_lo = le_bits_to_target(builder, &tree_bits[..lo_len]);
    let tree_hi = if tree_bits.len() > 58 {
        le_bits_to_target(builder, &tree_bits[58..])
    } else {
        builder.zero()
    };
    (tree_lo, tree_hi)
}

#[inline]
fn pack_kp_tree_hi(builder: &mut CircuitBuilder<F, D>, keypair: Target, tree_hi: Target) -> Target {
    let kp_term = builder.mul_const(F::from_canonical_u64(1u64 << 15), keypair);
    let hi_term = builder.mul_const(F::from_canonical_u64(1u64 << 56), tree_hi);
    builder.add(kp_term, hi_term)
}

fn cf1(
    builder: &mut CircuitBuilder<F, D>,
    pk_seed: &[Target],
    adrs: [Target; 2],
    x: &[Target],
    n: usize,
) -> Vec<Target> {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + x.len());
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    v.extend_from_slice(x);
    chf(builder, v, n)
}

fn cnode(
    builder: &mut CircuitBuilder<F, D>,
    pk_seed: &[Target],
    adrs: [Target; 2],
    a: &[Target],
    b: &[Target],
    n: usize,
) -> Vec<Target> {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + a.len() + b.len());
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    chf(builder, v, n)
}

fn cthash(
    builder: &mut CircuitBuilder<F, D>,
    pk_seed: &[Target],
    adrs: [Target; 2],
    xs: &[Vec<Target>],
    n: usize,
) -> Vec<Target> {
    let mut v = Vec::with_capacity(pk_seed.len() + 2 + xs.len() * n);
    v.extend_from_slice(pk_seed);
    v.extend_from_slice(&adrs);
    for x in xs {
        v.extend_from_slice(x);
    }
    chf(builder, v, n)
}

fn nibble(builder: &mut CircuitBuilder<F, D>, bits: &[BoolTarget]) -> Target {
    let mut acc = builder.zero();
    for (j, b) in bits.iter().enumerate() {
        acc = builder.mul_const_add(F::from_canonical_u64(1 << j), b.target, acc);
    }
    acc
}

fn cselect_dig(builder: &mut CircuitBuilder<F, D>, b: BoolTarget, x: &[Target], y: &[Target]) -> Vec<Target> {
    x.iter().zip(y).map(|(&xi, &yi)| builder.select(b, xi, yi)).collect()
}

pub(crate) fn cclimb(
    builder: &mut CircuitBuilder<F, D>,
    pk_seed: &[Target],
    adrs_type: u64,
    layer: u64,
    tree_lo: Target,
    tree_hi: Target,
    keypair: Target,
    fors_offset: Option<(usize, usize)>,
    mut cur: Vec<Target>,
    auth: &[Vec<Target>],
    bits: &[BoolTarget],
    n: usize,
) -> Vec<Target> {
    let kp_tree_hi = pack_kp_tree_hi(builder, keypair, tree_hi);
    let hash_shift = F::from_canonical_u64(1u64 << 35);
    for (lvl, (sib, bit)) in auth.iter().zip(bits).enumerate() {
        let left = cselect_dig(builder, *bit, sib, &cur);
        let right = cselect_dig(builder, *bit, &cur, sib);
        let parent_idx = le_bits_to_target(builder, &bits[lvl + 1..]);
        let idx_t = match fors_offset {
            Some((t, a)) => builder.add_const(parent_idx, F::from_canonical_u64((t as u64) << (a - (lvl + 1)))),
            None => parent_idx,
        };
        let const_hdr = adrs_type | (layer << 3) | (((lvl + 1) as u64) << 8);
        let base = builder.add_const(kp_tree_hi, F::from_canonical_u64(const_hdr));
        let adrs1 = builder.mul_const_add(hash_shift, idx_t, base);
        cur = cnode(builder, pk_seed, [tree_lo, adrs1], &left, &right, n);
    }
    cur
}

pub(crate) fn cwots_pk_from_sig(
    builder: &mut CircuitBuilder<F, D>,
    pk_seed: &[Target],
    layer: u64,
    tree_lo: Target,
    tree_hi: Target,
    keypair: Target,
    sig: &[Vec<Target>],
    msg: &[Target],
    p: &Params,
) -> Vec<Target> {
    let mut digits: Vec<Target> = Vec::with_capacity(p.len);
    for limb in msg {
        let bits = builder.split_le(*limb, 64);
        for nib in 0..16 {
            digits.push(nibble(builder, &bits[4 * nib..4 * nib + 4]));
        }
    }
    let sum = builder.add_many(digits.clone());
    let max = builder.constant(F::from_canonical_u64(((p.w - 1) * p.len1) as u64));
    let csum = builder.sub(max, sum);
    let cbits = builder.split_le(csum, 4 * p.len2);
    for nib in 0..p.len2 {
        digits.push(nibble(builder, &cbits[4 * nib..4 * nib + 4]));
    }

    let top = builder.constant(F::from_canonical_u64((p.w - 1) as u64));
    let kp_tree_hi = pack_kp_tree_hi(builder, keypair, tree_hi);
    let hash_shift = F::from_canonical_u64(1u64 << 35);
    let mut tops = Vec::with_capacity(p.len);
    for i in 0..p.len {
        let mut cur = sig[i].clone();
        let mut height = digits[i];
        let base_const = ADRS_WOTS_HASH | (layer << 3) | ((i as u64) << 8);
        let base_adrs1 = builder.add_const(kp_tree_hi, F::from_canonical_u64(base_const));
        for _ in 0..(p.w - 1) {
            let at_top = builder.is_equal(height, top);
            let step = builder.not(at_top);
            let adrs1 = builder.mul_const_add(hash_shift, height, base_adrs1);
            let hashed = cf1(builder, pk_seed, [tree_lo, adrs1], &cur, p.n_fe);
            cur = cur.iter().zip(&hashed).map(|(&c, &h)| builder.select(step, h, c)).collect();
            height = builder.add(height, step.target);
        }
        tops.push(cur);
    }
    let pk_adrs1 = builder.add_const(kp_tree_hi, F::from_canonical_u64(ADRS_WOTS_PK | (layer << 3)));
    cthash(builder, pk_seed, [tree_lo, pk_adrs1], &tops, p.n_fe)
}

/// In-circuit randomized message hashing (mirrors `h_msg`).
fn ch_msg(
    builder: &mut CircuitBuilder<F, D>,
    r: &[Target],
    pk_seed: &[Target],
    pk_root: &[Target],
    digest: &[Target; 4],
    count: usize,
) -> Vec<Target> {
    let mut out = Vec::with_capacity(count + 4);
    let mut chunk = 0u64;
    let tag = builder.constant(F::from_canonical_u64(TAG_H_MSG));
    while out.len() < count {
        let mut inp = Vec::with_capacity(2 + r.len() + pk_seed.len() + pk_root.len() + 4);
        inp.push(tag);
        inp.extend_from_slice(r);
        inp.extend_from_slice(pk_seed);
        inp.extend_from_slice(pk_root);
        inp.extend_from_slice(digest);
        inp.push(builder.constant(F::from_canonical_u64(chunk)));
        let h = builder.hash_n_to_hash_no_pad::<PoseidonHash>(inp);
        out.extend_from_slice(&h.elements);
        chunk += 1;
    }
    out.truncate(count);
    out
}

pub fn verify_signature(builder: &mut CircuitBuilder<F, D>, pk: &[Target], digest: HashOutTarget, s: &SigTargets, p: &Params) {
    assert_eq!(pk.len(), p.pk_fe(), "sphincs::verify_signature expects pk_fe = 2*n_fe targets");
    let (pk_seed, pk_root) = pk.split_at(p.n_fe);
    let dg: [Target; 4] = digest.elements;

    let md_fe = p.md_fe();
    let msg_elems = ch_msg(builder, &s.r, pk_seed, pk_root, &dg, md_fe + 2);
    let md_bits: Vec<BoolTarget> = msg_elems[..md_fe].iter().flat_map(|&e| builder.split_le(e, 64)).collect();
    let mut idx_bits: Vec<BoolTarget> = Vec::with_capacity(128);
    idx_bits.extend(builder.split_le(msg_elems[md_fe], 64));
    idx_bits.extend(builder.split_le(msg_elems[md_fe + 1], 64));

    let fors_leaf_bits = &idx_bits[..p.sub_h];
    let fors_keypair = le_bits_to_target(builder, fors_leaf_bits);
    let fors_tree_bits = &idx_bits[p.sub_h..p.h()];
    let (fors_tree_lo, fors_tree_hi) = split_tree_bits(builder, fors_tree_bits);
    let kp_tree_hi_fors = pack_kp_tree_hi(builder, fors_keypair, fors_tree_hi);
    let hash_shift = F::from_canonical_u64(1u64 << 35);

    let roots: Vec<Vec<Target>> = (0..p.k)
        .map(|t| {
            let bits = &md_bits[t * p.a..t * p.a + p.a];
            let l_idx = le_bits_to_target(builder, bits);
            let idx_t = builder.add_const(l_idx, F::from_canonical_u64((t as u64) << p.a));
            let base = builder.add_const(kp_tree_hi_fors, F::from_canonical_u64(ADRS_FORS_TREE));
            let adrs1 = builder.mul_const_add(hash_shift, idx_t, base);
            let leaf = cf1(builder, pk_seed, [fors_tree_lo, adrs1], &s.fors_sk[t], p.n_fe);
            cclimb(
                builder,
                pk_seed,
                ADRS_FORS_TREE,
                0,
                fors_tree_lo,
                fors_tree_hi,
                fors_keypair,
                Some((t, p.a)),
                leaf,
                &s.fors_auth[t],
                bits,
                p.n_fe,
            )
        })
        .collect();
    let fors_roots_adrs1 = builder.add_const(kp_tree_hi_fors, F::from_canonical_u64(ADRS_FORS_ROOTS));
    let mut cur = cthash(builder, pk_seed, [fors_tree_lo, fors_roots_adrs1], &roots, p.n_fe);

    let zero = builder.zero();
    for j in 0..p.d {
        let leaf_bits = &idx_bits[j * p.sub_h..(j + 1) * p.sub_h];
        let keypair = le_bits_to_target(builder, leaf_bits);
        let tree_bits = &idx_bits[(j + 1) * p.sub_h..p.h()];
        let (tree_lo, tree_hi) = split_tree_bits(builder, tree_bits);
        let wpk = cwots_pk_from_sig(builder, pk_seed, j as u64, tree_lo, tree_hi, keypair, &s.wots_sig[j], &cur, p);
        cur = cclimb(
            builder,
            pk_seed,
            ADRS_TREE,
            j as u64,
            tree_lo,
            tree_hi,
            zero,
            None,
            wpk,
            &s.hyper_auth[j],
            leaf_bits,
            p.n_fe,
        );
    }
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
    for t in 0..s.fors_sk.len() {
        set(pw, &s.fors_sk[t], &sig.fors_sk[t])?;
        for j in 0..s.fors_auth[t].len() {
            set(pw, &s.fors_auth[t][j], &sig.fors_auth[t][j])?;
        }
    }
    for j in 0..s.wots_sig.len() {
        for i in 0..s.wots_sig[j].len() {
            set(pw, &s.wots_sig[j][i], &sig.wots_sig[j][i])?;
        }
        for i in 0..s.hyper_auth[j].len() {
            set(pw, &s.hyper_auth[j][i], &sig.hyper_auth[j][i])?;
        }
    }
    Ok(())
}

pub fn sig_digest(sig: &Sig) -> [u64; 4] {
    let mut elements = Vec::new();
    elements.extend_from_slice(&sig.r);
    for sk in &sig.fors_sk {
        elements.extend_from_slice(sk);
    }
    for tree in &sig.fors_auth {
        for node in tree {
            elements.extend_from_slice(node);
        }
    }
    for layer in &sig.wots_sig {
        for dig in layer {
            elements.extend_from_slice(dig);
        }
    }
    for layer in &sig.hyper_auth {
        for node in layer {
            elements.extend_from_slice(node);
        }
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
        for sk in &sig.fors_sk {
            sig_targets.extend_from_slice(sk);
        }
        for tree in &sig.fors_auth {
            for node in tree {
                sig_targets.extend_from_slice(node);
            }
        }
        for layer in &sig.wots_sig {
            for dig in layer {
                sig_targets.extend_from_slice(dig);
            }
        }
        for layer in &sig.hyper_auth {
            for node in layer {
                sig_targets.extend_from_slice(node);
            }
        }
        let sig_digest = builder.hash_n_to_hash_no_pad::<PoseidonHash>(sig_targets);
        builder.register_public_inputs(&pk);
        builder.register_public_inputs(&digest);
        builder.register_public_inputs(&sig_digest.elements);
        let gates = builder.num_gates();
        let data = builder.build::<C>();
        Self { data, pk, digest, sig, p, gates }
    }

    pub fn prove(&self, pk: &[F], digest: &[F; 4], sig: &Sig) -> anyhow::Result<ProofWithPublicInputs<F, C, D>> {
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

    fn digest(a: u64, b: u64) -> [F; 4] {
        PoseidonHash::hash_no_pad(&[F::from_canonical_u64(a), F::from_canonical_u64(b)]).elements
    }

    #[test]
    fn host_roundtrip_tiny() {
        let p = Params::tiny();
        let key = Key::keygen(p.clone(), 7);
        let pk = key.public_key();
        for m in 0..4u64 {
            let d = digest(m, 99);
            let sig = key.sign(&d);
            assert!(verify(&pk, &d, &sig, &p), "valid (m={m})");
            assert!(!verify(&pk, &digest(m + 1000, 99), &sig, &p), "wrong message");
        }
    }

    #[test]
    fn sphincs_circuit_roundtrip_tiny() {
        let p = Params::tiny();
        let key = Key::keygen(p.clone(), 17);
        let pk = key.public_key();
        let vc = VerifierCircuit::build(p.clone());
        let d = digest(3, 42);
        let sig = key.sign(&d);
        let proof = vc.prove(&pk, &d, &sig).expect("prove");
        vc.data.verify(proof.clone()).expect("verify");
        let pis = &proof.public_inputs;
        assert_eq!(&pis[..p.pk_fe()], pk.as_slice());
        assert_eq!(&pis[p.pk_fe()..p.pk_fe() + 4], &d);
        let expected_sdig = sig_digest(&sig);
        let got_sdig: [u64; 4] = [
            pis[p.pk_fe() + 4].to_canonical_u64(),
            pis[p.pk_fe() + 5].to_canonical_u64(),
            pis[p.pk_fe() + 6].to_canonical_u64(),
            pis[p.pk_fe() + 7].to_canonical_u64(),
        ];
        assert_eq!(got_sdig, expected_sdig);
    }

    #[test]
    fn adrs_and_pk_seed_domain_separation() {
        let p = Params::tiny();
        let key = Key::keygen(p.clone(), 23);
        let pk = key.public_key();
        let d = digest(9, 100);
        let sig = key.sign(&d);
        let vc = VerifierCircuit::build(p.clone());

        // Flip pk_seed (keep pk_root fixed) -> both native verify and proving must fail.
        let mut bad_pk = pk.clone();
        bad_pk[0] += F::ONE;
        assert!(!verify(&bad_pk, &d, &sig, &p));
        let res_pk = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vc.prove(&bad_pk, &d, &sig)
        }));
        assert!(!matches!(res_pk, Ok(Ok(_))));

        // Tamper sig.r -> both native verify and proving must fail.
        let mut bad_sig = sig.clone();
        bad_sig.r[0] += F::ONE;
        assert!(!verify(&pk, &d, &bad_sig, &p));
        let res_r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vc.prove(&pk, &d, &bad_sig)
        }));
        assert!(!matches!(res_r, Ok(Ok(_))));
    }

    #[test]
    fn randomized_signing_distinct_sigs_both_verify() {
        let p = Params::tiny();
        let key = Key::keygen(p.clone(), 31);
        let pk = key.public_key();
        let vc = VerifierCircuit::build(p.clone());
        let d = digest(5, 77);
        let opt1 = vec![F::from_canonical_u64(111), F::from_canonical_u64(222)];
        let opt2 = vec![F::from_canonical_u64(333), F::from_canonical_u64(444)];
        let sig1 = key.sign_randomized(&d, &opt1);
        let sig2 = key.sign_randomized(&d, &opt2);
        assert_ne!(sig1.r, sig2.r);
        assert_ne!(sig_digest(&sig1), sig_digest(&sig2));
        assert!(verify(&pk, &d, &sig1, &p));
        assert!(verify(&pk, &d, &sig2, &p));
        let p1 = vc.prove(&pk, &d, &sig1).expect("prove sig1");
        let p2 = vc.prove(&pk, &d, &sig2).expect("prove sig2");
        vc.data.verify(p1).expect("verify sig1");
        vc.data.verify(p2).expect("verify sig2");
    }

    #[test]
    fn report_sphincs_and_xmss_verifier_gates() {
        for p in [Params::s128s(), Params::s128f(), Params::s256s(), Params::s256f()] {
            let vc = VerifierCircuit::build(p.clone());
            println!(
                "GATES sphincs-{}: gates={} degree=2^{}",
                p.name,
                vc.gates,
                vc.data.common.degree_bits()
            );
            assert!(vc.gates > 0);
        }
        for (label, n_fe, h) in [("xmss-128-h10", 2, 10), ("xmss-128-h16", 2, 16), ("xmss-256-h10", 4, 10)] {
            let p = Params::xmss(label, n_fe, h);
            let vc = crate::xmss::VerifierCircuit::build(p);
            println!(
                "GATES {}: gates={} degree=2^{}",
                label,
                vc.gates,
                vc.data.common.degree_bits()
            );
            assert!(vc.gates > 0);
        }
    }
}
