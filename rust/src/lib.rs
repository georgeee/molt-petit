//! Molt Petit — Rust reference implementation of the consensus protocol.
//!
//! The Rust analogue of `moltPetit.ts`, written in the fragment of Rust that
//! Charon + Aeneas translate to Lean 4. Received data enters through the public
//! wire entry points (`validate_deployed*_wire`, `select_deployed_wire`,
//! `select_wire_chain`, `select_wire_chain_list`), which recompute `prev` and
//! `id` from ID-free wire types before calling the internal (`pub(crate)`)
//! validators and selectors (`select_signed_chain`,
//! `select_deployed`, `validate_deployed*`). Plain predicates (`valid_chain`,
//! `sigs_ok`, etc.) and `validate_certified_chain` (used by the keyrot demo)
//! remain public for local data only. Block production (`produce_block`,
//! `produce_block_cert`, `produce_block_deployed`) operates on local data;
//! `produce_block_cert` is deliberately narrower: it does no
//! compaction. TS verifies over
//! `(slot, height, prev, id)`. The Rust trait passes the whole `Block`; the
//! fold client signs only its id. In both, the other fields are bound through
//! the recomputed id.
//!
//! Cryptographic material — block ids, payload commitments, signatures, keys,
//! certificates — is at least 32 bytes wide in practice, so it is represented
//! by `Hash` (256 bits = four `u64` limbs), never a bare `u64`. Equality is
//! limb-wise primitive `u64` equality (`hash_eq`), which keeps the Aeneas
//! extraction free of opaque `axiom`s (deriving `PartialEq` would emit one).
//!
//! Signatures/keys/certificates are opaque: the protocol never inspects them,
//! it only passes them to the injected `Crypto` dictionary (a Rust trait — the
//! analogue of TypeScript's `SigOps`/`CertOps` records).
//@ [lean] subdir=MoltPetit

// ---------------------------------------------------------------------------
// 256-bit opaque values (hashes, ids, and re-used as crypto handles)
// ---------------------------------------------------------------------------

/// A 256-bit (32-byte) value: block ids and payload commitments. Four `u64`
/// limbs; `Copy` so it can be returned by value from the tip helpers.
#[derive(Clone, Copy)]
pub struct Hash {
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub d: u64,
}

/// Hash equality, limb-wise (primitive `u64` `==`, no `PartialEq` axiom).
pub fn hash_eq(x: &Hash, y: &Hash) -> bool {
    x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d
}

// ---------------------------------------------------------------------------
// Blocks and chains
// ---------------------------------------------------------------------------

/// A block: slot, height, parent id (`None` at genesis), own id, and a
/// commitment to the payload (the algorithm never inspects the payload).
pub struct Block {
    pub slot: u64,
    pub height: u64,
    pub prev: Option<Hash>,
    pub id: Hash,
    pub contents_hash: Hash,
    /// The per-producer delegate-key index this block signed under
    /// (consensus-maintained in-band key rotation). The verifier selects the
    /// public key as `key_for(producer_for_slot(n, slot), key_index)`. See
    /// `MoltPetit/Model/KeyIndex.lean`.
    pub key_index: u64,
}

/// A chain, lowest height first (genesis at the head), newest block last.
pub enum Chain {
    Nil,
    Cons(Block, Box<Chain>),
}

// ---------------------------------------------------------------------------
// Arithmetic
// ---------------------------------------------------------------------------

/// Quorum: `ceil(2n/3)`, computed as `floor((2n + 2)/3)`. Written with `n + n`
/// rather than `2 * n` so the Lean extraction stays within the addition
/// fragment the equivalence bridge reasons about (same value).
pub fn quorum(n: u64) -> u64 {
    (n + n + 2) / 3
}

/// Byzantine budget per window: `floor((n - 1)/3)`.
pub fn max_byzantine(n: u64) -> u64 {
    (n - 1) / 3
}

/// Round-robin slot leader.
pub fn producer_for_slot(n: u64, slot: u64) -> u64 {
    slot % n
}

// ---------------------------------------------------------------------------
// Chain helpers
// ---------------------------------------------------------------------------

pub fn is_nil(c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(_, _) => false,
    }
}

/// Slot of the tip, starting from accumulator `cur`.
pub fn tip_slot_from(cur: u64, c: &Chain) -> u64 {
    match c {
        Chain::Nil => cur,
        Chain::Cons(b, tl) => tip_slot_from(b.slot, tl),
    }
}

/// Height of the tip, starting from accumulator `cur`.
pub fn tip_height_from(cur: u64, c: &Chain) -> u64 {
    match c {
        Chain::Nil => cur,
        Chain::Cons(b, tl) => tip_height_from(b.height, tl),
    }
}

/// Id of the tip, starting from accumulator `cur`.
pub fn tip_id_from(cur: Hash, c: &Chain) -> Hash {
    match c {
        Chain::Nil => cur,
        Chain::Cons(b, tl) => tip_id_from(b.id, tl),
    }
}

/// Append a single block at the end of the chain.
pub fn append_block(c: Chain, nb: Block) -> Chain {
    match c {
        Chain::Nil => Chain::Cons(nb, Box::new(Chain::Nil)),
        Chain::Cons(x, tl) => Chain::Cons(x, Box::new(append_block(*tl, nb))),
    }
}

/// Number of blocks of `c` whose slot lies in the window `[u, u + len)`.
pub fn window_count(c: &Chain, u: u64, len: u64) -> u64 {
    match c {
        Chain::Nil => 0,
        Chain::Cons(b, tl) => {
            let here = if u <= b.slot && b.slot < u + len { 1 } else { 0 };
            here + window_count(tl, u, len)
        }
    }
}

/// One window meets the quorum-density bound.
// local data only
pub fn window_dense(n: u64, c: &Chain, u: u64) -> bool {
    quorum(n) <= window_count(c, u, n)
}

// ---------------------------------------------------------------------------
// Cumulative window density (anchored, with the slide lemma proved in Lean)
// ---------------------------------------------------------------------------

/// Density at every anchored window start `b.slot + 1` (for `b` in `rest`)
/// that is at least `lo` and has matured at tip slot `t`.
// local data only
pub fn anchors_dense(all: &Chain, rest: &Chain, lo: u64, t: u64, n: u64) -> bool {
    match rest {
        Chain::Nil => true,
        Chain::Cons(b, tl) => {
            let u = b.slot + 1;
            let ok = if lo <= u && u + n <= t + 1 {
                window_dense(n, all, u)
            } else {
                true
            };
            ok && anchors_dense(all, tl, lo, t, n)
        }
    }
}

/// Every window `[u, u+n)` with `lo <= u` and `u + n <= t + 1` is dense.
// local data only
pub fn matured_dense(c: &Chain, lo: u64, t: u64, n: u64) -> bool {
    let base = if lo + n <= t + 1 {
        window_dense(n, c, lo)
    } else {
        true
    };
    base && anchors_dense(c, c, lo, t, n)
}

// ---------------------------------------------------------------------------
// Structural validity
// ---------------------------------------------------------------------------

/// Structural validity of a genesis block: height 0, no parent.
// local data only
pub fn genesis_ok(b: &Block) -> bool {
    b.height == 0 && b.prev.is_none()
}

/// `child` is the immediate successor of `parent`. The parent-id match avoids
/// `PartialEq` on `Option` (which Aeneas would emit as an axiom).
// local data only
pub fn child_ok(parent: &Block, child: &Block) -> bool {
    let prev_ok = match &child.prev {
        Some(p) => hash_eq(p, &parent.id),
        None => false,
    };
    parent.slot < child.slot && child.height == parent.height + 1 && prev_ok
}

/// Adjacent links from a parent through the rest of the chain.
fn links_from(parent: &Block, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => child_ok(parent, b) && links_from(b, tl),
    }
}

/// Every adjacent pair of the chain satisfies `child_ok`.
// local data only
pub fn links_ok(c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(a, tl) => links_from(a, tl),
    }
}

/// Full chain validation, replayed from genesis: the rule every participant
/// applies to every candidate chain. Verifies chains.
///
/// Local data only: it trusts the block ids it is given. Received chains go
/// through `select_wire_chain`, which recomputes them.
pub fn valid_chain(n: u64, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(g, tl) => {
            if !(genesis_ok(g) && links_ok(c)) {
                return false;
            }
            let tip_slot = tip_slot_from(g.slot, tl);
            matured_dense(c, 0, tip_slot, n)
        }
    }
}

// ---------------------------------------------------------------------------
// Key-index validator (in-band key rotation)
//
// STATUS: extracted and BRIDGED. These functions are vendored into
// `Spec/Rust.lean` (pinned Charon + Aeneas via the project flake)
// and proved sound against the model:
// `Rust/Bridge.lean` `valid_chain_k_sound` and the corollary
// `Rust/Results_rust.lean` `rust_valid_chain_k_sound` (acceptance projects to
// the model's ValidChain ∧ KeyIndexMonotone; the ≤ in-force pin follows on
// full chains via `inForcePinned_of_validChainK`), guarded in
// `Rust/Axioms.lean`. `valid_chain_be` (the circuit backend) is deliberately
// NOT extended: the `Backend` trait lacks the needed comparisons, and widening
// it would break the verbatim `Equiv.lean` proof; instead, the fold steps
// `cert_step_*_be` in this file check the mode's key rule.
// ---------------------------------------------------------------------------

/// Every block of `rest` produced by the same producer as `(n, slot)` declares
/// a key index at least `ki` — one block's half of the monotone rule against
/// all later blocks (two-function pattern, like `links_from`).
fn key_mono_against(n: u64, slot: u64, ki: u64, rest: &Chain) -> bool {
    match rest {
        Chain::Nil => true,
        Chain::Cons(b, tl) => {
            let ok = if producer_for_slot(n, slot) == producer_for_slot(n, b.slot) {
                ki <= b.key_index
            } else {
                true
            };
            ok && key_mono_against(n, slot, ki, tl)
        }
    }
}

/// The in-band monotone key-index rule (`KeyIndex.lean` `keyMonoOk`): along
/// the chain, a producer's declared key version never decreases. A rotation is
/// announced by signing under a higher index; this rule forbids any later
/// reversion to a rotated-out one. On a full chain it implies the `<=`
/// in-force pin (`KeyStealingCert.lean` `inForcePinned_of_validChainK`): no
/// block signs under a version below the one in force (Δconf-confirmed) at
/// its slot.
// local data only
pub fn key_mono_ok(n: u64, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => key_mono_against(n, b.slot, b.key_index, tl) && key_mono_ok(n, tl),
    }
}

/// The indexed validator (`KeyIndex.lean` `validChainK`): structural validity
/// and density plus the monotone key-index rule — the full-chain enforcement
/// of the key-rotation validator (`validChainK'` follows in the model).
// local data only
pub fn valid_chain_k(n: u64, c: &Chain) -> bool {
    valid_chain(n, c) && key_mono_ok(n, c)
}

// ---------------------------------------------------------------------------
// Block production (plain chain)
// ---------------------------------------------------------------------------

/// Honest block production for `at_slot`: extend the chain by one new block
/// iff the slot belongs to `me`, the chain is non-empty, and the extension
/// passes full validation. Produces blocks.
pub fn produce_block(
    n: u64,
    me: u64,
    at_slot: u64,
    new_id: Hash,
    contents_hash: Hash,
    key_index: u64,
    c: Chain,
) -> Option<Chain> {
    if producer_for_slot(n, at_slot) != me {
        return None;
    }
    if is_nil(&c) {
        return None;
    }
    let th = tip_height_from(0, &c);
    let ti = tip_id_from(new_id, &c);
    let nb = Block {
        slot: at_slot,
        height: th + 1,
        prev: Some(ti),
        id: new_id,
        contents_hash,
        key_index,
    };
    let extended = append_block(c, nb);
    if valid_chain(n, &extended) {
        Some(extended)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Signatures and certificates (the certified layer, dictionary-passing)
// ---------------------------------------------------------------------------

/// What a certificate attests: the tip (slot/height/id) and a boundary buffer
/// of near-tip blocks the certificate covers.
pub struct CertClaim {
    pub tip_slot: u64,
    pub tip_height: u64,
    pub tip_id: Hash,
    pub tail: Chain,
}

/// A signed chain: like `Chain`, plus each block's signature handle.
pub enum SignedChain {
    SNil,
    SCons(Block, Hash, Box<SignedChain>),
}

/// A certified chain: a certificate handle for the prefix plus a signed suffix
/// of recent blocks. `Invalid` is the failure result of production.
pub enum CertifiedChain {
    Invalid,
    CC(Hash, SignedChain),
}

/// Injected cryptographic operations — the analogue of TypeScript's
/// `SigOps`/`CertOps` records. Signatures, keys and certificates are opaque
/// 256-bit handles (`Hash`); the protocol only passes them to this dictionary.
pub trait Crypto {
    /// Verify a block's signature under the slot producer's public key.
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool;
    /// The public key registered for participant `i`'s delegate key at
    /// index `j` (the versioned directory `dk(i, j)`).
    fn key_for(&self, i: u64, j: u64) -> Hash;
    /// Sign a block with the secret key.
    fn sign(&self, sk: &Hash, b: &Block) -> Hash;
    /// Verify a certificate handle (a recursive proof in deployment).
    fn cert_verify(&self, cert: &Hash) -> bool;
    /// The claim a certificate attests.
    fn cert_claim(&self, cert: &Hash) -> CertClaim;
}

/// Drop the signatures, keeping block content.
pub fn strip_sigs(sc: &SignedChain) -> Chain {
    match sc {
        SignedChain::SNil => Chain::Nil,
        SignedChain::SCons(b, _, tl) => {
            let nb = Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            };
            Chain::Cons(nb, Box::new(strip_sigs(tl)))
        }
    }
}

/// Every block's signature verifies under its slot producer's key.
// local data only
pub fn sigs_ok<C: Crypto>(n: u64, crypto: &C, sc: &SignedChain) -> bool {
    match sc {
        SignedChain::SNil => true,
        SignedChain::SCons(b, sig, tl) => {
            let key = crypto.key_for(producer_for_slot(n, b.slot), b.key_index);
            crypto.verify(&key, b, sig) && sigs_ok(n, crypto, tl)
        }
    }
}

/// The first suffix block links to the certified claim's tip (the claim's
/// counterpart of `child_ok`). Factored out so the extraction stays clean.
fn links_to_claim(cl: &CertClaim, s1: &Block) -> bool {
    let prev_ok = match s1.prev {
        Some(p) => hash_eq(&p, &cl.tip_id),
        None => false,
    };
    cl.tip_slot < s1.slot && s1.height == cl.tip_height + 1 && prev_ok
}

/// The maturity lower bound for a claim: `tip_slot + 2 - n` clamped at 0
/// (young claims with `tip_slot + 2 < n` would otherwise underflow u64). The
/// clamp matches the Lean model's Nat truncation. Factored out so the
/// extraction stays clean (each branch returns directly).
fn suffix_lo(n: u64, tip_slot: u64) -> u64 {
    if n > tip_slot + 2 {
        0
    } else {
        tip_slot + 2 - n
    }
}

/// Validate a suffix as a continuation of a certified prefix: the first block
/// links to the certified tip, adjacent links hold, and every window that
/// matures within the suffix is dense (counted over the boundary buffer plus
/// the suffix).
// local data only
pub fn validate_suffix(n: u64, cl: &CertClaim, suffix: &Chain) -> bool {
    match suffix {
        Chain::Nil => true,
        Chain::Cons(s1, tl) => {
            if !(links_to_claim(cl, s1) && links_from(s1, tl)) {
                return false;
            }
            let tip_slot = tip_slot_from(s1.slot, tl);
            // counted over the claim's boundary buffer ++ suffix
            let buf = append_suffix_to_buffer(&cl.tail, suffix);
            let lo = suffix_lo(n, cl.tip_slot);
            matured_dense(&buf, lo, tip_slot, n)
        }
    }
}

/// `buffer ++ suffix` as a plain chain (boundary buffer then suffix blocks).
fn append_suffix_to_buffer(buffer: &Chain, suffix: &Chain) -> Chain {
    match buffer {
        Chain::Nil => clone_chain(suffix),
        Chain::Cons(b, tl) => {
            let nb = Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            };
            Chain::Cons(nb, Box::new(append_suffix_to_buffer(tl, suffix)))
        }
    }
}

fn clone_chain(c: &Chain) -> Chain {
    match c {
        Chain::Nil => Chain::Nil,
        Chain::Cons(b, tl) => {
            let nb = Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            };
            Chain::Cons(nb, Box::new(clone_chain(tl)))
        }
    }
}

// ---------------------------------------------------------------------------
// Certificate-boundary floor snapshot (key-rotation certificates)
// ---------------------------------------------------------------------------

/// The per-producer key-index floor snapshot a key-rotation certificate
/// attests alongside its claim (the Rust analogue of `moltPetit.ts`
/// `FloorList`): one `(producer, floor)` node per producer, canonical shape
/// checked by `floors_shape_ok`.
pub enum FloorList {
    FNil,
    FCons(u64, u64, Box<FloorList>),
}

/// First-match floor read; 0 when absent (a fail-open default that is never
/// consulted once `floors_shape_ok` has pinned the canonical shape).
pub fn floor_lookup(fl: &FloorList, i: u64) -> u64 {
    match fl {
        FloorList::FNil => 0,
        FloorList::FCons(p, f, tl) => {
            if *p == i {
                *f
            } else {
                floor_lookup(tl, i)
            }
        }
    }
}

fn clone_floors(fl: &FloorList) -> FloorList {
    match fl {
        FloorList::FNil => FloorList::FNil,
        FloorList::FCons(p, f, tl) => FloorList::FCons(*p, *f, Box::new(clone_floors(tl))),
    }
}

/// Raise producer `i`'s floor to at least `v` — first matching node only,
/// consistent with `floor_lookup`'s first-match read.
pub fn floor_bump(fl: &FloorList, i: u64, v: u64) -> FloorList {
    match fl {
        FloorList::FNil => FloorList::FNil,
        FloorList::FCons(p, f, tl) => {
            let nf = if *p == i {
                if *f < v {
                    v
                } else {
                    *f
                }
            } else {
                *f
            };
            let rest = if *p == i {
                clone_floors(tl)
            } else {
                floor_bump(tl, i, v)
            };
            FloorList::FCons(*p, nf, Box::new(rest))
        }
    }
}

/// Canonical shape from `i`: producers `i, i+1, ..., n-1`, each exactly once,
/// in order. The TS check also demands nonnegative floors — free at `u64`.
/// The `i < n` gate is redundant for the accepted set (a too-long list fails
/// the TS check too) but keeps the recursion's `i + 1` from overflowing.
fn floors_shape_from(i: u64, n: u64, fl: &FloorList) -> bool {
    match fl {
        FloorList::FNil => i == n,
        FloorList::FCons(p, _f, tl) => *p == i && i < n && floors_shape_from(i + 1, n, tl),
    }
}

/// Canonical snapshot shape (`floorsShapeOk`): producers `0..n-1` exactly
/// once, in order — so `floor_lookup`'s fail-open default is never consulted.
// local data only
pub fn floors_shape_ok(n: u64, fl: &FloorList) -> bool {
    floors_shape_from(0, n, fl)
}

/// The suffix monotone check against the snapshot (`keyMonoFromTs`): each
/// block's declared key index is at or above its slot producer's floor, and
/// the floor is bumped as the fold walks the suffix.
// local data only
pub fn key_mono_from(n: u64, fl: &FloorList, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => {
            let i = producer_for_slot(n, b.slot);
            let ok = floor_lookup(fl, i) <= b.key_index;
            let bumped = floor_bump(fl, i, b.key_index);
            ok && key_mono_from(n, &bumped, tl)
        }
    }
}

/// The certificate-boundary validator (`validateSuffixK`): the plain suffix
/// checks against the claim, the snapshot's canonical shape, and the monotone
/// key-index rule resumed from the attested floor.
// local data only
pub fn validate_suffix_k(n: u64, cl: &CertClaim, fl: &FloorList, suffix: &Chain) -> bool {
    validate_suffix(n, cl, suffix) && floors_shape_ok(n, fl) && key_mono_from(n, fl, suffix)
}

/// Full validation of a certified chain: verify the certificate, then the
/// suffix signatures, then the structural suffix checks against the claim.
///
/// Local data only: it trusts the block ids it is given. A light client checks
/// received data with `validate_deployed_wire` (or its mode variants) or
/// `select_deployed_wire`, which recompute them. This function is public only
/// for the `rust-keyrot` demo, whose crypto has no certificate state.
pub fn validate_certified_chain<C: Crypto>(n: u64, crypto: &C, cc: &CertifiedChain) -> bool {
    match cc {
        CertifiedChain::Invalid => false,
        CertifiedChain::CC(cert, suffix) => {
            let cl = crypto.cert_claim(cert);
            let stripped = strip_sigs(suffix);
            crypto.cert_verify(cert) && sigs_ok(n, crypto, suffix) && validate_suffix(n, &cl, &stripped)
        }
    }
}

/// Tip height/id of the signed suffix, starting from the certified claim's tip.
fn signed_tip_height_from(cur: u64, sc: &SignedChain) -> u64 {
    match sc {
        SignedChain::SNil => cur,
        SignedChain::SCons(b, _, tl) => signed_tip_height_from(b.height, tl),
    }
}

fn signed_tip_id_from(cur: Hash, sc: &SignedChain) -> Hash {
    match sc {
        SignedChain::SNil => cur,
        SignedChain::SCons(b, _, tl) => signed_tip_id_from(b.id, tl),
    }
}

/// Append a signed block at the end of the signed suffix.
fn append_signed(sc: SignedChain, nb: Block, sig: Hash) -> SignedChain {
    match sc {
        SignedChain::SNil => SignedChain::SCons(nb, sig, Box::new(SignedChain::SNil)),
        SignedChain::SCons(b, s, tl) => {
            SignedChain::SCons(b, s, Box::new(append_signed(*tl, nb, sig)))
        }
    }
}

/// Honest certified block production for `at_slot`: only in the caller's own
/// slot, sign the new block, append it to the suffix, and ship it only if the
/// result passes `validate_certified_chain`. The input chain is the producer's
/// own (local data only).
/// Produces blocks (certified form).
pub fn produce_block_cert<C: Crypto>(
    n: u64,
    me: u64,
    at_slot: u64,
    new_id: Hash,
    contents_hash: Hash,
    key_index: u64,
    sk: Hash,
    crypto: &C,
    cert: Hash,
    suffix: SignedChain,
) -> CertifiedChain {
    if producer_for_slot(n, at_slot) != me {
        return CertifiedChain::Invalid;
    }
    let cl = crypto.cert_claim(&cert);
    let tip_h = signed_tip_height_from(cl.tip_height, &suffix);
    let tip_i = signed_tip_id_from(cl.tip_id, &suffix);
    let nb = Block {
        slot: at_slot,
        height: tip_h + 1,
        prev: Some(tip_i),
        id: new_id,
        contents_hash,
        key_index,
    };
    let sig = crypto.sign(&sk, &nb);
    let new_suffix = append_signed(suffix, nb, sig);
    let cc = CertifiedChain::CC(cert, new_suffix);
    if validate_certified_chain(n, crypto, &cc) {
        cc
    } else {
        CertifiedChain::Invalid
    }
}

// ===========================================================================
// Backend-generic consensus validator.
//
// The concrete `valid_chain` above is unchanged (and stays the proven
// reference). `valid_chain_be` is the SAME validity logic written once over an
// arithmetic/boolean `Backend`: instantiated with the native `U64Backend` here
// (extracted to Lean, proven sound for the model's chain rule), and with a plonky2
// circuit backend in `rust-keyrot/` (`molt_petit_keyrot`) — so the verified validator is the
// one the circuit runs. It is written branch-free (no `if` on backend booleans)
// so a single source serves both the native and circuit instantiations.
// ===========================================================================

/// Arithmetic/boolean backend. `Num` is the number representation (`u64`
/// natively, a field wire in-circuit), `Bool` likewise.
pub trait Backend {
    type Num: Copy;
    type Bool;
    fn zero(&self) -> Self::Num;
    fn one(&self) -> Self::Num;
    fn add(&self, a: Self::Num, b: Self::Num) -> Self::Num;
    fn lt(&self, a: Self::Num, b: Self::Num) -> Self::Bool;
    fn eq(&self, a: Self::Num, b: Self::Num) -> Self::Bool;
    fn and(&self, a: Self::Bool, b: Self::Bool) -> Self::Bool;
    fn or(&self, a: Self::Bool, b: Self::Bool) -> Self::Bool;
    fn not(&self, a: Self::Bool) -> Self::Bool;
    fn bool_const(&self, b: bool) -> Self::Bool;
    fn bool_to_num(&self, b: Self::Bool) -> Self::Num;
}

/// Native backend: the validator just runs over `u64`/`bool`.
pub struct U64Backend;

impl Backend for U64Backend {
    type Num = u64;
    type Bool = bool;
    fn zero(&self) -> u64 { 0 }
    fn one(&self) -> u64 { 1 }
    fn add(&self, a: u64, b: u64) -> u64 { a + b }
    fn lt(&self, a: u64, b: u64) -> bool { a < b }
    fn eq(&self, a: u64, b: u64) -> bool { a == b }
    fn and(&self, a: bool, b: bool) -> bool { a && b }
    fn or(&self, a: bool, b: bool) -> bool { a || b }
    fn not(&self, a: bool) -> bool { !a }
    fn bool_const(&self, b: bool) -> bool { b }
    fn bool_to_num(&self, b: bool) -> u64 { if b { 1 } else { 0 } }
}

/// Generic 256-bit hash (four `Num` limbs).
pub struct HashG<N> {
    pub a: N,
    pub b: N,
    pub c: N,
    pub d: N,
}

/// Generic block. `has_prev = false` marks genesis (no parent), avoiding an
/// `Option` (whose `==` Aeneas would emit as an axiom).
pub struct BlockG<N> {
    pub slot: N,
    pub height: N,
    pub has_prev: bool,
    pub prev: HashG<N>,
    pub id: HashG<N>,
}

/// Generic chain, lowest height first.
pub enum ChainG<N> {
    NilG,
    ConsG(BlockG<N>, Box<ChainG<N>>),
}

/// Four-limb hash equality under the backend.
fn hashg_eq<B: Backend>(be: &B, x: &HashG<B::Num>, y: &HashG<B::Num>) -> B::Bool {
    let ea = be.eq(x.a, y.a);
    let eb = be.eq(x.b, y.b);
    let ec = be.eq(x.c, y.c);
    let ed = be.eq(x.d, y.d);
    let eab = be.and(ea, eb);
    let ecd = be.and(ec, ed);
    be.and(eab, ecd)
}

/// Number of blocks whose slot lies in `[u, u + len)` (branch-free count).
fn window_count_be<B: Backend>(be: &B, c: &ChainG<B::Num>, u: B::Num, len: B::Num) -> B::Num {
    match c {
        ChainG::NilG => be.zero(),
        ChainG::ConsG(b, tl) => {
            let lt_lo = be.lt(b.slot, u); // slot < u
            let ge_u = be.not(lt_lo); // u <= slot
            let hi = be.add(u, len);
            let lt_hi = be.lt(b.slot, hi); // slot < u + len
            let inw = be.and(ge_u, lt_hi);
            let here = be.bool_to_num(inw);
            let rest = window_count_be(be, tl, u, len);
            be.add(here, rest)
        }
    }
}

/// One window meets the quorum-density bound: `q <= window_count`.
fn window_dense_be<B: Backend>(be: &B, q: B::Num, c: &ChainG<B::Num>, u: B::Num, n: B::Num) -> B::Bool {
    let cnt = window_count_be(be, c, u, n);
    let lt = be.lt(cnt, q); // count < q
    be.not(lt) // q <= count
}

/// Structural validity of a genesis block: height 0, no parent.
fn genesis_ok_be<B: Backend>(be: &B, b: &BlockG<B::Num>) -> B::Bool {
    let h0 = be.eq(b.height, be.zero());
    let has = be.bool_const(b.has_prev);
    let np = be.not(has); // no parent
    be.and(h0, np)
}

/// `child` is the immediate successor of `parent`.
fn child_ok_be<B: Backend>(be: &B, parent: &BlockG<B::Num>, child: &BlockG<B::Num>) -> B::Bool {
    let succ = be.add(parent.height, be.one());
    let h_ok = be.eq(child.height, succ);
    let slot_ok = be.lt(parent.slot, child.slot);
    let prev_eq = hashg_eq(be, &child.prev, &parent.id);
    let has = be.bool_const(child.has_prev);
    let prev_ok = be.and(has, prev_eq); // has_prev && prev == parent.id
    let hs = be.and(h_ok, slot_ok);
    be.and(hs, prev_ok)
}

/// Adjacent links from a parent through the rest of the chain.
fn links_from_be<B: Backend>(be: &B, parent: &BlockG<B::Num>, c: &ChainG<B::Num>) -> B::Bool {
    match c {
        ChainG::NilG => be.bool_const(true),
        ChainG::ConsG(b, tl) => {
            let here = child_ok_be(be, parent, b);
            let rest = links_from_be(be, b, tl);
            be.and(here, rest)
        }
    }
}

/// Every adjacent pair of the chain satisfies `child_ok`.
fn links_ok_be<B: Backend>(be: &B, c: &ChainG<B::Num>) -> B::Bool {
    match c {
        ChainG::NilG => be.bool_const(true),
        ChainG::ConsG(a, tl) => links_from_be(be, a, tl),
    }
}

/// Slot of the tip, starting from accumulator `cur`.
fn tip_slot_from_be<B: Backend>(be: &B, cur: B::Num, c: &ChainG<B::Num>) -> B::Num {
    match c {
        ChainG::NilG => cur,
        ChainG::ConsG(b, tl) => tip_slot_from_be(be, b.slot, tl),
    }
}

/// Density at every anchored window start `b.slot + 1` that is matured.
fn anchors_dense_be<B: Backend>(
    be: &B,
    all: &ChainG<B::Num>,
    rest: &ChainG<B::Num>,
    lo: B::Num,
    t: B::Num,
    n: B::Num,
    q: B::Num,
) -> B::Bool {
    match rest {
        ChainG::NilG => be.bool_const(true),
        ChainG::ConsG(b, tl) => {
            let u = be.add(b.slot, be.one());
            let lt_u_lo = be.lt(u, lo);
            let lo_le_u = be.not(lt_u_lo); // lo <= u
            let u_plus_n = be.add(u, n);
            let t1 = be.add(t, be.one());
            let lt_t1 = be.lt(t1, u_plus_n);
            let matured = be.not(lt_t1); // u + n <= t + 1
            let cond = be.and(lo_le_u, matured);
            let dense = window_dense_be(be, q, all, u, n);
            let ncond = be.not(cond);
            let ok = be.or(ncond, dense); // cond => dense
            let rest_ok = anchors_dense_be(be, all, tl, lo, t, n, q);
            be.and(ok, rest_ok)
        }
    }
}

/// Every matured window `[u, u+n)` with `lo <= u` is dense.
fn matured_dense_be<B: Backend>(
    be: &B,
    c: &ChainG<B::Num>,
    lo: B::Num,
    t: B::Num,
    n: B::Num,
    q: B::Num,
) -> B::Bool {
    let lo_plus_n = be.add(lo, n);
    let t1 = be.add(t, be.one());
    let lt_base = be.lt(t1, lo_plus_n);
    let base_matured = be.not(lt_base); // lo + n <= t + 1
    let dense_lo = window_dense_be(be, q, c, lo, n);
    let nbase = be.not(base_matured);
    let base = be.or(nbase, dense_lo); // matured => dense
    let anch = anchors_dense_be(be, c, c, lo, t, n, q);
    be.and(base, anch)
}

/// Full chain validation, generic over the backend. `q` is `quorum(n)`, passed
/// in (a constant for fixed `n`, so no division is needed in-circuit).
pub fn valid_chain_be<B: Backend>(be: &B, n: B::Num, q: B::Num, c: &ChainG<B::Num>) -> B::Bool {
    match c {
        ChainG::NilG => be.bool_const(true),
        ChainG::ConsG(g, tl) => {
            let genesis = genesis_ok_be(be, g);
            let links = links_ok_be(be, c);
            let tip = tip_slot_from_be(be, g.slot, tl);
            let dense = matured_dense_be(be, c, be.zero(), tip, n, q);
            let gl = be.and(genesis, links);
            be.and(gl, dense)
        }
    }
}

// ===========================================================================
// Certificate fold step (review items N2, N5)
//
// One block folded into a certificate state: the checks of the model's
// `GroundedCertK.extend` (mode 1, per-producer floor), `GroundedCertSched.extend`
// (mode 2, pin `slot / era <= key_index`) and `GroundedCertLock.extend` (mode 3,
// threaded generation `g`), minus `Signed b`, which the circuit checks with its
// signature gadget. Written once over `BackendK`, like `valid_chain_be`: the
// native `U64Backend` instance is extracted to Lean and proved against the
// `extend` premises; the plonky2 instance in `rust-keyrot/` is the step of the
// recursive certificate. `Backend` and `valid_chain_be` above are untouched.
//
// The claim's tail holds the slots of the last `n - 1` blocks, oldest first,
// each with a presence flag (0 = padding while there are fewer blocks, 1 = a
// real block). It is a superset of the model's filtered tail; the extra (older)
// entries lie below every window the step checks, so window counts agree.
// ===========================================================================

/// Extra arithmetic for the fold step. In-circuit, `div`/`rem` are witnessed
/// (`a = q * d + r`, `r < d`) and `select` is `c * (a - b) + b`.
pub trait BackendK: Backend {
    /// Floor quotient `a / d`; callers pass `d > 0`.
    fn div(&self, a: Self::Num, d: Self::Num) -> Self::Num;
    /// Remainder `a % d`; callers pass `d > 0`.
    fn rem(&self, a: Self::Num, d: Self::Num) -> Self::Num;
    /// `if c { a } else { b }`.
    fn select(&self, c: Self::Bool, a: Self::Num, b: Self::Num) -> Self::Num;
    /// Truncated subtraction (Lean's `Nat` subtraction).
    fn monus(&self, a: Self::Num, b: Self::Num) -> Self::Num;
}

impl BackendK for U64Backend {
    fn div(&self, a: u64, d: u64) -> u64 { a / d }
    fn rem(&self, a: u64, d: u64) -> u64 { a % d }
    fn select(&self, c: bool, a: u64, b: u64) -> u64 { if c { a } else { b } }
    fn monus(&self, a: u64, b: u64) -> u64 { if a < b { 0 } else { a - b } }
}

/// The tail buffer: `(flag, slot)` entries, oldest first.
pub enum TailG<N> {
    TNil,
    TCons(N, N, Box<TailG<N>>),
}

/// Per-producer floors, producer `0` first (mode 1).
pub enum FloorsG<N> {
    FNil,
    FCons(N, Box<FloorsG<N>>),
}

/// The certificate state a fold step reads (the public claim).
pub struct CertStateG<N> {
    pub tip_id: HashG<N>,
    pub tip_slot: N,
    pub tip_height: N,
    pub tail: TailG<N>,
}

/// Number of present buffer entries in `[u, u + len)`.
fn tail_count_be<B: Backend>(be: &B, t: &TailG<B::Num>, u: B::Num, len: B::Num) -> B::Num {
    match t {
        TailG::TNil => be.zero(),
        TailG::TCons(f, s, tl) => {
            let lt_lo = be.lt(*s, u);
            let ge_u = be.not(lt_lo);
            let hi = be.add(u, len);
            let lt_hi = be.lt(*s, hi);
            let inw = be.and(ge_u, lt_hi);
            let present = be.eq(*f, be.one());
            let counted = be.and(present, inw);
            let here = be.bool_to_num(counted);
            let rest = tail_count_be(be, tl, u, len);
            be.add(here, rest)
        }
    }
}

/// The window `[u, u + n)` is checked by this fold (`tip_slot + 2 <= u + n` and
/// `u + n <= slot + 1`) and then holds `q` blocks of `tail ++ [b]`.
fn fold_window_ok_be<B: Backend>(
    be: &B,
    tail: &TailG<B::Num>,
    tip_slot: B::Num,
    slot: B::Num,
    u: B::Num,
    n: B::Num,
    q: B::Num,
) -> B::Bool {
    let un = be.add(u, n);
    let ts2 = be.add(tip_slot, be.add(be.one(), be.one()));
    let lt_lo = be.lt(un, ts2);
    let lo_ok = be.not(lt_lo); // tip_slot + 2 <= u + n
    let s1 = be.add(slot, be.one());
    let lt_hi = be.lt(s1, un);
    let hi_ok = be.not(lt_hi); // u + n <= slot + 1
    let checked = be.and(lo_ok, hi_ok);
    let in_tail = tail_count_be(be, tail, u, n);
    let b_lo = be.lt(slot, u);
    let b_ge = be.not(b_lo);
    let b_hi = be.lt(slot, un);
    let b_in = be.and(b_ge, b_hi);
    let cnt = be.add(in_tail, be.bool_to_num(b_in));
    let short = be.lt(cnt, q);
    let dense = be.not(short);
    let nchecked = be.not(checked);
    be.or(nchecked, dense) // checked => dense
}

/// The window starting just after each buffered slot is dense (when checked).
fn fold_anchors_ok_be<B: Backend>(
    be: &B,
    all: &TailG<B::Num>,
    rest: &TailG<B::Num>,
    tip_slot: B::Num,
    slot: B::Num,
    n: B::Num,
    q: B::Num,
) -> B::Bool {
    match rest {
        TailG::TNil => be.bool_const(true),
        TailG::TCons(_f, s, tl) => {
            let u = be.add(*s, be.one());
            let here = fold_window_ok_be(be, all, tip_slot, slot, u, n, q);
            let more = fold_anchors_ok_be(be, all, tl, tip_slot, slot, n, q);
            be.and(here, more)
        }
    }
}

/// The mode-independent fold checks: links to the tip and every newly matured
/// window dense. The minimum count over the checked range is at its lower end
/// `tip_slot + 2 - n` or just after some buffered slot, so those suffice.
pub fn cert_step_core_be<B: BackendK>(
    be: &B,
    n: B::Num,
    q: B::Num,
    st: &CertStateG<B::Num>,
    b: &BlockG<B::Num>,
) -> B::Bool {
    let succ = be.add(st.tip_height, be.one());
    let h_ok = be.eq(b.height, succ);
    let slot_ok = be.lt(st.tip_slot, b.slot);
    let prev_eq = hashg_eq(be, &b.prev, &st.tip_id);
    let has = be.bool_const(b.has_prev);
    let prev_ok = be.and(has, prev_eq);
    let links = be.and(be.and(h_ok, slot_ok), prev_ok);
    let ts2 = be.add(st.tip_slot, be.add(be.one(), be.one()));
    let lo = be.monus(ts2, n);
    let base = fold_window_ok_be(be, &st.tail, st.tip_slot, b.slot, lo, n, q);
    let anchors = fold_anchors_ok_be(be, &st.tail, &st.tail, st.tip_slot, b.slot, n, q);
    be.and(links, be.and(base, anchors))
}

/// Mode 1: the producer's floor is at most the block's key index.
fn floors_ok_be<B: BackendK>(be: &B, fl: &FloorsG<B::Num>, i: B::Num, p: B::Num, ki: B::Num) -> B::Bool {
    match fl {
        FloorsG::FNil => be.bool_const(true),
        FloorsG::FCons(f, tl) => {
            let me = be.eq(i, p);
            let below = be.lt(ki, *f);
            let bad = be.and(me, below);
            let ok = be.not(bad);
            let i1 = be.add(i, be.one());
            let more = floors_ok_be(be, tl, i1, p, ki);
            be.and(ok, more)
        }
    }
}

/// Mode 1: raise the producer's floor to the block's key index.
fn floors_bump_be<B: BackendK>(be: &B, fl: &FloorsG<B::Num>, i: B::Num, p: B::Num, ki: B::Num) -> FloorsG<B::Num> {
    match fl {
        FloorsG::FNil => FloorsG::FNil,
        FloorsG::FCons(f, tl) => {
            let me = be.eq(i, p);
            let raise = be.lt(*f, ki);
            let up = be.and(me, raise);
            let nf = be.select(up, ki, *f);
            let i1 = be.add(i, be.one());
            FloorsG::FCons(nf, Box::new(floors_bump_be(be, tl, i1, p, ki)))
        }
    }
}

/// Mode-1 fold step (`GroundedCertK.extend` without `Signed`); `fl` must have length `n`.
pub fn cert_step_k_be<B: BackendK>(
    be: &B,
    n: B::Num,
    q: B::Num,
    st: &CertStateG<B::Num>,
    fl: &FloorsG<B::Num>,
    b: &BlockG<B::Num>,
    ki: B::Num,
) -> B::Bool {
    let core = cert_step_core_be(be, n, q, st, b);
    let p = be.rem(b.slot, n);
    let fl_ok = floors_ok_be(be, fl, be.zero(), p, ki);
    be.and(core, fl_ok)
}

/// Mode-1 floors after the step.
pub fn cert_next_floors_be<B: BackendK>(
    be: &B,
    n: B::Num,
    fl: &FloorsG<B::Num>,
    b: &BlockG<B::Num>,
    ki: B::Num,
) -> FloorsG<B::Num> {
    let p = be.rem(b.slot, n);
    floors_bump_be(be, fl, be.zero(), p, ki)
}

/// Mode-2 fold step (`GroundedCertSched.extend` without `Signed`), for the
/// schedule `slot / era`.
pub fn cert_step_sched_be<B: BackendK>(
    be: &B,
    n: B::Num,
    q: B::Num,
    era: B::Num,
    st: &CertStateG<B::Num>,
    b: &BlockG<B::Num>,
    ki: B::Num,
) -> B::Bool {
    let core = cert_step_core_be(be, n, q, st, b);
    let gen = be.div(b.slot, era);
    let below = be.lt(ki, gen);
    let pinned = be.not(below);
    be.and(core, pinned)
}

/// Mode-3 fold step (`GroundedCertLock.extend` without `Signed`): `g <= ki`, and
/// a block in the tip's grid window `slot / n` declares `g`. The next state's
/// generation is `ki`.
pub fn cert_step_lock_be<B: BackendK>(
    be: &B,
    n: B::Num,
    q: B::Num,
    st: &CertStateG<B::Num>,
    g: B::Num,
    b: &BlockG<B::Num>,
    ki: B::Num,
) -> B::Bool {
    let core = cert_step_core_be(be, n, q, st, b);
    let below = be.lt(ki, g);
    let ge = be.not(below);
    let w_tip = be.div(st.tip_slot, n);
    let w_b = be.div(b.slot, n);
    let same = be.eq(w_tip, w_b);
    let keeps = be.eq(g, ki);
    let nsame = be.not(same);
    let mix_ok = be.or(nsame, keeps);
    be.and(core, be.and(ge, mix_ok))
}

/// Append `(flag, slot)` at the end of the buffer.
fn tail_push_be<N: Copy>(t: &TailG<N>, f: N, s: N) -> TailG<N> {
    match t {
        TailG::TNil => TailG::TCons(f, s, Box::new(TailG::TNil)),
        TailG::TCons(f0, s0, tl) => TailG::TCons(*f0, *s0, Box::new(tail_push_be(tl, f, s))),
    }
}

/// The buffer after the step: drop the oldest entry, append the new block's
/// slot (length is preserved; an empty buffer, `n = 1`, stays empty).
pub fn cert_next_tail_be<B: Backend>(be: &B, t: &TailG<B::Num>, slot: B::Num) -> TailG<B::Num> {
    match t {
        TailG::TNil => TailG::TNil,
        TailG::TCons(_f, _s, tl) => tail_push_be(tl, be.one(), slot),
    }
}

/// The genesis claim's check (`GroundedCert*.genesis` without `Signed`):
/// `genesis_ok` and slot 0.
pub fn cert_genesis_ok_be<B: Backend>(be: &B, g: &BlockG<B::Num>) -> B::Bool {
    let ok = genesis_ok_be(be, g);
    let s0 = be.eq(g.slot, be.zero());
    be.and(ok, s0)
}

// ---------------------------------------------------------------------------
// The certificate's floors reach the client
// ---------------------------------------------------------------------------

/// A crypto dictionary whose certificates also expose the per-producer key
/// floors the fold certificate threads (`cert_next_floors_be`), decoded from
/// the proof's public inputs like `cert_claim`.
pub trait CryptoK: Crypto {
    /// The floor list a certificate attests: `(i, floor_i)` for `i = 0..n-1`.
    fn cert_floors(&self, cert: &Hash) -> FloorList;
}

/// Mode 1's verifier rule at a certificate boundary: verify the certificate,
/// the suffix signatures, and the suffix against the claim, with the key
/// floors taken from the certificate (never from the caller).
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; uncalled inside lib.rs.
pub(crate) fn validate_certified_chain_k<C: CryptoK>(n: u64, crypto: &C, cc: &CertifiedChain) -> bool {
    match cc {
        CertifiedChain::Invalid => false,
        CertifiedChain::CC(cert, suffix) => {
            let cl = crypto.cert_claim(cert);
            let fl = crypto.cert_floors(cert);
            let stripped = strip_sigs(suffix);
            crypto.cert_verify(cert) && sigs_ok(n, crypto, suffix) && validate_suffix_k(n, &cl, &fl, &stripped)
        }
    }
}

// ===========================================================================
// The deployed client.
//
// Everything the agreement theorems used to take as hypotheses about a client
// is checked here by verified code: block ids are recomputed, the newest block
// is recent on the caller's clock reading, the certificate's claim is decoded
// from the fold certificate's public state by verified code, and each mode's
// key-version rule is run on the tail.
// ===========================================================================

/// What a deployed client needs beyond `Crypto`: the deployment's block-id
/// hash, and the fold certificate's public state (the proof's public inputs).
///
/// The four `cert_*` functions below are also called on certificates that have
/// not been verified, or do not verify, so they must return some value for any
/// input and never panic. Nothing read this way is accepted unless
/// `cert_verify` holds. The receiver hashes the whole suffix before that check,
/// so the network layer should bound the length of a received suffix.
pub trait CryptoD: Crypto {
    /// The id the hashing layer gives a block with these other fields and
    /// its parent's signature (`None` for the genesis).
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        prev: Option<Hash>,
        parent_sig: Option<Hash>,
        contents_hash: &Hash,
        key_index: u64,
    ) -> Hash;
    /// The signature of the certificate's tip block, which it exposes.
    fn cert_tip_sig(&self, cert: &Hash) -> Hash;
    /// The claim state the fold certificate exposes.
    fn cert_state(&self, cert: &Hash) -> CertStateG<u64>;
    /// Mode 1: the per-producer floors it exposes, producer 0 first.
    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64>;
    /// Mode 3: the tip generation it exposes.
    fn cert_gen(&self, cert: &Hash) -> u64;
}

/// Every block's id is the deployment's hash of its other fields and its
/// parent's signature: `parent_sig` for the first block, then each block's
/// own signature for the next.
// local data only
pub fn ids_ok<C: CryptoD>(crypto: &C, parent_sig: Option<Hash>, sc: &SignedChain) -> bool {
    match sc {
        SignedChain::SNil => true,
        SignedChain::SCons(b, s, tl) => {
            let id = crypto.block_id(b.slot, b.height, b.prev, parent_sig, &b.contents_hash, b.key_index);
            hash_eq(&id, &b.id) && ids_ok(crypto, Some(*s), tl)
        }
    }
}

/// The signature of the newest block of a signed tail, or `cur` if it is empty.
pub fn signed_tip_sig_from(cur: Hash, sc: &SignedChain) -> Hash {
    match sc {
        SignedChain::SNil => cur,
        SignedChain::SCons(_, s, tl) => signed_tip_sig_from(*s, tl),
    }
}

/// The verifier rule's recency check: `now <= tip + delta`, without overflow.
// local data only
pub fn recent_ok(now: u64, delta: u64, tip: u64) -> bool {
    if now <= tip {
        true
    } else {
        now - tip <= delta
    }
}

/// The verifier rule's future check: `tip <= now + lead`, without overflow.
// local data only
pub fn future_ok(now: u64, lead: u64, tip: u64) -> bool {
    if tip <= now {
        true
    } else {
        tip - now <= lead
    }
}

/// The claim's tail decoded from the buffer: one block per present entry at
/// or above `lo`, carrying only its slot (the validator reads nothing else).
fn tail_of_buffer(t: &TailG<u64>, lo: u64) -> Chain {
    match t {
        TailG::TNil => Chain::Nil,
        TailG::TCons(f, s, tl) => {
            let rest = tail_of_buffer(tl, lo);
            if *f == 1 && lo <= *s {
                let z = Hash { a: 0, b: 0, c: 0, d: 0 };
                let nb = Block {
                    slot: *s,
                    height: 0,
                    prev: None,
                    id: z,
                    contents_hash: z,
                    key_index: 0,
                };
                Chain::Cons(nb, Box::new(rest))
            } else {
                rest
            }
        }
    }
}

/// The claim a fold certificate's public state stands for.
pub fn claim_of_state(n: u64, st: &CertStateG<u64>) -> CertClaim {
    let tip_id = Hash { a: st.tip_id.a, b: st.tip_id.b, c: st.tip_id.c, d: st.tip_id.d };
    let lo = suffix_lo(n, st.tip_slot);
    CertClaim {
        tip_slot: st.tip_slot,
        tip_height: st.tip_height,
        tip_id,
        tail: tail_of_buffer(&st.tail, lo),
    }
}

/// The floors of the public state as a `FloorList` from producer `i` on.
fn floors_of_state(i: u64, fl: &FloorsG<u64>) -> FloorList {
    match fl {
        FloorsG::FNil => FloorList::FNil,
        FloorsG::FCons(f, tl) => FloorList::FCons(i, *f, Box::new(floors_of_state(i + 1, tl))),
    }
}

/// Mode 2's pin on the tail, for the schedule `slot / era`.
// local data only
pub fn sched_pin_ok(era: u64, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => era > 0 && b.slot / era <= b.key_index && sched_pin_ok(era, tl),
    }
}

/// Mode 3's lockstep rule on the tail (`lockstepFrom`): from the claim's tip
/// slot `ts` and generation `g`, no block states less than `g`, and a block in
/// the previous block's grid window states the same version.
// local data only
pub fn lockstep_from(n: u64, ts: u64, g: u64, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => {
            let same = ts / n == b.slot / n;
            let ok = g <= b.key_index && (!same || g == b.key_index);
            ok && lockstep_from(n, b.slot, b.key_index, tl)
        }
    }
}

/// The checks every mode runs: the certificate verifies, the tail is
/// non-empty, signed, with recomputed ids, valid against the decoded claim,
/// and its newest block is recent at `now` and not more than `lead` slots ahead of it.
pub(crate) fn validate_deployed<C: CryptoD>(n: u64, now: u64, delta: u64, lead: u64, crypto: &C, cert: &Hash, suffix: &SignedChain) -> bool {
    if !crypto.cert_verify(cert) {
        return false;
    }
    let st = crypto.cert_state(cert);
    let stripped = strip_sigs(suffix);
    let nonempty = !is_nil(&stripped);
    let tip = tip_slot_from(st.tip_slot, &stripped);
    if !(nonempty
        && sigs_ok(n, crypto, suffix)
        && ids_ok(crypto, Some(crypto.cert_tip_sig(cert)), suffix)
        && future_ok(now, lead, tip))
    {
        return false;
    }
    let tip_id = Hash { a: st.tip_id.a, b: st.tip_id.b, c: st.tip_id.c, d: st.tip_id.d };
    let raw_cl = CertClaim {
        tip_slot: st.tip_slot,
        tip_height: st.tip_height,
        tip_id,
        tail: Chain::Nil,
    };
    let links = match &stripped {
        Chain::Nil => false,
        Chain::Cons(s1, tl) => links_to_claim(&raw_cl, s1) && links_from(s1, tl),
    };
    if !links {
        return false;
    }
    let cl = claim_of_state(n, &st);
    validate_suffix(n, &cl, &stripped) && recent_ok(now, delta, tip)
}

/// Mode 1: the deployed checks plus the monotone rule from the certificate's
/// floors.
pub(crate) fn validate_deployed_k<C: CryptoD>(n: u64, now: u64, delta: u64, lead: u64, crypto: &C, cert: &Hash, suffix: &SignedChain) -> bool {
    if !validate_deployed(n, now, delta, lead, crypto, cert, suffix) {
        return false;
    }
    let fl = floors_of_state(0, &crypto.cert_floors_state(cert));
    let stripped = strip_sigs(suffix);
    floors_shape_ok(n, &fl) && key_mono_from(n, &fl, &stripped)
}

/// Mode 2: the deployed checks plus the schedule pin on the tail.
pub(crate) fn validate_deployed_sched<C: CryptoD>(n: u64, era: u64, now: u64, delta: u64, lead: u64, crypto: &C, cert: &Hash, suffix: &SignedChain) -> bool {
    let stripped = strip_sigs(suffix);
    validate_deployed(n, now, delta, lead, crypto, cert, suffix) && sched_pin_ok(era, &stripped)
}

/// Mode 3: the deployed checks plus the lockstep rule on the tail, from the
/// certificate's tip slot and generation.
pub(crate) fn validate_deployed_lock<C: CryptoD>(n: u64, now: u64, delta: u64, lead: u64, crypto: &C, cert: &Hash, suffix: &SignedChain) -> bool {
    let st = crypto.cert_state(cert);
    let g = crypto.cert_gen(cert);
    let stripped = strip_sigs(suffix);
    validate_deployed(n, now, delta, lead, crypto, cert, suffix) && lockstep_from(n, st.tip_slot, g, &stripped)
}

/// Honest production for the deployed client: only in the caller's own slot,
/// build the next block with its id computed by the hashing layer, sign it,
/// and ship it only if the result passes `validate_deployed` at the new slot.
pub fn produce_block_deployed<C: CryptoD>(
    n: u64,
    me: u64,
    at_slot: u64,
    delta: u64,
    lead: u64,
    contents_hash: Hash,
    key_index: u64,
    sk: Hash,
    crypto: &C,
    cert: Hash,
    suffix: SignedChain,
) -> CertifiedChain {
    if producer_for_slot(n, at_slot) != me {
        return CertifiedChain::Invalid;
    }
    let cl = claim_of_state(n, &crypto.cert_state(&cert));
    let tip_h = signed_tip_height_from(cl.tip_height, &suffix);
    let tip_i = signed_tip_id_from(cl.tip_id, &suffix);
    let prev = Some(tip_i);
    let parent_sig = Some(signed_tip_sig_from(crypto.cert_tip_sig(&cert), &suffix));
    let id = crypto.block_id(at_slot, tip_h + 1, prev, parent_sig, &contents_hash, key_index);
    let nb = Block {
        slot: at_slot,
        height: tip_h + 1,
        prev,
        id,
        contents_hash,
        key_index,
    };
    let sig = crypto.sign(&sk, &nb);
    let new_suffix = append_signed(suffix, nb, sig);
    if validate_deployed(n, at_slot, delta, lead, crypto, &cert, &new_suffix) {
        CertifiedChain::CC(cert, new_suffix)
    } else {
        CertifiedChain::Invalid
    }
}

// ===========================================================================
// Chain selection (plain/mode full-chain `selCond`, certified
// `selectCertifiedChain`, and deployed `CryptoD` selection).
// ===========================================================================

/// Consensus mode selector for `select_chain` and `select_deployed`.
pub enum SelectMode {
    Plain,
    KeyMono,
    Sched(u64),
    Lock,
}

/// Optional `Hash` equality without `PartialEq` (avoids Aeneas opaque axioms).
fn opt_hash_eq(x: &Option<Hash>, y: &Option<Hash>) -> bool {
    match x {
        None => match y {
            None => true,
            Some(_) => false,
        },
        Some(xh) => match y {
            None => false,
            Some(yh) => hash_eq(xh, yh),
        },
    }
}

/// Field-wise block equality without `PartialEq`.
// local data only
pub fn block_eq(a: &Block, b: &Block) -> bool {
    a.slot == b.slot
        && a.height == b.height
        && opt_hash_eq(&a.prev, &b.prev)
        && hash_eq(&a.id, &b.id)
        && hash_eq(&a.contents_hash, &b.contents_hash)
        && a.key_index == b.key_index
}

/// Check `c.head? == some g` (matches `selCond` genesis pin).
// local data only
pub fn head_eq(c: &Chain, g: &Block) -> bool {
    match c {
        Chain::Nil => false,
        Chain::Cons(b, _) => block_eq(b, g),
    }
}

/// Number of blocks in a chain (matches `Chain.length` in `selCond`).
pub fn chain_len(c: &Chain) -> u64 {
    match c {
        Chain::Nil => 0,
        Chain::Cons(_, tl) => 1 + chain_len(tl),
    }
}

/// Tip slot of a signed suffix, starting from the certified claim's tip slot
/// (counterpart of existing `signed_tip_height_from`).
fn signed_tip_slot_from(cur: u64, sc: &SignedChain) -> u64 {
    match sc {
        SignedChain::SNil => cur,
        SignedChain::SCons(b, _, tl) => signed_tip_slot_from(b.slot, tl),
    }
}

/// Lexicographic chain preference: taller/longer, or equal with later tip slot.
/// Shared by `selectCertifiedChain` and `selCond`.
// local data only
pub fn chain_better(cur_rank: u64, cur_slot: u64, cand_rank: u64, cand_slot: u64) -> bool {
    cand_rank > cur_rank || (cand_rank == cur_rank && cand_slot > cur_slot)
}

/// Start-up recency guard from `selCond`:
/// `3 <= delta + 1 -> n <= now -> n - 1 <= tip`, overflow- and underflow-free.
// local data only
pub fn startup_ok(n: u64, delta: u64, now: u64, tip: u64) -> bool {
    if delta >= 2 && now >= n && n >= 1 {
        tip >= n - 1
    } else {
        true
    }
}

/// Full-chain Mode 3 lockstep check, reusing `lockstep_from`.
// local data only
pub fn lockstep_ok(n: u64, c: &Chain) -> bool {
    match c {
        Chain::Nil => true,
        Chain::Cons(b, tl) => lockstep_from(n, b.slot, b.key_index, tl),
    }
}

/// Mode-specific full-chain check (reuses `key_mono_ok`, `sched_pin_ok`, `lockstep_from`).
// local data only
pub fn mode_chain_ok(n: u64, mode: &SelectMode, c: &Chain) -> bool {
    match mode {
        SelectMode::Plain => true,
        SelectMode::KeyMono => key_mono_ok(n, c),
        SelectMode::Sched(era) => sched_pin_ok(*era, c),
        SelectMode::Lock => key_mono_ok(n, c) && lockstep_ok(n, c),
    }
}

/// Decision predicate for full-chain `selCond` (all computable clauses).
pub(crate) fn should_select_chain(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    cur: &Chain,
    cand: &Chain,
) -> bool {
    let cand_tip = tip_slot_from(0, cand);
    let cur_tip = tip_slot_from(0, cur);
    if !(cand_tip <= now
        && valid_chain(n, cand)
        && mode_chain_ok(n, mode, cand)
        && head_eq(cand, g)
        && recent_ok(now, delta, cand_tip)
        && startup_ok(n, delta, now, cand_tip))
    {
        return false;
    }
    let cand_len = chain_len(cand);
    let cur_len = chain_len(cur);
    chain_better(cur_len, cur_tip, cand_len, cand_tip)
}

/// Full-chain selection step (Rust mirror of `MoltPetit.Model.sel`).
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; only called by select_chain_list.
pub(crate) fn select_chain(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    cur: Chain,
    cand: Chain,
) -> Chain {
    if should_select_chain(n, delta, now, mode, g, &cur, &cand) {
        cand
    } else {
        cur
    }
}

/// Decision predicate for signed full-chain selection (`sigs_ok` + `should_select_chain`).
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; uncalled inside lib.rs.
pub(crate) fn should_select_signed_chain<C: Crypto>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    crypto: &C,
    cur: &Chain,
    cand: &SignedChain,
) -> bool {
    let stripped = strip_sigs(cand);
    sigs_ok(n, crypto, cand)
        && should_select_chain(n, delta, now, mode, g, cur, &stripped)
}

/// Signed full-chain selection step: checks signatures with `sigs_ok` and selects
/// the stripped chain via `should_select_chain`.
pub(crate) fn select_signed_chain<C: Crypto>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    crypto: &C,
    cur: Chain,
    cand: SignedChain,
) -> Chain {
    let stripped = strip_sigs(&cand);
    if sigs_ok(n, crypto, &cand)
        && should_select_chain(n, delta, now, mode, g, &cur, &stripped)
    {
        stripped
    } else {
        cur
    }
}

/// Algebraic list of candidate chains for batch folding (`TimedRunCore.preChain`/`postChain`).
pub enum ChainList {
    CNil,
    CCons(Chain, Box<ChainList>),
}

/// Fold `select_chain` over a list of received candidate chains.
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; uncalled inside lib.rs.
pub(crate) fn select_chain_list(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    cur: Chain,
    cands: ChainList,
) -> Chain {
    match cands {
        ChainList::CNil => cur,
        ChainList::CCons(cand, rest) => {
            let next = select_chain(n, delta, now, mode, g, cur, cand);
            select_chain_list(n, delta, now, mode, g, next, *rest)
        }
    }
}

/// Decision predicate for abstract certified chain selection (`selectCertifiedChain`).
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; only called by select_certified_chain.
pub(crate) fn should_select_certified<C: Crypto>(
    n: u64,
    now: u64,
    crypto: &C,
    cur: &CertifiedChain,
    cand: &CertifiedChain,
) -> bool {
    if validate_certified_chain(n, crypto, cand) {
        match cand {
            CertifiedChain::Invalid => false,
            CertifiedChain::CC(cand_cert, cand_sfx) => {
                let cand_cl = crypto.cert_claim(cand_cert);
                let cand_slot = signed_tip_slot_from(cand_cl.tip_slot, cand_sfx);
                if cand_slot <= now {
                    let cand_height = signed_tip_height_from(cand_cl.tip_height, cand_sfx);
                    match cur {
                        CertifiedChain::Invalid => true,
                        CertifiedChain::CC(cur_cert, cur_sfx) => {
                            let cur_cl = crypto.cert_claim(cur_cert);
                            let cur_height = signed_tip_height_from(cur_cl.tip_height, cur_sfx);
                            let cur_slot = signed_tip_slot_from(cur_cl.tip_slot, cur_sfx);
                            chain_better(cur_height, cur_slot, cand_height, cand_slot)
                        }
                    }
                } else {
                    false
                }
            }
        }
    } else {
        false
    }
}

/// Certified chain selection (Rust mirror of `MoltPetit.Model.selectCertifiedChain`).
#[allow(dead_code)] // Kept pub(crate) for Aeneas extraction; uncalled inside lib.rs.
pub(crate) fn select_certified_chain<C: Crypto>(
    n: u64,
    now: u64,
    crypto: &C,
    cur: CertifiedChain,
    cand: CertifiedChain,
) -> CertifiedChain {
    if should_select_certified(n, now, crypto, &cur, &cand) {
        cand
    } else {
        cur
    }
}

/// Mode-dispatched deployed validator wrapper (reuses `validate_deployed*`).
pub(crate) fn validate_deployed_mode<C: CryptoD>(
    n: u64,
    now: u64,
    delta: u64,
    lead: u64,
    mode: &SelectMode,
    crypto: &C,
    cert: &Hash,
    suffix: &SignedChain,
) -> bool {
    match mode {
        SelectMode::Plain => validate_deployed(n, now, delta, lead, crypto, cert, suffix),
        SelectMode::KeyMono => validate_deployed_k(n, now, delta, lead, crypto, cert, suffix),
        SelectMode::Sched(era) => {
            validate_deployed_sched(n, *era, now, delta, lead, crypto, cert, suffix)
        }
        SelectMode::Lock => validate_deployed_lock(n, now, delta, lead, crypto, cert, suffix),
    }
}

/// Decision predicate for deployed certified chain selection (`CryptoD` + recency + startup + mode).
pub(crate) fn should_select_deployed<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    crypto: &C,
    cur: &CertifiedChain,
    cand: &CertifiedChain,
) -> bool {
    match cand {
        CertifiedChain::Invalid => false,
        CertifiedChain::CC(cand_cert, cand_sfx) => {
            if validate_deployed_mode(n, now, delta, 0, mode, crypto, cand_cert, cand_sfx) {
                let cand_st = crypto.cert_state(cand_cert);
                let cand_slot = signed_tip_slot_from(cand_st.tip_slot, cand_sfx);
                let cand_height = signed_tip_height_from(cand_st.tip_height, cand_sfx);
                if startup_ok(n, delta, now, cand_slot) {
                    match cur {
                        CertifiedChain::Invalid => true,
                        CertifiedChain::CC(cur_cert, cur_sfx) => {
                            let cur_st = crypto.cert_state(cur_cert);
                            let cur_height = signed_tip_height_from(cur_st.tip_height, cur_sfx);
                            let cur_slot = signed_tip_slot_from(cur_st.tip_slot, cur_sfx);
                            chain_better(cur_height, cur_slot, cand_height, cand_slot)
                        }
                    }
                } else {
                    false
                }
            } else {
                false
            }
        }
    }
}

/// Deployed certified chain selection step (recency + startup + mode-aware).
pub(crate) fn select_deployed<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    crypto: &C,
    cur: CertifiedChain,
    cand: CertifiedChain,
) -> CertifiedChain {
    if should_select_deployed(n, delta, now, mode, crypto, &cur, &cand) {
        cand
    } else {
        cur
    }
}

// ===========================================================================
// ID-free wire format and receiver-side ID recomputation.
//
// Received blocks never carry `prev` or `id`; the receiver recomputes both
// from the trusted local parent `(parent_id, parent_sig)` (genesis `(g, g_sig)`
// for full chains; certificate `(tip_id, tip_sig)` for certified suffixes)
// before running the internal validators and selectors.
// ===========================================================================

/// Received block fields without `prev` or `id` (both recomputed by receiver).
pub struct WireBlock {
    pub slot: u64,
    pub height: u64,
    pub contents_hash: Hash,
    pub key_index: u64,
}

/// Wire signed chain (post-genesis blocks for full chains, or suffix blocks after a cert).
pub enum WireSignedChain {
    WNil,
    WCons(WireBlock, Hash, Box<WireSignedChain>),
}

/// Wire gossip list of candidate full chains.
pub enum WireChainList {
    WCNil,
    WCCons(WireSignedChain, Box<WireChainList>),
}

/// Wire certified chain: certificate handle + ID-free signed suffix.
pub enum WireCertifiedChain {
    WInvalid,
    WCC(Hash, WireSignedChain),
}

fn clone_block(b: &Block) -> Block {
    Block {
        slot: b.slot,
        height: b.height,
        prev: b.prev,
        id: b.id,
        contents_hash: b.contents_hash,
        key_index: b.key_index,
    }
}

/// Single shared builder: computes `prev = Some(parent_id)` and
/// `id = crypto.block_id(slot, height, prev, Some(parent_sig), &contents_hash, key_index)`.
pub(crate) fn build_signed_chain_from<C: CryptoD>(
    crypto: &C,
    parent_id: Hash,
    parent_sig: Hash,
    wc: &WireSignedChain,
) -> SignedChain {
    match wc {
        WireSignedChain::WNil => SignedChain::SNil,
        WireSignedChain::WCons(wb, sig, tl) => {
            let prev = Some(parent_id);
            let id = crypto.block_id(
                wb.slot,
                wb.height,
                prev,
                Some(parent_sig),
                &wb.contents_hash,
                wb.key_index,
            );
            let b = Block {
                slot: wb.slot,
                height: wb.height,
                prev,
                id,
                contents_hash: wb.contents_hash,
                key_index: wb.key_index,
            };
            SignedChain::SCons(
                b,
                *sig,
                Box::new(build_signed_chain_from(crypto, id, *sig, tl)),
            )
        }
    }
}

/// Recompute post-genesis `prev` and `id` from local genesis `(g, g_sig)` and prepend `(g, g_sig)`.
pub(crate) fn build_full_signed_chain<C: CryptoD>(
    crypto: &C,
    g: &Block,
    g_sig: &Hash,
    wc: &WireSignedChain,
) -> SignedChain {
    let tail = build_signed_chain_from(crypto, g.id, *g_sig, wc);
    SignedChain::SCons(clone_block(g), *g_sig, Box::new(tail))
}

/// Recompute suffix `prev` and `id` from the certificate's exposed tip `(tip_id, tip_sig)`.
pub(crate) fn build_deployed_suffix<C: CryptoD>(
    crypto: &C,
    cert: &Hash,
    wc: &WireSignedChain,
) -> SignedChain {
    let st = crypto.cert_state(cert);
    let tip_id = Hash {
        a: st.tip_id.a,
        b: st.tip_id.b,
        c: st.tip_id.c,
        d: st.tip_id.d,
    };
    let tip_sig = crypto.cert_tip_sig(cert);
    build_signed_chain_from(crypto, tip_id, tip_sig, wc)
}

/// Public wire entry point for deployed plain validation (recomputes suffix IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + lead + n + 1 <= u64::MAX`.
pub fn validate_deployed_wire<C: CryptoD>(
    n: u64,
    now: u64,
    delta: u64,
    lead: u64,
    crypto: &C,
    cert: &Hash,
    suffix: &WireSignedChain,
) -> bool {
    let built = build_deployed_suffix(crypto, cert, suffix);
    validate_deployed(n, now, delta, lead, crypto, cert, &built)
}

/// Public wire entry point for deployed Mode 1 (`KeyMono`) validation (recomputes suffix IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + lead + n + 1 <= u64::MAX`.
pub fn validate_deployed_k_wire<C: CryptoD>(
    n: u64,
    now: u64,
    delta: u64,
    lead: u64,
    crypto: &C,
    cert: &Hash,
    suffix: &WireSignedChain,
) -> bool {
    let built = build_deployed_suffix(crypto, cert, suffix);
    validate_deployed_k(n, now, delta, lead, crypto, cert, &built)
}

/// Public wire entry point for deployed Mode 2 (`Sched`) validation (recomputes suffix IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + lead + n + 1 <= u64::MAX`.
pub fn validate_deployed_sched_wire<C: CryptoD>(
    n: u64,
    era: u64,
    now: u64,
    delta: u64,
    lead: u64,
    crypto: &C,
    cert: &Hash,
    suffix: &WireSignedChain,
) -> bool {
    let built = build_deployed_suffix(crypto, cert, suffix);
    validate_deployed_sched(n, era, now, delta, lead, crypto, cert, &built)
}

/// Public wire entry point for deployed Mode 3 (`Lock`) validation (recomputes suffix IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + lead + n + 1 <= u64::MAX`.
pub fn validate_deployed_lock_wire<C: CryptoD>(
    n: u64,
    now: u64,
    delta: u64,
    lead: u64,
    crypto: &C,
    cert: &Hash,
    suffix: &WireSignedChain,
) -> bool {
    let built = build_deployed_suffix(crypto, cert, suffix);
    validate_deployed_lock(n, now, delta, lead, crypto, cert, &built)
}

/// Public wire entry point for deployed certified chain selection (recomputes suffix IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + n + 1 <= u64::MAX`.
pub fn select_deployed_wire<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    crypto: &C,
    cur: CertifiedChain,
    cand: WireCertifiedChain,
) -> CertifiedChain {
    match cand {
        WireCertifiedChain::WInvalid => cur,
        WireCertifiedChain::WCC(cert, wsfx) => {
            let built = CertifiedChain::CC(cert, build_deployed_suffix(crypto, &cert, &wsfx));
            select_deployed(n, delta, now, mode, crypto, cur, built)
        }
    }
}

/// Public wire entry point for full-chain selection from local `(g, g_sig)` (recomputes IDs).
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + n + 1 <= u64::MAX`.
pub fn select_wire_chain<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    g_sig: &Hash,
    crypto: &C,
    cur: Chain,
    cand: WireSignedChain,
) -> Chain {
    let built = build_full_signed_chain(crypto, g, g_sig, &cand);
    select_signed_chain(n, delta, now, mode, g, crypto, cur, built)
}

/// Public wire entry point for folding full-chain selection over a wire gossip list.
/// Caller bounds (setup and clock): `1 <= n < 2^63 - 1` and `now + n + 1 <= u64::MAX`.
pub fn select_wire_chain_list<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    g: &Block,
    g_sig: &Hash,
    crypto: &C,
    cur: Chain,
    cands: WireChainList,
) -> Chain {
    match cands {
        WireChainList::WCNil => cur,
        WireChainList::WCCons(cand, rest) => {
            let next = select_wire_chain(n, delta, now, mode, g, g_sig, crypto, cur, cand);
            select_wire_chain_list(n, delta, now, mode, g, g_sig, crypto, next, *rest)
        }
    }
}

#[cfg(test)]
mod internal_tests;

// ===========================================================================
// Node-level wire selection and box-backed certified block production.
// ===========================================================================

/// Wire gossip list of candidate certified chains.
pub enum WireCertifiedChainList {
    WCCNil,
    WCCCons(WireCertifiedChain, Box<WireCertifiedChainList>),
}

/// Fold `select_deployed_wire` over a wire list of received certified chains.
pub fn select_deployed_wire_list<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    crypto: &C,
    cur: CertifiedChain,
    cands: WireCertifiedChainList,
) -> CertifiedChain {
    match cands {
        WireCertifiedChainList::WCCNil => cur,
        WireCertifiedChainList::WCCCons(cand, rest) => {
            let next = select_deployed_wire(n, delta, now, mode, crypto, cur, cand);
            select_deployed_wire_list(n, delta, now, mode, crypto, next, *rest)
        }
    }
}

/// Plain list of expected key versions indexed by grid window `0, 1, ...`
/// for Mode 3 (`Lock`).
pub enum RosterList {
    RNil,
    RCons(u64, Box<RosterList>),
}

/// Look up the roster's key version for grid window `idx`, or `None` if absent.
pub fn roster_lookup(roster: &RosterList, idx: u64) -> Option<u64> {
    match roster {
        RosterList::RNil => None,
        RosterList::RCons(v, tl) => {
            if idx == 0 {
                Some(*v)
            } else {
                roster_lookup(tl, idx - 1)
            }
        }
    }
}

/// Mode 3 check on a wire suffix: every block has `slot <= now` and uses the
/// roster's version for its grid window `slot / n`. Checks `slot > now`
/// before reading `roster`.
pub fn suffix_on_roster(
    n: u64,
    now: u64,
    roster: &RosterList,
    suffix: &WireSignedChain,
) -> bool {
    if n == 0 {
        return false;
    }
    match suffix {
        WireSignedChain::WNil => true,
        WireSignedChain::WCons(wb, _, tl) => {
            if wb.slot > now {
                return false;
            }
            let win = wb.slot / n;
            let ok = match roster_lookup(roster, win) {
                None => false,
                Some(rv) => wb.key_index == rv,
            };
            ok && suffix_on_roster(n, now, roster, tl)
        }
    }
}

/// Node-level wire selection: identical to `select_deployed_wire` in Plain,
/// KeyMono and Sched; in Mode 3 (`Lock`), drops any candidate whose suffix has
/// `slot > now` or a key version different from the roster.
pub fn select_node_wire<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    roster: &RosterList,
    crypto: &C,
    cur: CertifiedChain,
    cand: WireCertifiedChain,
) -> CertifiedChain {
    match mode {
        SelectMode::Lock => match cand {
            WireCertifiedChain::WInvalid => cur,
            WireCertifiedChain::WCC(cert, wsfx) => {
                if suffix_on_roster(n, now, roster, &wsfx) {
                    select_deployed_wire(
                        n,
                        delta,
                        now,
                        mode,
                        crypto,
                        cur,
                        WireCertifiedChain::WCC(cert, wsfx),
                    )
                } else {
                    cur
                }
            }
        },
        SelectMode::Plain | SelectMode::KeyMono | SelectMode::Sched(_) => {
            select_deployed_wire(n, delta, now, mode, crypto, cur, cand)
        }
    }
}

/// Fold `select_node_wire` over a wire list of received certified chains.
pub fn select_node_wire_list<C: CryptoD>(
    n: u64,
    delta: u64,
    now: u64,
    mode: &SelectMode,
    roster: &RosterList,
    crypto: &C,
    cur: CertifiedChain,
    cands: WireCertifiedChainList,
) -> CertifiedChain {
    match cands {
        WireCertifiedChainList::WCCNil => cur,
        WireCertifiedChainList::WCCCons(cand, rest) => {
            let next = select_node_wire(n, delta, now, mode, roster, crypto, cur, cand);
            select_node_wire_list(n, delta, now, mode, roster, crypto, next, *rest)
        }
    }
}

/// Read producer `idx`'s floor from a certificate's `FloorsG` state (0 if absent).
fn floors_state_get(idx: u64, fl: &FloorsG<u64>) -> u64 {
    match fl {
        FloorsG::FNil => 0,
        FloorsG::FCons(f, tl) => {
            if idx == 0 {
                *f
            } else {
                floors_state_get(idx - 1, tl)
            }
        }
    }
}

fn max_u64(a: u64, b: u64) -> u64 {
    if a < b {
        b
    } else {
        a
    }
}

fn suffix_key_floor(n: u64, me: u64, acc: u64, suffix: &SignedChain) -> u64 {
    match suffix {
        SignedChain::SNil => acc,
        SignedChain::SCons(b, _, tl) => {
            let next = if producer_for_slot(n, b.slot) == me {
                max_u64(acc, b.key_index)
            } else {
                acc
            };
            suffix_key_floor(n, me, next, tl)
        }
    }
}

/// Smallest key version `me` may use next in Mode 1 (`KeyMono`), combining
/// the certificate's floor state with `me`'s blocks in `suffix`.
pub fn key_floor_deployed(
    n: u64,
    me: u64,
    floors: &FloorsG<u64>,
    suffix: &SignedChain,
) -> u64 {
    if n == 0 {
        return 0;
    }
    let cert_floor = floors_state_get(me, floors);
    suffix_key_floor(n, me, cert_floor, suffix)
}

/// Step 2 of certified block production: choose the key version for `at_slot`
/// (`own_ki` is the caller's version in Plain/KeyMono, and the roster version
/// input in Lock). Returns `None` if `n == 0` or `era == 0`.
pub fn choose_key_deployed(
    n: u64,
    at_slot: u64,
    mode: &SelectMode,
    own_ki: u64,
    floors: &FloorsG<u64>,
    suffix: &SignedChain,
) -> Option<u64> {
    if n == 0 {
        return None;
    }
    match mode {
        SelectMode::Plain => Some(own_ki),
        SelectMode::KeyMono => {
            let me = producer_for_slot(n, at_slot);
            let fl = key_floor_deployed(n, me, floors, suffix);
            Some(max_u64(own_ki, fl))
        }
        SelectMode::Sched(era) => {
            if *era == 0 {
                None
            } else {
                Some(at_slot / *era)
            }
        }
        SelectMode::Lock => Some(own_ki),
    }
}

/// Mode-specific rule on a stripped suffix against the certificate's state.
pub(crate) fn mode_deployed_ok<C: CryptoD>(
    n: u64,
    mode: &SelectMode,
    crypto: &C,
    cert: &Hash,
    st: &CertStateG<u64>,
    stripped: &Chain,
) -> bool {
    match mode {
        SelectMode::Plain => true,
        SelectMode::KeyMono => {
            let fl = floors_of_state(0, &crypto.cert_floors_state(cert));
            floors_shape_ok(n, &fl) && key_mono_from(n, &fl, stripped)
        }
        SelectMode::Sched(era) => sched_pin_ok(*era, stripped),
        SelectMode::Lock => {
            let g = crypto.cert_gen(cert);
            lockstep_from(n, st.tip_slot, g, stripped)
        }
    }
}

/// Check suffix validity against the certificate's claim and the mode's rule.
fn suffix_and_mode_ok<C: CryptoD>(
    n: u64,
    mode: &SelectMode,
    crypto: &C,
    cert: &Hash,
    st: &CertStateG<u64>,
    stripped: &Chain,
) -> bool {
    let cl = claim_of_state(n, st);
    validate_suffix(n, &cl, stripped) && mode_deployed_ok(n, mode, crypto, cert, st, stripped)
}

/// Steps 2 to 4 of a certified production run: pick the key version, build the
/// candidate block with its recomputed id, and check all non-signature rules
/// (own slot, slot after tip, claim validity, mode rule). Works with an empty
/// suffix. No key or signing is used.
pub fn propose_block_deployed<C: CryptoD>(
    n: u64,
    me: u64,
    at_slot: u64,
    mode: &SelectMode,
    own_ki: u64,
    contents_hash: Hash,
    crypto: &C,
    cert: &Hash,
    suffix: &SignedChain,
) -> Option<Block> {
    if n == 0 || n > 0x7fff_ffff_ffff_fffeu64 || at_slot == 0 {
        return None;
    }
    if at_slot == 0xffff_ffff_ffff_ffffu64 || n > 0xffff_ffff_ffff_ffffu64 - 1 - at_slot {
        return None;
    }
    if producer_for_slot(n, at_slot) != me {
        return None;
    }
    let st = crypto.cert_state(cert);
    let tip_s = signed_tip_slot_from(st.tip_slot, suffix);
    if at_slot <= tip_s {
        return None;
    }
    let ki = match mode {
        SelectMode::KeyMono => {
            let floors_st = crypto.cert_floors_state(cert);
            match choose_key_deployed(n, at_slot, mode, own_ki, &floors_st, suffix) {
                Some(k) => k,
                None => return None,
            }
        }
        SelectMode::Plain | SelectMode::Sched(_) | SelectMode::Lock => {
            let empty_floors = FloorsG::FNil;
            match choose_key_deployed(n, at_slot, mode, own_ki, &empty_floors, suffix) {
                Some(k) => k,
                None => return None,
            }
        }
    };
    if st.tip_slot > 0xffff_ffff_ffff_fffdu64 || st.tip_height == 0xffff_ffff_ffff_ffffu64 {
        return None;
    }
    let tip_h = signed_tip_height_from(st.tip_height, suffix);
    if tip_h == 0xffff_ffff_ffff_ffffu64 {
        return None;
    }
    let st_tip_id = Hash {
        a: st.tip_id.a,
        b: st.tip_id.b,
        c: st.tip_id.c,
        d: st.tip_id.d,
    };
    let tip_i = signed_tip_id_from(st_tip_id, suffix);
    let prev = Some(tip_i);
    let parent_sig = signed_tip_sig_from(crypto.cert_tip_sig(cert), suffix);
    let id = crypto.block_id(at_slot, tip_h + 1, prev, Some(parent_sig), &contents_hash, ki);
    let nb = Block {
        slot: at_slot,
        height: tip_h + 1,
        prev,
        id,
        contents_hash,
        key_index: ki,
    };
    let extended = append_block(strip_sigs(suffix), clone_block(&nb));
    if suffix_and_mode_ok(n, mode, crypto, cert, &st, &extended) {
        Some(nb)
    } else {
        None
    }
}

/// A block paired with its signature, stored in a signing box entry.
pub struct SignedBlock {
    pub block: Block,
    pub sig: Hash,
}

/// Pure write-once store of sealed blocks kept in lasting storage by a
/// signing box, one entry per sealed slot.
pub enum SealStore {
    Empty,
    Entry(SignedBlock, Box<SealStore>),
}

/// Result of a signing-box operation: the updated store and the entry if any.
pub struct SealResult {
    pub store: SealStore,
    pub entry: Option<SignedBlock>,
}

fn clone_signed_block(sb: &SignedBlock) -> SignedBlock {
    SignedBlock {
        block: clone_block(&sb.block),
        sig: sb.sig,
    }
}

/// Look up the entry for `slot` in the signing-box store.
pub fn seal_lookup(store: &SealStore, slot: u64) -> Option<SignedBlock> {
    match store {
        SealStore::Empty => None,
        SealStore::Entry(sb, rest) => {
            if sb.block.slot == slot {
                Some(clone_signed_block(sb))
            } else {
                seal_lookup(rest, slot)
            }
        }
    }
}

/// Write-once step: if an entry for `block.slot` already exists, it wins and
/// is returned while `sig` is dropped; otherwise `(block, sig)` is stored.
pub fn seal_with(store: SealStore, block: Block, sig: Hash) -> SealResult {
    match seal_lookup(&store, block.slot) {
        Some(existing) => SealResult {
            store,
            entry: Some(existing),
        },
        None => {
            let sb = SignedBlock { block, sig };
            let ret = clone_signed_block(&sb);
            let next_store = SealStore::Entry(sb, Box::new(store));
            SealResult {
                store: next_store,
                entry: Some(ret),
            }
        }
    }
}

/// Signing-box `seal_block` operation: looks up `block.slot` first and returns any
/// existing entry without signing. Only if empty, checks `n != 0`,
/// `slot >= 1`, own slot, `window_open`, and key present, then signs, verifies
/// under `key_for(me, block.key_index)`, and commits with `seal_with`.
pub fn seal_block<C: Crypto>(
    n: u64,
    me: u64,
    window_open: bool,
    sk: Option<Hash>,
    crypto: &C,
    store: SealStore,
    block: Block,
) -> SealResult {
    match seal_lookup(&store, block.slot) {
        Some(existing) => SealResult {
            store,
            entry: Some(existing),
        },
        None => {
            if n == 0
                || block.slot == 0
                || producer_for_slot(n, block.slot) != me
                || !window_open
            {
                return SealResult { store, entry: None };
            }
            let secret = match sk {
                Some(k) => k,
                None => return SealResult { store, entry: None },
            };
            let sig = crypto.sign(&secret, &block);
            let pk = crypto.key_for(producer_for_slot(n, block.slot), block.key_index);
            if crypto.verify(&pk, &block, &sig) {
                seal_with(store, block, sig)
            } else {
                SealResult { store, entry: None }
            }
        }
    }
}

/// Step 6 of a certified production run: check that `sealed` extends
/// `(cert, suffix)` (slot after tip, `prev` = tip id, `height` = tip height + 1,
/// recomputed `id` from fields and tip signature, verifying signature,
/// extended suffix valid against the certificate's claim and mode rule), then
/// append it to `suffix`.
pub fn attach_sealed_deployed<C: CryptoD>(
    n: u64,
    mode: &SelectMode,
    crypto: &C,
    cert: Hash,
    suffix: SignedChain,
    sealed: SignedBlock,
) -> Option<CertifiedChain> {
    if n == 0 || n > 0x7fff_ffff_ffff_fffeu64 {
        return None;
    }
    if sealed.block.slot == 0xffff_ffff_ffff_ffffu64
        || n > 0xffff_ffff_ffff_ffffu64 - 1 - sealed.block.slot
    {
        return None;
    }
    let st = crypto.cert_state(&cert);
    if st.tip_slot > 0xffff_ffff_ffff_fffdu64 || st.tip_height == 0xffff_ffff_ffff_ffffu64 {
        return None;
    }
    let tip_s = signed_tip_slot_from(st.tip_slot, &suffix);
    if sealed.block.slot <= tip_s {
        return None;
    }
    let tip_h = signed_tip_height_from(st.tip_height, &suffix);
    if sealed.block.height == 0 || sealed.block.height - 1 != tip_h {
        return None;
    }
    let st_tip_id = Hash {
        a: st.tip_id.a,
        b: st.tip_id.b,
        c: st.tip_id.c,
        d: st.tip_id.d,
    };
    let tip_i = signed_tip_id_from(st_tip_id, &suffix);
    let prev_ok = match &sealed.block.prev {
        Some(p) => hash_eq(p, &tip_i),
        None => false,
    };
    if !prev_ok {
        return None;
    }
    let tip_sig = signed_tip_sig_from(crypto.cert_tip_sig(&cert), &suffix);
    let expected_id = crypto.block_id(
        sealed.block.slot,
        sealed.block.height,
        sealed.block.prev,
        Some(tip_sig),
        &sealed.block.contents_hash,
        sealed.block.key_index,
    );
    if !hash_eq(&sealed.block.id, &expected_id) {
        return None;
    }
    let pk = crypto.key_for(producer_for_slot(n, sealed.block.slot), sealed.block.key_index);
    if !crypto.verify(&pk, &sealed.block, &sealed.sig) {
        return None;
    }
    let extended = append_block(strip_sigs(&suffix), clone_block(&sealed.block));
    if !suffix_and_mode_ok(n, mode, crypto, &cert, &st, &extended) {
        return None;
    }
    let new_suffix = append_signed(suffix, sealed.block, sealed.sig);
    Some(CertifiedChain::CC(cert, new_suffix))
}

/// Outcome of one box-backed certified production run.
pub enum ProduceOutcome {
    Rejected,
    NotSealed,
    AttachFailed,
    Done(CertifiedChain),
}

/// Result of `produce_with_box`: the updated box store and run outcome.
pub struct ProduceBoxResult {
    pub store: SealStore,
    pub outcome: ProduceOutcome,
}

/// One crash-free certified production run: propose, seal in the signing box,
/// and attach the sealed block to `(cert, suffix)`.
pub fn produce_with_box<C: CryptoD>(
    n: u64,
    me: u64,
    at_slot: u64,
    mode: &SelectMode,
    own_ki: u64,
    contents_hash: Hash,
    window_open: bool,
    sk: Option<Hash>,
    crypto: &C,
    store: SealStore,
    cert: Hash,
    suffix: SignedChain,
) -> ProduceBoxResult {
    let cand = match propose_block_deployed(
        n,
        me,
        at_slot,
        mode,
        own_ki,
        contents_hash,
        crypto,
        &cert,
        &suffix,
    ) {
        Some(b) => b,
        None => {
            return ProduceBoxResult {
                store,
                outcome: ProduceOutcome::Rejected,
            };
        }
    };
    let sealed = seal_block(n, me, window_open, sk, crypto, store, cand);
    let sb = match sealed.entry {
        Some(entry) => entry,
        None => {
            return ProduceBoxResult {
                store: sealed.store,
                outcome: ProduceOutcome::NotSealed,
            };
        }
    };
    match attach_sealed_deployed(n, mode, crypto, cert, suffix, sb) {
        Some(cc) => ProduceBoxResult {
            store: sealed.store,
            outcome: ProduceOutcome::Done(cc),
        },
        None => ProduceBoxResult {
            store: sealed.store,
            outcome: ProduceOutcome::AttachFailed,
        },
    }
}
