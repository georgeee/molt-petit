//! Integration of the Molt Petit consensus (`molt_petit`) with a plonky2
//! signed key-rotation chain.
//!
//! The current design is the fold certificate ([`fold_circuit`],
//! [`fold_crypto`]: SPHINCS+ or XMSS with cold-root delegation). The points
//! below describe the older whole-chain demo.
//!
//! * Hashing is **Poseidon** over Goldilocks throughout (block ids, payload
//!   commitments, signature/key material).
//! * A block signature is a plonky2 proof of knowledge of the secret key
//!   behind `pk = Poseidon(sk)[0]` ([`pok`]); [`spec`] checks the co-signers of
//!   a rotation the same way, inside the circuit. The Lamport-over-Poseidon
//!   modules [`pq_sig`] and [`pq_chain`] are an earlier experiment.
//! * Each consensus block's content is **one** key-rotation transition
//!   (`old_pk -> new_pk` in a fixed-capacity key set, [`keyset`]), and the
//!   block's `contents_hash` is the **Poseidon digest of that transition**.
//! * The certificate is one plonky2 proof of [`spec::run`] over the whole chain.
//!
//! The consensus rule itself comes from the `molt_petit` crate (the Rust
//! reference that is mechanically extracted to Lean). This crate adds the
//! prototype circuits, the cryptographic back ends, the benchmark (`bench`)
//! and the demo (`keyrot_demo`, `src/main.rs`).

pub mod backend;
pub mod chain;
pub mod es256;
pub mod fold_circuit;
pub mod fold_crypto;
pub mod crypto;
pub mod keyset;
pub mod leaf_store;
pub mod mp_circuit;
pub mod pok;
pub mod poseidon_util;
pub mod pq_chain;
pub mod pq_sig;
pub mod spec;
pub mod sphincs;
pub mod types;
pub mod xmss;

/// Sender-side conversion from a local `SignedChain` to an ID-free `WireSignedChain`
/// (kept outside the Aeneas-extracted `molt_petit` library crate).
pub fn to_wire_signed_chain(sc: &molt_petit::SignedChain) -> molt_petit::WireSignedChain {
    match sc {
        molt_petit::SignedChain::SNil => molt_petit::WireSignedChain::WNil,
        molt_petit::SignedChain::SCons(b, sig, tl) => molt_petit::WireSignedChain::WCons(
            molt_petit::WireBlock {
                slot: b.slot,
                height: b.height,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            },
            *sig,
            Box::new(to_wire_signed_chain(tl)),
        ),
    }
}
