//! Regression test for #14: the validator must never wrap on overflow.
//!
//! The Lean theorems are about the extracted code, where a u64 overflow is
//! `fail .integerOverflow`, never an acceptance. A wrapping build would let
//! `t + 1` wrap to 0 for a tip at `u64::MAX` and skip every density check.
//! Run under `cargo test --release` (as `nix flake check`'s `keyrot` does),
//! this checks that the release profile keeps overflow checks on.

use molt_petit::{valid_chain, Block, Chain, Hash};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn h(x: u64) -> Hash {
    Hash { a: x, b: 0, c: 0, d: 0 }
}

fn block(slot: u64, height: u64, prev: Option<Hash>, id: u64) -> Block {
    Block { slot, height, prev, id: h(id), contents_hash: h(0), key_index: 0 }
}

#[test]
fn arithmetic_overflow_panics_in_this_profile() {
    let x = std::hint::black_box(u64::MAX);
    assert!(catch_unwind(|| x + 1).is_err(), "u64 overflow wrapped: overflow-checks is off");
}

#[test]
fn tip_at_u64_max_is_never_accepted() {
    // Genesis at slot 0, then one block at slot u64::MAX: every window in
    // between is empty, so the chain is not dense and must not be accepted.
    let tip = block(u64::MAX, 1, Some(h(1)), 2);
    let c = Chain::Cons(block(0, 0, None, 1), Box::new(Chain::Cons(tip, Box::new(Chain::Nil))));
    let r = catch_unwind(AssertUnwindSafe(|| valid_chain(7, &c)));
    assert!(!matches!(r, Ok(true)), "a sparse chain with tip slot u64::MAX was accepted");
}
