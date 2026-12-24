//! Unit tests for `pub(crate)` internal selection functions (`select_chain`,
//! `select_chain_list`, `select_signed_chain`, `select_certified_chain`,
//! `select_deployed`) moved from `tests/select_chain.rs` after narrowing those
//! functions to `pub(crate)`.
//!
//! Because this module is gated by `#[cfg(test)]`, `charon cargo --preset=aeneas`
//! (which compiles the library target without `--cfg test`) does not see it and
//! extraction output is unaffected.

use super::*;

fn h(v: u64) -> Hash {
    Hash { a: v, b: 0, c: 0, d: 0 }
}

fn hg(v: u64) -> HashG<u64> {
    HashG { a: v, b: 0, c: 0, d: 0 }
}

fn mk_block(slot: u64, height: u64, prev: Option<Hash>, id: u64, key_index: u64) -> Block {
    Block {
        slot,
        height,
        prev,
        id: h(id),
        contents_hash: h(100 + id),
        key_index,
    }
}

fn mk_chain(blocks: &[Block]) -> Chain {
    let mut c = Chain::Nil;
    for b in blocks.iter().rev() {
        c = Chain::Cons(
            Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            },
            Box::new(c),
        );
    }
    c
}

fn mk_signed(blocks: &[Block], sig_tag: u64) -> SignedChain {
    let mut sc = SignedChain::SNil;
    for b in blocks.iter().rev() {
        sc = SignedChain::SCons(
            Block {
                slot: b.slot,
                height: b.height,
                prev: b.prev,
                id: b.id,
                contents_hash: b.contents_hash,
                key_index: b.key_index,
            },
            h(sig_tag),
            Box::new(sc),
        );
    }
    sc
}

struct MockCrypto {
    n: u64,
    valid_sig_tag: u64,
    valid_cert_tag: u64,
}

impl Crypto for MockCrypto {
    fn verify(&self, _key: &Hash, _b: &Block, sig: &Hash) -> bool {
        sig.a == self.valid_sig_tag
    }
    fn key_for(&self, i: u64, j: u64) -> Hash {
        h(1000 + i * 10 + j)
    }
    fn sign(&self, _sk: &Hash, _b: &Block) -> Hash {
        h(self.valid_sig_tag)
    }
    fn cert_verify(&self, cert: &Hash) -> bool {
        cert.a == self.valid_cert_tag || cert.a == self.valid_cert_tag + 1
    }
    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        if cert.a == self.valid_cert_tag + 1 {
            // Higher tip claim (slot 2, height 2)
            CertClaim {
                tip_slot: 2,
                tip_height: 2,
                tip_id: h(2),
                tail: mk_chain(&[
                    mk_block(0, 0, None, 10, 0),
                    mk_block(1, 1, Some(h(10)), 1, 0),
                    mk_block(2, 2, Some(h(1)), 2, 0),
                ]),
            }
        } else {
            // Base claim (slot 0, height 0)
            CertClaim {
                tip_slot: 0,
                tip_height: 0,
                tip_id: h(10),
                tail: mk_chain(&[mk_block(0, 0, None, 10, 0)]),
            }
        }
    }
}

impl CryptoD for MockCrypto {
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        _prev: Option<Hash>,
        _parent_sig: Option<Hash>,
        _contents_hash: &Hash,
        _key_index: u64,
    ) -> Hash {
        // Deterministic id matching mk_block(slot, height, ..., slot + 10, ...)
        let _ = (self.n, height);
        h(slot + 10)
    }
    fn cert_tip_sig(&self, _cert: &Hash) -> Hash {
        h(self.valid_sig_tag)
    }
    fn cert_state(&self, cert: &Hash) -> CertStateG<u64> {
        if cert.a == self.valid_cert_tag + 1 {
            CertStateG {
                tip_id: hg(12),
                tip_slot: 2,
                tip_height: 2,
                tail: TailG::TCons(1, 0, Box::new(TailG::TCons(1, 1, Box::new(TailG::TCons(1, 2, Box::new(TailG::TNil)))))),
            }
        } else {
            CertStateG {
                tip_id: hg(10),
                tip_slot: 0,
                tip_height: 0,
                tail: TailG::TCons(1, 0, Box::new(TailG::TNil)),
            }
        }
    }
    fn cert_floors_state(&self, _cert: &Hash) -> FloorsG<u64> {
        // For n = 1
        FloorsG::FCons(0, Box::new(FloorsG::FNil))
    }
    fn cert_gen(&self, _cert: &Hash) -> u64 {
        0
    }
}

#[test]
fn test_select_chain_modes_and_tie_breaking() {
    // Use n = 3 (quorum = 2) so a 3-block chain can legitimately skip 1 slot in [0, 3].
    let n = 3;
    let delta = 10;
    let now = 5;
    let g = mk_block(0, 0, None, 10, 0);

    let cur_len2 = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    let cand_len3_early = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
        mk_block(2, 2, Some(h(11)), 12, 0),
    ]);
    let cand_len3_late = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
        mk_block(3, 2, Some(h(11)), 13, 0),
    ]);

    // Longer chain wins
    let res = select_chain(n, delta, now, &SelectMode::Plain, &g, cur_len2, cand_len3_early);
    assert_eq!(chain_len(&res), 3);

    // Equal length, later tip wins
    let res2 = select_chain(n, delta, now, &SelectMode::Plain, &g, res, cand_len3_late);
    assert_eq!(tip_slot_from(0, &res2), 3);

    // Equal length, earlier or equal tip keeps cur
    let cand_len3_early2 = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
        mk_block(2, 2, Some(h(11)), 12, 0),
    ]);
    let res3 = select_chain(n, delta, now, &SelectMode::Plain, &g, res2, cand_len3_early2);
    assert_eq!(tip_slot_from(0, &res3), 3);

    // KeyMono, Sched(era), Lock all accept valid key_index=0 blocks for n=1
    for mode in [
        SelectMode::KeyMono,
        SelectMode::Sched(2),
        SelectMode::Lock,
    ] {
        let c0 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
        let c1 = mk_chain(&[
            mk_block(0, 0, None, 10, 0),
            mk_block(1, 1, Some(h(10)), 11, 0),
        ]);
        let r = select_chain(1, delta, now, &mode, &g, c0, c1);
        assert_eq!(chain_len(&r), 2);
    }

    // Mode-violation rejections (each candidate passes valid_chain, head_eq, timing, and length)
    // 1. KeyMono rejects key_index decrease on same producer (n = 1)
    let g_k1 = mk_block(0, 0, None, 10, 1);
    let cur_k1 = mk_chain(&[mk_block(0, 0, None, 10, 1)]);
    let cand_k_dec = mk_chain(&[
        mk_block(0, 0, None, 10, 1),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    assert_eq!(
        chain_len(&select_chain(1, delta, now, &SelectMode::KeyMono, &g_k1, cur_k1, cand_k_dec)),
        1
    );

    // 2. Sched(era) rejects slot / era > key_index and era = 0
    let cur_s = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let cand_s_bad = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
        mk_block(2, 2, Some(h(11)), 12, 0), // 2 / 2 = 1 > key_index 0
    ]);
    assert_eq!(
        chain_len(&select_chain(1, delta, now, &SelectMode::Sched(2), &g, cur_s, cand_s_bad)),
        1
    );
    let cur_s0 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let cand_s0 = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    assert_eq!(
        chain_len(&select_chain(1, delta, now, &SelectMode::Sched(0), &g, cur_s0, cand_s0)),
        1
    );

    // 3. Lock rejects same-grid key_index mismatch (n = 2: 0/2 == 1/2, so key_index must match)
    let cur_l = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let cand_l_bad = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 1),
    ]);
    assert_eq!(
        chain_len(&select_chain(2, delta, now, &SelectMode::Lock, &g, cur_l, cand_l_bad)),
        1
    );
}

#[test]
fn test_select_chain_gates() {
    let n = 1;
    let g = mk_block(0, 0, None, 10, 0);
    let cur = mk_chain(&[mk_block(0, 0, None, 10, 0)]);

    // Future tip rejected as the SOLE rejecting check:
    // cand [slot 0, slot 1] passes valid_chain(1, _), head_eq, recent_ok(0, 10, 1),
    // startup_ok(1, 10, 0, 1), and chain_better; only cand_tip (1) <= now (0) fails.
    let cand_future = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    assert!(valid_chain(n, &cand_future));
    let r_future = select_chain(n, 10, 0, &SelectMode::Plain, &g, cur, cand_future);
    assert_eq!(chain_len(&r_future), 1);

    // Recency rejected (now = 20 > tip + delta = 1 + 10)
    let cur2 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let cand_stale = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    let r_stale = select_chain(n, 10, 20, &SelectMode::Plain, &g, cur2, cand_stale);
    assert_eq!(chain_len(&r_stale), 1);

    // Wrong genesis rejected
    let cur3 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let cand_bad_g = mk_chain(&[
        mk_block(0, 0, None, 999, 0),
        mk_block(1, 1, Some(h(999)), 11, 0),
    ]);
    let r_bad_g = select_chain(n, 10, 5, &SelectMode::Plain, &g, cur3, cand_bad_g);
    assert_eq!(chain_len(&r_bad_g), 1);

    // Startup guard as the SOLE rejecting check:
    // n = 3, delta = 3, now = 3, tip = 0: recent_ok(3, 3, 0) passes (3 - 0 <= 3),
    // valid_chain/head_eq/cand_tip<=now/chain_better all pass; only startup_ok(3, 3, 3, 0) rejects.
    let g3 = mk_block(0, 0, None, 10, 0);
    let cur4 = Chain::Nil;
    let cand_tip0 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    assert!(valid_chain(3, &cand_tip0));
    assert!(recent_ok(3, 3, 0));
    let r_guard = select_chain(3, 3, 3, &SelectMode::Plain, &g3, cur4, cand_tip0);
    assert_eq!(chain_len(&r_guard), 0);

    assert!(startup_ok(3, 1, 3, 0));

    let cur6 = Chain::Nil;
    let cand_tip0_c = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let r_bypass_now = select_chain(3, 2, 2, &SelectMode::Plain, &g3, cur6, cand_tip0_c);
    assert_eq!(chain_len(&r_bypass_now), 1);
}

#[test]
fn test_select_signed_chain_and_list() {
    let crypto = MockCrypto {
        n: 1,
        valid_sig_tag: 77,
        valid_cert_tag: 500,
    };
    let g = mk_block(0, 0, None, 10, 0);
    let b0 = mk_block(0, 0, None, 10, 0);
    let b1 = mk_block(1, 1, Some(h(10)), 11, 0);

    let cur = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let bad_sig = mk_signed(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ], 88);
    let res_bad = select_signed_chain(1, 10, 5, &SelectMode::Plain, &g, &crypto, cur, bad_sig);
    assert_eq!(chain_len(&res_bad), 1);

    let good_sig = mk_signed(&[b0, b1], 77);
    let res_good = select_signed_chain(1, 10, 5, &SelectMode::Plain, &g, &crypto, res_bad, good_sig);
    assert_eq!(chain_len(&res_good), 2);

    // select_chain_list fold
    let c0 = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let c1 = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
    ]);
    let c2 = mk_chain(&[
        mk_block(0, 0, None, 10, 0),
        mk_block(1, 1, Some(h(10)), 11, 0),
        mk_block(2, 2, Some(h(11)), 12, 0),
    ]);
    let list = ChainList::CCons(c1, Box::new(ChainList::CCons(c2, Box::new(ChainList::CNil))));
    let folded = select_chain_list(1, 10, 5, &SelectMode::Plain, &g, c0, list);
    assert_eq!(chain_len(&folded), 3);
}

#[test]
fn test_select_certified_and_deployed() {
    let crypto = MockCrypto {
        n: 1,
        valid_sig_tag: 77,
        valid_cert_tag: 500,
    };
    let sfx1 = mk_signed(&[mk_block(1, 1, Some(h(10)), 11, 0)], 77);
    let sfx2 = mk_signed(
        &[
            mk_block(1, 1, Some(h(10)), 11, 0),
            mk_block(2, 2, Some(h(11)), 12, 0),
        ],
        77,
    );

    // Invalid cur replaced by valid CC
    let cur_inv = CertifiedChain::Invalid;
    let cand1 = CertifiedChain::CC(h(500), sfx1);
    let res1 = select_certified_chain(1, 5, &crypto, cur_inv, cand1);
    match res1 {
        CertifiedChain::CC(_, _) => {}
        CertifiedChain::Invalid => panic!("expected valid CC"),
    }

    // Invalid cand keeps cur
    let res2 = select_certified_chain(1, 5, &crypto, res1, CertifiedChain::Invalid);
    match res2 {
        CertifiedChain::CC(_, _) => {}
        CertifiedChain::Invalid => panic!("expected valid CC"),
    }

    // Taller CC wins
    let cand2 = CertifiedChain::CC(h(500), sfx2);
    let res3 = select_certified_chain(1, 5, &crypto, res2, cand2);
    match res3 {
        CertifiedChain::CC(_, sc) => match sc {
            SignedChain::SCons(_, _, tl) => match *tl {
                SignedChain::SCons(_, _, _) => {}
                SignedChain::SNil => panic!("expected 2-block suffix"),
            },
            SignedChain::SNil => panic!("expected non-empty suffix"),
        },
        CertifiedChain::Invalid => panic!("expected valid CC"),
    }

    // Deployed selection across modes
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(2),
        SelectMode::Lock,
    ] {
        let d_sfx = mk_signed(&[mk_block(1, 1, Some(h(10)), 11, 0)], 77);
        let d_cand = CertifiedChain::CC(h(500), d_sfx);
        let d_res = select_deployed(1, 10, 5, &mode, &crypto, CertifiedChain::Invalid, d_cand);
        match d_res {
            CertifiedChain::CC(_, _) => {}
            CertifiedChain::Invalid => panic!("expected deployed CC"),
        }
    }
}

#[test]
fn test_boundary_no_panic() {
    let g = mk_block(0, 0, None, 10, 0);
    // u64::MAX now/delta should not panic on Nil or on valid non-empty chains reaching recent_ok/startup_ok
    let r = select_chain(1, u64::MAX, u64::MAX, &SelectMode::Plain, &g, Chain::Nil, Chain::Nil);
    assert_eq!(chain_len(&r), 0);

    let cand_max = mk_chain(&[mk_block(0, 0, None, 10, 0)]);
    let r_max = select_chain(1, u64::MAX, u64::MAX, &SelectMode::Plain, &g, Chain::Nil, cand_max);
    assert_eq!(chain_len(&r_max), 1);

    // n = 0 with Nil chains should not panic
    let r0 = select_chain(0, 10, 5, &SelectMode::Plain, &g, Chain::Nil, Chain::Nil);
    assert_eq!(chain_len(&r0), 0);
}

#[test]
fn test_q1_links_to_claim_tip_height_u64_max_rejected() {
    let cl = CertClaim {
        tip_slot: 5,
        tip_height: u64::MAX,
        tip_id: h(10),
        tail: Chain::Nil,
    };
    let s1 = mk_block(0, 0, Some(h(10)), 11, 0);
    assert!(!links_to_claim(&cl, &s1));
}
