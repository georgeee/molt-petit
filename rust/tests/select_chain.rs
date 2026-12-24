use std::cell::RefCell;
use std::collections::HashMap;

use molt_petit::{
    chain_len, child_ok, claim_of_state, hash_eq, producer_for_slot, recent_ok,
    select_deployed_wire, select_wire_chain, select_wire_chain_list, startup_ok, tip_slot_from,
    valid_chain, validate_deployed_k_wire, validate_deployed_lock_wire,
    validate_deployed_sched_wire, validate_deployed_wire, validate_suffix, Block, CertClaim,
    CertStateG, CertifiedChain, Chain, Crypto, CryptoD, FloorsG, Hash, HashG, SelectMode,
    SignedChain, TailG, WireBlock, WireCertifiedChain, WireChainList, WireSignedChain,
};

fn h(v: u64) -> Hash {
    Hash { a: v, b: 0, c: 0, d: 0 }
}

fn hg(h: Hash) -> HashG<u64> {
    HashG { a: h.a, b: h.b, c: h.c, d: h.d }
}

fn hkey(x: &Hash) -> (u64, u64, u64, u64) {
    (x.a, x.b, x.c, x.d)
}

fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Deterministic 256-bit mixing hash over an arbitrary slice of `u64` words.
fn hash_words(words: &[u64]) -> Hash {
    let mut s = [
        0x243f_6a88_85a3_08d3u64,
        0x1319_8a2e_0370_7344u64,
        0xa409_3822_299f_31d0u64,
        0x082e_fa98_ec4e_6c89u64,
    ];
    for (idx, &w) in words.iter().enumerate() {
        let lane = idx & 3;
        s[lane] = mix64(s[lane] ^ w ^ ((idx as u64).wrapping_mul(0x517c_c1b7_2722_0a95)));
        s[(lane + 1) & 3] = s[(lane + 1) & 3].wrapping_add(s[lane].rotate_left(17));
        s[(lane + 2) & 3] ^= s[(lane + 1) & 3].rotate_left(29);
        s[(lane + 3) & 3] = mix64(s[(lane + 3) & 3].wrapping_add(s[(lane + 2) & 3]));
    }
    for r in 0..4u64 {
        s[0] = mix64(s[0] ^ s[3].wrapping_add(r));
        s[1] = mix64(s[1] ^ s[0].rotate_left(13));
        s[2] = mix64(s[2] ^ s[1].rotate_left(23));
        s[3] = mix64(s[3] ^ s[2].rotate_left(37));
    }
    Hash { a: s[0], b: s[1], c: s[2], d: s[3] }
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

fn clone_tail(t: &TailG<u64>) -> TailG<u64> {
    match t {
        TailG::TNil => TailG::TNil,
        TailG::TCons(f, s, tl) => TailG::TCons(*f, *s, Box::new(clone_tail(tl))),
    }
}

fn clone_floors(fl: &FloorsG<u64>) -> FloorsG<u64> {
    match fl {
        FloorsG::FNil => FloorsG::FNil,
        FloorsG::FCons(f, tl) => FloorsG::FCons(*f, Box::new(clone_floors(tl))),
    }
}

fn mk_floors_zero(n: u64) -> FloorsG<u64> {
    let mut fl = FloorsG::FNil;
    for _ in 0..n {
        fl = FloorsG::FCons(0, Box::new(fl));
    }
    fl
}

fn mk_tail_from_slots(slots: &[u64]) -> TailG<u64> {
    let mut t = TailG::TNil;
    for &s in slots.iter().rev() {
        t = TailG::TCons(1, s, Box::new(t));
    }
    t
}

/// Sender-side conversion from `SignedChain` to `WireSignedChain` (strips `prev` and `id`).
fn to_wire_signed_chain(sc: &SignedChain) -> WireSignedChain {
    match sc {
        SignedChain::SNil => WireSignedChain::WNil,
        SignedChain::SCons(b, sig, tl) => WireSignedChain::WCons(
            WireBlock {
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

fn to_wire_certified_chain(cc: &CertifiedChain) -> WireCertifiedChain {
    match cc {
        CertifiedChain::Invalid => WireCertifiedChain::WInvalid,
        CertifiedChain::CC(cert, sfx) => WireCertifiedChain::WCC(*cert, to_wire_signed_chain(sfx)),
    }
}

fn clone_wire_signed_chain(wc: &WireSignedChain) -> WireSignedChain {
    match wc {
        WireSignedChain::WNil => WireSignedChain::WNil,
        WireSignedChain::WCons(wb, sig, tl) => WireSignedChain::WCons(
            WireBlock {
                slot: wb.slot,
                height: wb.height,
                contents_hash: wb.contents_hash,
                key_index: wb.key_index,
            },
            *sig,
            Box::new(clone_wire_signed_chain(tl)),
        ),
    }
}

fn mk_chain(blocks: &[Block]) -> Chain {
    let mut c = Chain::Nil;
    for b in blocks.iter().rev() {
        c = Chain::Cons(clone_block(b), Box::new(c));
    }
    c
}

fn mk_signed(items: &[(Block, Hash)]) -> SignedChain {
    let mut sc = SignedChain::SNil;
    for (b, sig) in items.iter().rev() {
        sc = SignedChain::SCons(clone_block(b), *sig, Box::new(sc));
    }
    sc
}

fn mk_wire(items: &[(WireBlock, Hash)]) -> WireSignedChain {
    let mut wc = WireSignedChain::WNil;
    for (wb, sig) in items.iter().rev() {
        wc = WireSignedChain::WCons(
            WireBlock {
                slot: wb.slot,
                height: wb.height,
                contents_hash: wb.contents_hash,
                key_index: wb.key_index,
            },
            *sig,
            Box::new(wc),
        );
    }
    wc
}

struct StrongCert {
    valid: bool,
    tip_sig: Hash,
    tip_id: Hash,
    tip_slot: u64,
    tip_height: u64,
    tail: TailG<u64>,
    floors: FloorsG<u64>,
    gen_val: u64,
}

/// Cryptographic mock whose `block_id` binds every field + `parent_sig` and whose
/// `verify` binds `key`, every `Block` field (including recomputed `prev` and `id`),
/// and `sig`.
struct StrongCrypto {
    n: u64,
    certs: RefCell<HashMap<(u64, u64, u64, u64), StrongCert>>,
}

impl StrongCrypto {
    fn new(n: u64) -> Self {
        Self {
            n,
            certs: RefCell::new(HashMap::new()),
        }
    }

    fn sk_for(i: u64, j: u64) -> Hash {
        Hash { a: i, b: j, c: 0x534B_504B, d: 0x01 }
    }

    fn register_cert(
        &self,
        cert: Hash,
        tip_sig: Hash,
        tip_block: &Block,
        tail_slots: &[u64],
        floors: FloorsG<u64>,
        gen_val: u64,
    ) {
        self.certs.borrow_mut().insert(
            hkey(&cert),
            StrongCert {
                valid: true,
                tip_sig,
                tip_id: tip_block.id,
                tip_slot: tip_block.slot,
                tip_height: tip_block.height,
                tail: mk_tail_from_slots(tail_slots),
                floors,
                gen_val,
            },
        );
    }

    fn make_genesis(&self, slot: u64, contents_hash: Hash, key_index: u64) -> (Block, Hash) {
        let id = self.block_id(slot, 0, None, None, &contents_hash, key_index);
        let g = Block {
            slot,
            height: 0,
            prev: None,
            id,
            contents_hash,
            key_index,
        };
        let sk = Self::sk_for(producer_for_slot(self.n, slot), key_index);
        let g_sig = self.sign(&sk, &g);
        (g, g_sig)
    }

    fn make_child(
        &self,
        parent: &Block,
        parent_sig: &Hash,
        slot: u64,
        contents_hash: Hash,
        key_index: u64,
    ) -> (Block, Hash) {
        let height = parent.height + 1;
        let prev = Some(parent.id);
        let id = self.block_id(slot, height, prev, Some(*parent_sig), &contents_hash, key_index);
        let b = Block {
            slot,
            height,
            prev,
            id,
            contents_hash,
            key_index,
        };
        let sk = Self::sk_for(producer_for_slot(self.n, slot), key_index);
        let sig = self.sign(&sk, &b);
        (b, sig)
    }

    fn build_post_genesis_wire(
        &self,
        g: &Block,
        g_sig: &Hash,
        specs: &[(u64, Hash, u64)],
    ) -> (Vec<(Block, Hash)>, WireSignedChain) {
        let mut parent = clone_block(g);
        let mut parent_sig = *g_sig;
        let mut pairs = Vec::with_capacity(specs.len());
        for &(slot, contents_hash, key_index) in specs {
            let (b, sig) = self.make_child(&parent, &parent_sig, slot, contents_hash, key_index);
            parent = clone_block(&b);
            parent_sig = sig;
            pairs.push((b, sig));
        }
        let sc = mk_signed(&pairs);
        let wc = to_wire_signed_chain(&sc);
        (pairs, wc)
    }
}

impl Crypto for StrongCrypto {
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool {
        let (has_prev, prev) = match b.prev {
            Some(p) => (1u64, p),
            None => (0u64, h(0)),
        };
        let expected = hash_words(&[
            0x5349_4701,
            key.a,
            key.b,
            key.c,
            key.d,
            b.slot,
            b.height,
            has_prev,
            prev.a,
            prev.b,
            prev.c,
            prev.d,
            b.id.a,
            b.id.b,
            b.id.c,
            b.id.d,
            b.contents_hash.a,
            b.contents_hash.b,
            b.contents_hash.c,
            b.contents_hash.d,
            b.key_index,
        ]);
        hash_eq(sig, &expected)
    }

    fn key_for(&self, i: u64, j: u64) -> Hash {
        hash_words(&[0x4B45_5901, i, j])
    }

    fn sign(&self, sk: &Hash, b: &Block) -> Hash {
        let key = self.key_for(sk.a, sk.b);
        let (has_prev, prev) = match b.prev {
            Some(p) => (1u64, p),
            None => (0u64, h(0)),
        };
        hash_words(&[
            0x5349_4701,
            key.a,
            key.b,
            key.c,
            key.d,
            b.slot,
            b.height,
            has_prev,
            prev.a,
            prev.b,
            prev.c,
            prev.d,
            b.id.a,
            b.id.b,
            b.id.c,
            b.id.d,
            b.contents_hash.a,
            b.contents_hash.b,
            b.contents_hash.c,
            b.contents_hash.d,
            b.key_index,
        ])
    }

    fn cert_verify(&self, cert: &Hash) -> bool {
        self.certs.borrow().get(&hkey(cert)).is_some_and(|c| c.valid)
    }

    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        claim_of_state(self.n, &self.cert_state(cert))
    }
}

impl CryptoD for StrongCrypto {
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        prev: Option<Hash>,
        parent_sig: Option<Hash>,
        contents_hash: &Hash,
        key_index: u64,
    ) -> Hash {
        let (has_prev, p) = match prev {
            Some(x) => (1u64, x),
            None => (0u64, h(0)),
        };
        let (has_psig, ps) = match parent_sig {
            Some(x) => (1u64, x),
            None => (0u64, h(0)),
        };
        hash_words(&[
            0x4249_4401,
            slot,
            height,
            has_prev,
            p.a,
            p.b,
            p.c,
            p.d,
            has_psig,
            ps.a,
            ps.b,
            ps.c,
            ps.d,
            contents_hash.a,
            contents_hash.b,
            contents_hash.c,
            contents_hash.d,
            key_index,
        ])
    }

    fn cert_tip_sig(&self, cert: &Hash) -> Hash {
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| c.tip_sig)
            .unwrap_or_else(|| h(0))
    }

    fn cert_state(&self, cert: &Hash) -> CertStateG<u64> {
        let table = self.certs.borrow();
        match table.get(&hkey(cert)) {
            Some(c) => CertStateG {
                tip_id: hg(c.tip_id),
                tip_slot: c.tip_slot,
                tip_height: c.tip_height,
                tail: clone_tail(&c.tail),
            },
            None => CertStateG {
                tip_id: hg(h(0)),
                tip_slot: 0,
                tip_height: 0,
                tail: TailG::TNil,
            },
        }
    }

    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64> {
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| clone_floors(&c.floors))
            .unwrap_or(FloorsG::FNil)
    }

    fn cert_gen(&self, cert: &Hash) -> u64 {
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| c.gen_val)
            .unwrap_or(0)
    }
}

fn wire_from_blocks(pairs: &[(Block, Hash)]) -> WireSignedChain {
    let items: Vec<(WireBlock, Hash)> = pairs
        .iter()
        .map(|(b, sig)| {
            (
                WireBlock {
                    slot: b.slot,
                    height: b.height,
                    contents_hash: b.contents_hash,
                    key_index: b.key_index,
                },
                *sig,
            )
        })
        .collect();
    mk_wire(&items)
}

#[test]
fn test_strong_crypto_binds_all_fields() {
    let crypto = StrongCrypto::new(3);
    let ch = Hash { a: 11, b: 22, c: 33, d: 44 };
    let prev = Some(Hash { a: 1, b: 2, c: 3, d: 4 });
    let psig = Some(Hash { a: 5, b: 6, c: 7, d: 8 });
    let base_id = crypto.block_id(7, 3, prev, psig, &ch, 2);

    // Every argument and limb to block_id must change the resulting id.
    assert!(!hash_eq(&base_id, &crypto.block_id(8, 3, prev, psig, &ch, 2)));
    assert!(!hash_eq(&base_id, &crypto.block_id(7, 4, prev, psig, &ch, 2)));
    assert!(!hash_eq(&base_id, &crypto.block_id(7, 3, None, psig, &ch, 2)));
    assert!(!hash_eq(
        &base_id,
        &crypto.block_id(7, 3, Some(Hash { a: 1, b: 2, c: 3, d: 99 }), psig, &ch, 2),
    ));
    assert!(!hash_eq(&base_id, &crypto.block_id(7, 3, prev, None, &ch, 2)));
    assert!(!hash_eq(
        &base_id,
        &crypto.block_id(7, 3, prev, Some(Hash { a: 5, b: 6, c: 7, d: 99 }), &ch, 2),
    ));
    assert!(!hash_eq(
        &base_id,
        &crypto.block_id(7, 3, prev, psig, &Hash { a: 11, b: 22, c: 33, d: 99 }, 2),
    ));
    assert!(!hash_eq(&base_id, &crypto.block_id(7, 3, prev, psig, &ch, 3)));

    // verify must bind key, every Block field, and sig.
    let blk = Block {
        slot: 7,
        height: 3,
        prev,
        id: base_id,
        contents_hash: ch,
        key_index: 2,
    };
    let pr = producer_for_slot(3, 7);
    let pk = crypto.key_for(pr, 2);
    let sig = crypto.sign(&StrongCrypto::sk_for(pr, 2), &blk);
    assert!(crypto.verify(&pk, &blk, &sig));

    assert!(!crypto.verify(&crypto.key_for((pr + 1) % 3, 2), &blk, &sig));
    assert!(!crypto.verify(&crypto.key_for(pr, 3), &blk, &sig));
    assert!(!crypto.verify(&pk, &Block { slot: 8, ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { height: 4, ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { prev: None, ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { prev: Some(h(999)), ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { id: h(999), ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { contents_hash: h(999), ..clone_block(&blk) }, &sig));
    assert!(!crypto.verify(&pk, &Block { key_index: 9, ..clone_block(&blk) }, &sig));
    let mut bad_sig = sig;
    bad_sig.a ^= 1;
    assert!(!crypto.verify(&pk, &blk, &bad_sig));
}

#[test]
fn test_select_wire_chain_modes_and_tie_breaking() {
    let n = 3;
    let delta = 10;
    let now = 5;
    let crypto3 = StrongCrypto::new(n);
    let (g, g_sig) = crypto3.make_genesis(0, h(100), 0);

    let (b_len2, _) = crypto3.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let mut cur_blocks = vec![clone_block(&g)];
    cur_blocks.push(clone_block(&b_len2[0].0));
    let cur_len2 = mk_chain(&cur_blocks);

    let (_, cand_len3_early) =
        crypto3.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0)]);
    let (_, cand_len3_late) =
        crypto3.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (3, h(103), 0)]);
    let (_, cand_len3_early2) =
        crypto3.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0)]);

    // Longer chain wins
    let res = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto3,
        cur_len2,
        cand_len3_early,
    );
    assert_eq!(chain_len(&res), 3);

    // Equal length, later tip wins
    let res2 = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto3,
        res,
        cand_len3_late,
    );
    assert_eq!(tip_slot_from(0, &res2), 3);

    // Equal length, earlier tip keeps cur
    let res3 = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto3,
        res2,
        cand_len3_early2,
    );
    assert_eq!(tip_slot_from(0, &res3), 3);

    // KeyMono, Sched(era), Lock all accept valid key_index=0 blocks for n=1
    let crypto1 = StrongCrypto::new(1);
    let (g1, g1_sig) = crypto1.make_genesis(0, h(200), 0);
    for mode in [
        SelectMode::KeyMono,
        SelectMode::Sched(2),
        SelectMode::Lock,
    ] {
        let c0 = mk_chain(&[clone_block(&g1)]);
        let (_, c1_wire) = crypto1.build_post_genesis_wire(&g1, &g1_sig, &[(1, h(201), 0)]);
        let r = select_wire_chain(1, delta, now, &mode, &g1, &g1_sig, &crypto1, c0, c1_wire);
        assert_eq!(chain_len(&r), 2);
    }

    // Mode-violation rejections (each candidate is honestly signed & valid_chain)
    // 1. KeyMono rejects key_index decrease on same producer (n = 1)
    let (g_k1, g_k1_sig) = crypto1.make_genesis(0, h(300), 1);
    let cur_k1 = mk_chain(&[clone_block(&g_k1)]);
    let (_, cand_k_dec) = crypto1.build_post_genesis_wire(&g_k1, &g_k1_sig, &[(1, h(301), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            1,
            delta,
            now,
            &SelectMode::KeyMono,
            &g_k1,
            &g_k1_sig,
            &crypto1,
            cur_k1,
            cand_k_dec,
        )),
        1
    );

    // 2. Sched(era) rejects slot / era > key_index and era = 0
    let cur_s = mk_chain(&[clone_block(&g1)]);
    let (_, cand_s_bad) =
        crypto1.build_post_genesis_wire(&g1, &g1_sig, &[(1, h(302), 0), (2, h(303), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            1,
            delta,
            now,
            &SelectMode::Sched(2),
            &g1,
            &g1_sig,
            &crypto1,
            cur_s,
            cand_s_bad,
        )),
        1
    );
    let cur_s0 = mk_chain(&[clone_block(&g1)]);
    let (_, cand_s0) = crypto1.build_post_genesis_wire(&g1, &g1_sig, &[(1, h(304), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            1,
            delta,
            now,
            &SelectMode::Sched(0),
            &g1,
            &g1_sig,
            &crypto1,
            cur_s0,
            cand_s0,
        )),
        1
    );

    // 3. Lock rejects same-grid key_index mismatch (n = 2: 0/2 == 1/2, so key_index must match)
    let crypto2 = StrongCrypto::new(2);
    let (g2, g2_sig) = crypto2.make_genesis(0, h(400), 0);
    let cur_l = mk_chain(&[clone_block(&g2)]);
    let (_, cand_l_bad) = crypto2.build_post_genesis_wire(&g2, &g2_sig, &[(1, h(401), 1)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            2,
            delta,
            now,
            &SelectMode::Lock,
            &g2,
            &g2_sig,
            &crypto2,
            cur_l,
            cand_l_bad,
        )),
        1
    );
}

#[test]
fn test_select_wire_chain_gates() {
    let n = 1;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur = mk_chain(&[clone_block(&g)]);

    // Future tip rejected as the SOLE rejecting check:
    // cand [slot 0, slot 1] passes valid_chain(1, _), head_eq, recent_ok(0, 10, 1),
    // startup_ok(1, 10, 0, 1), and chain_better; only cand_tip (1) <= now (0) fails.
    let (future_pairs, cand_future) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let cand_future_local = mk_chain(&[clone_block(&g), clone_block(&future_pairs[0].0)]);
    assert!(valid_chain(n, &cand_future_local));
    let r_future = select_wire_chain(
        n,
        10,
        0,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur,
        clone_wire_signed_chain(&cand_future),
    );
    assert_eq!(chain_len(&r_future), 1);
    let r_future_ok = select_wire_chain(
        n,
        10,
        1,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        r_future,
        cand_future,
    );
    assert_eq!(chain_len(&r_future_ok), 2);

    // Recency rejected (now = 20 > tip + delta = 1 + 10)
    let cur2 = mk_chain(&[clone_block(&g)]);
    let (_, cand_stale) = crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let r_stale = select_wire_chain(
        n,
        10,
        20,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur2,
        cand_stale,
    );
    assert_eq!(chain_len(&r_stale), 1);

    // Wrong genesis (chain signed on g_other instead of client's g) rejected
    let (g_other, g_other_sig) = crypto.make_genesis(0, h(999), 0);
    let cur3 = mk_chain(&[clone_block(&g)]);
    let (_, cand_bad_g) =
        crypto.build_post_genesis_wire(&g_other, &g_other_sig, &[(1, h(101), 0)]);
    let r_bad_g = select_wire_chain(
        n,
        10,
        5,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur3,
        cand_bad_g,
    );
    assert_eq!(chain_len(&r_bad_g), 1);

    // Startup guard as the SOLE rejecting check:
    // n = 3, delta = 3, now = 3, tip = 0: recent_ok(3, 3, 0) passes, startup_ok(3, 3, 3, 0) rejects.
    let crypto3 = StrongCrypto::new(3);
    let (g3, g3_sig) = crypto3.make_genesis(0, h(500), 0);
    let c3_only = mk_chain(&[clone_block(&g3)]);
    assert!(valid_chain(3, &c3_only));
    assert!(recent_ok(3, 3, 0));
    let r_guard = select_wire_chain(
        3,
        3,
        3,
        &SelectMode::Plain,
        &g3,
        &g3_sig,
        &crypto3,
        Chain::Nil,
        WireSignedChain::WNil,
    );
    assert_eq!(chain_len(&r_guard), 0);

    assert!(startup_ok(3, 1, 3, 0));

    let r_bypass_now = select_wire_chain(
        3,
        2,
        2,
        &SelectMode::Plain,
        &g3,
        &g3_sig,
        &crypto3,
        Chain::Nil,
        WireSignedChain::WNil,
    );
    assert_eq!(chain_len(&r_bypass_now), 1);
}

#[test]
fn test_select_wire_chain_and_list() {
    let crypto = StrongCrypto::new(1);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur = mk_chain(&[clone_block(&g)]);

    let bad_sig_wire = mk_wire(&[(
        WireBlock {
            slot: 1,
            height: 1,
            contents_hash: h(101),
            key_index: 0,
        },
        h(88),
    )]);
    let res_bad = select_wire_chain(
        1,
        10,
        5,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur,
        bad_sig_wire,
    );
    assert_eq!(chain_len(&res_bad), 1);

    let (_, good_sig_wire) = crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let res_good = select_wire_chain(
        1,
        10,
        5,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        res_bad,
        good_sig_wire,
    );
    assert_eq!(chain_len(&res_good), 2);

    // select_wire_chain_list fold
    let c0 = mk_chain(&[clone_block(&g)]);
    let (_, w1) = crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let (_, w2) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0)]);
    let list = WireChainList::WCCons(w1, Box::new(WireChainList::WCCons(w2, Box::new(WireChainList::WCNil))));
    let folded = select_wire_chain_list(1, 10, 5, &SelectMode::Plain, &g, &g_sig, &crypto, c0, list);
    assert_eq!(chain_len(&folded), 3);
}

#[test]
fn test_select_deployed_wire() {
    let crypto = StrongCrypto::new(1);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cert_h = h(500);
    crypto.register_cert(cert_h, g_sig, &g, &[0], mk_floors_zero(1), 0);

    let (b1, b1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (b2, b2_sig) = crypto.make_child(&b1, &b1_sig, 2, h(102), 0);
    let sfx1 = wire_from_blocks(&[(clone_block(&b1), b1_sig)]);
    let sfx2 = wire_from_blocks(&[(clone_block(&b1), b1_sig), (clone_block(&b2), b2_sig)]);

    // Invalid cur replaced by valid WCC
    let cur_inv = CertifiedChain::Invalid;
    let cand1 = WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&sfx1));
    let res1 = select_deployed_wire(1, 10, 5, &SelectMode::Plain, &crypto, cur_inv, cand1);
    match res1 {
        CertifiedChain::CC(_, _) => {}
        CertifiedChain::Invalid => panic!("expected valid CC"),
    }

    // WInvalid cand keeps cur
    let res2 = select_deployed_wire(
        1,
        10,
        5,
        &SelectMode::Plain,
        &crypto,
        res1,
        to_wire_certified_chain(&CertifiedChain::Invalid),
    );
    match res2 {
        CertifiedChain::CC(_, _) => {}
        CertifiedChain::Invalid => panic!("expected valid CC"),
    }

    // Taller WCC wins
    let cand2 = WireCertifiedChain::WCC(cert_h, sfx2);
    let res3 = select_deployed_wire(1, 10, 5, &SelectMode::Plain, &crypto, res2, cand2);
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

    // Deployed wire selection across all 4 modes
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(2),
        SelectMode::Lock,
    ] {
        let d_cand = WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&sfx1));
        let d_res = select_deployed_wire(
            1,
            10,
            5,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            d_cand,
        );
        match d_res {
            CertifiedChain::CC(_, _) => {}
            CertifiedChain::Invalid => panic!("expected deployed CC"),
        }
    }
}

#[test]
fn test_wire_boundary_no_panic() {
    let crypto = StrongCrypto::new(1);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);

    // u64::MAX now/delta should not panic on WNil or WCNil
    let r_list = select_wire_chain_list(
        1,
        u64::MAX,
        u64::MAX,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        Chain::Nil,
        WireChainList::WCNil,
    );
    assert_eq!(chain_len(&r_list), 0);

    let r_max = select_wire_chain(
        1,
        u64::MAX,
        u64::MAX,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        Chain::Nil,
        WireSignedChain::WNil,
    );
    assert_eq!(chain_len(&r_max), 1);

    // n = 0 with an empty candidate list should not panic. A non-empty signed chain needs
    // n >= 1 (`producer_for_slot` is `slot % n`); n is local setup, never received data.
    let r0_list = select_wire_chain_list(
        0,
        10,
        5,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        Chain::Nil,
        WireChainList::WCNil,
    );
    assert_eq!(chain_len(&r0_list), 0);
}

#[test]
fn test_wire_chain_negative_tampering() {
    // n = 3 (quorum = 2): slots [0, 1, 2, 4] and [0, 1, 3, 4] are both valid_chain(3, _),
    // so tampering b2.slot from 2 -> 3 passes every structural/timing/mode check and is
    // rejected solely because recomputed id/block fails sigs_ok.
    let n = 3;
    let delta = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur_g = || mk_chain(&[clone_block(&g)]);

    let specs = [(1u64, h(101), 0u64), (2, h(102), 0), (4, h(103), 0)];
    let (honest_pairs, honest_wire) = crypto.build_post_genesis_wire(&g, &g_sig, &specs);

    // Helper: check both select_wire_chain and select_wire_chain_list reject `bad_wire`
    // while accepting `honest_wire`.
    let assert_rejected_both = |bad_wire: WireSignedChain, msg: &str| {
        let r1 = select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            clone_wire_signed_chain(&bad_wire),
        );
        assert_eq!(chain_len(&r1), 1, "select_wire_chain accepted: {msg}");

        let list = WireChainList::WCCons(bad_wire, Box::new(WireChainList::WCNil));
        let r2 = select_wire_chain_list(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            list,
        );
        assert_eq!(chain_len(&r2), 1, "select_wire_chain_list accepted: {msg}");
    };

    // 0. Unmodified chain accepted by both select_wire_chain and select_wire_chain_list.
    let acc1 = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        clone_wire_signed_chain(&honest_wire),
    );
    assert_eq!(chain_len(&acc1), 4);
    let acc_list = select_wire_chain_list(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        WireChainList::WCCons(clone_wire_signed_chain(&honest_wire), Box::new(WireChainList::WCNil)),
    );
    assert_eq!(chain_len(&acc_list), 4);

    // 1a. Tampered slot on middle block (2 -> 3): positive re-signed control passes, tampered fails.
    let (_, re_signed_slot3) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (3, h(102), 0), (4, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            re_signed_slot3,
        )),
        4
    );
    let mut bad_slot = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_slot[1].0.slot = 3;
    assert_rejected_both(wire_from_blocks(&bad_slot), "tampered slot");

    // 1b. Tampered height on middle block (2 -> 9).
    let mut bad_height = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_height[1].0.height = 9;
    assert_rejected_both(wire_from_blocks(&bad_height), "tampered height");

    // 1c. Tampered contents_hash on middle block: re-signed control passes, tampered fails.
    let (_, re_signed_ch) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(999), 0), (4, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            re_signed_ch,
        )),
        4
    );
    let mut bad_ch = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_ch[1].0.contents_hash.a ^= 1;
    assert_rejected_both(wire_from_blocks(&bad_ch), "tampered contents_hash");

    // 1d. Tampered key_index on middle block (0 -> 1): re-signed control passes in Plain, tampered fails.
    let (_, re_signed_ki) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 1), (4, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            re_signed_ki,
        )),
        4
    );
    let mut bad_ki = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_ki[1].0.key_index = 1;
    assert_rejected_both(wire_from_blocks(&bad_ki), "tampered key_index");

    // 2. Bad signature on middle block.
    let mut bad_sig = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_sig[1].1.a ^= 1;
    assert_rejected_both(wire_from_blocks(&bad_sig), "bad signature");

    // 3a. Wrong parent: b2_on_alt and b3_on_alt are validly signed on b1_alt (same slot/height/ki),
    // grafted onto honest b1. Control [b1_alt, b2_on_alt, b3_on_alt] is accepted; grafted is rejected.
    let (alt_pairs, alt_wire) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(777), 0), (2, h(102), 0), (4, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            alt_wire,
        )),
        4
    );
    let grafted = wire_from_blocks(&[
        (clone_block(&honest_pairs[0].0), honest_pairs[0].1),
        (clone_block(&alt_pairs[1].0), alt_pairs[1].1),
        (clone_block(&alt_pairs[2].0), alt_pairs[2].1),
    ]);
    assert_rejected_both(grafted, "wrong parent (signed on alternate b1_alt)");

    // 3b. Wrong parent_sig only: b2 signed with b1.id as prev, but a wrong parent_sig in block_id.
    let mut wrong_psig = honest_pairs[0].1;
    wrong_psig.a ^= 0x55;
    let (b2_wpsig, b2_wpsig_sig) =
        crypto.make_child(&honest_pairs[0].0, &wrong_psig, 2, h(102), 0);
    let (b3_wpsig, b3_wpsig_sig) = crypto.make_child(&b2_wpsig, &b2_wpsig_sig, 4, h(103), 0);
    assert_rejected_both(
        wire_from_blocks(&[
            (clone_block(&honest_pairs[0].0), honest_pairs[0].1),
            (b2_wpsig, b2_wpsig_sig),
            (b3_wpsig, b3_wpsig_sig),
        ]),
        "wrong parent_sig",
    );

    // 4. Dropped middle block ([b1, b3]) and dropped first block ([b2, b3]).
    let dropped_mid = wire_from_blocks(&[
        (clone_block(&honest_pairs[0].0), honest_pairs[0].1),
        (clone_block(&honest_pairs[2].0), honest_pairs[2].1),
    ]);
    assert_rejected_both(dropped_mid, "dropped middle block");
    let dropped_first = wire_from_blocks(&[
        (clone_block(&honest_pairs[1].0), honest_pairs[1].1),
        (clone_block(&honest_pairs[2].0), honest_pairs[2].1),
    ]);
    assert_rejected_both(dropped_first, "dropped first block");

    // 4b. Changed contents_hash on the first and on the last block.
    for i in [0, 2] {
        let mut bad = honest_pairs.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
        bad[i].0.contents_hash.a ^= 1;
        assert_rejected_both(wire_from_blocks(&bad), "changed contents_hash on an end block");
    }

    // 4c. A bad candidate in the list neither blocks nor replaces the honest one.
    // The bad one is longer with a later tip, so it would win if its signature were not checked:
    // the control below shows the same chain with the signature intact does replace honest_wire.
    let long_specs = [(1u64, h(101), 0u64), (2, h(102), 0), (4, h(103), 0), (5, h(104), 0)];
    let (mut bad_mix, long_good) = crypto.build_post_genesis_wire(&g, &g_sig, &long_specs);
    let control = WireChainList::WCCons(
        clone_wire_signed_chain(&honest_wire),
        Box::new(WireChainList::WCCons(long_good, Box::new(WireChainList::WCNil))),
    );
    let r_control = select_wire_chain_list(
        n, delta, now, &SelectMode::Plain, &g, &g_sig, &crypto, cur_g(), control,
    );
    assert_eq!(chain_len(&r_control), 5);
    bad_mix[1].1.a ^= 1;
    let bad_mix = wire_from_blocks(&bad_mix);
    for bad_first in [true, false] {
        let (x, y) = if bad_first { (&bad_mix, &honest_wire) } else { (&honest_wire, &bad_mix) };
        let list = WireChainList::WCCons(
            clone_wire_signed_chain(x),
            Box::new(WireChainList::WCCons(clone_wire_signed_chain(y), Box::new(WireChainList::WCNil))),
        );
        let r = select_wire_chain_list(
            n, delta, now, &SelectMode::Plain, &g, &g_sig, &crypto, cur_g(), list,
        );
        assert_eq!(chain_len(&r), 4);
        assert_eq!(tip_slot_from(0, &r), 4);
    }

    // 5. Wrong genesis signature: used by the sender (5a), or in the client's setup (5b).
    let mut wrong_g_sig = g_sig;
    wrong_g_sig.a ^= 1;
    // 5a. The client's (g, g_sig) is honest; only the first block was made with a wrong
    // parent signature, so the genesis passes and the first block fails.
    let (_, wrong_first_parent_sig) = crypto.build_post_genesis_wire(&g, &wrong_g_sig, &specs);
    assert_rejected_both(wrong_first_parent_sig, "first block made with a wrong genesis signature");
    // 5b. The client's own g_sig is wrong.
    let r_wrong_gsig = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &wrong_g_sig,
        &crypto,
        cur_g(),
        clone_wire_signed_chain(&honest_wire),
    );
    assert_eq!(chain_len(&r_wrong_gsig), 1);
    let r_wrong_gsig_list = select_wire_chain_list(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &wrong_g_sig,
        &crypto,
        cur_g(),
        WireChainList::WCCons(clone_wire_signed_chain(&honest_wire), Box::new(WireChainList::WCNil)),
    );
    assert_eq!(chain_len(&r_wrong_gsig_list), 1);

    // 6. Empty wire chain (WNil) cannot displace an existing [g, b1] chain.
    let (cur_b1, _) = crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0)]);
    let cur_len2 = mk_chain(&[clone_block(&g), clone_block(&cur_b1[0].0)]);
    let r_empty = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_len2,
        WireSignedChain::WNil,
    );
    assert_eq!(chain_len(&r_empty), 2);
}

#[test]
fn test_deployed_wire_negative_tampering() {
    // n = 3 (quorum = 2), era = 10, delta = 10, lead = 10, now = 6.
    // Certified prefix: g(0) -> p1(1) -> p2(2).
    // Honest suffix: s1(3, h=3, ki=0) -> s2(4, h=4, ki=0) -> s3(6, h=5, ki=0).
    // Tampering s2.slot from 4 -> 5 keeps all density/link/Lock-grid checks valid!
    let n = 3;
    let era = 10;
    let delta = 10;
    let lead = 10;
    let now = 6;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);

    let cert_h = Hash { a: 0xCE27, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    let build_suffix = |specs: &[(u64, Hash, u64)]| -> (Vec<(Block, Hash)>, WireSignedChain) {
        let mut parent = clone_block(&p2);
        let mut psig = p2_sig;
        let mut pairs = Vec::with_capacity(specs.len());
        for &(slot, ch, ki) in specs {
            let (b, sig) = crypto.make_child(&parent, &psig, slot, ch, ki);
            parent = clone_block(&b);
            psig = sig;
            pairs.push((b, sig));
        }
        let wc = wire_from_blocks(&pairs);
        (pairs, wc)
    };

    let (honest_sfx, honest_wire) =
        build_suffix(&[(3, h(201), 0), (4, h(202), 0), (6, h(203), 0)]);

    let assert_all_modes_accept = |w: &WireSignedChain, msg: &str| {
        assert!(
            validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "Plain rejected: {msg}"
        );
        assert!(
            validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "KeyMono rejected: {msg}"
        );
        assert!(
            validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_h, w),
            "Sched rejected: {msg}"
        );
        assert!(
            validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "Lock rejected: {msg}"
        );
        for mode in [
            SelectMode::Plain,
            SelectMode::KeyMono,
            SelectMode::Sched(era),
            SelectMode::Lock,
        ] {
            let res = select_deployed_wire(
                n,
                delta,
                now,
                &mode,
                &crypto,
                CertifiedChain::Invalid,
                WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(w)),
            );
            assert!(
                matches!(res, CertifiedChain::CC(_, _)),
                "select_deployed_wire rejected: {msg}"
            );
        }
    };

    let assert_all_modes_reject = |w: &WireSignedChain, msg: &str| {
        assert!(
            !validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "Plain accepted: {msg}"
        );
        assert!(
            !validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "KeyMono accepted: {msg}"
        );
        assert!(
            !validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_h, w),
            "Sched accepted: {msg}"
        );
        assert!(
            !validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, w),
            "Lock accepted: {msg}"
        );
        for mode in [
            SelectMode::Plain,
            SelectMode::KeyMono,
            SelectMode::Sched(era),
            SelectMode::Lock,
        ] {
            let res = select_deployed_wire(
                n,
                delta,
                now,
                &mode,
                &crypto,
                CertifiedChain::Invalid,
                WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(w)),
            );
            assert!(
                matches!(res, CertifiedChain::Invalid),
                "select_deployed_wire accepted: {msg}"
            );
        }
    };

    // 0. Unmodified suffix accepted in all 4 modes + select_deployed_wire.
    assert_all_modes_accept(&honest_wire, "unmodified honest suffix");

    // 1a. Tampered slot (4 -> 5): re-signed control passes all 4 modes, tampered fails all 4 modes.
    let (_, re_signed_slot5) = build_suffix(&[(3, h(201), 0), (5, h(202), 0), (6, h(203), 0)]);
    assert_all_modes_accept(&re_signed_slot5, "re-signed slot 5 control");
    let mut bad_slot = honest_sfx.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_slot[1].0.slot = 5;
    assert_all_modes_reject(&wire_from_blocks(&bad_slot), "tampered slot");

    // 1b. Tampered height (4 -> 9).
    let mut bad_height = honest_sfx.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_height[1].0.height = 9;
    assert_all_modes_reject(&wire_from_blocks(&bad_height), "tampered height");

    // 1c. Tampered contents_hash: re-signed control passes all 4 modes, tampered fails all 4 modes.
    let (_, re_signed_ch) = build_suffix(&[(3, h(201), 0), (4, h(999), 0), (6, h(203), 0)]);
    assert_all_modes_accept(&re_signed_ch, "re-signed contents_hash control");
    let mut bad_ch = honest_sfx.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_ch[1].0.contents_hash.b ^= 1;
    assert_all_modes_reject(&wire_from_blocks(&bad_ch), "tampered contents_hash");

    // 1d. Tampered key_index (0 -> 1): re-signed control passes Plain, KeyMono & Sched, tampered fails all 4 modes.
    let (_, re_signed_ki) = build_suffix(&[(3, h(201), 0), (4, h(202), 1), (6, h(203), 0)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &re_signed_ki));
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &re_signed_ki));
    assert!(validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_h, &re_signed_ki));
    let mut bad_ki = honest_sfx.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_ki[1].0.key_index = 1;
    assert_all_modes_reject(&wire_from_blocks(&bad_ki), "tampered key_index");

    // 2. Bad signature on middle suffix block.
    let mut bad_sig = honest_sfx.iter().map(|(b, s)| (clone_block(b), *s)).collect::<Vec<_>>();
    bad_sig[1].1.c ^= 1;
    assert_all_modes_reject(&wire_from_blocks(&bad_sig), "bad signature");

    // 3a. Wrong parent: s2_on_alt validly signed on s1_alt, grafted onto s1.
    let (alt_sfx, alt_wire) = build_suffix(&[(3, h(888), 0), (4, h(202), 0), (6, h(203), 0)]);
    assert_all_modes_accept(&alt_wire, "alternate honest suffix control");
    let grafted = wire_from_blocks(&[
        (clone_block(&honest_sfx[0].0), honest_sfx[0].1),
        (clone_block(&alt_sfx[1].0), alt_sfx[1].1),
        (clone_block(&alt_sfx[2].0), alt_sfx[2].1),
    ]);
    assert_all_modes_reject(&grafted, "wrong parent (signed on s1_alt)");

    // 3b. Wrong cert parent_sig: s1 signed on p2.id with wrong parent_sig.
    let mut wrong_tip_sig = p2_sig;
    wrong_tip_sig.a ^= 0x77;
    let (s1_wtip, s1_wtip_sig) = crypto.make_child(&p2, &wrong_tip_sig, 3, h(201), 0);
    let (s2_wtip, s2_wtip_sig) = crypto.make_child(&s1_wtip, &s1_wtip_sig, 4, h(202), 0);
    assert_all_modes_reject(
        &wire_from_blocks(&[(s1_wtip, s1_wtip_sig), (s2_wtip, s2_wtip_sig)]),
        "wrong cert tip_sig",
    );

    // 3c. Suffix signed under another valid cert's tip, validated against cert_h.
    let (p2_alt, p2_alt_sig) = crypto.make_child(&p1, &p1_sig, 2, h(555), 0);
    let other_cert = Hash { a: 0xCE27, b: 9, c: 9, d: 9 };
    crypto.register_cert(other_cert, p2_alt_sig, &p2_alt, &[0, 1, 2], mk_floors_zero(n), 0);
    let (s1_oc, s1_oc_sig) = crypto.make_child(&p2_alt, &p2_alt_sig, 3, h(201), 0);
    let (s2_oc, s2_oc_sig) = crypto.make_child(&s1_oc, &s1_oc_sig, 4, h(202), 0);
    let other_wire = wire_from_blocks(&[(s1_oc, s1_oc_sig), (s2_oc, s2_oc_sig)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &other_cert, &other_wire));
    assert_all_modes_reject(&other_wire, "wrong cert tip");

    // 4. Dropped middle block: [s1, s3] (drops s2) and [s2, s3] (drops s1).
    let drop_s2 = wire_from_blocks(&[
        (clone_block(&honest_sfx[0].0), honest_sfx[0].1),
        (clone_block(&honest_sfx[2].0), honest_sfx[2].1),
    ]);
    assert_all_modes_reject(&drop_s2, "dropped middle block s2");
    let drop_s1 = wire_from_blocks(&[
        (clone_block(&honest_sfx[1].0), honest_sfx[1].1),
        (clone_block(&honest_sfx[2].0), honest_sfx[2].1),
    ]);
    assert_all_modes_reject(&drop_s1, "dropped first suffix block s1");

    // 5. Empty wire suffix (WNil) rejected in all 4 modes + select_deployed_wire.
    assert_all_modes_reject(&WireSignedChain::WNil, "empty wire suffix");

    // 5b. Certificates that do not verify: an unknown handle, and one that exposes exactly
    // the honest state and tip signature but fails cert_verify. No panic, always rejected.
    let same_state = Hash { a: 0xCE27, b: 7, c: 7, d: 7 };
    crypto.register_cert(same_state, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);
    let results = |cert: &Hash| {
        let mut out = vec![
            validate_deployed_wire(n, now, delta, lead, &crypto, cert, &honest_wire),
            validate_deployed_k_wire(n, now, delta, lead, &crypto, cert, &honest_wire),
            validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, cert, &honest_wire),
            validate_deployed_lock_wire(n, now, delta, lead, &crypto, cert, &honest_wire),
        ];
        for mode in [
            SelectMode::Plain,
            SelectMode::KeyMono,
            SelectMode::Sched(era),
            SelectMode::Lock,
        ] {
            let cand = WireCertifiedChain::WCC(*cert, clone_wire_signed_chain(&honest_wire));
            let r = select_deployed_wire(n, delta, now, &mode, &crypto, CertifiedChain::Invalid, cand);
            out.push(matches!(r, CertifiedChain::CC(_, _)));
        }
        out
    };
    assert_eq!(results(&same_state), vec![true; 8], "control: same state, cert verifies");
    crypto.certs.borrow_mut().get_mut(&hkey(&same_state)).unwrap().valid = false;
    assert_eq!(results(&same_state), vec![false; 8], "same state, cert does not verify");
    assert_eq!(results(&Hash { a: 0xBAD, b: 0, c: 0, d: 0 }), vec![false; 8], "unknown cert");

    // 6. WInvalid keeps cur (both Invalid and non-empty CC) in select_deployed_wire.
    let cur_cc = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&honest_wire)),
    );
    assert!(matches!(cur_cc, CertifiedChain::CC(_, _)));
    let kept = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        cur_cc,
        WireCertifiedChain::WInvalid,
    );
    assert!(matches!(kept, CertifiedChain::CC(_, _)));
}

#[test]
fn test_o2_1_slot_u64_max_validate_deployed_wire_rejected() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0x021A, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    // u64::MAX % 3 == 0, so validator 0 can sign a correctly linked block at slot u64::MAX.
    let (s_max, s_max_sig) = crypto.make_child(&p2, &p2_sig, u64::MAX, h(201), 0);
    let wire_sfx = wire_from_blocks(&[(s_max, s_max_sig)]);
    assert!(!validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_h, &wire_sfx));
    let (s_ok, s_ok_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let wire_ok = wire_from_blocks(&[(s_ok, s_ok_sig)]);
    assert!(validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_h, &wire_ok));
}

#[test]
fn test_o2_1_slot_u64_max_select_wire_chain_rejected() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur = mk_chain(&[clone_block(&g)]);
    let (_pairs, cand) = crypto.build_post_genesis_wire(
        &g,
        &g_sig,
        &[(1, h(101), 0), (2, h(102), 0), (u64::MAX, h(103), 0)],
    );
    let res = select_wire_chain(n, 10, 5, &SelectMode::Plain, &g, &g_sig, &crypto, cur, cand);
    assert_eq!(chain_len(&res), 1);
    let (_ok_pairs, cand_ok) = crypto.build_post_genesis_wire(
        &g,
        &g_sig,
        &[(1, h(101), 0), (2, h(102), 0), (3, h(103), 0)],
    );
    let res_ok = select_wire_chain(n, 10, 5, &SelectMode::Plain, &g, &g_sig, &crypto, res, cand_ok);
    assert_eq!(chain_len(&res_ok), 4);
}

#[test]
fn test_o2_1_slot_u64_max_select_wire_chain_list_rejected() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur = mk_chain(&[clone_block(&g)]);
    let (_pairs, cand) = crypto.build_post_genesis_wire(
        &g,
        &g_sig,
        &[(1, h(101), 0), (2, h(102), 0), (u64::MAX, h(103), 0)],
    );
    let list = WireChainList::WCCons(cand, Box::new(WireChainList::WCNil));
    let res = select_wire_chain_list(n, 10, 5, &SelectMode::Plain, &g, &g_sig, &crypto, cur, list);
    assert_eq!(chain_len(&res), 1);
    let (_ok_pairs, cand_ok) = crypto.build_post_genesis_wire(
        &g,
        &g_sig,
        &[(1, h(101), 0), (2, h(102), 0), (3, h(103), 0)],
    );
    let list_ok = WireChainList::WCCons(cand_ok, Box::new(WireChainList::WCNil));
    let res_ok = select_wire_chain_list(n, 10, 5, &SelectMode::Plain, &g, &g_sig, &crypto, res, list_ok);
    assert_eq!(chain_len(&res_ok), 4);
}

#[test]
fn test_o2_1_height_u64_max_two_block_suffix_rejected() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0x021B, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    // Two-block signed suffix whose first block has height = u64::MAX (slots <= now = 5).
    let s1_id = crypto.block_id(3, u64::MAX, Some(p2.id), Some(p2_sig), &h(301), 0);
    let s1 = Block {
        slot: 3,
        height: u64::MAX,
        prev: Some(p2.id),
        id: s1_id,
        contents_hash: h(301),
        key_index: 0,
    };
    let s1_sig = crypto.sign(&StrongCrypto::sk_for(producer_for_slot(n, 3), 0), &s1);

    let s2_id = crypto.block_id(4, 0, Some(s1.id), Some(s1_sig), &h(302), 0);
    let s2 = Block {
        slot: 4,
        height: 0,
        prev: Some(s1.id),
        id: s2_id,
        contents_hash: h(302),
        key_index: 0,
    };
    let s2_sig = crypto.sign(&StrongCrypto::sk_for(producer_for_slot(n, 4), 0), &s2);

    let wire_sfx = wire_from_blocks(&[(s1, s1_sig), (s2, s2_sig)]);
    assert!(!validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_h, &wire_sfx));
    let sel = select_deployed_wire(
        n,
        10,
        5,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, wire_sfx),
    );
    assert!(matches!(sel, CertifiedChain::Invalid));
    let (ok1, ok1_sig) = crypto.make_child(&p2, &p2_sig, 3, h(301), 0);
    let (ok2, ok2_sig) = crypto.make_child(&ok1, &ok1_sig, 4, h(302), 0);
    let wire_ok = wire_from_blocks(&[(ok1, ok1_sig), (ok2, ok2_sig)]);
    assert!(validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_h, &wire_ok));
    let sel_ok = select_deployed_wire(
        n,
        10,
        5,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, wire_ok),
    );
    assert!(matches!(sel_ok, CertifiedChain::CC(_, _)));
}

#[test]
fn validate_deployed_k_wire_rejects_below_cert_floor() {
    let n = 3;
    let delta = 10;
    let lead = 10;
    let now = 5;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);

    // Cert exposes floor 1 for producer 1: [0, 1, 0].
    let floors = FloorsG::FCons(
        0,
        Box::new(FloorsG::FCons(1, Box::new(FloorsG::FCons(0, Box::new(FloorsG::FNil))))),
    );
    let cert_h = Hash { a: 0xC14A, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[0, 1, 2], floors, 0);

    // Slot 4 belongs to producer 4 % 3 = 1. key_index = 0 < floor 1.
    let (s_low, s_low_sig) = crypto.make_child(&p2, &p2_sig, 4, h(201), 0);
    let wire_low = wire_from_blocks(&[(s_low, s_low_sig)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_low));
    assert!(!validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_low));

    // Control: key_index = 1 >= floor 1 passes KeyMono.
    let (s_ok, s_ok_sig) = crypto.make_child(&p2, &p2_sig, 4, h(201), 1);
    let wire_ok = wire_from_blocks(&[(s_ok, s_ok_sig)]);
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_ok));
}

#[test]
fn validate_deployed_lock_wire_rejects_same_grid_mix_and_gen_drop() {
    let n = 3;
    let delta = 10;
    let lead = 10;
    let now = 5;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 1);

    // Cert at tip_slot = 1, g = 1.
    let cert_h = Hash { a: 0xC14B, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p1_sig, &p1, &[0, 1], mk_floors_zero(n), 1);

    // Same-grid mix: slot 2 has 1/3 == 2/3, key_index = 2 != g = 1.
    let (s_mix, s_mix_sig) = crypto.make_child(&p1, &p1_sig, 2, h(201), 2);
    let wire_mix = wire_from_blocks(&[(s_mix, s_mix_sig)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_mix));
    assert!(!validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, &wire_mix));

    // Generation drop: slot 3 has key_index = 0 < g = 1.
    let (s_drop, s_drop_sig) = crypto.make_child(&p1, &p1_sig, 3, h(202), 0);
    let wire_drop = wire_from_blocks(&[(s_drop, s_drop_sig)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_drop));
    assert!(!validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, &wire_drop));

    // Controls: key_index = 1 at slot 2, and key_index = 1 (or 2) at slot 3 pass Lock.
    let (s_ok2, s_ok2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(201), 1);
    assert!(validate_deployed_lock_wire(
        n,
        now,
        delta,
        lead,
        &crypto,
        &cert_h,
        &wire_from_blocks(&[(s_ok2, s_ok2_sig)]),
    ));
    let (s_ok3, s_ok3_sig) = crypto.make_child(&p1, &p1_sig, 3, h(202), 2);
    assert!(validate_deployed_lock_wire(
        n,
        now,
        delta,
        lead,
        &crypto,
        &cert_h,
        &wire_from_blocks(&[(s_ok3, s_ok3_sig)]),
    ));
}

#[test]
fn test_select_deployed_wire_timing_and_startup_gates() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);

    let cert_p2 = Hash { a: 0xC15A, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_p2, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    // (a) Future tip rejection (cand_slot > now, lead = 0).
    let (s3, s3_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let (s4, s4_sig) = crypto.make_child(&p2, &p2_sig, 4, h(202), 0);
    let w3 = wire_from_blocks(&[(s3, s3_sig)]);
    let w4 = wire_from_blocks(&[(s4, s4_sig)]);
    let res_ok = select_deployed_wire(
        n,
        10,
        3,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_p2, clone_wire_signed_chain(&w3)),
    );
    assert!(matches!(res_ok, CertifiedChain::CC(_, _)));
    let res_fut = select_deployed_wire(
        n,
        10,
        3,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_p2, w4),
    );
    assert!(matches!(res_fut, CertifiedChain::Invalid));

    // (b) Stale tip rejection (now > cand_slot + delta).
    let res_not_stale = select_deployed_wire(
        n,
        2,
        5,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_p2, clone_wire_signed_chain(&w3)),
    );
    assert!(matches!(res_not_stale, CertifiedChain::CC(_, _)));
    let res_stale = select_deployed_wire(
        n,
        2,
        6,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_p2, w3),
    );
    assert!(matches!(res_stale, CertifiedChain::Invalid));

    // (c) startup_ok(3, 3, 3, 1) rejection: delta = 3 >= 2, now = 3 >= n = 3, cand_slot = 1 < 2.
    assert!(!startup_ok(3, 3, 3, 1));
    let cert_g = Hash { a: 0xC15A, b: 0, c: 0, d: 1 };
    crypto.register_cert(cert_g, g_sig, &g, &[0], mk_floors_zero(n), 0);
    let w_p1 = wire_from_blocks(&[(clone_block(&p1), p1_sig)]);
    assert!(validate_deployed_wire(3, 3, 3, 0, &crypto, &cert_g, &w_p1));
    let res_startup_rej = select_deployed_wire(
        3,
        3,
        3,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_g, w_p1),
    );
    assert!(matches!(res_startup_rej, CertifiedChain::Invalid));

    // Control: extending to slot 2 >= n - 1 satisfies startup_ok(3, 3, 3, 2).
    let w_p1_p2 = wire_from_blocks(&[(p1, p1_sig), (p2, p2_sig)]);
    let res_startup_ok = select_deployed_wire(
        3,
        3,
        3,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_g, w_p1_p2),
    );
    assert!(matches!(res_startup_ok, CertifiedChain::CC(_, _)));
}

#[test]
fn test_select_deployed_wire_equal_height_tie_breaking() {
    let n = 3;
    let delta = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0xC15B, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    let (s3, s3_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let (s3_alt, s3_alt_sig) = crypto.make_child(&p2, &p2_sig, 3, h(202), 0);
    let (s4, s4_sig) = crypto.make_child(&p2, &p2_sig, 4, h(203), 0);

    let w3 = wire_from_blocks(&[(clone_block(&s3), s3_sig)]);
    let w3_alt = wire_from_blocks(&[(s3_alt, s3_alt_sig)]);
    let w4 = wire_from_blocks(&[(s4, s4_sig)]);

    let tip_info = |cc: &CertifiedChain| -> (u64, Hash) {
        match cc {
            CertifiedChain::CC(_, SignedChain::SCons(b, _, tl)) => match tl.as_ref() {
                SignedChain::SNil => (b.slot, b.contents_hash),
                _ => panic!("expected 1-block suffix"),
            },
            _ => panic!("expected CC"),
        }
    };

    // Initial selection: slot 3, height 3.
    let cur1 = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&w3)),
    );
    assert_eq!(tip_info(&cur1).0, 3);
    assert!(hash_eq(&tip_info(&cur1).1, &h(201)));

    // Equal height, equal tip slot (3 == 3): keeps cur.
    let cur2 = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        cur1,
        WireCertifiedChain::WCC(cert_h, w3_alt),
    );
    assert_eq!(tip_info(&cur2).0, 3);
    assert!(hash_eq(&tip_info(&cur2).1, &h(201)));

    // Equal height, strictly later tip slot (4 > 3): replaces cur.
    let cur3 = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        cur2,
        WireCertifiedChain::WCC(cert_h, w4),
    );
    assert_eq!(tip_info(&cur3).0, 4);
    assert!(hash_eq(&tip_info(&cur3).1, &h(203)));

    // Equal height, earlier tip slot (3 < 4): keeps cur.
    let cur4 = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        cur3,
        WireCertifiedChain::WCC(cert_h, w3),
    );
    assert_eq!(tip_info(&cur4).0, 4);
    assert!(hash_eq(&tip_info(&cur4).1, &h(203)));
}

#[test]
fn test_select_deployed_wire_mode_rejections() {
    let n = 3;
    let era = 3;
    let delta = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 1);

    let sfx_len = |cc: &CertifiedChain| -> usize {
        match cc {
            CertifiedChain::CC(_, sc) => {
                let mut cur = sc;
                let mut len = 0;
                while let SignedChain::SCons(_, _, tl) = cur {
                    len += 1;
                    cur = tl;
                }
                len
            }
            CertifiedChain::Invalid => 0,
        }
    };

    // 1. KeyMono: cert floor = [1, 0, 0]; cur has len 1, taller cand drops producer 0 to ki = 0.
    let floors_k = FloorsG::FCons(
        1,
        Box::new(FloorsG::FCons(0, Box::new(FloorsG::FCons(0, Box::new(FloorsG::FNil))))),
    );
    let cert_k = Hash { a: 0xC15C, b: 1, c: 0, d: 1 };
    crypto.register_cert(cert_k, p1_sig, &p1, &[0, 1], floors_k, 0);
    let (k_cur_b, k_cur_sig) = crypto.make_child(&p1, &p1_sig, 2, h(201), 1);
    let cur_k = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::KeyMono,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_k, wire_from_blocks(&[(clone_block(&k_cur_b), k_cur_sig)])),
    );
    assert_eq!(sfx_len(&cur_k), 1);

    // Slot 3 belongs to producer 3 % 3 = 0 (floor 1); ki = 0 violates KeyMono.
    let (k_s2, k_s2_sig) = crypto.make_child(&k_cur_b, &k_cur_sig, 3, h(202), 0);
    let cand_bad_k = wire_from_blocks(&[(k_cur_b, k_cur_sig), (k_s2, k_s2_sig)]);
    let kept_k = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::KeyMono,
        &crypto,
        cur_k,
        WireCertifiedChain::WCC(cert_k, clone_wire_signed_chain(&cand_bad_k)),
    );
    assert_eq!(sfx_len(&kept_k), 1);
    // Same candidate wins under Plain.
    let plain_k = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        kept_k,
        WireCertifiedChain::WCC(cert_k, cand_bad_k),
    );
    assert_eq!(sfx_len(&plain_k), 2);

    // 2. Sched(3): cur has len 1 at slot 2 (ki = 0), taller cand at slot 3 uses ki = 0 < 3 / 3 = 1.
    let cert_s = Hash { a: 0xC15C, b: 2, c: 0, d: 2 };
    crypto.register_cert(cert_s, p1_sig, &p1, &[0, 1], mk_floors_zero(n), 0);
    let (s_cur_b, s_cur_sig) = crypto.make_child(&p1, &p1_sig, 2, h(301), 0);
    let cur_s = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Sched(era),
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_s, wire_from_blocks(&[(clone_block(&s_cur_b), s_cur_sig)])),
    );
    assert_eq!(sfx_len(&cur_s), 1);

    let (s_s2, s_s2_sig) = crypto.make_child(&s_cur_b, &s_cur_sig, 3, h(302), 0);
    let cand_bad_s = wire_from_blocks(&[(s_cur_b, s_cur_sig), (s_s2, s_s2_sig)]);
    let kept_s = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Sched(era),
        &crypto,
        cur_s,
        WireCertifiedChain::WCC(cert_s, clone_wire_signed_chain(&cand_bad_s)),
    );
    assert_eq!(sfx_len(&kept_s), 1);
    let plain_s = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        kept_s,
        WireCertifiedChain::WCC(cert_s, cand_bad_s),
    );
    assert_eq!(sfx_len(&plain_s), 2);

    // 3. Lock: cert at tip_slot = 1, g = 1; cur has len 1 at slot 3 (ki = 1),
    // taller cand starts at slot 2 (1/3 == 2/3) with ki = 2 != 1.
    let cert_l = Hash { a: 0xC15C, b: 3, c: 0, d: 3 };
    crypto.register_cert(cert_l, p1_sig, &p1, &[0, 1], mk_floors_zero(n), 1);
    let (l_cur_b, l_cur_sig) = crypto.make_child(&p1, &p1_sig, 3, h(401), 1);
    let cur_l = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_l, wire_from_blocks(&[(l_cur_b, l_cur_sig)])),
    );
    assert_eq!(sfx_len(&cur_l), 1);

    let (l_s1, l_s1_sig) = crypto.make_child(&p1, &p1_sig, 2, h(402), 2);
    let (l_s2, l_s2_sig) = crypto.make_child(&l_s1, &l_s1_sig, 3, h(403), 2);
    let cand_bad_l = wire_from_blocks(&[(l_s1, l_s1_sig), (l_s2, l_s2_sig)]);
    let kept_l = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &crypto,
        cur_l,
        WireCertifiedChain::WCC(cert_l, clone_wire_signed_chain(&cand_bad_l)),
    );
    assert_eq!(sfx_len(&kept_l), 1);
    let plain_l = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &crypto,
        kept_l,
        WireCertifiedChain::WCC(cert_l, cand_bad_l),
    );
    assert_eq!(sfx_len(&plain_l), 2);
}

#[test]
fn test_p1_unverified_cert_tip_slot_u64_max_validate_deployed_wire() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let valid_cert = Hash { a: 0x101A, b: 1, c: 2, d: 3 };
    crypto.register_cert(valid_cert, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    let (s_ok, s_ok_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let wire_ok = wire_from_blocks(&[(s_ok, s_ok_sig)]);
    assert!(validate_deployed_wire(n, 5, 10, 1, &crypto, &valid_cert, &wire_ok));

    let bad_cert = Hash { a: 0x101B, b: 9, c: 9, d: 9 };
    crypto.certs.borrow_mut().insert(
        hkey(&bad_cert),
        StrongCert {
            valid: false,
            tip_sig: p2_sig,
            tip_id: p2.id,
            tip_slot: u64::MAX,
            tip_height: 2,
            tail: TailG::TNil,
            floors: mk_floors_zero(n),
            gen_val: 0,
        },
    );
    assert!(!validate_deployed_wire(n, 5, 10, 1, &crypto, &bad_cert, &wire_ok));
}

#[test]
fn test_p1_unverified_cert_tip_slot_u64_max_select_deployed_wire() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let valid_cert = Hash { a: 0x101C, b: 1, c: 2, d: 3 };
    crypto.register_cert(valid_cert, p2_sig, &p2, &[0, 1, 2], mk_floors_zero(n), 0);

    let (s_ok, s_ok_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let wire_ok = wire_from_blocks(&[(s_ok, s_ok_sig)]);
    let sel_ok = select_deployed_wire(
        n,
        10,
        5,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(valid_cert, clone_wire_signed_chain(&wire_ok)),
    );
    assert!(matches!(sel_ok, CertifiedChain::CC(_, _)));

    let bad_cert = Hash { a: 0x101D, b: 9, c: 9, d: 9 };
    crypto.certs.borrow_mut().insert(
        hkey(&bad_cert),
        StrongCert {
            valid: false,
            tip_sig: p2_sig,
            tip_id: p2.id,
            tip_slot: u64::MAX,
            tip_height: 2,
            tail: TailG::TNil,
            floors: mk_floors_zero(n),
            gen_val: 0,
        },
    );
    let sel_bad = select_deployed_wire(
        n,
        10,
        5,
        &SelectMode::Plain,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(bad_cert, wire_ok),
    );
    assert!(matches!(sel_bad, CertifiedChain::Invalid));
}

#[test]
fn review2_density_full() {
    let n = 3;
    let delta = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur_g = || mk_chain(&[clone_block(&g)]);

    // Sparse candidate: slots [0, 1, 2, 5]; windows [2, 5) and [3, 6) have count 1 < quorum(3) = 2.
    let (_, sparse_wire) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0), (5, h(103), 0)]);
    let r1 = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        clone_wire_signed_chain(&sparse_wire),
    );
    assert_eq!(chain_len(&r1), 1);
    let r2 = select_wire_chain_list(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        WireChainList::WCCons(sparse_wire, Box::new(WireChainList::WCNil)),
    );
    assert_eq!(chain_len(&r2), 1);

    // Control: slots [0, 1, 2, 4] satisfy matured_dense.
    let (_, ok_wire) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0), (4, h(103), 0)]);
    let acc1 = select_wire_chain(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        clone_wire_signed_chain(&ok_wire),
    );
    assert_eq!(chain_len(&acc1), 4);
    let acc2 = select_wire_chain_list(
        n,
        delta,
        now,
        &SelectMode::Plain,
        &g,
        &g_sig,
        &crypto,
        cur_g(),
        WireChainList::WCCons(ok_wire, Box::new(WireChainList::WCNil)),
    );
    assert_eq!(chain_len(&acc2), 4);
}

#[test]
fn review2_density_suffix() {
    let n = 3;
    let era = 10;
    let delta = 10;
    let lead = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0x2201, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[1, 2], mk_floors_zero(n), 0);

    // Sparse suffix: slots [4, 7] at now = 7; windows [3, 6), [4, 7), [5, 8) have count 1 < 2.
    let (s1_bad, s1_bad_sig) = crypto.make_child(&p2, &p2_sig, 4, h(201), 0);
    let (s2_bad, s2_bad_sig) = crypto.make_child(&s1_bad, &s1_bad_sig, 7, h(202), 0);
    let wire_bad = wire_from_blocks(&[(s1_bad, s1_bad_sig), (s2_bad, s2_bad_sig)]);
    let now_bad = 7;
    assert!(!validate_deployed_wire(n, now_bad, delta, lead, &crypto, &cert_h, &wire_bad));
    assert!(!validate_deployed_k_wire(n, now_bad, delta, lead, &crypto, &cert_h, &wire_bad));
    assert!(!validate_deployed_sched_wire(n, era, now_bad, delta, lead, &crypto, &cert_h, &wire_bad));
    assert!(!validate_deployed_lock_wire(n, now_bad, delta, lead, &crypto, &cert_h, &wire_bad));
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(era),
        SelectMode::Lock,
    ] {
        let sel = select_deployed_wire(
            n,
            delta,
            now_bad,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&wire_bad)),
        );
        assert!(matches!(sel, CertifiedChain::Invalid));
    }

    // Control: slots [4, 5] at now = 5; windows [1, 4), [2, 5), [3, 6) all have count 2.
    let (s1_ok, s1_ok_sig) = crypto.make_child(&p2, &p2_sig, 4, h(201), 0);
    let (s2_ok, s2_ok_sig) = crypto.make_child(&s1_ok, &s1_ok_sig, 5, h(202), 0);
    let wire_ok = wire_from_blocks(&[(s1_ok, s1_ok_sig), (s2_ok, s2_ok_sig)]);
    let now_ok = 5;
    assert!(validate_deployed_wire(n, now_ok, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_k_wire(n, now_ok, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_sched_wire(n, era, now_ok, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_lock_wire(n, now_ok, delta, lead, &crypto, &cert_h, &wire_ok));
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(era),
        SelectMode::Lock,
    ] {
        let sel = select_deployed_wire(
            n,
            delta,
            now_ok,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&wire_ok)),
        );
        assert!(matches!(sel, CertifiedChain::CC(_, _)));
    }
}

#[test]
fn review2_density_buffer() {
    let n = 3;
    let era = 10;
    let delta = 10;
    let lead = 10;
    let now = 5;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);

    // Certificate A: certified chain [0, 1, 2], buffer slots [1, 2].
    let (p1_a, p1_a_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2_a, p2_a_sig) = crypto.make_child(&p1_a, &p1_a_sig, 2, h(102), 0);
    let cert_a = Hash { a: 0x2202, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_a, p2_a_sig, &p2_a, &[1, 2], mk_floors_zero(n), 0);
    let (s1_a, s1_a_sig) = crypto.make_child(&p2_a, &p2_a_sig, 4, h(201), 0);
    let (s2_a, s2_a_sig) = crypto.make_child(&s1_a, &s1_a_sig, 5, h(202), 0);
    let wire_a = wire_from_blocks(&[(s1_a, s1_a_sig), (s2_a, s2_a_sig)]);

    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_a, &wire_a));
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_a, &wire_a));
    assert!(validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_a, &wire_a));
    assert!(validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_a, &wire_a));
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(era),
        SelectMode::Lock,
    ] {
        let sel = select_deployed_wire(
            n,
            delta,
            now,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(cert_a, clone_wire_signed_chain(&wire_a)),
        );
        assert!(matches!(sel, CertifiedChain::CC(_, _)));
    }

    // Certificate B: certified chain [0, 2] (valid on its own), buffer slots [0, 2].
    // With suffix [4, 5], window [1, 4) holds only slot 2 -> count 1 < 2 -> rejected.
    let (p2_b, p2_b_sig) = crypto.make_child(&g, &g_sig, 2, h(102), 0);
    let cert_b = Hash { a: 0x2202, b: 9, c: 9, d: 9 };
    crypto.register_cert(cert_b, p2_b_sig, &p2_b, &[0, 2], mk_floors_zero(n), 0);
    let (s1_b, s1_b_sig) = crypto.make_child(&p2_b, &p2_b_sig, 4, h(201), 0);
    let (s2_b, s2_b_sig) = crypto.make_child(&s1_b, &s1_b_sig, 5, h(202), 0);
    let wire_b = wire_from_blocks(&[(s1_b, s1_b_sig), (s2_b, s2_b_sig)]);

    assert!(!validate_deployed_wire(n, now, delta, lead, &crypto, &cert_b, &wire_b));
    assert!(!validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_b, &wire_b));
    assert!(!validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_b, &wire_b));
    assert!(!validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_b, &wire_b));
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(era),
        SelectMode::Lock,
    ] {
        let sel = select_deployed_wire(
            n,
            delta,
            now,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(cert_b, clone_wire_signed_chain(&wire_b)),
        );
        assert!(matches!(sel, CertifiedChain::Invalid));
    }
}

#[test]
fn review2_floors_shape() {
    let n = 3;
    let delta = 10;
    let lead = 10;
    let now = 5;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let (s1, s1_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let wire = wire_from_blocks(&[(s1, s1_sig)]);

    // Too-short floor list (length 2 != 3) and too-long floor list (length 4 != 3).
    let cert_short = Hash { a: 0x2203, b: 2, c: 0, d: 0 };
    let cert_long = Hash { a: 0x2203, b: 4, c: 0, d: 0 };
    let cert_ok = Hash { a: 0x2203, b: 3, c: 0, d: 0 };
    crypto.register_cert(cert_short, p2_sig, &p2, &[1, 2], mk_floors_zero(2), 0);
    crypto.register_cert(cert_long, p2_sig, &p2, &[1, 2], mk_floors_zero(4), 0);
    crypto.register_cert(cert_ok, p2_sig, &p2, &[1, 2], mk_floors_zero(3), 0);

    for bad_cert in [cert_short, cert_long] {
        assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &bad_cert, &wire));
        assert!(!validate_deployed_k_wire(n, now, delta, lead, &crypto, &bad_cert, &wire));
        let sel = select_deployed_wire(
            n,
            delta,
            now,
            &SelectMode::KeyMono,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(bad_cert, clone_wire_signed_chain(&wire)),
        );
        assert!(matches!(sel, CertifiedChain::Invalid));
    }

    // Control: floor list of length n = 3 accepts.
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_ok, &wire));
    let sel_ok = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::KeyMono,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_ok, wire),
    );
    assert!(matches!(sel_ok, CertifiedChain::CC(_, _)));
}

#[test]
fn review2_floor_raised_in_suffix() {
    let n = 3;
    let delta = 10;
    let lead = 10;
    let now = 6;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0x2204, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[1, 2], mk_floors_zero(n), 0);

    // s1 (slot 3, producer 0) raises producer 0's floor from 0 to 2.
    // s3 (slot 6, producer 0) signs with key_index = 1 < 2.
    let (s1, s1_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 2);
    let (s2, s2_sig) = crypto.make_child(&s1, &s1_sig, 4, h(202), 0);
    let (s3_bad, s3_bad_sig) = crypto.make_child(&s2, &s2_sig, 6, h(203), 1);
    let wire_bad = wire_from_blocks(&[
        (clone_block(&s1), s1_sig),
        (clone_block(&s2), s2_sig),
        (s3_bad, s3_bad_sig),
    ]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_bad));
    assert!(!validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_bad));
    let sel_bad = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::KeyMono,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, wire_bad),
    );
    assert!(matches!(sel_bad, CertifiedChain::Invalid));

    // Control: s3 at slot 6 uses key_index = 2 >= floor 2.
    let (s3_ok, s3_ok_sig) = crypto.make_child(&s2, &s2_sig, 6, h(203), 2);
    let wire_ok = wire_from_blocks(&[(s1, s1_sig), (s2, s2_sig), (s3_ok, s3_ok_sig)]);
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_ok));
    let sel_ok = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::KeyMono,
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, wire_ok),
    );
    assert!(matches!(sel_ok, CertifiedChain::CC(_, _)));
}

#[test]
fn review2_era_zero_suffix() {
    let n = 3;
    let delta = 10;
    let lead = 10;
    let now = 5;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let cert_h = Hash { a: 0x2205, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p2_sig, &p2, &[1, 2], mk_floors_zero(n), 0);

    let (s1, s1_sig) = crypto.make_child(&p2, &p2_sig, 3, h(201), 0);
    let (s2, s2_sig) = crypto.make_child(&s1, &s1_sig, 4, h(202), 0);
    let wire = wire_from_blocks(&[(s1, s1_sig), (s2, s2_sig)]);

    assert!(!validate_deployed_sched_wire(n, 0, now, delta, lead, &crypto, &cert_h, &wire));
    let sel_bad = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Sched(0),
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&wire)),
    );
    assert!(matches!(sel_bad, CertifiedChain::Invalid));

    // Control: non-zero era = 10 accepts the same suffix.
    assert!(validate_deployed_sched_wire(n, 10, now, delta, lead, &crypto, &cert_h, &wire));
    let sel_ok = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Sched(10),
        &crypto,
        CertifiedChain::Invalid,
        WireCertifiedChain::WCC(cert_h, wire),
    );
    assert!(matches!(sel_ok, CertifiedChain::CC(_, _)));
}

#[test]
fn review2_slot_order_full() {
    let n = 3;
    let delta = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let cur_g = || mk_chain(&[clone_block(&g)]);

    // Equal slot: [0, 1, 2, 2] (density at [0, 3) holds 4 >= 2; tip_slot = 2 >= n - 1).
    let (_, eq_wire) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0), (2, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            clone_wire_signed_chain(&eq_wire),
        )),
        1
    );
    assert_eq!(
        chain_len(&select_wire_chain_list(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            WireChainList::WCCons(eq_wire, Box::new(WireChainList::WCNil)),
        )),
        1
    );
    let (_, eq_ctrl) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (2, h(102), 0), (3, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            clone_wire_signed_chain(&eq_ctrl),
        )),
        4
    );
    assert_eq!(
        chain_len(&select_wire_chain_list(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            WireChainList::WCCons(eq_ctrl, Box::new(WireChainList::WCNil)),
        )),
        4
    );

    // Earlier slot: [0, 1, 3, 2] (density at [0, 3) holds 3 >= 2; tip_slot = 2 >= n - 1).
    let (_, lt_wire) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (3, h(102), 0), (2, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            clone_wire_signed_chain(&lt_wire),
        )),
        1
    );
    assert_eq!(
        chain_len(&select_wire_chain_list(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            WireChainList::WCCons(lt_wire, Box::new(WireChainList::WCNil)),
        )),
        1
    );
    let (_, lt_ctrl) =
        crypto.build_post_genesis_wire(&g, &g_sig, &[(1, h(101), 0), (3, h(102), 0), (4, h(103), 0)]);
    assert_eq!(
        chain_len(&select_wire_chain(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            clone_wire_signed_chain(&lt_ctrl),
        )),
        4
    );
    assert_eq!(
        chain_len(&select_wire_chain_list(
            n,
            delta,
            now,
            &SelectMode::Plain,
            &g,
            &g_sig,
            &crypto,
            cur_g(),
            WireChainList::WCCons(lt_ctrl, Box::new(WireChainList::WCNil)),
        )),
        4
    );
}

#[test]
fn review2_slot_order_suffix() {
    let n = 3;
    let era = 10;
    let delta = 10;
    let lead = 10;
    let now = 10;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);
    let (p3, p3_sig) = crypto.make_child(&p2, &p2_sig, 3, h(103), 0);
    let cert_h = Hash { a: 0x2206, b: 1, c: 2, d: 3 };
    crypto.register_cert(cert_h, p3_sig, &p3, &[2, 3], mk_floors_zero(n), 0);

    // Equal slot (3 == cert tip_slot 3) and earlier slot (2 < cert tip_slot 3).
    for bad_slot in [3u64, 2] {
        let (s1, s1_sig) = crypto.make_child(&p3, &p3_sig, bad_slot, h(201), 0);
        let wire_bad = wire_from_blocks(&[(s1, s1_sig)]);
        assert!(!validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_bad));
        assert!(!validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_bad));
        assert!(!validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_h, &wire_bad));
        assert!(!validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, &wire_bad));
        for mode in [
            SelectMode::Plain,
            SelectMode::KeyMono,
            SelectMode::Sched(era),
            SelectMode::Lock,
        ] {
            let sel = select_deployed_wire(
                n,
                delta,
                now,
                &mode,
                &crypto,
                CertifiedChain::Invalid,
                WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&wire_bad)),
            );
            assert!(matches!(sel, CertifiedChain::Invalid));
        }
    }

    // Control: first suffix block strictly later than cert tip_slot (4 > 3).
    let (s1_ok, s1_ok_sig) = crypto.make_child(&p3, &p3_sig, 4, h(201), 0);
    let wire_ok = wire_from_blocks(&[(s1_ok, s1_ok_sig)]);
    assert!(validate_deployed_wire(n, now, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_k_wire(n, now, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_sched_wire(n, era, now, delta, lead, &crypto, &cert_h, &wire_ok));
    assert!(validate_deployed_lock_wire(n, now, delta, lead, &crypto, &cert_h, &wire_ok));
    for mode in [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(era),
        SelectMode::Lock,
    ] {
        let sel = select_deployed_wire(
            n,
            delta,
            now,
            &mode,
            &crypto,
            CertifiedChain::Invalid,
            WireCertifiedChain::WCC(cert_h, clone_wire_signed_chain(&wire_ok)),
        );
        assert!(matches!(sel, CertifiedChain::CC(_, _)));
    }
}

#[test]
fn test_q1_valid_chain_genesis_height_u64_max_rejected() {
    let g = Block {
        slot: 0,
        height: u64::MAX,
        prev: None,
        id: h(100),
        contents_hash: h(101),
        key_index: 0,
    };
    let b = Block {
        slot: 1,
        height: 0,
        prev: Some(h(100)),
        id: h(102),
        contents_hash: h(103),
        key_index: 0,
    };
    let cand = mk_chain(&[g, b]);
    assert!(!valid_chain(3, &cand));
}

#[test]
fn test_q1_child_ok_parent_height_u64_max_rejected() {
    let parent = Block {
        slot: 5,
        height: u64::MAX,
        prev: None,
        id: h(100),
        contents_hash: h(101),
        key_index: 0,
    };
    let child = Block {
        slot: 0,
        height: 0,
        prev: Some(h(100)),
        id: h(102),
        contents_hash: h(103),
        key_index: 0,
    };
    assert!(!child_ok(&parent, &child));
}

#[test]
fn test_q1_validate_suffix_u64_max_tip_rejected() {
    let cl_slot_max = CertClaim {
        tip_slot: u64::MAX,
        tip_height: 2,
        tip_id: h(100),
        tail: Chain::Nil,
    };
    let s1_low_slot = Block {
        slot: 0,
        height: 3,
        prev: Some(h(100)),
        id: h(102),
        contents_hash: h(103),
        key_index: 0,
    };
    let sfx1 = mk_chain(&[s1_low_slot]);
    assert!(!validate_suffix(3, &cl_slot_max, &sfx1));

    let cl_height_max = CertClaim {
        tip_slot: 5,
        tip_height: u64::MAX,
        tip_id: h(100),
        tail: Chain::Nil,
    };
    let s1_zero_height = Block {
        slot: 0,
        height: 0,
        prev: Some(h(100)),
        id: h(102),
        contents_hash: h(103),
        key_index: 0,
    };
    let sfx2 = mk_chain(&[s1_zero_height]);
    assert!(!validate_suffix(3, &cl_height_max, &sfx2));
}

#[test]
fn test_q1_validate_deployed_verified_cert_tip_slot_u64_max_rejected() {
    let n = 3;
    let crypto = StrongCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(100), 0);
    let (p1, p1_sig) = crypto.make_child(&g, &g_sig, 1, h(101), 0);
    let (p2, p2_sig) = crypto.make_child(&p1, &p1_sig, 2, h(102), 0);

    // Case 1: valid=true cert with tip_slot = u64::MAX and 1-block suffix at slot 0 (future_ok passes).
    let cert_max = Hash { a: 0x9101, b: 1, c: 2, d: 3 };
    crypto.certs.borrow_mut().insert(
        hkey(&cert_max),
        StrongCert {
            valid: true,
            tip_sig: p2_sig,
            tip_id: p2.id,
            tip_slot: u64::MAX,
            tip_height: 2,
            tail: TailG::TNil,
            floors: mk_floors_zero(n),
            gen_val: 0,
        },
    );
    let (s_zero, s_zero_sig) = crypto.make_child(&p2, &p2_sig, 0, h(201), 0);
    let wire_1 = wire_from_blocks(&[(s_zero, s_zero_sig)]);
    assert!(!validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_max, &wire_1));

    // Case 2 (F3): valid=true cert with tip_slot = u64::MAX - 1 and 2-block suffix [u64::MAX, 0],
    // where tip = 0 passes future_ok(5, 1, 0) and st.tip_slot < s1.slot passes, before links_from rejects.
    let cert_m1 = Hash { a: 0x9102, b: 1, c: 2, d: 3 };
    crypto.certs.borrow_mut().insert(
        hkey(&cert_m1),
        StrongCert {
            valid: true,
            tip_sig: p2_sig,
            tip_id: p2.id,
            tip_slot: u64::MAX - 1,
            tip_height: 2,
            tail: TailG::TNil,
            floors: mk_floors_zero(n),
            gen_val: 0,
        },
    );
    let (s1, s1_sig) = crypto.make_child(&p2, &p2_sig, u64::MAX, h(202), 0);
    let (s2, s2_sig) = crypto.make_child(&s1, &s1_sig, 0, h(203), 0);
    let wire_2 = wire_from_blocks(&[(s1, s1_sig), (s2, s2_sig)]);
    assert!(!validate_deployed_wire(n, 5, 10, 1, &crypto, &cert_m1, &wire_2));
}
