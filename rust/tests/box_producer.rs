use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use molt_petit::{
    attach_sealed_deployed, block_eq, choose_key_deployed, claim_of_state, hash_eq,
    key_floor_deployed, produce_with_box, producer_for_slot, propose_block_deployed,
    roster_lookup, seal_block, seal_lookup, seal_with, select_deployed_wire, select_deployed_wire_list,
    select_node_wire, select_node_wire_list, strip_sigs, suffix_on_roster, valid_chain, Block,
    CertClaim, CertStateG, CertifiedChain, Crypto, CryptoD, FloorsG, Hash, HashG,
    ProduceOutcome, RosterList, SealStore, SelectMode, SignedBlock, SignedChain, TailG, WireBlock,
    WireCertifiedChain, WireCertifiedChainList, WireSignedChain,
};

fn h(v: u64) -> Hash {
    Hash { a: v, b: 0, c: 0, d: 0 }
}

fn hg(x: Hash) -> HashG<u64> {
    HashG { a: x.a, b: x.b, c: x.c, d: x.d }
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

fn clone_signed_chain(sc: &SignedChain) -> SignedChain {
    match sc {
        SignedChain::SNil => SignedChain::SNil,
        SignedChain::SCons(b, sig, tl) => {
            SignedChain::SCons(clone_block(b), *sig, Box::new(clone_signed_chain(tl)))
        }
    }
}

fn signed_chain_eq(a: &SignedChain, b: &SignedChain) -> bool {
    match (a, b) {
        (SignedChain::SNil, SignedChain::SNil) => true,
        (SignedChain::SCons(ba, sa, ta), SignedChain::SCons(bb, sb, tb)) => {
            block_eq(ba, bb) && hash_eq(sa, sb) && signed_chain_eq(ta, tb)
        }
        _ => false,
    }
}

fn signed_tip(sc: &SignedChain) -> Option<(Block, Hash)> {
    match sc {
        SignedChain::SNil => None,
        SignedChain::SCons(b, sig, tl) => match signed_tip(tl) {
            None => Some((clone_block(b), *sig)),
            Some(t) => Some(t),
        },
    }
}

fn signed_to_vec(sc: &SignedChain) -> Vec<(Block, Hash)> {
    let mut out = Vec::new();
    let mut cur = sc;
    while let SignedChain::SCons(b, sig, tl) = cur {
        out.push((clone_block(b), *sig));
        cur = tl;
    }
    out
}

fn vec_to_signed(items: &[(Block, Hash)]) -> SignedChain {
    let mut acc = SignedChain::SNil;
    for (b, sig) in items.iter().rev() {
        acc = SignedChain::SCons(clone_block(b), *sig, Box::new(acc));
    }
    acc
}

fn to_wire_signed(sc: &SignedChain) -> WireSignedChain {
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
            Box::new(to_wire_signed(tl)),
        ),
    }
}

fn to_wire_certified(cc: &CertifiedChain) -> WireCertifiedChain {
    match cc {
        CertifiedChain::Invalid => WireCertifiedChain::WInvalid,
        CertifiedChain::CC(c, s) => WireCertifiedChain::WCC(*c, to_wire_signed(s)),
    }
}

fn mk_tail(slots: &[u64]) -> TailG<u64> {
    let mut acc = TailG::TNil;
    for &s in slots.iter().rev() {
        acc = TailG::TCons(1, s, Box::new(acc));
    }
    acc
}

fn mk_floors(floors: &[u64]) -> FloorsG<u64> {
    let mut acc = FloorsG::FNil;
    for &f in floors.iter().rev() {
        acc = FloorsG::FCons(f, Box::new(acc));
    }
    acc
}

fn mk_roster(versions: &[u64]) -> RosterList {
    let mut acc = RosterList::RNil;
    for &v in versions.iter().rev() {
        acc = RosterList::RCons(v, Box::new(acc));
    }
    acc
}

struct CertRecord {
    blocks: Vec<(Block, Hash)>,
    tip_sig: Hash,
    state: CertStateG<u64>,
    floors: FloorsG<u64>,
    tip_gen: u64,
}

/// Test crypto with:
/// - a `Cell<u64>` counter in `sign` so every call returns a distinct signature,
/// - certificates implemented as handles to verified lists of signed blocks.
struct BoxTestCrypto {
    n: u64,
    sign_calls: Cell<u64>,
    certs: RefCell<HashMap<(u64, u64, u64, u64), CertRecord>>,
    next_cert_id: Cell<u64>,
}

impl BoxTestCrypto {
    fn new(n: u64) -> Self {
        Self {
            n,
            sign_calls: Cell::new(0),
            certs: RefCell::new(HashMap::new()),
            next_cert_id: Cell::new(1),
        }
    }

    fn sk_for(i: u64, j: u64) -> Hash {
        Hash { a: i, b: j, c: 0x534B_504B, d: 0x01 }
    }

    fn mac_for(&self, key: &Hash, b: &Block, nonce: u64) -> Hash {
        let (has_prev, prev) = match b.prev {
            Some(p) => (1u64, p),
            None => (0u64, h(0)),
        };
        hash_words(&[
            0x5349_4702,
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
            nonce,
        ])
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

    /// Build and store a certificate handle for a non-empty list of signed blocks.
    fn cert_from_blocks(&self, blocks: &[(Block, Hash)]) -> Hash {
        assert!(!blocks.is_empty());
        let sc = vec_to_signed(blocks);
        assert!(valid_chain(self.n, &strip_sigs(&sc)));
        let (tip_b, tip_sig) = blocks.last().expect("non-empty");
        let slots: Vec<u64> = blocks.iter().map(|(b, _)| b.slot).collect();
        let mut floors = vec![0u64; self.n as usize];
        for (b, _) in blocks {
            let p = producer_for_slot(self.n, b.slot) as usize;
            if b.key_index > floors[p] {
                floors[p] = b.key_index;
            }
        }
        let cid = self.next_cert_id.get();
        self.next_cert_id.set(cid + 1);
        let handle = hash_words(&[0x4345_5254, cid, tip_b.id.a, tip_sig.a]);
        let rec = CertRecord {
            blocks: blocks.iter().map(|(b, s)| (clone_block(b), *s)).collect(),
            tip_sig: *tip_sig,
            state: CertStateG {
                tip_id: hg(tip_b.id),
                tip_slot: tip_b.slot,
                tip_height: tip_b.height,
                tail: mk_tail(&slots),
            },
            floors: mk_floors(&floors),
            tip_gen: tip_b.key_index,
        };
        self.certs.borrow_mut().insert(hkey(&handle), rec);
        handle
    }

    /// Reconstruct the full signed chain that `(cert, suffix)` stands for.
    fn full_chain_of(&self, cc: &CertifiedChain) -> Vec<(Block, Hash)> {
        match cc {
            CertifiedChain::Invalid => panic!("invalid certified chain"),
            CertifiedChain::CC(cert, suffix) => {
                let certs = self.certs.borrow();
                let rec = certs.get(&hkey(cert)).expect("known cert");
                let mut out: Vec<(Block, Hash)> =
                    rec.blocks.iter().map(|(b, s)| (clone_block(b), *s)).collect();
                out.extend(signed_to_vec(suffix));
                out
            }
        }
    }
}

impl Crypto for BoxTestCrypto {
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool {
        if sig.d == 0 {
            return false;
        }
        let mac = self.mac_for(key, b, sig.d);
        sig.a == mac.a && sig.b == mac.b && sig.c == mac.c
    }

    fn key_for(&self, i: u64, j: u64) -> Hash {
        hash_words(&[0x4B45_5901, i, j])
    }

    fn sign(&self, sk: &Hash, b: &Block) -> Hash {
        let cnt = self.sign_calls.get() + 1;
        self.sign_calls.set(cnt);
        let key = self.key_for(sk.a, sk.b);
        let mac = self.mac_for(&key, b, cnt);
        Hash { a: mac.a, b: mac.b, c: mac.c, d: cnt }
    }

    fn cert_verify(&self, cert: &Hash) -> bool {
        self.certs.borrow().contains_key(&hkey(cert))
    }

    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        claim_of_state(self.n, &self.cert_state(cert))
    }
}

impl CryptoD for BoxTestCrypto {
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
            0x424C_4B49,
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
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| CertStateG {
                tip_id: HashG {
                    a: c.state.tip_id.a,
                    b: c.state.tip_id.b,
                    c: c.state.tip_id.c,
                    d: c.state.tip_id.d,
                },
                tip_slot: c.state.tip_slot,
                tip_height: c.state.tip_height,
                tail: clone_tail(&c.state.tail),
            })
            .unwrap_or(CertStateG {
                tip_id: hg(h(0)),
                tip_slot: 0,
                tip_height: 0,
                tail: TailG::TNil,
            })
    }

    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64> {
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| clone_floors_g(&c.floors))
            .unwrap_or(FloorsG::FNil)
    }

    fn cert_gen(&self, cert: &Hash) -> u64 {
        self.certs
            .borrow()
            .get(&hkey(cert))
            .map(|c| c.tip_gen)
            .unwrap_or(0)
    }
}

fn clone_tail(t: &TailG<u64>) -> TailG<u64> {
    match t {
        TailG::TNil => TailG::TNil,
        TailG::TCons(f, s, tl) => TailG::TCons(*f, *s, Box::new(clone_tail(tl))),
    }
}

fn clone_floors_g(fl: &FloorsG<u64>) -> FloorsG<u64> {
    match fl {
        FloorsG::FNil => FloorsG::FNil,
        FloorsG::FCons(v, tl) => FloorsG::FCons(*v, Box::new(clone_floors_g(tl))),
    }
}

fn certified_eq(a: &CertifiedChain, b: &CertifiedChain) -> bool {
    match (a, b) {
        (CertifiedChain::Invalid, CertifiedChain::Invalid) => true,
        (CertifiedChain::CC(ca, sa), CertifiedChain::CC(cb, sb)) => {
            hash_eq(ca, cb) && signed_chain_eq(sa, sb)
        }
        _ => false,
    }
}

fn full_blocks_eq(a: &[(Block, Hash)], b: &[(Block, Hash)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for ((ba, sa), (bb, sb)) in a.iter().zip(b.iter()) {
        if !block_eq(ba, bb) || !hash_eq(sa, sb) {
            return false;
        }
    }
    true
}

#[test]
fn test_a_normal_run_extends_and_peer_accepts_all_modes_empty_and_nonempty() {
    let n = 4;
    let delta = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(clone_block(&g), g_sig)]);
    let roster = mk_roster(&[0, 1]);

    let modes = [
        SelectMode::Plain,
        SelectMode::KeyMono,
        SelectMode::Sched(2),
        SelectMode::Lock,
    ];

    for (idx, mode) in modes.iter().enumerate() {
        // 1. Empty suffix: extend (gen_cert, SNil) at slot 1.
        let p1 = producer_for_slot(n, 1);
        let sk1 = BoxTestCrypto::sk_for(p1, 0);
        let r1 = produce_with_box(
            n,
            p1,
            1,
            mode,
            0,
            h(100 + idx as u64),
            true,
            Some(sk1),
            &crypto,
            SealStore::Empty,
            gen_cert,
            SignedChain::SNil,
        );
        let cc1 = match r1.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("expected Done for empty suffix"),
        };
        let entry1 = seal_lookup(&r1.store, 1).expect("slot 1 stored");
        let (c1, s1) = match &cc1 {
            CertifiedChain::CC(c, s) => (*c, s),
            CertifiedChain::Invalid => panic!("expected CC"),
        };
        assert!(hash_eq(&c1, &gen_cert));
        let (tip1_b, tip1_sig) = signed_tip(s1).expect("non-empty suffix");
        assert!(block_eq(&entry1.block, &tip1_b));
        assert!(hash_eq(&entry1.sig, &tip1_sig));

        let peer1_init = CertifiedChain::CC(gen_cert, SignedChain::SNil);
        let accepted1 = select_node_wire(
            n,
            delta,
            1,
            mode,
            &roster,
            &crypto,
            peer1_init,
            to_wire_certified(&cc1),
        );
        assert!(certified_eq(&accepted1, &cc1));

        // 2. Non-empty suffix: extend cc1 at slot 2.
        let p2 = producer_for_slot(n, 2);
        let ki2 = match mode {
            SelectMode::Sched(era) => 2 / *era,
            _ => 0,
        };
        let sk2 = BoxTestCrypto::sk_for(p2, ki2);
        let s1_clone = clone_signed_chain(s1);
        let r2 = produce_with_box(
            n,
            p2,
            2,
            mode,
            0,
            h(200 + idx as u64),
            true,
            Some(sk2),
            &crypto,
            r1.store,
            gen_cert,
            s1_clone,
        );
        let cc2 = match r2.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("expected Done for non-empty suffix"),
        };
        let (c2, s2) = match &cc2 {
            CertifiedChain::CC(c, s) => (*c, s),
            CertifiedChain::Invalid => panic!("expected CC"),
        };
        assert!(hash_eq(&c2, &gen_cert));
        assert_eq!(signed_to_vec(s2).len(), 2);

        let list = WireCertifiedChainList::WCCCons(
            WireCertifiedChain::WInvalid,
            Box::new(WireCertifiedChainList::WCCCons(
                to_wire_certified(&cc2),
                Box::new(WireCertifiedChainList::WCCNil),
            )),
        );
        let accepted2 =
            select_node_wire_list(n, delta, 2, mode, &roster, &crypto, cc1, list);
        assert!(certified_eq(&accepted2, &cc2));
    }
}

#[test]
fn test_b_two_runs_different_contents_return_first_block_one_signature() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);

    let calls_before = crypto.sign_calls.get();
    let run1 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(201),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    let cc1 = match run1.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("expected Done"),
    };
    let calls_after_1 = crypto.sign_calls.get();
    assert_eq!(calls_after_1, calls_before + 1);

    let run2 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(999),
        true,
        Some(sk),
        &crypto,
        run1.store,
        gen_cert,
        SignedChain::SNil,
    );
    let cc2 = match run2.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("expected Done"),
    };
    assert_eq!(crypto.sign_calls.get(), calls_after_1);
    assert!(certified_eq(&cc1, &cc2));

    let s2 = match &cc2 {
        CertifiedChain::CC(_, s) => s,
        CertifiedChain::Invalid => panic!("expected CC"),
    };
    let (b2, sig2) = signed_tip(s2).expect("tip");
    assert!(hash_eq(&b2.contents_hash, &h(201)));
    let stored = seal_lookup(&run2.store, 1).expect("stored");
    assert!(hash_eq(&stored.sig, &sig2));

    // Write-once step drops a second signature for the same slot.
    let extra = seal_with(run2.store, b2, h(77777));
    let kept = extra.entry.expect("existing entry wins");
    assert!(hash_eq(&kept.sig, &sig2));
}

#[test]
fn test_c_crash_after_seal_new_run_returns_sealed_block() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);

    let proposed = propose_block_deployed(
        n,
        me,
        1,
        &SelectMode::KeyMono,
        0,
        h(301),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .expect("proposal valid");
    let sealed = seal_block(n, me, true, Some(sk), &crypto, SealStore::Empty, proposed);
    let sb = sealed.entry.expect("sealed");
    // Crash before attach_sealed_deployed: only `sealed.store` and `(gen_cert, SNil)` survive.

    let recovered = produce_with_box(
        n,
        me,
        1,
        &SelectMode::KeyMono,
        0,
        h(302),
        true,
        Some(sk),
        &crypto,
        sealed.store,
        gen_cert,
        SignedChain::SNil,
    );
    let cc = match recovered.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("expected Done"),
    };
    let s = match &cc {
        CertifiedChain::CC(_, s) => s,
        CertifiedChain::Invalid => panic!("expected CC"),
    };
    let (tip_b, tip_sig) = signed_tip(s).expect("tip");
    assert!(block_eq(&tip_b, &sb.block));
    assert!(hash_eq(&tip_sig, &sb.sig));
}

#[test]
fn test_d_full_entry_returned_without_key_or_open_window_without_signing() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);

    let run1 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(401),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    let cc1 = match run1.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("expected Done"),
    };
    let calls_before = crypto.sign_calls.get();

    let cand2 = propose_block_deployed(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(402),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .expect("proposal valid");
    let seal2 = seal_block(n, me, false, None, &crypto, run1.store, cand2);
    assert_eq!(crypto.sign_calls.get(), calls_before);
    let sb2 = seal2.entry.expect("full entry returned");

    let run2 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(403),
        false,
        None,
        &crypto,
        seal2.store,
        gen_cert,
        SignedChain::SNil,
    );
    assert_eq!(crypto.sign_calls.get(), calls_before);
    let cc2 = match run2.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("expected Done"),
    };
    assert!(certified_eq(&cc1, &cc2));
    let s2 = match &cc2 {
        CertifiedChain::CC(_, s) => s,
        CertifiedChain::Invalid => panic!("expected CC"),
    };
    let (tip_b, tip_sig) = signed_tip(s2).expect("tip");
    assert!(block_eq(&tip_b, &sb2.block));
    assert!(hash_eq(&tip_sig, &sb2.sig));
}

#[test]
fn test_e_window_closed_or_no_key_returns_nothing_and_leaves_store_unchanged() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);

    let calls_before = crypto.sign_calls.get();
    let closed = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(501),
        false,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(closed.outcome, ProduceOutcome::NotSealed));
    assert!(seal_lookup(&closed.store, 1).is_none());
    assert_eq!(crypto.sign_calls.get(), calls_before);

    let no_key = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(502),
        true,
        None,
        &crypto,
        closed.store,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(no_key.outcome, ProduceOutcome::NotSealed));
    assert!(seal_lookup(&no_key.store, 1).is_none());
    assert_eq!(crypto.sign_calls.get(), calls_before);
}

#[test]
fn test_f_rejected_not_dense_told_apart_from_not_sealed_and_entry_stays_empty() {
    let n = 4; // quorum = 3
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    let r1 = produce_with_box(
        n,
        producer_for_slot(n, 1),
        1,
        &SelectMode::Plain,
        0,
        h(601),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 1), 0)),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    let s1 = match r1.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("slot 1"),
    };
    let r2 = produce_with_box(
        n,
        producer_for_slot(n, 2),
        2,
        &SelectMode::Plain,
        0,
        h(602),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 2), 0)),
        &crypto,
        r1.store,
        gen_cert,
        s1,
    );
    let s2 = match r2.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("slot 2"),
    };

    // Slot 5 skips slots 3 and 4 -> window [1, 5) has only 2 blocks (< 3) -> not dense.
    let rej = produce_with_box(
        n,
        producer_for_slot(n, 5),
        5,
        &SelectMode::Plain,
        0,
        h(605),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 5), 0)),
        &crypto,
        r2.store,
        gen_cert,
        clone_signed_chain(&s2),
    );
    assert!(matches!(rej.outcome, ProduceOutcome::Rejected));
    assert!(seal_lookup(&rej.store, 5).is_none());

    // Slot 3 is dense, so with window closed it is NotSealed (distinct from Rejected).
    let not_sealed = produce_with_box(
        n,
        producer_for_slot(n, 3),
        3,
        &SelectMode::Plain,
        0,
        h(603),
        false,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 3), 0)),
        &crypto,
        rej.store,
        gen_cert,
        s2,
    );
    assert!(matches!(not_sealed.outcome, ProduceOutcome::NotSealed));
    assert!(seal_lookup(&not_sealed.store, 3).is_none());
}

#[test]
fn test_g_key_floor_mode1_cert_and_suffix_key_switch_and_modes_2_and_3() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(clone_block(&g), g_sig)]);
    let gen_floors = crypto.cert_floors_state(&gen_cert);
    assert_eq!(key_floor_deployed(n, 1, &gen_floors, &SignedChain::SNil), 0);

    // Mode 1: slot 1 uses ki = 1 (floor in suffix).
    let mut store = SealStore::Empty;
    let mut sfx = SignedChain::SNil;
    let r1 = produce_with_box(
        n,
        1,
        1,
        &SelectMode::KeyMono,
        1,
        h(701),
        true,
        Some(BoxTestCrypto::sk_for(1, 1)),
        &crypto,
        store,
        gen_cert,
        sfx,
    );
    store = r1.store;
    sfx = match r1.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("slot 1"),
    };
    assert_eq!(key_floor_deployed(n, 1, &gen_floors, &sfx), 1);

    for slot in 2..=4 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::KeyMono,
            0,
            h(700 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            store,
            gen_cert,
            sfx,
        );
        store = r.store;
        sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("slot"),
        };
    }
    assert_eq!(key_floor_deployed(n, 1, &gen_floors, &sfx), 1);
    assert_eq!(
        choose_key_deployed(n, 5, &SelectMode::KeyMono, 0, &gen_floors, &sfx),
        Some(1)
    );

    // Fold [G, 1..=4] into an updated certificate, so floor 1 now comes from the certificate.
    let prefix_blocks = crypto.full_chain_of(&CertifiedChain::CC(gen_cert, clone_signed_chain(&sfx)));
    let cert_4 = crypto.cert_from_blocks(&prefix_blocks);
    let cert4_floors = crypto.cert_floors_state(&cert_4);
    assert_eq!(key_floor_deployed(n, 1, &cert4_floors, &SignedChain::SNil), 1);
    assert_eq!(
        choose_key_deployed(n, 5, &SelectMode::KeyMono, 0, &cert4_floors, &SignedChain::SNil),
        Some(1)
    );

    // Slot 5 with stale own_ki = 0 reads floor = 1 from the certificate.
    let r5 = produce_with_box(
        n,
        1,
        5,
        &SelectMode::KeyMono,
        0,
        h(705),
        true,
        Some(BoxTestCrypto::sk_for(1, 1)),
        &crypto,
        store,
        cert_4,
        SignedChain::SNil,
    );
    store = r5.store;
    let mut sfx4 = match r5.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("slot 5"),
    };
    assert_eq!(signed_tip(&sfx4).expect("tip").0.key_index, 1);

    for slot in 6..=8 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::KeyMono,
            0,
            h(700 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            store,
            cert_4,
            sfx4,
        );
        store = r.store;
        sfx4 = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("slot"),
        };
    }

    // Key switch at slot 9: own_ki = 4 bumps floor from 1 to 4.
    let r9 = produce_with_box(
        n,
        1,
        9,
        &SelectMode::KeyMono,
        4,
        h(709),
        true,
        Some(BoxTestCrypto::sk_for(1, 4)),
        &crypto,
        store,
        cert_4,
        sfx4,
    );
    let sfx9 = match r9.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("slot 9"),
    };
    assert_eq!(signed_tip(&sfx9).expect("tip").0.key_index, 4);
    assert_eq!(key_floor_deployed(n, 1, &cert4_floors, &sfx9), 4);
    assert_eq!(
        choose_key_deployed(n, 13, &SelectMode::KeyMono, 2, &cert4_floors, &sfx9),
        Some(4)
    );

    // Mode 2 (Sched(2)): slot 1 -> 0, slot 2 -> 1, slot 3 -> 1.
    let sched = SelectMode::Sched(2);
    assert_eq!(
        choose_key_deployed(n, 3, &sched, 99, &gen_floors, &SignedChain::SNil),
        Some(1)
    );
    let m2_1 = produce_with_box(
        n,
        1,
        1,
        &sched,
        99,
        h(711),
        true,
        Some(BoxTestCrypto::sk_for(1, 0)),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    let m2_s1 = match m2_1.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("m2 slot 1"),
    };
    assert_eq!(signed_tip(&m2_s1).expect("tip").0.key_index, 0);
    let m2_2 = produce_with_box(
        n,
        2,
        2,
        &sched,
        99,
        h(712),
        true,
        Some(BoxTestCrypto::sk_for(2, 1)),
        &crypto,
        m2_1.store,
        gen_cert,
        m2_s1,
    );
    let m2_s2 = match m2_2.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("m2 slot 2"),
    };
    assert_eq!(signed_tip(&m2_s2).expect("tip").0.key_index, 1);

    // Mode 3 (Lock): same grid window [0, n) must stay at gen 0; next window [n, 2n) advances to 1.
    let lock = SelectMode::Lock;
    assert_eq!(
        choose_key_deployed(n, 2, &lock, 7, &gen_floors, &SignedChain::SNil),
        Some(7)
    );
    let bad_same_grid = produce_with_box(
        n,
        1,
        1,
        &lock,
        1,
        h(721),
        true,
        Some(BoxTestCrypto::sk_for(1, 1)),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(bad_same_grid.outcome, ProduceOutcome::Rejected));

    let mut lock_store = SealStore::Empty;
    let mut lock_sfx = SignedChain::SNil;
    for slot in 1..=3 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &lock,
            0,
            h(730 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            lock_store,
            gen_cert,
            lock_sfx,
        );
        lock_store = r.store;
        lock_sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("lock grid 0"),
        };
    }
    let r_grid1 = produce_with_box(
        n,
        producer_for_slot(n, 4),
        4,
        &lock,
        1,
        h(734),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 4), 1)),
        &crypto,
        lock_store,
        gen_cert,
        lock_sfx,
    );
    let s_grid1 = match r_grid1.outcome {
        ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
        _ => panic!("grid 1"),
    };
    assert_eq!(signed_tip(&s_grid1).expect("tip").0.key_index, 1);
}

#[test]
fn test_h_guards_era0_n0_wrong_slot_and_slot0() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let gen_floors = crypto.cert_floors_state(&gen_cert);
    let sk = BoxTestCrypto::sk_for(1, 0);

    // era = 0
    assert!(
        choose_key_deployed(n, 1, &SelectMode::Sched(0), 0, &gen_floors, &SignedChain::SNil)
            .is_none()
    );
    assert!(propose_block_deployed(
        n,
        1,
        1,
        &SelectMode::Sched(0),
        0,
        h(1),
        &crypto,
        &gen_cert,
        &SignedChain::SNil
    )
    .is_none());
    let r_era0 = produce_with_box(
        n,
        1,
        1,
        &SelectMode::Sched(0),
        0,
        h(1),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r_era0.outcome, ProduceOutcome::Rejected));

    // n = 0
    assert_eq!(key_floor_deployed(0, 1, &gen_floors, &SignedChain::SNil), 0);
    assert!(
        choose_key_deployed(0, 1, &SelectMode::KeyMono, 0, &gen_floors, &SignedChain::SNil)
            .is_none()
    );
    assert!(propose_block_deployed(
        0,
        1,
        1,
        &SelectMode::Plain,
        0,
        h(1),
        &crypto,
        &gen_cert,
        &SignedChain::SNil
    )
    .is_none());
    let r_n0 = produce_with_box(
        0,
        1,
        1,
        &SelectMode::Plain,
        0,
        h(1),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r_n0.outcome, ProduceOutcome::Rejected));

    // wrong slot (slot 2 belongs to producer 2, not 1)
    assert!(propose_block_deployed(
        n,
        1,
        2,
        &SelectMode::Plain,
        0,
        h(1),
        &crypto,
        &gen_cert,
        &SignedChain::SNil
    )
    .is_none());
    let r_wrong = produce_with_box(
        n,
        1,
        2,
        &SelectMode::Plain,
        0,
        h(1),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r_wrong.outcome, ProduceOutcome::Rejected));

    // slot 0
    assert!(propose_block_deployed(
        n,
        0,
        0,
        &SelectMode::Plain,
        0,
        h(1),
        &crypto,
        &gen_cert,
        &SignedChain::SNil
    )
    .is_none());
    let r_slot0 = produce_with_box(
        n,
        0,
        0,
        &SelectMode::Plain,
        0,
        h(1),
        true,
        Some(BoxTestCrypto::sk_for(0, 0)),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r_slot0.outcome, ProduceOutcome::Rejected));

    // Direct seal guards for n = 0, wrong slot, slot 0.
    let valid_b = propose_block_deployed(
        n,
        1,
        1,
        &SelectMode::Plain,
        0,
        h(1),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .expect("valid_b");
    let s_n0 = seal_block(0, 1, true, Some(sk), &crypto, SealStore::Empty, clone_block(&valid_b));
    assert!(s_n0.entry.is_none());
    let s_wrong = seal_block(n, 2, true, Some(sk), &crypto, s_n0.store, valid_b);
    assert!(s_wrong.entry.is_none());
    let slot0_b = Block {
        slot: 0,
        height: 1,
        prev: None,
        id: h(1),
        contents_hash: h(1),
        key_index: 0,
    };
    let s_slot0 = seal_block(
        n,
        0,
        true,
        Some(BoxTestCrypto::sk_for(0, 0)),
        &crypto,
        s_wrong.store,
        slot0_b,
    );
    assert!(s_slot0.entry.is_none());
    assert!(seal_lookup(&s_slot0.store, 0).is_none());
    assert!(seal_lookup(&s_slot0.store, 1).is_none());
}

#[test]
fn test_i_unverifying_signature_is_not_stored() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let me = producer_for_slot(n, 1);

    let wrong_sk = BoxTestCrypto::sk_for(me + 1, 0);
    let res1 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(901),
        true,
        Some(wrong_sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(res1.outcome, ProduceOutcome::NotSealed));
    assert!(seal_lookup(&res1.store, 1).is_none());

    let good_sk = BoxTestCrypto::sk_for(me, 0);
    let res2 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(902),
        true,
        Some(good_sk),
        &crypto,
        res1.store,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(res2.outcome, ProduceOutcome::Done(_)));
    assert!(seal_lookup(&res2.store, 1).is_some());
}

#[test]
fn test_j_attach_refuses_different_parent_signature() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig1) = crypto.make_genesis(0, h(1000), 0);
    let g_sig2 = crypto.sign(&BoxTestCrypto::sk_for(producer_for_slot(n, 0), 0), &g);
    assert!(!hash_eq(&g_sig1, &g_sig2));

    let cert1 = crypto.cert_from_blocks(&[(clone_block(&g), g_sig1)]);
    let cert2 = crypto.cert_from_blocks(&[(g, g_sig2)]);

    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);
    let b_on_2 = propose_block_deployed(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(1001),
        &crypto,
        &cert2,
        &SignedChain::SNil,
    )
    .expect("proposal on cert2");
    let sealed_on_2 = seal_block(n, me, true, Some(sk), &crypto, SealStore::Empty, b_on_2)
        .entry
        .expect("sealed on cert2");

    // Attaching onto cert1 (same g, different g_sig) must fail id recomputation check.
    assert!(attach_sealed_deployed(
        n,
        &SelectMode::Plain,
        &crypto,
        cert1,
        SignedChain::SNil,
        SignedBlock {
            block: clone_block(&sealed_on_2.block),
            sig: sealed_on_2.sig,
        },
    )
    .is_none());

    // Attaching onto cert2 succeeds.
    assert!(attach_sealed_deployed(
        n,
        &SelectMode::Plain,
        &crypto,
        cert2,
        SignedChain::SNil,
        sealed_on_2,
    )
    .is_some());
}

#[test]
fn test_k_mode3_wrapper_drops_off_roster_and_future_without_lookup() {
    let n = 4;
    let delta = 4;
    let now = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    // Build [1, 2, 3] with ki = 0 (grid 0), then slot 4 (grid 1) with ki = 2.
    let mut store = SealStore::Empty;
    let mut sfx = SignedChain::SNil;
    for slot in 1..=3 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::Lock,
            0,
            h(1100 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            store,
            gen_cert,
            sfx,
        );
        store = r.store;
        sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("grid 0"),
        };
    }
    let sfx_3 = clone_signed_chain(&sfx);
    let r4_off_roster = produce_with_box(
        n,
        producer_for_slot(n, 4),
        4,
        &SelectMode::Lock,
        2,
        h(1104),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 4), 2)),
        &crypto,
        store,
        gen_cert,
        sfx,
    );
    let cc_off_roster = match r4_off_roster.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("lockstep itself allows 0 -> 2 across grid boundary"),
    };

    // select_deployed_wire alone ACCEPTS cc_off_roster.
    let cur0 = CertifiedChain::CC(gen_cert, SignedChain::SNil);
    let sel_raw = select_deployed_wire(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &crypto,
        cur0,
        to_wire_certified(&cc_off_roster),
    );
    assert!(certified_eq(&sel_raw, &cc_off_roster));

    // Roster says grid 0 -> 0, grid 1 -> 1. select_node_wire DROPS cc_off_roster.
    let roster = mk_roster(&[0, 1]);
    assert_eq!(roster_lookup(&roster, 0), Some(0));
    assert_eq!(roster_lookup(&roster, 1), Some(1));
    assert_eq!(roster_lookup(&roster, 2), None);
    let cur1 = CertifiedChain::CC(gen_cert, SignedChain::SNil);
    let sel_node = select_node_wire(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &roster,
        &crypto,
        CertifiedChain::CC(gen_cert, SignedChain::SNil),
        to_wire_certified(&cc_off_roster),
    );
    assert!(certified_eq(&sel_node, &cur1));

    // Block with slot > now (slot 5 > now = 4, grid 1 where roster[1] == 1) is dropped
    // BEFORE looking up version, and slot 8 > now = 4 (missing window 2 in roster) is dropped cleanly.
    let future_same_win = WireSignedChain::WCons(
        WireBlock {
            slot: 5,
            height: 1,
            contents_hash: h(1105),
            key_index: 1,
        },
        h(1),
        Box::new(WireSignedChain::WNil),
    );
    assert!(!suffix_on_roster(n, now, &roster, &future_same_win));

    let future_missing_win = WireSignedChain::WCons(
        WireBlock {
            slot: 8,
            height: 1,
            contents_hash: h(1108),
            key_index: 2,
        },
        h(1),
        Box::new(WireSignedChain::WNil),
    );
    assert!(!suffix_on_roster(n, now, &roster, &future_missing_win));

    // With slot <= now (now = 8) and missing entry for grid 2, suffix_on_roster still drops.
    assert!(!suffix_on_roster(n, 8, &roster, &future_missing_win));

    // List fold drops off-roster and future candidates while keeping valid on-roster ones.
    let valid_wire = to_wire_certified(&cc_off_roster);
    let sel_list_raw = select_deployed_wire_list(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &crypto,
        CertifiedChain::CC(gen_cert, SignedChain::SNil),
        WireCertifiedChainList::WCCCons(
            valid_wire,
            Box::new(WireCertifiedChainList::WCCNil),
        ),
    );
    assert!(certified_eq(&sel_list_raw, &cc_off_roster));

    let r4_on_roster = produce_with_box(
        n,
        producer_for_slot(n, 4),
        4,
        &SelectMode::Lock,
        1,
        h(1140),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 4), 1)),
        &crypto,
        SealStore::Empty,
        gen_cert,
        sfx_3,
    );
    let cc_on_roster = match r4_on_roster.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("on-roster grid 1"),
    };
    let future_cand = WireCertifiedChain::WCC(gen_cert, future_same_win);
    let no_crypto = PanicAllCrypto;
    let sel_future_drop = select_node_wire(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &roster,
        &no_crypto,
        CertifiedChain::CC(gen_cert, SignedChain::SNil),
        WireCertifiedChain::WCC(
            gen_cert,
            WireSignedChain::WCons(
                WireBlock {
                    slot: 5,
                    height: 1,
                    contents_hash: h(1105),
                    key_index: 1,
                },
                h(1),
                Box::new(WireSignedChain::WNil),
            ),
        ),
    );
    assert!(certified_eq(&sel_future_drop, &cur1));

    let sel_list_node = select_node_wire_list(
        n,
        delta,
        now,
        &SelectMode::Lock,
        &roster,
        &crypto,
        CertifiedChain::CC(gen_cert, SignedChain::SNil),
        WireCertifiedChainList::WCCCons(
            to_wire_certified(&cc_off_roster),
            Box::new(WireCertifiedChainList::WCCCons(
                future_cand,
                Box::new(WireCertifiedChainList::WCCCons(
                    to_wire_certified(&cc_on_roster),
                    Box::new(WireCertifiedChainList::WCCNil),
                )),
            )),
        ),
    );
    assert!(certified_eq(&sel_list_node, &cc_on_roster));

    // Non-Lock modes ignore `roster` (identical to `select_deployed_wire` even with `RNil`).
    let empty_roster = RosterList::RNil;
    for non_lock in &[SelectMode::Plain, SelectMode::KeyMono, SelectMode::Sched(2)] {
        let r1 = produce_with_box(
            n,
            1,
            1,
            non_lock,
            0,
            h(1190),
            true,
            Some(BoxTestCrypto::sk_for(1, 0)),
            &crypto,
            SealStore::Empty,
            gen_cert,
            SignedChain::SNil,
        );
        let cc1 = match r1.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("non-lock slot 1"),
        };
        let sel_non_lock = select_node_wire(
            n,
            delta,
            1,
            non_lock,
            &empty_roster,
            &crypto,
            CertifiedChain::CC(gen_cert, SignedChain::SNil),
            to_wire_certified(&cc1),
        );
        assert!(certified_eq(&sel_non_lock, &cc1));
    }
}

#[test]
fn test_l_result_same_before_and_after_certificate_update() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let cert0 = crypto.cert_from_blocks(&[(clone_block(&g), g_sig)]);

    let cases: Vec<(SelectMode, [(u64, u64); 3], u64, u64)> = vec![
        (SelectMode::Plain, [(1, 0), (2, 0), (3, 0)], 0, 0),
        (SelectMode::KeyMono, [(1, 2), (2, 0), (3, 3)], 0, 2),
        (SelectMode::Sched(2), [(1, 0), (2, 1), (3, 1)], 0, 2),
        (SelectMode::Lock, [(1, 0), (2, 0), (3, 0)], 1, 1),
    ];

    for (mode_idx, (mode, prefix_steps, own_ki_5, expected_ki_5)) in cases.iter().enumerate() {
        let mut store_build = SealStore::Empty;
        let mut sfx = SignedChain::SNil;
        for &(slot, ki) in prefix_steps {
            let p = producer_for_slot(n, slot);
            let r = produce_with_box(
                n,
                p,
                slot,
                mode,
                ki,
                h(1200 + (mode_idx as u64) * 10 + slot),
                true,
                Some(BoxTestCrypto::sk_for(p, ki)),
                &crypto,
                store_build,
                cert0,
                sfx,
            );
            store_build = r.store;
            sfx = match r.outcome {
                ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
                _ => panic!("build"),
            };
        }

        let blocks_all = crypto.full_chain_of(&CertifiedChain::CC(cert0, clone_signed_chain(&sfx)));
        assert_eq!(blocks_all.len(), 4);
        // Certificate update 1: fold [G, B1, B2], leaving suffix [B3].
        let cert1 = crypto.cert_from_blocks(&blocks_all[..3]);
        let sfx1 = vec_to_signed(&blocks_all[3..]);
        // Certificate update 2: fold [G, B1, B2, B3], leaving empty suffix [].
        let cert2 = crypto.cert_from_blocks(&blocks_all);
        let sfx2 = SignedChain::SNil;

        let f0 = crypto.cert_floors_state(&cert0);
        let f1 = crypto.cert_floors_state(&cert1);
        let f2 = crypto.cert_floors_state(&cert2);

        if matches!(mode, SelectMode::KeyMono) {
            assert_eq!(key_floor_deployed(n, 1, &f0, &sfx), 2);
            assert_eq!(key_floor_deployed(n, 1, &f1, &sfx1), 2);
            assert_eq!(key_floor_deployed(n, 1, &f2, &sfx2), 2);
        }

        assert_eq!(
            choose_key_deployed(n, 5, mode, *own_ki_5, &f0, &sfx),
            Some(*expected_ki_5)
        );
        assert_eq!(
            choose_key_deployed(n, 5, mode, *own_ki_5, &f1, &sfx1),
            Some(*expected_ki_5)
        );
        assert_eq!(
            choose_key_deployed(n, 5, mode, *own_ki_5, &f2, &sfx2),
            Some(*expected_ki_5)
        );

        let b0 = propose_block_deployed(n, 1, 5, mode, *own_ki_5, h(1250), &crypto, &cert0, &sfx)
            .expect("b0");
        let b1 = propose_block_deployed(n, 1, 5, mode, *own_ki_5, h(1250), &crypto, &cert1, &sfx1)
            .expect("b1");
        let b2 = propose_block_deployed(n, 1, 5, mode, *own_ki_5, h(1250), &crypto, &cert2, &sfx2)
            .expect("b2");
        assert!(block_eq(&b0, &b1));
        assert!(block_eq(&b0, &b2));

        // Same box (SealStore) on all three certificate representations produces the exact same full chain.
        let sk = BoxTestCrypto::sk_for(1, b0.key_index);
        let run0 = produce_with_box(
            n,
            1,
            5,
            mode,
            *own_ki_5,
            h(1250),
            true,
            Some(sk),
            &crypto,
            SealStore::Empty,
            cert0,
            clone_signed_chain(&sfx),
        );
        let cc_out0 = match run0.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("run0"),
        };
        let run1 = produce_with_box(
            n,
            1,
            5,
            mode,
            *own_ki_5,
            h(1250),
            true,
            Some(sk),
            &crypto,
            run0.store,
            cert1,
            clone_signed_chain(&sfx1),
        );
        let cc_out1 = match run1.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("run1"),
        };
        let run2 = produce_with_box(
            n,
            1,
            5,
            mode,
            *own_ki_5,
            h(1250),
            true,
            Some(sk),
            &crypto,
            run1.store,
            cert2,
            clone_signed_chain(&sfx2),
        );
        let cc_out2 = match run2.outcome {
            ProduceOutcome::Done(cc) => cc,
            _ => panic!("run2"),
        };

        let full0 = crypto.full_chain_of(&cc_out0);
        let full1 = crypto.full_chain_of(&cc_out1);
        let full2 = crypto.full_chain_of(&cc_out2);
        assert!(full_blocks_eq(&full0, &full1));
        assert!(full_blocks_eq(&full0, &full2));
    }
}

/// `CryptoD` that panics if any method is invoked (verifies Mode 3 drop before crypto calls).
struct PanicAllCrypto;

impl Crypto for PanicAllCrypto {
    fn verify(&self, _key: &Hash, _b: &Block, _sig: &Hash) -> bool {
        panic!("verify called unexpectedly");
    }
    fn key_for(&self, _i: u64, _j: u64) -> Hash {
        panic!("key_for called unexpectedly");
    }
    fn sign(&self, _sk: &Hash, _b: &Block) -> Hash {
        panic!("sign called unexpectedly");
    }
    fn cert_verify(&self, _cert: &Hash) -> bool {
        panic!("cert_verify called unexpectedly");
    }
    fn cert_claim(&self, _cert: &Hash) -> CertClaim {
        panic!("cert_claim called unexpectedly");
    }
}

impl CryptoD for PanicAllCrypto {
    fn block_id(
        &self,
        _slot: u64,
        _height: u64,
        _prev: Option<Hash>,
        _parent_sig: Option<Hash>,
        _contents_hash: &Hash,
        _key_index: u64,
    ) -> Hash {
        panic!("block_id called unexpectedly");
    }
    fn cert_tip_sig(&self, _cert: &Hash) -> Hash {
        panic!("cert_tip_sig called unexpectedly");
    }
    fn cert_state(&self, _cert: &Hash) -> CertStateG<u64> {
        panic!("cert_state called unexpectedly");
    }
    fn cert_floors_state(&self, _cert: &Hash) -> FloorsG<u64> {
        panic!("cert_floors_state called unexpectedly");
    }
    fn cert_gen(&self, _cert: &Hash) -> u64 {
        panic!("cert_gen called unexpectedly");
    }
}

/// Wrapper around `BoxTestCrypto` that panics if `cert_floors_state` is called,
/// and optionally tracks `block_id` calls or overrides `cert_state`/`cert_floors_state`.
struct GuardCrypto<'a> {
    inner: &'a BoxTestCrypto,
    panic_on_floors: bool,
    override_floors: Option<FloorsG<u64>>,
    override_state: Option<CertStateG<u64>>,
    block_id_calls: Cell<u64>,
}

impl<'a> GuardCrypto<'a> {
    fn new(inner: &'a BoxTestCrypto) -> Self {
        Self {
            inner,
            panic_on_floors: false,
            override_floors: None,
            override_state: None,
            block_id_calls: Cell::new(0),
        }
    }
}

impl<'a> Crypto for GuardCrypto<'a> {
    fn verify(&self, key: &Hash, b: &Block, sig: &Hash) -> bool {
        self.inner.verify(key, b, sig)
    }
    fn key_for(&self, i: u64, j: u64) -> Hash {
        self.inner.key_for(i, j)
    }
    fn sign(&self, sk: &Hash, b: &Block) -> Hash {
        self.inner.sign(sk, b)
    }
    fn cert_verify(&self, cert: &Hash) -> bool {
        self.inner.cert_verify(cert)
    }
    fn cert_claim(&self, cert: &Hash) -> CertClaim {
        self.inner.cert_claim(cert)
    }
}

impl<'a> CryptoD for GuardCrypto<'a> {
    fn block_id(
        &self,
        slot: u64,
        height: u64,
        prev: Option<Hash>,
        parent_sig: Option<Hash>,
        contents_hash: &Hash,
        key_index: u64,
    ) -> Hash {
        self.block_id_calls.set(self.block_id_calls.get() + 1);
        self.inner
            .block_id(slot, height, prev, parent_sig, contents_hash, key_index)
    }
    fn cert_tip_sig(&self, cert: &Hash) -> Hash {
        self.inner.cert_tip_sig(cert)
    }
    fn cert_state(&self, cert: &Hash) -> CertStateG<u64> {
        if let Some(st) = &self.override_state {
            CertStateG {
                tip_id: HashG {
                    a: st.tip_id.a,
                    b: st.tip_id.b,
                    c: st.tip_id.c,
                    d: st.tip_id.d,
                },
                tip_slot: st.tip_slot,
                tip_height: st.tip_height,
                tail: clone_tail(&st.tail),
            }
        } else {
            self.inner.cert_state(cert)
        }
    }
    fn cert_floors_state(&self, cert: &Hash) -> FloorsG<u64> {
        if self.panic_on_floors {
            panic!("cert_floors_state called outside Mode 1");
        }
        if let Some(fl) = &self.override_floors {
            clone_floors_g(fl)
        } else {
            self.inner.cert_floors_state(cert)
        }
    }
    fn cert_gen(&self, cert: &Hash) -> u64 {
        self.inner.cert_gen(cert)
    }
}

#[test]
fn test_m_n1_production_and_selection() {
    let n = 1;
    let delta = 2;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);
    let sk = BoxTestCrypto::sk_for(0, 0);
    let roster = mk_roster(&[0, 0, 0]);

    // Empty suffix: slot 1 produced and accepted.
    let r1 = produce_with_box(
        n,
        0,
        1,
        &SelectMode::KeyMono,
        0,
        h(1301),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    let cc1 = match r1.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("n=1 slot 1"),
    };
    let sel1 = select_node_wire(
        n,
        delta,
        1,
        &SelectMode::KeyMono,
        &roster,
        &crypto,
        CertifiedChain::CC(gen_cert, SignedChain::SNil),
        to_wire_certified(&cc1),
    );
    assert!(certified_eq(&sel1, &cc1));

    // Non-empty suffix: slot 2 produced and accepted.
    let s1 = match &cc1 {
        CertifiedChain::CC(_, s) => clone_signed_chain(s),
        CertifiedChain::Invalid => panic!("cc1"),
    };
    let r2 = produce_with_box(
        n,
        0,
        2,
        &SelectMode::KeyMono,
        0,
        h(1302),
        true,
        Some(sk),
        &crypto,
        r1.store,
        gen_cert,
        s1,
    );
    let cc2 = match r2.outcome {
        ProduceOutcome::Done(cc) => cc,
        _ => panic!("n=1 slot 2"),
    };
    let sel2 = select_node_wire(
        n,
        delta,
        2,
        &SelectMode::KeyMono,
        &roster,
        &crypto,
        cc1,
        to_wire_certified(&cc2),
    );
    assert!(certified_eq(&sel2, &cc2));

    // Skipping slot 1 (quorum(1) = 1, window [1, 2) has 0 blocks) is Rejected.
    let r_skip = produce_with_box(
        n,
        0,
        2,
        &SelectMode::KeyMono,
        0,
        h(1399),
        true,
        Some(sk),
        &crypto,
        r2.store,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r_skip.outcome, ProduceOutcome::Rejected));
}

#[test]
fn test_n_at_slot_not_after_nonzero_tip_rejected() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    // Build suffix with slots 1 and 2 so tip_slot = 2 > 0.
    let mut store = SealStore::Empty;
    let mut sfx = SignedChain::SNil;
    for slot in 1..=2 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::Plain,
            0,
            h(1400 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            store,
            gen_cert,
            sfx,
        );
        store = r.store;
        sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("build"),
        };
    }

    let gc = GuardCrypto::new(&crypto);
    // Equal to tip_slot (2 == 2): rejected before block_id/cert_floors_state.
    assert!(propose_block_deployed(
        n,
        producer_for_slot(n, 2),
        2,
        &SelectMode::Plain,
        0,
        h(1410),
        &gc,
        &gen_cert,
        &sfx,
    )
    .is_none());
    // Strictly below tip_slot (1 < 2): rejected before block_id/cert_floors_state.
    assert!(propose_block_deployed(
        n,
        producer_for_slot(n, 1),
        1,
        &SelectMode::Plain,
        0,
        h(1411),
        &gc,
        &gen_cert,
        &sfx,
    )
    .is_none());
    assert_eq!(gc.block_id_calls.get(), 0);

    // Also attach_sealed_deployed rejects a sealed block with slot <= tip_slot.
    let b_slot2 = propose_block_deployed(
        n,
        producer_for_slot(n, 2),
        2,
        &SelectMode::Plain,
        0,
        h(1412),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .expect("valid on empty suffix");
    let sb2 = seal_block(
        n,
        producer_for_slot(n, 2),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 2), 0)),
        &crypto,
        SealStore::Empty,
        b_slot2,
    )
    .entry
    .expect("sealed");
    assert!(attach_sealed_deployed(
        n,
        &SelectMode::Plain,
        &crypto,
        gen_cert,
        sfx,
        sb2,
    )
    .is_none());
}

#[test]
fn test_o_mode1_short_floors_list() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    // Short FloorsG (length 1 < n = 4).
    let short_floors = mk_floors(&[5]);
    assert_eq!(key_floor_deployed(n, 1, &short_floors, &SignedChain::SNil), 0);
    assert_eq!(key_floor_deployed(n, 3, &short_floors, &SignedChain::SNil), 0);

    let mut gc = GuardCrypto::new(&crypto);
    gc.override_floors = Some(short_floors);
    // propose_block_deployed rejects via floors_shape_ok without panicking.
    assert!(propose_block_deployed(
        n,
        1,
        1,
        &SelectMode::KeyMono,
        0,
        h(1501),
        &gc,
        &gen_cert,
        &SignedChain::SNil,
    )
    .is_none());
    let r = produce_with_box(
        n,
        1,
        1,
        &SelectMode::KeyMono,
        0,
        h(1502),
        true,
        Some(BoxTestCrypto::sk_for(1, 0)),
        &gc,
        SealStore::Empty,
        gen_cert,
        SignedChain::SNil,
    );
    assert!(matches!(r.outcome, ProduceOutcome::Rejected));
}

#[test]
fn test_p_mode3_decreasing_version_across_grid_rejected() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    let mut store = SealStore::Empty;
    let mut sfx = SignedChain::SNil;
    for slot in 1..=3 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::Lock,
            0,
            h(1600 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 0)),
            &crypto,
            store,
            gen_cert,
            sfx,
        );
        store = r.store;
        sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("grid 0"),
        };
    }
    // Grid 1 (slots 4..=7) advances to version 2.
    for slot in 4..=7 {
        let p = producer_for_slot(n, slot);
        let r = produce_with_box(
            n,
            p,
            slot,
            &SelectMode::Lock,
            2,
            h(1600 + slot),
            true,
            Some(BoxTestCrypto::sk_for(p, 2)),
            &crypto,
            store,
            gen_cert,
            sfx,
        );
        store = r.store;
        sfx = match r.outcome {
            ProduceOutcome::Done(CertifiedChain::CC(_, s)) => s,
            _ => panic!("grid 1"),
        };
    }

    // Slot 8 (grid 2) attempting to decrease version from 2 to 1 is Rejected.
    let r_dec = produce_with_box(
        n,
        producer_for_slot(n, 8),
        8,
        &SelectMode::Lock,
        1,
        h(1608),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 8), 1)),
        &crypto,
        store,
        gen_cert,
        clone_signed_chain(&sfx),
    );
    assert!(matches!(r_dec.outcome, ProduceOutcome::Rejected));
    assert!(seal_lookup(&r_dec.store, 8).is_none());

    // Valid version 2 at slot 8 succeeds.
    let r_ok = produce_with_box(
        n,
        producer_for_slot(n, 8),
        8,
        &SelectMode::Lock,
        2,
        h(1608),
        true,
        Some(BoxTestCrypto::sk_for(producer_for_slot(n, 8), 2)),
        &crypto,
        r_dec.store,
        gen_cert,
        sfx,
    );
    assert!(matches!(r_ok.outcome, ProduceOutcome::Done(_)));
}

#[test]
fn test_q_u64_overflow_boundary_guards() {
    let crypto = BoxTestCrypto::new(4);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    // 1. at_slot = u64::MAX
    assert!(propose_block_deployed(
        4,
        producer_for_slot(4, u64::MAX),
        u64::MAX,
        &SelectMode::Plain,
        0,
        h(1701),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .is_none());

    // 2. at_slot = u64::MAX - 1 with n = 1 (at_slot + 1 + n == u64::MAX + 1)
    assert!(propose_block_deployed(
        1,
        0,
        u64::MAX - 1,
        &SelectMode::Plain,
        0,
        h(1702),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .is_none());

    // 3. n = 1 << 63 (2*n + 2 > u64::MAX)
    let big_n = 1u64 << 63;
    assert!(propose_block_deployed(
        big_n,
        1,
        1,
        &SelectMode::Plain,
        0,
        h(1703),
        &crypto,
        &gen_cert,
        &SignedChain::SNil,
    )
    .is_none());

    // 4. st.tip_height = u64::MAX
    let mut gc = GuardCrypto::new(&crypto);
    gc.override_state = Some(CertStateG {
        tip_id: hg(h(1)),
        tip_slot: 0,
        tip_height: u64::MAX,
        tail: TailG::TNil,
    });
    assert!(propose_block_deployed(
        4,
        1,
        1,
        &SelectMode::Plain,
        0,
        h(1704),
        &gc,
        &gen_cert,
        &SignedChain::SNil,
    )
    .is_none());

    // Matching boundary guards in attach_sealed_deployed.
    let mk_sb = |slot: u64, height: u64| SignedBlock {
        block: Block {
            slot,
            height,
            prev: Some(h(1)),
            id: h(2),
            contents_hash: h(1705),
            key_index: 0,
        },
        sig: h(3),
    };
    assert!(attach_sealed_deployed(
        4,
        &SelectMode::Plain,
        &crypto,
        gen_cert,
        SignedChain::SNil,
        mk_sb(u64::MAX, 1),
    )
    .is_none());
    assert!(attach_sealed_deployed(
        1,
        &SelectMode::Plain,
        &crypto,
        gen_cert,
        SignedChain::SNil,
        mk_sb(u64::MAX - 1, 1),
    )
    .is_none());
    assert!(attach_sealed_deployed(
        big_n,
        &SelectMode::Plain,
        &crypto,
        gen_cert,
        SignedChain::SNil,
        mk_sb(1, 1),
    )
    .is_none());
    assert!(attach_sealed_deployed(
        4,
        &SelectMode::Plain,
        &gc,
        gen_cert,
        SignedChain::SNil,
        mk_sb(1, 1),
    )
    .is_none());
}

#[test]
fn test_r_no_cert_floors_outside_mode1() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig) = crypto.make_genesis(0, h(1000), 0);
    let gen_cert = crypto.cert_from_blocks(&[(g, g_sig)]);

    let mut gc = GuardCrypto::new(&crypto);
    gc.panic_on_floors = true;
    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);

    for mode in [SelectMode::Plain, SelectMode::Sched(2), SelectMode::Lock] {
        let b = propose_block_deployed(
            n,
            me,
            1,
            &mode,
            0,
            h(1801),
            &gc,
            &gen_cert,
            &SignedChain::SNil,
        );
        assert!(b.is_some());
        let r = produce_with_box(
            n,
            me,
            1,
            &mode,
            0,
            h(1802),
            true,
            Some(sk),
            &gc,
            SealStore::Empty,
            gen_cert,
            SignedChain::SNil,
        );
        assert!(matches!(r.outcome, ProduceOutcome::Done(_)));
    }
}

#[test]
fn test_s_post_seal_attach_failed() {
    let n = 4;
    let crypto = BoxTestCrypto::new(n);
    let (g, g_sig1) = crypto.make_genesis(0, h(1000), 0);
    let g_sig2 = crypto.sign(&BoxTestCrypto::sk_for(producer_for_slot(n, 0), 0), &g);
    let cert1 = crypto.cert_from_blocks(&[(clone_block(&g), g_sig1)]);
    let cert2 = crypto.cert_from_blocks(&[(g, g_sig2)]);

    let me = producer_for_slot(n, 1);
    let sk = BoxTestCrypto::sk_for(me, 0);
    // Seal slot 1 against cert2.
    let r2 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(1901),
        true,
        Some(sk),
        &crypto,
        SealStore::Empty,
        cert2,
        SignedChain::SNil,
    );
    assert!(matches!(r2.outcome, ProduceOutcome::Done(_)));

    // Now run produce_with_box on cert1 with the store that already holds slot 1 for cert2:
    // step 4 (propose) passes, step 5 (seal) returns the stored entry, step 6 (attach) fails -> AttachFailed.
    let r1 = produce_with_box(
        n,
        me,
        1,
        &SelectMode::Plain,
        0,
        h(1902),
        true,
        Some(sk),
        &crypto,
        r2.store,
        cert1,
        SignedChain::SNil,
    );
    assert!(matches!(r1.outcome, ProduceOutcome::AttachFailed));
    assert!(seal_lookup(&r1.store, 1).is_some());
}
