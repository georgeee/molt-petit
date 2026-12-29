import Rust.SymbolicLock256
import Rust.SymbolicWitness256

/-!
# Witnesses for Lemmas 2 and 3 with derived unforgeability

All premises hold together on the 6-block Rust run of `Rust.SymbolicWitness256`
(`n = 2`, `now = 5`, `Δ = 1`, limit `L = 5`, `h = 1`).

* Lemma 2: the slot-1 signature is a DISHONEST event on block 1 of the chain, and
  slot 1 is rented. With `n = 2` the budget is `maxByzantine 2 = 0`, so this is only
  possible because window 0 is older than the windows that `windowBound` counts.
* Lemma 3: `rentBound` counts every window, so with `n = 2` no slot can be rented
  and no key of a seat can be stolen. All events of this witness are honest.

The two clients run on the same chain, as in the existing mode 3 witnesses.
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

/-! ## Concrete facts (private lemmas of `Rust.SymbolicWitness256`, under new names) -/

private lemma witDy_toNat0 : hashToNat wit256Hash0 = 0 := by simp [hashToNat, wit256Hash0]
private lemma witDy_toNat1 : hashToNat wit256Hash1 = 1 := by simp [hashToNat, wit256Hash1]
private lemma witDy_toNat2 : hashToNat wit256Hash2 = 2 := by simp [hashToNat, wit256Hash2]
private lemma witDy_toNat3 : hashToNat wit256Hash3 = 3 := by simp [hashToNat, wit256Hash3]
private lemma witDy_toNat4 : hashToNat wit256Hash4 = 4 := by simp [hashToNat, wit256Hash4]
private lemma witDy_toNat5 : hashToNat wit256Hash5 = 5 := by simp [hashToNat, wit256Hash5]

private lemma witDy_G :
    wit256G_M = { slot := 0, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256G_M, toModelBlock, wit256G, witDy_toNat0]
private lemma witDy_B1 :
    wit256B1_M = { slot := 1, height := 1, prev := some 0, id := 1, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B1_M, toModelBlock, wit256B1, witDy_toNat0, witDy_toNat1]
private lemma witDy_B2 :
    wit256B2_M = { slot := 2, height := 2, prev := some 1, id := 2, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B2_M, toModelBlock, wit256B2, witDy_toNat0, witDy_toNat1, witDy_toNat2]
private lemma witDy_B3 :
    wit256B3_M = { slot := 3, height := 3, prev := some 2, id := 3, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B3_M, toModelBlock, wit256B3, witDy_toNat0, witDy_toNat2, witDy_toNat3]
private lemma witDy_B4 :
    wit256B4_M = { slot := 4, height := 4, prev := some 3, id := 4, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B4_M, toModelBlock, wit256B4, witDy_toNat0, witDy_toNat3, witDy_toNat4]
private lemma witDy_B5 :
    wit256B5_M = { slot := 5, height := 5, prev := some 4, id := 5, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B5_M, toModelBlock, wit256B5, witDy_toNat0, witDy_toNat4, witDy_toNat5]

private lemma witDy_sig1 : wit256SigOfHash wit256Hash1 = Option.some wit256Sig1_term := by
  simp [wit256SigOfHash, wit256Hash1, show (1#u64 : U64) ≠ 0#u64 by decide]
private lemma witDy_sig2 : wit256SigOfHash wit256Hash2 = Option.some wit256Sig2_term := by
  simp [wit256SigOfHash, wit256Hash2, show (2#u64 : U64) ≠ 0#u64 by decide,
    show (2#u64 : U64) ≠ 1#u64 by decide]
private lemma witDy_sig3 : wit256SigOfHash wit256Hash3 = Option.some wit256Sig3_term := by
  simp [wit256SigOfHash, wit256Hash3, show (3#u64 : U64) ≠ 0#u64 by decide,
    show (3#u64 : U64) ≠ 1#u64 by decide, show (3#u64 : U64) ≠ 2#u64 by decide]
private lemma witDy_sig4 : wit256SigOfHash wit256Hash4 = Option.some wit256Sig4_term := by
  simp [wit256SigOfHash, wit256Hash4, show (4#u64 : U64) ≠ 0#u64 by decide,
    show (4#u64 : U64) ≠ 1#u64 by decide, show (4#u64 : U64) ≠ 2#u64 by decide,
    show (4#u64 : U64) ≠ 3#u64 by decide]
private lemma witDy_sig5 : wit256SigOfHash wit256Hash5 = Option.some wit256Sig5_term := by
  simp [wit256SigOfHash, wit256Hash5, show (5#u64 : U64) ≠ 0#u64 by decide,
    show (5#u64 : U64) ≠ 1#u64 by decide, show (5#u64 : U64) ≠ 2#u64 by decide,
    show (5#u64 : U64) ≠ 3#u64 by decide, show (5#u64 : U64) ≠ 4#u64 by decide]

private lemma witDy_genesisPre_ne {s : Nat} {G B : MoltPetit.Model.Block} {p : SymTerm} :
    genesisPreimage s G ≠ blockPreimage B p := by
  intro h
  simp only [genesisPreimage, blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  exact absurd h.1 (by decide)

private lemma witDy_G_B1_ne : wit256GPre ≠ wit256B1Pre := witDy_genesisPre_ne

private lemma witDy_h256_B1 : wit256H256 wit256B1Pre = wit256Hash1 := by
  simp [wit256H256, witDy_G_B1_ne.symm]

/-- The slot-1 event signs the id `1`. -/
private lemma witDy_digest1 : msgDigest256 wit256H256 wit256Ev1.msg = Option.some 1 := by
  change Option.some (hashToNat (wit256H256 wit256B1Pre)) = Option.some 1
  rw [witDy_h256_B1, witDy_toNat1]

private lemma witDy_fullChain :
    fullChain wit256G wit256Bs wit256Tl =
      [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M, wit256B4_M, wit256B5_M] := rfl

/-- On the witness chain the id equals the slot, and every block states version 0. -/
private lemma witDy_chain_facts {B : MoltPetit.Model.Block}
    (hB : B ∈ fullChain wit256G wit256Bs wit256Tl) : B.id = B.slot ∧ B.keyIndex = 0 := by
  rw [witDy_fullChain] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h
  · rw [h, witDy_G]; exact ⟨rfl, rfl⟩
  · rw [h, witDy_B1]; exact ⟨rfl, rfl⟩
  · rw [h, witDy_B2]; exact ⟨rfl, rfl⟩
  · rw [h, witDy_B3]; exact ⟨rfl, rfl⟩
  · rw [h, witDy_B4]; exact ⟨rfl, rfl⟩
  · rw [h, witDy_B5]; exact ⟨rfl, rfl⟩

/-- On the witness chain a slot has one block. -/
private lemma witDy_chain_slot_inj {B B' : MoltPetit.Model.Block}
    (hB : B ∈ fullChain wit256G wit256Bs wit256Tl)
    (hB' : B' ∈ fullChain wit256G wit256Bs wit256Tl)
    (hSlot : B.slot = B'.slot) : B = B' := by
  rw [witDy_fullChain] at hB hB'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB hB'
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hB' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp [witDy_G, witDy_B1, witDy_B2, witDy_B3, witDy_B4, witDy_B5] at hSlot)

/-- `RustVerify256` for the id-only mode 3 crypto, from the one of `witDeploySym256`:
whatever the mode 3 check accepts, the other check accepts too. -/
private lemma witDy_verify256 :
    RustVerify256 witLockCryptoD.CryptoInst () 2#u64 wit256H256 wit256SigOfHash := by
  intro b s pSig hbId hSig
  obtain ⟨i, key, hi, hk, hv⟩ := hSig
  refine witDeploySym256.hVerify256 b s pSig hbId ⟨i, key, hi, hk, ?_⟩
  dsimp only [witLockCryptoD] at hv
  have hB := ok.inj hv
  dsimp only [witDeployCryptoD]
  apply congrArg ok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hB ⊢
  rcases hB with ⟨_, ((((⟨⟨h1, _⟩, h3⟩ | ⟨⟨h1, _⟩, h3⟩) | ⟨⟨h1, _⟩, h3⟩) | ⟨⟨h1, _⟩, h3⟩) |
    ⟨⟨h1, _⟩, h3⟩) | ⟨⟨h1, _⟩, h3⟩⟩
  · left; left; left; left; left; exact ⟨h1, h3⟩
  · left; left; left; left; right; exact ⟨h1, h3⟩
  · left; left; left; right; exact ⟨h1, h3⟩
  · left; left; right; exact ⟨h1, h3⟩
  · left; right; exact ⟨h1, h3⟩
  · right; exact ⟨h1, h3⟩

/-- All signatures of the witness chain are held at `L = 5`, for any events that
publish the five signatures in slots 1 to 5. -/
private lemma witDy_held {events : Nat → List SymEvent}
    (h1 : ∃ ev ∈ events 1, wit256Sig1_term = ev.sigTerm)
    (h2 : ∃ ev ∈ events 2, wit256Sig2_term = ev.sigTerm)
    (h3 : ∃ ev ∈ events 3, wit256Sig3_term = ev.sigTerm)
    (h4 : ∃ ev ∈ events 4, wit256Sig4_term = ev.sigTerm)
    (h5 : ∃ ev ∈ events 5, wit256Sig5_term = ev.sigTerm) :
    SymHeldRustChainAt wit256SigOfHash 2 events 0 0 wit256G_M 5 wit256Bs wit256Suffix := by
  obtain ⟨e1, m1, p1⟩ := h1
  obtain ⟨e2, m2, p2⟩ := h2
  obtain ⟨e3, m3, p3⟩ := h3
  obtain ⟨e4, m4, p4⟩ := h4
  obtain ⟨e5, m5, p5⟩ := h5
  refine ⟨?_, ?_⟩
  · intro p hp _
    simp only [wit256Bs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨wit256Sig1_term, witDy_sig1,
        Derivable.pub (Or.inr ⟨1, by decide, e1, m1, p1⟩)⟩
    · exact ⟨wit256Sig2_term, witDy_sig2,
        Derivable.pub (Or.inr ⟨2, by decide, e2, m2, p2⟩)⟩
  · exact ⟨fun _ => ⟨wit256Sig3_term, witDy_sig3,
        Derivable.pub (Or.inr ⟨3, by decide, e3, m3, p3⟩)⟩,
      fun _ => ⟨wit256Sig4_term, witDy_sig4,
        Derivable.pub (Or.inr ⟨4, by decide, e4, m4, p4⟩)⟩,
      fun _ => ⟨wit256Sig5_term, witDy_sig5,
        Derivable.pub (Or.inr ⟨5, by decide, e5, m5, p5⟩)⟩,
      trivial⟩

/-! ## Lemma 2: one dishonest signature under a rented slot -/

/-- The slot-1 signature, made by the renter of slot 1. -/
def witDyRentEv1 : SymEvent :=
  { key := symKeyOf 2 wit256B1_M, msg := .hash wit256B1Pre, rand := 0, honest := false }

/-- As `wit256Events`, with the dishonest event in slot 1. -/
def witDyRentEvents : Nat → List SymEvent
  | 1 => [witDyRentEv1]
  | 2 => [wit256Ev2]
  | 3 => [wit256Ev3]
  | 4 => [wit256Ev4]
  | 5 => [wit256Ev5]
  | _ => []

private lemma witDyRent_dishonest {r : Nat} {ev : SymEvent} (hev : ev ∈ witDyRentEvents r)
    (hh : ev.honest = false) : ev = witDyRentEv1 := by
  match r, hev with
  | 0, hev => simp [witDyRentEvents] at hev
  | 1, hev => simpa only [witDyRentEvents, List.mem_singleton] using hev
  | 2, hev =>
    simp only [witDyRentEvents, List.mem_singleton] at hev
    rw [hev] at hh
    exact absurd (show true = false from hh) (by decide)
  | 3, hev =>
    simp only [witDyRentEvents, List.mem_singleton] at hev
    rw [hev] at hh
    exact absurd (show true = false from hh) (by decide)
  | 4, hev =>
    simp only [witDyRentEvents, List.mem_singleton] at hev
    rw [hev] at hh
    exact absurd (show true = false from hh) (by decide)
  | 5, hev =>
    simp only [witDyRentEvents, List.mem_singleton] at hev
    rw [hev] at hh
    exact absurd (show true = false from hh) (by decide)
  | _ + 6, hev => simp [witDyRentEvents] at hev

private lemma witDyRent_custody :
    SymLockCustody256
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      wit256H256 2 (fun _ => 0) witDyRentEvents wit256G_M 5
      (fun s => s = 1) (fun _ _ => False) where
  custody := by
    intro r ev B _ hev hh hS _ hSign
    have hM : B ∈ fullChain wit256G wit256Bs wit256Tl := hS.1.elim id id
    have hEv := witDyRent_dishonest hev hh
    obtain ⟨_, hDig⟩ := hSign
    rw [hEv] at hDig
    have hDig1 : msgDigest256 wit256H256 wit256Ev1.msg = Option.some B.id := hDig
    rw [witDy_digest1] at hDig1
    have hid : 1 = B.id := Option.some.inj hDig1
    left
    show B.slot = 1
    rw [← (witDy_chain_facts hM).1]
    exact hid.symm
  honestOnce := by
    intro r r' ev ev' B B' _ _ _ _ _ _ hS hS' _ _ _ _ hSlot
    exact witDy_chain_slot_inj (hS.1.elim id id) (hS'.1.elim id id) hSlot
  version := by
    intro r ev B _ _ _ hS _ _
    exact (witDy_chain_facts (hS.1.elim id id)).2
  genesisGen := by
    show wit256G_M.keyIndex = 0
    rw [witDy_G]

private lemma witDyRent_budget_lit :
    SymLockBudgetGen256 2 (fun _ => 0) (fun s => s = 1) (fun _ _ => False) 5 1 := by
  classical
  refine ⟨?_, fun j => by simp⟩
  intro W hW
  have hc : (badSlotsIn (badLockAt 2 (fun _ => 0) (fun s => s = 1) (fun _ _ => False))
      (W * 2) 2).card = 0 := by
    unfold badSlotsIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hbad
    rw [Finset.mem_Ico] at hs
    rcases hbad with h | h
    · have h1 : s = 1 := h
      omega
    · exact h
  rw [hc]
  exact Nat.zero_le _

private lemma witDyRent_budget :
    SymLockBudgetGen256 2 (fun _ => 0) (fun s => s = 1) (fun _ _ => False)
      (min (5#u64 : U64).val (5#u64 : U64).val) (1#u64 : U64).val :=
  witDyRent_budget_lit

private lemma witDyRent_held :
    SymHeldRustChainAt wit256SigOfHash 2 witDyRentEvents 0 0 wit256G_M 5 wit256Bs wit256Suffix :=
  witDy_held ⟨witDyRentEv1, List.Mem.head _, rfl⟩ ⟨wit256Ev2, List.Mem.head _, rfl⟩
    ⟨wit256Ev3, List.Mem.head _, rfl⟩ ⟨wit256Ev4, List.Mem.head _, rfl⟩
    ⟨wit256Ev5, List.Mem.head _, rfl⟩

/-- The dishonest event signs block 1 of the chain, and the slot of block 1 is rented. -/
private lemma witDyRent_attack :
    ∃ ev ∈ witDyRentEvents 1, ev.honest = false ∧
      EventSignsId256 wit256H256 (symKeyOf 2) ev wit256B1_M ∧
      wit256B1_M ∈ fullChain wit256G wit256Bs wit256Tl ∧ wit256B1_M.slot = 1 := by
  refine ⟨witDyRentEv1, List.Mem.head _, rfl, ⟨rfl, ?_⟩, ?_, ?_⟩
  · have hid : wit256B1_M.id = 1 := by rw [witDy_B1]
    rw [hid]
    exact witDy_digest1
  · rw [witDy_fullChain]
    simp
  · rw [witDy_B1]

/-- Joint witness for `thm_symbolic_rust_deployed_lock_agreement_dy`, with a dishonest
signature on a chain block under a rented slot (`n = 2`, length 6, `h = 1`). This is an extra: both
clients hold the same chain, the budget is zero, and the rented slot lies outside the windows that
the budget counts. The main example, with two chains and `n = 4`, is in `SymbolicLockWitnessN4`. -/
theorem thm_symbolic_rust_deployed_lock_agreement_dy_witness :
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun s => s = 1
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let G := wit256G
    let now : U64 := 5#u64
    let L := 5
    let sG := wit256Hash0
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let gidSeed := 0
    let gRand := 0
    let h256 := wit256H256
    let sigOfHash := wit256SigOfHash
    let events := witDyRentEvents
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs tl) ∧ RustFormed witLockCryptoD () n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen ∧
    SymLockBudgetGen256 n.val rosterGen rented Stolen (min now.val now.val) Δ.val ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witLockCryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock witLockCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witLockCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witLockCryptoD.cert_state () cert = ok stO) ∧
    (witLockCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witLockCryptoD () n q G sG bs stO gO ts ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustVerify256 witLockCryptoD.CryptoInst () n h256 sigOfHash ∧
    RustBlockId256 witLockCryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs ts suffix) ∧
    (h + 2 * n.val < (fullChain G bs tl).length) ∧
    (∃ ev ∈ events 1, ev.honest = false ∧
      EventSignsId256 h256 (symKeyOf n.val) ev wit256B1_M ∧
      wit256B1_M ∈ fullChain G bs tl ∧ rented wit256B1_M.slot) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  obtain ⟨hn, hq, _, hG, hSigG, hval, hstr, hts, hst, hgen, hA, hG256, hBlockId, hDec, hInj,
    hDeep, _⟩ := thm_symbolic_rust_deployed_lock_agreement_witness
  exact ⟨hn, hq, witDyRent_custody, witDyRent_budget, hG, hSigG, hval, hstr, hts, hst, hgen, hA,
    hG256, witDy_verify256, hBlockId, hDec, witDyRent_held, hInj, hDeep, witDyRent_attack,
    symbolic_rust_deployed_lock_agreement_dy hn hq witLockCryptoD () 0 0 5
      wit256H256 wit256SigOfHash witDyRentEvents
      witDyRent_custody witDyRent_budget hG hSigG hval hval hstr hstr hts hts hst hst hgen hgen
      hA hA hG256 witDy_verify256 hBlockId hDec hDec witDyRent_held witDyRent_held hInj
      hDeep hDeep⟩

/-! ## Lemma 3: all events honest, because `n = 2` leaves no budget -/

private lemma witDy_events_honest {r : Nat} {ev : SymEvent} (hev : ev ∈ wit256Events r) :
    ev.honest = true := by
  match r, hev with
  | 0, hev => simp [wit256Events] at hev
  | 1, hev => simp only [wit256Events, List.mem_singleton] at hev; rw [hev]; rfl
  | 2, hev => simp only [wit256Events, List.mem_singleton] at hev; rw [hev]; rfl
  | 3, hev => simp only [wit256Events, List.mem_singleton] at hev; rw [hev]; rfl
  | 4, hev => simp only [wit256Events, List.mem_singleton] at hev; rw [hev]; rfl
  | 5, hev => simp only [wit256Events, List.mem_singleton] at hev; rw [hev]; rfl
  | _ + 6, hev => simp [wit256Events] at hev

private lemma witDyLife_custody :
    SymLockCustody256
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      wit256H256 2 (fun _ => 0) wit256Events wit256G_M 5
      (fun _ => False) (fun _ _ => False) where
  custody := by
    intro r ev B _ hev hh _ _ _
    rw [witDy_events_honest hev] at hh
    exact absurd hh (by decide)
  honestOnce := by
    intro r r' ev ev' B B' _ _ _ _ _ _ hS hS' _ _ _ _ hSlot
    exact witDy_chain_slot_inj (hS.1.elim id id) (hS'.1.elim id id) hSlot
  version := by
    intro r ev B _ _ _ hS _ _
    exact (witDy_chain_facts (hS.1.elim id id)).2
  genesisGen := by
    show wit256G_M.keyIndex = 0
    rw [witDy_G]

private lemma witDyLife_budget :
    SymLockBudgetLife256 2 (fun _ => 0) (fun _ => False) (fun _ _ => False) 0 0 :=
  ⟨fun u => by simp [badSlotsIn],
    fun u => by simp [exposedProducersSched, theftSched],
    by decide⟩

private lemma witDyLife_held :
    SymHeldRustChainAt wit256SigOfHash 2 wit256Events 0 0 wit256G_M 5 wit256Bs wit256Suffix :=
  witDy_held ⟨wit256Ev1, List.Mem.head _, rfl⟩ ⟨wit256Ev2, List.Mem.head _, rfl⟩
    ⟨wit256Ev3, List.Mem.head _, rfl⟩ ⟨wit256Ev4, List.Mem.head _, rfl⟩
    ⟨wit256Ev5, List.Mem.head _, rfl⟩

/-- Joint witness for `thm_symbolic_rust_deployed_lock_lifetime_agreement_dy`
(`n = 2`, length 6, `h = 1`). This is an extra: both clients hold the same chain, and no attack is
present, because with `n = 2` the premises force `R = T = 0`. The main example, with two chains and
`n = 4`, is in `SymbolicLockWitnessN4`. -/
theorem thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness :
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun _ => False
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let G := wit256G
    let now : U64 := 5#u64
    let R := 0
    let T := 0
    let L := 5
    let sG := wit256Hash0
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let gidSeed := 0
    let gRand := 0
    let h256 := wit256H256
    let sigOfHash := wit256SigOfHash
    let events := wit256Events
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs tl) ∧ RustFormed witLockCryptoD () n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen ∧
    SymLockBudgetLife256 n.val rosterGen rented Stolen R T ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witLockCryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock witLockCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witLockCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witLockCryptoD.cert_state () cert = ok stO) ∧
    (witLockCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witLockCryptoD () n q G sG bs stO gO ts ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustVerify256 witLockCryptoD.CryptoInst () n h256 sigOfHash ∧
    RustBlockId256 witLockCryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs ts suffix) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  obtain ⟨hn, hq, _, hG, hSigG, hval, hstr, hts, hst, hgen, hA, hG256, hBlockId, hDec, hInj,
    hDeep, _⟩ := thm_symbolic_rust_deployed_lock_lifetime_agreement_witness
  exact ⟨hn, hq, witDyLife_custody, witDyLife_budget, hG, hSigG, hval, hstr, hts, hst, hgen, hA,
    hG256, witDy_verify256, hBlockId, hDec, witDyLife_held, hInj, hDeep,
    symbolic_rust_deployed_lock_lifetime_agreement_dy hn hq witLockCryptoD () 0 0 5
      wit256H256 wit256SigOfHash wit256Events
      witDyLife_custody witDyLife_budget hG hSigG hval hval hstr hstr hts hts hst hst hgen hgen
      hA hA hG256 witDy_verify256 hBlockId hDec hDec witDyLife_held witDyLife_held hInj
      hDeep hDeep⟩

end Rust
