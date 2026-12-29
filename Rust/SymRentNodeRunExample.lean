import Rust.SymRentNodeRun
import Rust.RentNodeRunExample
import Rust.NodeRunExample

/-!
# The premises of `symbolic_certified_rent_liveness_of_N7` hold together

The run is the one of `L8_joint_example` (`n = 4`, five slots, every selection mode, slot `2`
offline). Blocks 1, 3, 4 and 5 are signed at ticks 10, 30, 40 and 50 by their honest producers. The
key of seat 2 is rented during real slot 1, and at tick 11 the renter really signs a rival block for
slot 2 on top of block 1 (an event with `honest := false`).

Every certificate received in this run is the genesis certificate, whose history is empty.
`symExCert1_premises` shows that the two premises on received pairs also hold at tick 50 for a
certificate with a real history, blocks 1 and 3.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open MoltPetit.Model (SymTerm SymEvent Derivable SymEventValid genesisPreimage blockPreimage symKeyOf
  publishedBy publishedBefore msgDigest256 Hash256InjOn Hash256PreimageKnowledgeH OccPreimages256H
  EventSignsBlock256 traceLog256 SymFormed256 SymFormedTerm256 AvailableAt TimedLog natToHash256
  optNatTerm)

open private exCtxL8 exCertRunL8 exBase exLog exOwnerOf exSealTrace exRecvPostWire exWcc1 exWcc3
  exWcc4 exWcc5 exWsfx1 exWsfx3 exWsfx4 exWsfx5 exSfx1 exSfx3 exSfx4 exSfx5 exGenCert exCert1 exG
  exSG exSign exB1 exB3 exB4 exB5 exSig1 exSig3 exSig4 exSig5 exKi exCh1Alt mkExBlock toWireBlock
  handleBlockId_a_mod hashToNat_mod u64_rem_lit u64_rem_1_4 u64_rem_3_4 u64_rem_4_4 u64_rem_5_4
  handleCryptoD_key_for handleCryptoD_verify handleCryptoD_block_id handleCryptoD_cert_state
  handleCryptoD_cert_tip_sig exModelBlock_id_mod_G exModelBlock_id_mod_B1 exModelBlock_id_mod_B3
  exModelBlock_id_mod_B4 exModelBlock_id_mod_B5 exCertTipSig_genCert exAttestsMode_genCert
  exAttestsMode_cert1 exCertVerify_cert1 exCertState_cert1 exBuild_wcc1 exBuild_wcc3 exBuild_wcc4
  exBuild_wcc5 exBadUpTo_subset_two exBudget_of_bad_eq_two exDeliveredInTime_of_base
  from Rust.NodeRunExample

open private exSealTrace_tick exOwner_ne_none exN4 from Rust.RentNodeRunExample

/-! ## 1. The hash of the example -/

/-- The number in a `nat` term. -/
def symExNat : SymTerm → Nat
  | .nat v => v
  | _ => 0

/-- First component of a pair. -/
def symExFst : SymTerm → SymTerm
  | .pair a _ => a
  | t => t

/-- Second component of a pair. -/
def symExSnd : SymTerm → SymTerm
  | .pair _ b => b
  | t => t

/-- The parent id in an optional `nat` term. -/
def symExPrev : SymTerm → Option Hash
  | .some (.nat p) => some (natToHash256 p)
  | _ => none

/-- The seat of a signature term. -/
def symExSeatOf : SymTerm → Nat
  | .sig i _ _ _ => i
  | _ => 0

/-- The hash of the example: `handleBlockId` on block preimages, the genesis id on anything else. -/
def symExH256 (t : SymTerm) : Hash :=
  if symExNat (symExFst t) = 1 then
    handleBlockId (u64OfNat (symExNat (symExFst (symExSnd t))))
      (u64OfNat (symExNat (symExFst (symExSnd (symExSnd t)))))
      (symExPrev (symExFst (symExSnd (symExSnd (symExSnd t)))))
      (some ⟨u64OfNat (symExSeatOf (symExFst (symExSnd (symExSnd (symExSnd (symExSnd t)))))),
        0#u64, 0#u64, 0#u64⟩)
      (natToHash256 (symExNat (symExFst (symExSnd (symExSnd (symExSnd (symExSnd (symExSnd t))))))))
      (u64OfNat (symExNat (symExSnd (symExSnd (symExSnd (symExSnd (symExSnd (symExSnd t))))))))
  else exG.id

private lemma symEx_hash_ext {x y : Hash} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c)
    (h4 : x.d = y.d) : x = y := by
  cases x
  cases y
  simp_all

private lemma symEx_u64OfNat_val (x : U64) : u64OfNat x.val = x := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 64 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  exact Nat.mod_eq_of_lt hx

private lemma symEx_nat_a {a b c d : Nat} (ha : a < 2 ^ 64) :
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192) % 2 ^ 64 = a := by omega
private lemma symEx_nat_b {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192) / 2 ^ 64 % 2 ^ 64 = b := by omega
private lemma symEx_nat_c {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192) / 2 ^ 128 % 2 ^ 64 = c := by omega
private lemma symEx_nat_d {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 64) :
    (a + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192) / 2 ^ 192 % 2 ^ 64 = d := by omega

private lemma symEx_nth_a (v : Nat) : (natToHash256 v).a.val = v % 2 ^ 64 := rfl
private lemma symEx_nth_b (v : Nat) : (natToHash256 v).b.val = v / 2 ^ 64 % 2 ^ 64 := rfl
private lemma symEx_nth_c (v : Nat) : (natToHash256 v).c.val = v / 2 ^ 128 % 2 ^ 64 := rfl
private lemma symEx_nth_d (v : Nat) : (natToHash256 v).d.val = v / 2 ^ 192 % 2 ^ 64 := rfl

private lemma symEx_natToHash (x : Hash) : natToHash256 (hashToNat x) = x := by
  have ha : x.a.val < 2 ^ 64 := by scalar_tac
  have hb : x.b.val < 2 ^ 64 := by scalar_tac
  have hc : x.c.val < 2 ^ 64 := by scalar_tac
  have hd : x.d.val < 2 ^ 64 := by scalar_tac
  apply symEx_hash_ext <;> apply UScalar.eq_of_val_eq
  · rw [symEx_nth_a, hashToNat]
    exact symEx_nat_a ha
  · rw [symEx_nth_b, hashToNat]
    exact symEx_nat_b ha hb
  · rw [symEx_nth_c, hashToNat]
    exact symEx_nat_c ha hb hc
  · rw [symEx_nth_d, hashToNat]
    exact symEx_nat_d ha hb hc hd

private lemma symEx_prev (o : Option Hash) : symExPrev (optNatTerm (o.map hashToNat)) = o := by
  cases o with
  | none => rfl
  | some p => exact congrArg some (symEx_natToHash p)

private lemma symEx_h256_block (b : Block) (i j ρ : Nat) (m : SymTerm) :
    symExH256 (blockPreimage (toModelBlock b) (.sig i j m ρ)) =
      handleBlockId b.slot b.height b.prev (some ⟨u64OfNat i, 0#u64, 0#u64, 0#u64⟩)
        b.contents_hash b.key_index := by
  have h : symExH256 (blockPreimage (toModelBlock b) (.sig i j m ρ)) =
      handleBlockId (u64OfNat b.slot.val) (u64OfNat b.height.val)
        (symExPrev (optNatTerm (b.prev.map hashToNat)))
        (some ⟨u64OfNat i, 0#u64, 0#u64, 0#u64⟩)
        (natToHash256 (hashToNat b.contents_hash)) (u64OfNat b.key_index.val) := by
    unfold symExH256
    exact if_pos rfl
  rw [h, symEx_u64OfNat_val, symEx_u64OfNat_val, symEx_u64OfNat_val, symEx_prev, symEx_natToHash]

private lemma symEx_h256_G : symExH256 (genesisPreimage 0 (toModelBlock exG)) = exG.id := by
  unfold symExH256
  exact if_neg (show ¬ ((0 : Nat) = 1) by decide)

private lemma symEx_blockId_psig {s h ki : U64} {pv : Option Hash} {ch x y : Hash}
    (hxy : x.a = y.a) :
    handleBlockId s h pv (some x) ch ki = handleBlockId s h pv (some y) ch ki := by
  simp only [handleBlockId, hxy]

private lemma symEx_optNatTerm_inj {a b : Option Nat} (h : optNatTerm a = optNatTerm b) :
    a = b := by
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma symEx_model_fields {B B' : MoltPetit.Model.Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  unfold blockPreimage at h
  have h1 := (SymTerm.pair.inj h).2
  have h2 := (SymTerm.pair.inj h1).2
  have h3 := (SymTerm.pair.inj h2).2
  have h4 := (SymTerm.pair.inj h3).2
  have h5 := (SymTerm.pair.inj h4).2
  exact ⟨SymTerm.nat.inj (SymTerm.pair.inj h1).1, SymTerm.nat.inj (SymTerm.pair.inj h2).1,
    symEx_optNatTerm_inj (SymTerm.pair.inj h3).1, (SymTerm.pair.inj h4).1,
    SymTerm.nat.inj (SymTerm.pair.inj h5).1, SymTerm.nat.inj (SymTerm.pair.inj h5).2⟩

private lemma symEx_model_ext {B B' : MoltPetit.Model.Block}
    (hSlot : B.slot = B'.slot) (hHeight : B.height = B'.height)
    (hPrev : B.prev = B'.prev) (hId : B.id = B'.id)
    (hCh : B.contentsHash = B'.contentsHash) (hKi : B.keyIndex = B'.keyIndex) :
    B = B' := by
  cases B
  cases B'
  simp only at hSlot hHeight hPrev hId hCh hKi
  subst hSlot hHeight hPrev hId hCh hKi
  rfl

private lemma symEx_rust_ext {b b' : Block} (h1 : b.slot = b'.slot) (h2 : b.height = b'.height)
    (h3 : b.prev = b'.prev) (h4 : b.id = b'.id) (h5 : b.contents_hash = b'.contents_hash)
    (h6 : b.key_index = b'.key_index) : b = b' := by
  cases b
  cases b'
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

private lemma symEx_rust_fields {b b' : Block} {p p' : SymTerm}
    (h : blockPreimage (toModelBlock b) p = blockPreimage (toModelBlock b') p') :
    b.slot = b'.slot ∧ b.height = b'.height ∧ b.prev = b'.prev ∧
    b.contents_hash = b'.contents_hash ∧ b.key_index = b'.key_index := by
  obtain ⟨g1, g2, g3, _, g5, g6⟩ := symEx_model_fields h
  have g3' : b.prev.map hashToNat = b'.prev.map hashToNat := g3
  exact ⟨UScalar.eq_of_val_eq g1, UScalar.eq_of_val_eq g2,
    Option.map_injective (fun _ _ h => hashToNat_inj h) g3', hashToNat_inj g5,
    UScalar.eq_of_val_eq g6⟩

/-! ## 2. The five signed blocks -/

/-- Names of the five signing events. `a2` is the renter's. -/
inductive SymExIx where
  | a1
  | a2
  | a3
  | a4
  | a5

/-- All five names. -/
def symExAll : List SymExIx := [.a1, .a2, .a3, .a4, .a5]

/-- The tick of each event. -/
def symExTick : SymExIx → Nat
  | .a1 => 10
  | .a2 => 11
  | .a3 => 30
  | .a4 => 40
  | .a5 => 50

/-- The slot of the signed block. -/
def symExSlotN : SymExIx → Nat
  | .a1 => 1
  | .a2 => 2
  | .a3 => 3
  | .a4 => 4
  | .a5 => 5

/-- The seat whose key signs. -/
def symExSeat : SymExIx → U64
  | .a1 => 1#u64
  | .a2 => 2#u64
  | .a3 => 3#u64
  | .a4 => 0#u64
  | .a5 => 1#u64

/-- Whether the honest producer signs. -/
def symExHonest : SymExIx → Bool
  | .a2 => false
  | _ => true

/-- The renter's rival block for slot `2`, on top of block 1. -/
def symExB2 (mode : SelectMode) : Block :=
  mkExBlock 2#u64 2#u64 (some (exB1 mode).id) (some (exSig1 mode)) exCh1Alt (exKi mode 2)

/-- The signed block. -/
def symExBlk (mode : SelectMode) : SymExIx → Block
  | .a1 => exB1 mode
  | .a2 => symExB2 mode
  | .a3 => exB3 mode
  | .a4 => exB4 mode
  | .a5 => exB5 mode

/-- The signature bytes on the block. -/
def symExSg (mode : SelectMode) (i : SymExIx) : Hash := exSign (symExSeat i) (symExBlk mode i)

/-- The signature bytes on the parent. -/
def symExPs (mode : SelectMode) : SymExIx → Hash
  | .a1 => exSG
  | .a2 => symExSg mode .a1
  | .a3 => symExSg mode .a1
  | .a4 => symExSg mode .a3
  | .a5 => symExSg mode .a4

/-- The genesis signature term. -/
def symExTG : SymTerm :=
  .sig (symKeyOf (4#u64).val (toModelBlock exG)).1 (symKeyOf (4#u64).val (toModelBlock exG)).2
    (.hash (genesisPreimage 0 (toModelBlock exG))) 0

/-- The signature term on block `b` with parent signature term `t`. -/
def symExSigT (b : Block) (t : SymTerm) : SymTerm :=
  .sig (symKeyOf (4#u64).val (toModelBlock b)).1 (symKeyOf (4#u64).val (toModelBlock b)).2
    (.hash (blockPreimage (toModelBlock b) t)) 0

/-- The parent signature term. -/
def symExPar (mode : SelectMode) : SymExIx → SymTerm
  | .a1 => symExTG
  | .a2 => symExSigT (exB1 mode) symExTG
  | .a3 => symExSigT (exB1 mode) symExTG
  | .a4 => symExSigT (exB3 mode) (symExSigT (exB1 mode) symExTG)
  | .a5 => symExSigT (exB4 mode) (symExSigT (exB3 mode) (symExSigT (exB1 mode) symExTG))

/-- The signature term on the block. -/
def symExT (mode : SelectMode) (i : SymExIx) : SymTerm :=
  symExSigT (symExBlk mode i) (symExPar mode i)

/-- The hash input of the block's id. -/
def symExPre (mode : SelectMode) (i : SymExIx) : SymTerm :=
  blockPreimage (toModelBlock (symExBlk mode i)) (symExPar mode i)

/-- The signing event. -/
def symExEvent (mode : SelectMode) (i : SymExIx) : SymEvent :=
  { key := symKeyOf (4#u64).val (toModelBlock (symExBlk mode i))
    msg := .hash (symExPre mode i)
    rand := 0
    honest := symExHonest i }

/-- The events of each tick. -/
def symExEvents (mode : SelectMode) (τ : Nat) : List SymEvent :=
  (symExAll.filter fun i => decide (symExTick i = τ)).map (symExEvent mode)

open Classical in
/-- Decoding of signatures: the genesis signature and the five others; other bytes are not
signatures. -/
noncomputable def symExSigOfHash (mode : SelectMode) (s : Hash) : Option SymTerm :=
  if s = exSG then some symExTG
  else if h : ∃ i, s = symExSg mode i then some (symExT mode (Classical.choose h))
  else none

/-- The hash inputs that occur in the example. -/
def symExS (mode : SelectMode) : Set SymTerm := tickOcc 5 10 (symExEvents mode) 0 exG ∅

/-- The terms published by tick `R`. -/
def symExPub (mode : SelectMode) (R : Nat) : Set SymTerm :=
  publishedBy (symExEvents mode) (symKeyOf (4#u64).val) 0 0 (toModelBlock exG) R

/-! ## 3. Facts about the five blocks -/

private lemma symEx_slotN_inj {i j : SymExIx} (h : symExSlotN i = symExSlotN j) : i = j := by
  cases i <;> cases j <;> first | rfl | exact absurd h (by decide)

private lemma symEx_slotN_pos (i : SymExIx) : symExSlotN i ≠ 0 := by
  cases i <;> decide

private lemma symEx_tick_mod (i : SymExIx) (h : symExHonest i = true) : symExTick i % 10 = 0 := by
  cases i <;> first | rfl | exact absurd h (by decide)

private lemma symEx_rival (i : SymExIx) (h : symExHonest i = false) : i = .a2 := by
  cases i <;> first | rfl | exact absurd h (by decide)

private lemma symEx_tick_le (i : SymExIx) : symExTick i ≤ tickHorizon 5 10 + 1 := by
  cases i <;> decide

private lemma symEx_mem_events {mode : SelectMode} {τ : Nat} {ev : SymEvent} :
    ev ∈ symExEvents mode τ ↔ ∃ i, symExTick i = τ ∧ ev = symExEvent mode i := by
  have hAll : ∀ i, i ∈ symExAll := fun i => by cases i <;> simp [symExAll]
  simp only [symExEvents, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨_, h⟩, h'⟩
    exact ⟨i, h, h'.symm⟩
  · rintro ⟨i, h, h'⟩
    exact ⟨i, ⟨hAll i, h⟩, h'.symm⟩

private lemma symEx_event_mem (mode : SelectMode) (i : SymExIx) :
    symExEvent mode i ∈ symExEvents mode (symExTick i) :=
  symEx_mem_events.mpr ⟨i, rfl, rfl⟩

private lemma symEx_mem_S {mode : SelectMode} {t : SymTerm} :
    t ∈ symExS mode ↔ t = genesisPreimage 0 (toModelBlock exG) ∨ ∃ i, t = symExPre mode i := by
  constructor
  · intro h
    have h' : t = genesisPreimage 0 (toModelBlock exG) ∨
        (∃ r ≤ tickHorizon 5 10 + 1, ∃ ev ∈ symExEvents mode r, ev.msg = .hash t) ∨
        t ∈ (∅ : Set SymTerm) := h
    rcases h' with h | ⟨r, _, ev, hev, hmsg⟩ | h
    · exact Or.inl h
    · obtain ⟨i, _, hi⟩ := symEx_mem_events.mp hev
      subst hi
      have hmsg' : SymTerm.hash (symExPre mode i) = SymTerm.hash t := hmsg
      injection hmsg' with h
      exact Or.inr ⟨i, h.symm⟩
    · exact False.elim h
  · intro h
    have key : t = genesisPreimage 0 (toModelBlock exG) ∨
        (∃ r ≤ tickHorizon 5 10 + 1, ∃ ev ∈ symExEvents mode r, ev.msg = .hash t) ∨
        t ∈ (∅ : Set SymTerm) := by
      rcases h with h | ⟨i, h⟩
      · exact Or.inl h
      · subst h
        exact Or.inr (Or.inl ⟨symExTick i, symEx_tick_le i, symExEvent mode i,
          symEx_event_mem mode i, rfl⟩)
    exact key

private lemma symEx_G_mem_S (mode : SelectMode) :
    genesisPreimage 0 (toModelBlock exG) ∈ symExS mode := symEx_mem_S.mpr (Or.inl rfl)

private lemma symEx_pre_mem_S (mode : SelectMode) (i : SymExIx) : symExPre mode i ∈ symExS mode :=
  symEx_mem_S.mpr (Or.inr ⟨i, rfl⟩)

private lemma symEx_sg_d (mode : SelectMode) (i : SymExIx) :
    (symExSg mode i).d.val = symExSlotN i := by
  cases i <;> rfl

private lemma symEx_sg_inj {mode : SelectMode} {i j : SymExIx}
    (h : symExSg mode i = symExSg mode j) : i = j := by
  apply symEx_slotN_inj
  rw [← symEx_sg_d mode i, ← symEx_sg_d mode j, h]

private lemma symEx_sg_ne_G (mode : SelectMode) (i : SymExIx) : symExSg mode i ≠ exSG := by
  intro h
  have h0 : exSG.d.val = 0 := rfl
  apply symEx_slotN_pos i
  rw [← symEx_sg_d mode i, h, h0]

private lemma symEx_dec_G (mode : SelectMode) : symExSigOfHash mode exSG = some symExTG := by
  unfold symExSigOfHash
  exact if_pos rfl

private lemma symEx_dec_sg (mode : SelectMode) (i : SymExIx) :
    symExSigOfHash mode (symExSg mode i) = some (symExT mode i) := by
  have hex : ∃ j, symExSg mode i = symExSg mode j := ⟨i, rfl⟩
  unfold symExSigOfHash
  rw [if_neg (symEx_sg_ne_G mode i), dif_pos hex]
  exact congrArg (fun j => some (symExT mode j)) (symEx_sg_inj (Classical.choose_spec hex)).symm

private lemma symEx_dec_cases {mode : SelectMode} {s : Hash} {t : SymTerm}
    (h : symExSigOfHash mode s = some t) :
    (s = exSG ∧ t = symExTG) ∨ ∃ i, s = symExSg mode i ∧ t = symExT mode i := by
  unfold symExSigOfHash at h
  by_cases h1 : s = exSG
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : ∃ i, s = symExSg mode i
    · rw [dif_pos h2] at h
      exact Or.inr ⟨Classical.choose h2, Classical.choose_spec h2, (Option.some.inj h).symm⟩
    · rw [dif_neg h2] at h
      exact absurd h (by simp)

private lemma symEx_dec_ps (mode : SelectMode) (i : SymExIx) :
    symExSigOfHash mode (symExPs mode i) = some (symExPar mode i) := by
  cases i with
  | a1 => exact symEx_dec_G mode
  | a2 => exact symEx_dec_sg mode .a1
  | a3 => exact symEx_dec_sg mode .a1
  | a4 => exact symEx_dec_sg mode .a3
  | a5 => exact symEx_dec_sg mode .a4

private lemma symEx_seat_G :
    exSG.a = u64OfNat (symKeyOf (4#u64).val (toModelBlock exG)).1 :=
  UScalar.eq_of_val_eq (by first | rfl | decide)

/-- Membership in a filtered set, whatever the decision instance is. -/
private lemma symEx_mem_filter {α : Type*} {p : α → Prop} (inst : DecidablePred p)
    {s : Finset α} {a : α} (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a :=
  Finset.mem_filter.mp h

private lemma symEx_seat (mode : SelectMode) (i : SymExIx) :
    (symExSg mode i).a = u64OfNat (symKeyOf (4#u64).val (toModelBlock (symExBlk mode i))).1 := by
  cases i with
  | a1 => exact UScalar.eq_of_val_eq rfl
  | a2 => exact UScalar.eq_of_val_eq rfl
  | a3 => exact UScalar.eq_of_val_eq rfl
  | a4 =>
    have h : (0#u64 : U64) = u64OfNat (4 % 4) := by
      rw [show 4 % 4 = 0 by decide]; exact UScalar.eq_of_val_eq rfl
    exact h
  | a5 =>
    have h : (1#u64 : U64) = u64OfNat (5 % 4) := by
      rw [show 5 % 4 = 1 by decide]; exact UScalar.eq_of_val_eq rfl
    exact h

/-- In the example `block_id` hashes the block's fields and the parent signature. -/
private lemma symEx_blockId (mode : SelectMode) :
    RustBlockId256 handleCryptoD (exCtxL8 mode) symExH256 (symExSigOfHash mode) := by
  intro b ps bid pSig hdec hid
  rw [handleCryptoD_block_id] at hid
  injection hid with hid
  rw [← hid]
  rcases symEx_dec_cases hdec with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
  · subst h1
    subst h2
    refine Eq.trans ?_ (symEx_h256_block b _ _ _ _).symm
    exact symEx_blockId_psig symEx_seat_G
  · subst h1
    subst h2
    refine Eq.trans ?_ (symEx_h256_block b _ _ _ _).symm
    exact symEx_blockId_psig (symEx_seat mode i)

private lemma symEx_id (mode : SelectMode) (i : SymExIx) :
    (symExBlk mode i).id = symExH256 (symExPre mode i) := by
  have h : handleCryptoD.block_id (exCtxL8 mode) (symExBlk mode i).slot (symExBlk mode i).height
      (symExBlk mode i).prev (some (symExPs mode i)) (symExBlk mode i).contents_hash
      (symExBlk mode i).key_index = ok (symExBlk mode i).id := by
    cases i <;> rfl
  exact symEx_blockId mode (symExBlk mode i) (symExPs mode i) _ _ (symEx_dec_ps mode i) h

private lemma symEx_id_mod (mode : SelectMode) (i : SymExIx) :
    hashToNat (symExBlk mode i).id % 65536 = symExSlotN i := by
  cases i with
  | a1 => exact exModelBlock_id_mod_B1 mode
  | a2 =>
    rw [hashToNat_mod]
    exact handleBlockId_a_mod 2#u64 2#u64 (some (exB1 mode).id) (some (exSig1 mode)) exCh1Alt
      (exKi mode 2) (by decide)
  | a3 => exact exModelBlock_id_mod_B3 mode
  | a4 => exact exModelBlock_id_mod_B4 mode
  | a5 => exact exModelBlock_id_mod_B5 mode

private lemma symEx_G_mod : hashToNat exG.id % 65536 = 0 := exModelBlock_id_mod_G

/-- No collision among the six hash inputs that occur: their ids differ modulo `65536`. -/
private lemma symEx_inj (mode : SelectMode) : Hash256InjOn symExH256 (symExS mode) := by
  intro t₁ t₂ h₁ h₂ hEq
  rcases symEx_mem_S.mp h₁ with h | ⟨i, h⟩ <;> rcases symEx_mem_S.mp h₂ with h' | ⟨j, h'⟩
  · rw [h, h']
  · exfalso
    rw [h, h', symEx_h256_G, ← symEx_id] at hEq
    have h1 := symEx_id_mod mode j
    rw [← hEq, symEx_G_mod] at h1
    exact symEx_slotN_pos j h1.symm
  · exfalso
    rw [h, h', symEx_h256_G, ← symEx_id] at hEq
    have h1 := symEx_id_mod mode i
    rw [hEq, symEx_G_mod] at h1
    exact symEx_slotN_pos i h1.symm
  · rw [h, h', ← symEx_id, ← symEx_id] at hEq
    have h1 := symEx_id_mod mode i
    rw [hEq, symEx_id_mod mode j] at h1
    have hij : j = i := symEx_slotN_inj h1
    rw [h, h', hij]

private lemma symEx_prod (mode : SelectMode) (i : SymExIx) :
    producer_for_slot 4#u64 (symExBlk mode i).slot = ok (symExSeat i) := by
  have h2 : 2#u64 % 4#u64 = ok 2#u64 := u64_rem_lit (by decide) (by decide)
  cases i with
  | a1 => exact u64_rem_1_4
  | a2 => exact h2
  | a3 => exact u64_rem_3_4
  | a4 => exact u64_rem_4_4
  | a5 => exact u64_rem_5_4

private lemma symEx_and6 : ∀ a b c d e f : Bool, (a && b && c && d && e && f) = true →
    c = true ∧ d = true ∧ e = true ∧ f = true := by
  decide

private lemma symEx_sigOn {mode : SelectMode} {i : SymExIx} {s : Hash}
    (h : SigOn handleCryptoD.CryptoInst (exCtxL8 mode) 4#u64 (symExBlk mode i) s) :
    s = symExSg mode i := by
  obtain ⟨u, key, hp, hk, hv⟩ := h
  rw [symEx_prod mode i] at hp
  injection hp with hp
  subst hp
  rw [handleCryptoD_key_for] at hk
  injection hk with hk
  subst hk
  rw [handleCryptoD_verify] at hv
  injection hv with hv
  obtain ⟨h1, h2, h3, h4⟩ := symEx_and6 _ _ _ _ _ _ hv
  exact symEx_hash_ext (beq_iff_eq.mp h1) (beq_iff_eq.mp h2) (beq_iff_eq.mp h3)
    (beq_iff_eq.mp h4)

private lemma symEx_digest (mode : SelectMode) (i : SymExIx) :
    msgDigest256 symExH256 (.hash (symExPre mode i)) = some (hashToNat (symExBlk mode i).id) :=
  (congrArg (fun x => some (hashToNat x)) (symEx_id mode i)).symm

/-- In the example a signature that verifies on a hashed block is a signature term on its id. -/
private lemma symEx_verify (mode : SelectMode) :
    RustVerify256On handleCryptoD.CryptoInst (exCtxL8 mode) 4#u64 symExH256 (symExSigOfHash mode)
      (symExS mode) := by
  intro b s pSig hS hid hSig
  rcases symEx_mem_S.mp hS with h | ⟨i, h⟩
  · exact absurd h (by simp [blockPreimage, genesisPreimage])
  · have hf : blockPreimage (toModelBlock b) pSig =
        blockPreimage (toModelBlock (symExBlk mode i)) (symExPar mode i) := h
    obtain ⟨h1, h2, h3, h5, h6⟩ := symEx_rust_fields hf
    have hid' : b.id = (symExBlk mode i).id := by
      rw [hid, h]
      exact (symEx_id mode i).symm
    have hb : b = symExBlk mode i := symEx_rust_ext h1 h2 h3 hid' h5 h6
    subst hb
    have hs := symEx_sigOn hSig
    subst hs
    exact ⟨_, _, symEx_digest mode i, symEx_dec_sg mode i⟩

/-! ## 4. Events, published terms and formed blocks -/

private lemma symEx_getElem {mode : SelectMode} {τ : Nat} (k : Fin (symExEvents mode τ).length) :
    ∃ i, symExTick i = τ ∧ (symExEvents mode τ)[k] = symExEvent mode i := by
  have hm : (symExEvents mode τ)[k] ∈ symExEvents mode τ := List.getElem_mem k.isLt
  exact symEx_mem_events.mp hm

private lemma symEx_derivable_pre {pub : Set SymTerm} {B : MoltPetit.Model.Block} {p : SymTerm}
    (hp : Derivable pub p) : Derivable pub (blockPreimage B p) := by
  have hprev : Derivable pub (optNatTerm B.prev) := by
    cases B.prev with
    | none => exact Derivable.none
    | some v => exact Derivable.some (Derivable.nat v)
  exact Derivable.pair (Derivable.nat _) (Derivable.pair (Derivable.nat _)
    (Derivable.pair (Derivable.nat _) (Derivable.pair hprev (Derivable.pair hp
      (Derivable.pair (Derivable.nat _) (Derivable.nat _))))))

private lemma symEx_parent (mode : SelectMode) (i : SymExIx) :
    symExPar mode i = symExTG ∨
      ∃ j, symExPar mode i = symExT mode j ∧ symExTick j < symExTick i := by
  cases i with
  | a1 => exact Or.inl rfl
  | a2 => exact Or.inr ⟨.a1, rfl, by decide⟩
  | a3 => exact Or.inr ⟨.a1, rfl, by decide⟩
  | a4 => exact Or.inr ⟨.a3, rfl, by decide⟩
  | a5 => exact Or.inr ⟨.a4, rfl, by decide⟩

private lemma symEx_validEv (mode : SelectMode) (τ : Nat) (k : Fin (symExEvents mode τ).length) :
    SymEventValid (symExEvents mode) (symKeyOf (4#u64).val) 0 0 (toModelBlock exG) τ k := by
  obtain ⟨i, hi, hev⟩ := symEx_getElem k
  unfold MoltPetit.Model.SymEventValid
  rw [hev]
  have hpar : Derivable (publishedBefore (symExEvents mode) (symKeyOf (4#u64).val) 0 0
      (toModelBlock exG) τ k.val) (symExPar mode i) := by
    rcases symEx_parent mode i with h | ⟨j, h, hlt⟩
    · rw [h]
      exact Derivable.pub (Or.inl (Or.inr rfl))
    · rw [h]
      rw [hi] at hlt
      exact Derivable.pub (Or.inr (Or.inl
        ⟨symExTick j, hlt, symExEvent mode j, symEx_event_mem mode j, rfl⟩))
  exact Derivable.hash (symEx_derivable_pre hpar)

private lemma symEx_preKnow (mode : SelectMode) :
    Hash256PreimageKnowledgeH symExH256 (symExS mode) (symExEvents mode) (tickHorizon 5 10)
      (symKeyOf (4#u64).val) 0 0 (toModelBlock exG) := by
  intro r _ k v t hmsg _ _
  obtain ⟨i, _, hev⟩ := symEx_getElem k
  rw [hev] at hmsg
  have hmsg' : SymTerm.hash (symExPre mode i) = SymTerm.nat v := hmsg
  exact absurd hmsg' (by simp)

private lemma symEx_held {mode : SelectMode} {i : SymExIx} {R : Nat} (h : symExTick i ≤ R) :
    HeldIfDecoded (symExSigOfHash mode) (symExPub mode R) (symExSg mode i) := by
  intro t ht
  rw [symEx_dec_sg] at ht
  have ht' := Option.some.inj ht
  subst ht'
  exact Derivable.pub (Or.inr
    ⟨symExTick i, h, symExEvent mode i, symEx_event_mem mode i, rfl⟩)

private lemma symEx_signs (mode : SelectMode) (i : SymExIx) :
    EventSignsBlock256 symExH256 (symExS mode) (symKeyOf (4#u64).val) (symExEvent mode i)
      (toModelBlock (symExBlk mode i)) :=
  ⟨rfl, symExPar mode i, symEx_pre_mem_S mode i, congrArg hashToNat (symEx_id mode i),
    symEx_digest mode i⟩

/-- Each event signs one block only. -/
private lemma symEx_evBlock {mode : SelectMode} {i : SymExIx} {B : MoltPetit.Model.Block}
    (h : EventSignsBlock256 symExH256 (symExS mode) (symKeyOf (4#u64).val) (symExEvent mode i) B) :
    B = toModelBlock (symExBlk mode i) := by
  obtain ⟨_, pSig, hpS, hId, hDig⟩ := h
  have hDig' : msgDigest256 symExH256 (.hash (symExPre mode i)) = some B.id := hDig
  rw [symEx_digest mode i] at hDig'
  have h1 : hashToNat (symExBlk mode i).id = B.id := Option.some.inj hDig'
  have h2 : symExH256 (symExPre mode i) = symExH256 (blockPreimage B pSig) := by
    rw [← symEx_id mode i]
    exact hashToNat_inj (h1.trans hId)
  have h3 : blockPreimage (toModelBlock (symExBlk mode i)) (symExPar mode i) =
      blockPreimage B pSig := symEx_inj mode (symEx_pre_mem_S mode i) hpS h2
  obtain ⟨g1, g2, g3, _, g5, g6⟩ := symEx_model_fields h3
  exact (symEx_model_ext g1 g2 g3 h1 g5 g6).symm

private lemma symEx_formed_step {mode : SelectMode} (i : SymExIx) {P : Block} {idT m : SymTerm}
    (hF : SymFormedTerm256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock P) idT)
    (hDig : msgDigest256 symExH256 m = some (hashToNat P.id))
    (hpar : symExPar mode i = .sig (symKeyOf (4#u64).val (toModelBlock P)).1
      (symKeyOf (4#u64).val (toModelBlock P)).2 m 0)
    (hprev : (symExBlk mode i).prev = some P.id) :
    SymFormed256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock (symExBlk mode i)) := by
  have hS := symEx_pre_mem_S mode i
  have hI := congrArg hashToNat (symEx_id mode i)
  unfold symExPre at hS hI
  rw [hpar] at hS hI
  have hprev' : (toModelBlock (symExBlk mode i)).prev = some (toModelBlock P).id := by
    simp [toModelBlock, hprev]
  exact ⟨_, SymFormedTerm256.step hF hDig hS hprev' hI⟩

private lemma symEx_formed (mode : SelectMode) (i : SymExIx) :
    SymFormed256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock (symExBlk mode i)) := by
  have hG : SymFormedTerm256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock exG) (.hash (genesisPreimage 0 (toModelBlock exG))) :=
    SymFormedTerm256.genesis (symEx_G_mem_S mode) rfl (congrArg hashToNat symEx_h256_G.symm)
  have hDigG : msgDigest256 symExH256 (.hash (genesisPreimage 0 (toModelBlock exG))) =
      some (hashToNat exG.id) := congrArg (fun x => some (hashToNat x)) symEx_h256_G
  have h1 : SymFormed256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock (symExBlk mode .a1)) := symEx_formed_step .a1 (P := exG) hG hDigG rfl rfl
  have h3 : SymFormed256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock (symExBlk mode .a3)) := by
    obtain ⟨idT, hF⟩ := h1
    exact symEx_formed_step .a3 (P := symExBlk mode .a1) hF (symEx_digest mode .a1) rfl rfl
  have h4 : SymFormed256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0 (toModelBlock exG)
      (toModelBlock (symExBlk mode .a4)) := by
    obtain ⟨idT, hF⟩ := h3
    exact symEx_formed_step .a4 (P := symExBlk mode .a3) hF (symEx_digest mode .a3) rfl rfl
  cases i with
  | a1 => exact h1
  | a2 =>
    obtain ⟨idT, hF⟩ := h1
    exact symEx_formed_step .a2 (P := symExBlk mode .a1) hF (symEx_digest mode .a1) rfl rfl
  | a3 => exact h3
  | a4 => exact h4
  | a5 =>
    obtain ⟨idT, hF⟩ := h4
    exact symEx_formed_step .a5 (P := symExBlk mode .a4) hF (symEx_digest mode .a4) rfl rfl

/-- Every signed block is in the derived tick log at the tick of its event. -/
private lemma symEx_logged (mode : SelectMode) (i : SymExIx) :
    toModelBlock (symExBlk mode i) ∈ formedTraceLog256 symExH256 (symExS mode)
      (symKeyOf (4#u64).val) 0 (toModelBlock exG) (symExEvents mode) (symExTick i) := by
  refine mem_formedTraceLog256.mpr ⟨?_, symEx_formed mode i⟩
  refine (MoltPetit.Model.mem_traceLog256_iff (symEx_inj mode)).mpr ?_
  obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp (symEx_event_mem mode i)
  refine ⟨⟨k, hk⟩, ?_⟩
  have h := symEx_signs mode i
  rw [← hEq] at h
  exact h

/-! ## 5. Received pairs -/

/-- The suffix that holds the named blocks. -/
def symExSfx (mode : SelectMode) : List SymExIx → SignedChain
  | [] => .SNil
  | i :: l => .SCons (symExBlk mode i) (symExSg mode i) (symExSfx mode l)

/-- Each block of the list names the signature before it as its parent signature. -/
def symExLinked (mode : SelectMode) : Hash → List SymExIx → Prop
  | _, [] => True
  | ps, i :: l => symExPs mode i = ps ∧ symExLinked mode (symExSg mode i) l

private lemma symEx_sfx_held {mode : SelectMode} {R : Nat} :
    ∀ l : List SymExIx, (∀ i ∈ l, symExTick i ≤ R) →
      SuffixHeld (symExSigOfHash mode) (symExPub mode R) (symExSfx mode l) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact True.intro
  | cons i l ih =>
    intro h
    exact ⟨symEx_held (h i (by simp)), ih fun j hj => h j (by simp [hj])⟩

private lemma symEx_sfx_pre {mode : SelectMode} :
    ∀ (l : List SymExIx) (ps : Hash), symExLinked mode ps l →
      suffixPreimages256 (symExSigOfHash mode) ps (symExSfx mode l) ⊆ symExS mode := by
  intro l
  induction l with
  | nil =>
    intro ps _ x hx
    simp [symExSfx, suffixPreimages256] at hx
  | cons i l ih =>
    intro ps h x hx
    obtain ⟨h1, h2⟩ := h
    subst h1
    simp only [symExSfx, suffixPreimages256] at hx
    rcases hx with ⟨pSig, hdec, hx⟩ | hx
    · rw [symEx_dec_ps] at hdec
      have hdec' := Option.some.inj hdec
      subst hdec'
      rw [hx]
      exact symEx_pre_mem_S mode i
    · exact ih _ h2 hx

private lemma symEx_suffixSym {mode : SelectMode} {R : Nat} {cert ps : Hash}
    {wsfx : WireSignedChain} (l : List SymExIx)
    (hb : build_deployed_suffix handleCryptoD (exCtxL8 mode) cert wsfx = ok (symExSfx mode l))
    (hts : handleCryptoD.cert_tip_sig (exCtxL8 mode) cert = ok ps)
    (hl : symExLinked mode ps l) (hR : ∀ i ∈ l, symExTick i ≤ R) :
    SuffixSym handleCryptoD (exCtxL8 mode) (symExSigOfHash mode) (symExS mode) (symExPub mode R)
      cert wsfx := by
  refine ⟨fun sc ts hb' hts' => ?_⟩
  rw [hb] at hb'
  injection hb' with hsc
  rw [hts] at hts'
  injection hts' with hps
  rw [← hsc, ← hps]
  exact ⟨symEx_sfx_held l hR, symEx_sfx_pre l ps hl⟩

private lemma symEx_genTip (mode : SelectMode) :
    handleCryptoD.cert_tip_sig (exCtxL8 mode) exGenCert = ok exSG := by
  rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert (exCtxL8 mode) rfl rfl]

/-- The pairs received during slot `s`: the genesis certificate with the blocks up to `s`. -/
private lemma symEx_recv_cases {mode : SelectMode} {p : Fin 4} {s : Nat}
    {W : WireCertifiedChain} (h1 : 1 ≤ s) (h2 : s ≤ 5)
    (hm : W ∈ wireCertListToList (exRecvPostWire mode p s)) :
    (W = exWcc1 mode ∧ 1 ≤ s) ∨ (W = exWcc3 mode ∧ 3 ≤ s) ∨ (W = exWcc4 mode ∧ 4 ≤ s) ∨
      (W = exWcc5 mode ∧ 5 ≤ s) := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · have hm' : W ∈ [exWcc1 mode] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    exact Or.inl ⟨hm', by decide⟩
  · have hm' : W ∈ [exWcc1 mode] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    exact Or.inl ⟨hm', by decide⟩
  · have hm' : W ∈ [exWcc1 mode, exWcc3 mode] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with h | h
    · exact Or.inl ⟨h, by decide⟩
    · exact Or.inr (Or.inl ⟨h, by decide⟩)
  · have hm' : W ∈ [exWcc1 mode, exWcc3 mode, exWcc4 mode] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with h | h | h
    · exact Or.inl ⟨h, by decide⟩
    · exact Or.inr (Or.inl ⟨h, by decide⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by decide⟩))
  · have hm' : W ∈ [exWcc1 mode, exWcc3 mode, exWcc4 mode, exWcc5 mode] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with h | h | h | h
    · exact Or.inl ⟨h, by decide⟩
    · exact Or.inr (Or.inl ⟨h, by decide⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by decide⟩))

private lemma symEx_netPost {mode : SelectMode} {p : Fin 4} {s : Nat} {cert : Hash}
    {wsfx : WireSignedChain} (h1 : 1 ≤ s) (h2 : s ≤ 5)
    (hm : .WCC cert wsfx ∈ wireCertListToList (exRecvPostWire mode p s)) :
    SuffixSym handleCryptoD (exCtxL8 mode) (symExSigOfHash mode) (symExS mode)
      (symExPub mode (10 * s + 9)) cert wsfx := by
  have t1 : symExTick .a1 = 10 := rfl
  have t3 : symExTick .a3 = 30 := rfl
  have t4 : symExTick .a4 = 40 := rfl
  have t5 : symExTick .a5 = 50 := rfl
  rcases symEx_recv_cases h1 h2 hm with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
  · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx1 mode) := h
    injection h' with hc hw
    rw [hc, hw]
    refine symEx_suffixSym [.a1] (exBuild_wcc1 (exCtxL8 mode) mode rfl rfl rfl rfl)
      (symEx_genTip mode) ⟨rfl, True.intro⟩ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi]
    omega
  · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx3 mode) := h
    injection h' with hc hw
    rw [hc, hw]
    refine symEx_suffixSym [.a1, .a3] (exBuild_wcc3 (exCtxL8 mode) mode rfl rfl rfl rfl)
      (symEx_genTip mode) ⟨rfl, rfl, True.intro⟩ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> rw [hi] <;> omega
  · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx4 mode) := h
    injection h' with hc hw
    rw [hc, hw]
    refine symEx_suffixSym [.a1, .a3, .a4] (exBuild_wcc4 (exCtxL8 mode) mode rfl rfl rfl rfl)
      (symEx_genTip mode) ⟨rfl, rfl, rfl, True.intro⟩ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi <;> rw [hi] <;> omega
  · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx5 mode) := h
    injection h' with hc hw
    rw [hc, hw]
    refine symEx_suffixSym [.a1, .a3, .a4, .a5]
      (exBuild_wcc5 (exCtxL8 mode) mode rfl rfl rfl rfl)
      (symEx_genTip mode) ⟨rfl, rfl, rfl, rfl, True.intro⟩ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi | hi | hi <;> rw [hi] <;> omega

private lemma symEx_certPost {mode : SelectMode} {p : Fin 4} {s R : Nat} {cert : Hash}
    {wsfx : WireSignedChain} (h1 : 1 ≤ s) (h2 : s ≤ 5)
    (hm : .WCC cert wsfx ∈ wireCertListToList (exRecvPostWire mode p s)) :
    CertKnow handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG (symExSigOfHash mode)
      (symExS mode) (symExPub mode R) cert := by
  have hc : cert = exGenCert := by
    rcases symEx_recv_cases h1 h2 hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx1 mode) := h
      exact (WireCertifiedChain.WCC.inj h').1
    · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx3 mode) := h
      exact (WireCertifiedChain.WCC.inj h').1
    · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx4 mode) := h
      exact (WireCertifiedChain.WCC.inj h').1
    · have h' : WireCertifiedChain.WCC cert wsfx = .WCC exGenCert (exWsfx5 mode) := h
      exact (WireCertifiedChain.WCC.inj h').1
  rw [hc]
  refine ⟨fun _ => ⟨[], exAttestsMode_genCert (exCtxL8 mode) 3#u64 mode rfl rfl rfl rfl,
    fun p hp => by simp at hp, fun x hx => by simp [histPreimages256] at hx⟩⟩

/-- **A certificate with a real history.** At tick `50` both premises on received pairs hold for the
certificate `exCert1`, which verifies and attests blocks 1 and 3, together with the suffix made of
block 4. -/
theorem symExCert1_premises (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    handleCryptoD.CryptoInst.cert_verify (exCtxL8 mode) exCert1 = ok true ∧
    build_deployed_suffix handleCryptoD (exCtxL8 mode) exCert1
      (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil) =
        ok (.SCons (exB4 mode) (exSig4 mode) .SNil) ∧
    SuffixSym handleCryptoD (exCtxL8 mode) (symExSigOfHash mode) (symExS mode) (symExPub mode 50)
      exCert1 (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil) ∧
    CertKnow handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG (symExSigOfHash mode)
      (symExS mode) (symExPub mode 50) exCert1 := by
  have hTip : handleCertTipSig (exCtxL8 mode) exCert1 = exSig3 mode := by
    simp [handleCertTipSig, exCtxL8, exCert1]
  have hBuild : build_deployed_suffix handleCryptoD (exCtxL8 mode) exCert1
      (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil) =
        ok (.SCons (exB4 mode) (exSig4 mode) .SNil) := by
    simp [build_deployed_suffix, build_signed_chain_from, handleCryptoD_cert_state,
      handleCryptoD_cert_tip_sig, handleCryptoD_block_id, exCertState_cert1, hTip, stepState,
      toHashG, toWireBlock, exB4, mkExBlock]
  have hTs : handleCryptoD.cert_tip_sig (exCtxL8 mode) exCert1 = ok (symExSg mode .a3) := by
    rw [handleCryptoD_cert_tip_sig, hTip]
    rfl
  refine ⟨exCertVerify_cert1 mode hEra, hBuild, ?_, ?_⟩
  · refine symEx_suffixSym [.a4] hBuild hTs ⟨rfl, True.intro⟩ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi]
    decide
  · refine ⟨fun _ => ⟨[(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)],
      exAttestsMode_cert1 mode hEra, ?_, ?_⟩⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp
      · rw [hp]
        exact symEx_held (i := .a1) (by decide)
      · rw [hp]
        exact symEx_held (i := .a3) (by decide)
    · intro x hx
      simp only [histPreimages256] at hx
      rcases hx with ⟨pSig, hdec, hx⟩ | ⟨pSig, hdec, hx⟩ | hx
      · have hdec' := Option.some.inj ((symEx_dec_ps mode .a1).symm.trans hdec)
        rw [hx, ← hdec']
        exact symEx_pre_mem_S mode .a1
      · have hdec' := Option.some.inj ((symEx_dec_ps mode .a3).symm.trans hdec)
        rw [hx, ← hdec']
        exact symEx_pre_mem_S mode .a3
      · exact False.elim hx

/-! ## 6. Custody -/

private lemma symEx_honest_log (mode : SelectMode) (i : SymExIx) (h : symExHonest i = true) :
    toModelBlock (symExBlk mode i) ∈ exLog mode (symExTick i / 10) := by
  cases i with
  | a1 =>
    have h1 : toModelBlock (exB1 mode) ∈ exLog mode 1 := Finset.mem_singleton_self _
    exact h1
  | a2 => exact absurd h (by decide)
  | a3 =>
    have h1 : toModelBlock (exB3 mode) ∈ exLog mode 3 := Finset.mem_singleton_self _
    exact h1
  | a4 =>
    have h1 : toModelBlock (exB4 mode) ∈ exLog mode 4 := Finset.mem_singleton_self _
    exact h1
  | a5 =>
    have h1 : toModelBlock (exB5 mode) ∈ exLog mode 5 := Finset.mem_singleton_self _
    exact h1

private lemma symEx_exLog_cases {mode : SelectMode} {ρ : Nat} {B : MoltPetit.Model.Block}
    (h : B ∈ exLog mode ρ) :
    ∃ i, symExTick i / 10 = ρ ∧ B = toModelBlock (symExBlk mode i) := by
  unfold exLog at h
  split at h
  · exact ⟨.a1, rfl, Finset.mem_singleton.mp h⟩
  · exact ⟨.a3, rfl, Finset.mem_singleton.mp h⟩
  · exact ⟨.a4, rfl, Finset.mem_singleton.mp h⟩
  · exact ⟨.a5, rfl, Finset.mem_singleton.mp h⟩
  · exact absurd h (Finset.notMem_empty _)

private lemma symEx_custody_ix (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (i : SymExIx) (B : MoltPetit.Model.Block) (hτ : symExTick i / 10 ≤ 5 + 1) (hBs : B.slot ≤ 5)
    (hne : B ≠ toModelBlock exG) (hB : B = toModelBlock (symExBlk mode i))
    (hAdm : ModeAdm handleCryptoD (exCtxL8 mode) 4#u64 mode exG B)
    (hFil : (toModelMode (4#u64).val (fun w => w) mode).blockFilter B) :
    (symExHonest i = false →
      exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val B.slot) = none ∨
        (B.slot = 2 ∧ symExTick i / 10 = 1)) ∧
    (symExHonest i = true →
      1 ≤ B.slot ∧ ∃ (p : Fin 4) (sb : SignedBlock),
        exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val B.slot) = some p ∧
        boxEntryOfTrace (exSealTrace mode p) B.slot = some sb ∧
        toModelBlock sb.block = B ∧
        ∃ sc ∈ exSealTrace mode p,
          sc.slot = B.slot ∧ sc.res.entry = some sb ∧
          seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧ sc.tick = symExTick i) := by
  constructor
  · intro h
    have hi := symEx_rival i h
    subst hi
    exact Or.inr ⟨(congrArg MoltPetit.Model.Block.slot hB).trans rfl, rfl⟩
  · intro h
    have hl : B ∈ exLog mode (symExTick i / 10) := by
      rw [hB]
      exact symEx_honest_log mode i h
    obtain ⟨hs, p, sb, τ', h2, h3, h4, sc, h5, h6, h7, h8, h9, h10⟩ :=
      (exCertRunL8 mode hEra).hN3 (r := symExTick i / 10) hτ hBs hne hl hAdm hFil id
    refine ⟨hs, p, sb, h2, h3, h4, sc, h5, h6, h7, h8, ?_⟩
    have h11 := exSealTrace_tick (mode := mode) (p := p) h5
    have h12 := symEx_tick_mod i h
    change τ' / 10 = symExTick i / 10 at h10
    omega

private lemma symEx_custody (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (τ : Nat) (k : Fin (symExEvents mode τ).length) (B : MoltPetit.Model.Block)
    (hτ : τ / 10 ≤ 5 + 1) (hBs : B.slot ≤ 5) (hne : B ≠ toModelBlock exG)
    (hE : EventSignsBlock256 symExH256 (symExS mode) (symKeyOf (4#u64).val)
      (symExEvents mode τ)[k] B)
    (hAdm : ModeAdm handleCryptoD (exCtxL8 mode) 4#u64 mode exG B)
    (hFil : (toModelMode (4#u64).val (fun w => w) mode).blockFilter B) :
    ((symExEvents mode τ)[k].honest = false →
      exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val B.slot) = none ∨
        (B.slot = 2 ∧ τ / 10 = 1)) ∧
    ((symExEvents mode τ)[k].honest = true →
      1 ≤ B.slot ∧ ∃ (p : Fin 4) (sb : SignedBlock),
        exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val B.slot) = some p ∧
        boxEntryOfTrace (exSealTrace mode p) B.slot = some sb ∧
        toModelBlock sb.block = B ∧
        ∃ sc ∈ exSealTrace mode p,
          sc.slot = B.slot ∧ sc.res.entry = some sb ∧
          seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧ sc.tick = τ) := by
  obtain ⟨i, hi, hev⟩ := symEx_getElem k
  rw [hev] at hE
  rw [hev]
  have h := symEx_custody_ix mode hEra i B (by rw [hi]; exact hτ) hBs hne (symEx_evBlock hE)
    hAdm hFil
  rw [hi] at h
  exact h

/-! ## 7. The run -/

/-- The example run: the frame of `L8_joint_example`, the five events above, and a rental of slot
`2` during the real slot `1`. -/
noncomputable def symExRun (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    SymTickRun handleCryptoD (exCtxL8 mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 where
  toNodeRunFrame := (exCertRunL8 mode hEra).frame
  gidSeed := 0
  gRand := 0
  h256 := symExH256
  sigOfHash := symExSigOfHash mode
  extra := ∅
  events := symExEvents mode
  canSign := fun s τ => s = 2 ∧ τ / 10 = 1
  hG256 := ⟨rfl, symEx_h256_G.symm⟩
  hGenSig := symEx_dec_G mode
  hBlockId := symEx_blockId mode
  hVerify := symEx_verify mode
  hInj := symEx_inj mode
  hPre := symEx_preKnow mode
  hValidEv := fun τ _ k => symEx_validEv mode τ k
  hNetPre := by
    intro p s cert wsfx _ _ hm
    have hm' : WireCertifiedChain.WCC cert wsfx ∈ ([] : List WireCertifiedChain) := hm
    simp at hm'
  hNetPost := by
    intro p s cert wsfx h1 h2 hm
    exact symEx_netPost (p := p) h1 h2 hm
  hCertPre := by
    intro p s cert wsfx _ _ hm
    have hm' : WireCertifiedChain.WCC cert wsfx ∈ ([] : List WireCertifiedChain) := hm
    simp at hm'
  hCertPost := by
    intro p s cert wsfx h1 h2 hm
    exact symEx_certPost (p := p) (R := 10 * s + 9) h1 h2 hm
  hCustody := by
    intro τ k B hτ hBs hne hE _ hAdm hFil
    exact symEx_custody mode hEra τ k B hτ hBs hne hE hAdm hFil

section Run

variable (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64)

private lemma symEx_tickLog_mem (i : SymExIx) :
    toModelBlock (symExBlk mode i) ∈ (symExRun mode hEra).tickLog (symExTick i) :=
  symEx_logged mode i

/-- The log of `L8_joint_example` is contained in the derived log, which also holds the rival
block. -/
private lemma symEx_log_sub (ρ : Nat) (B : MoltPetit.Model.Block) (h : B ∈ exLog mode ρ) :
    B ∈ (symExRun mode hEra).toRun.log ρ := by
  obtain ⟨i, hi, hB⟩ := symEx_exLog_cases h
  have hK : 0 < 10 := by decide
  have h' : B ∈ slotLog 10 (symExRun mode hEra).tickLog ρ :=
    (mem_slotLog hK).mpr ⟨symExTick i, hi, by rw [hB]; exact symEx_tickLog_mem mode hEra i⟩
  exact h'

private lemma symEx_log_cases {ρ : Nat} {B : MoltPetit.Model.Block}
    (h : B ∈ (symExRun mode hEra).toRun.log ρ) :
    ∃ i, symExTick i / 10 = ρ ∧ B = toModelBlock (symExBlk mode i) := by
  have hK : 0 < 10 := by decide
  have h' : B ∈ slotLog 10 (symExRun mode hEra).tickLog ρ := h
  obtain ⟨τ, hτ, hm⟩ := (mem_slotLog hK).mp h'
  have hm' : B ∈ formedTraceLog256 symExH256 (symExS mode) (symKeyOf (4#u64).val) 0
      (toModelBlock exG) (symExEvents mode) τ := hm
  obtain ⟨k, hk⟩ := (MoltPetit.Model.mem_traceLog256_iff (symEx_inj mode)).mp
    (mem_formedTraceLog256.mp hm').1
  obtain ⟨i, hi, hev⟩ := symEx_getElem k
  rw [hev] at hk
  exact ⟨i, by rw [hi]; exact hτ, symEx_evBlock hk⟩

private lemma symEx_offline {s : Nat} (h : (symExRun mode hEra).toRun.offlineSlot s) :
    (exCertRunL8 mode hEra).offlineSlot s :=
  ((exCertRunL8 mode hEra).frame.run_offline_iff (exCertRunL8 mode hEra).cryptoPart
    (symExRun mode hEra).cryptoPart s).mpr h

private lemma symEx_outOfT {s : Nat} (h : (symExRun mode hEra).toRun.outOfTSlot s) :
    (exCertRunL8 mode hEra).outOfTSlot s :=
  (exCertRunL8 mode hEra).frame.run_outOfT_of_larger (c := (exCertRunL8 mode hEra).cryptoPart)
    (c' := (symExRun mode hEra).cryptoPart) (symEx_log_sub mode hEra) h

private lemma symEx_bad {s : Nat}
    (hs : MoltPetit.Model.badUpTo (symExRun mode hEra).toTickLog.badSlots 5 s) : s = 2 := by
  have key := exBadUpTo_subset_two hEra (Or.inr ⟨rfl, rfl⟩) (exCertRunL8 mode hEra) rfl
    (fun hs1 hsH hown hs => exDeliveredInTime_of_base hEra (Or.inr ⟨rfl, rfl⟩)
      (exCertRunL8 mode hEra) rfl hown hs)
  rcases hs.2 with h | h | h | ⟨_, h, _⟩
  · exact absurd h (exOwner_ne_none s)
  · exact key s ⟨hs.1, Or.inr (Or.inr (Or.inl (symEx_offline mode hEra h)))⟩
  · exact key s ⟨hs.1, Or.inr (Or.inr (Or.inr (symEx_outOfT mode hEra h)))⟩
  · exact h.1

/-- The mode-3 premise, with seat `2` rented during real slot `1` and no stolen key. -/
private lemma symEx_N7 (hm : mode = .Lock) :
    Mode3N7 handleCryptoD (exCtxL8 mode) 4#u64 1#u64 (symExRun mode hEra).toRun.G (fun w => w)
      (symExRun mode hEra).toRun.exposed (symExRun mode hEra).toRun.log
      (symExRun mode hEra).toRun.K (symExRun mode hEra).toRun.σ_t 5
      (fun v r => v = 2 ∧ r = 1) (fun _ _ => False) 0 7 5 2 := by
  refine ⟨Nat.zero_le _, by decide, ⟨?_, ?_⟩, by decide, by decide, ?_, ?_⟩
  · intro W
    refine Nat.le_trans (Finset.card_le_card (t := {2}) fun v hv => ?_) (by decide)
    replace hv := symEx_mem_filter _ hv
    rcases hv.2 with ⟨_, _, _, h, _⟩ | h
    · exact Finset.mem_singleton.mpr h
    · exact False.elim h
  · intro j
    refine Nat.le_trans (Finset.card_le_card (t := {2}) fun v hv => ?_) (by decide)
    replace hv := symEx_mem_filter _ hv
    exact False.elim hv.2
  · intro r B _ _ _ hB _ hNotRented _
    obtain ⟨i, hi, hBi⟩ := symEx_log_cases mode hEra hB
    subst hBi
    subst hm
    cases i with
    | a1 => first | rfl | decide
    | a2 => exact absurd ⟨rfl, hi.symm⟩ hNotRented
    | a3 => first | rfl | decide
    | a4 => first | rfl | decide
    | a5 => first | rfl | decide
  · intro s r _ _ _ h
    rcases h with h | ⟨τ, h1, h2, h3⟩
    · exact absurd h (exOwner_ne_none s)
    · subst h2
      exact Or.inl ⟨rfl, h1.symm.trans h3⟩

end Run

/-- In every mode (with `era = 2` in mode 2) a concrete symbolic run in which a renter signs a rival
block meets every premise of `symbolic_certified_rent_liveness_of_N7`. Every certificate
that a node receives in this run is the genesis certificate, and no key is stolen. -/
theorem symbolic_rent_joint_example (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (R : SymTickRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ₇ p₇ φ₇ : Nat),
      (mode = .Lock →
        Mode3N7 handleCryptoD ctx 4#u64 1#u64 R.toRun.G (fun w => w) R.toRun.exposed R.toRun.log
          R.toRun.K R.toRun.σ_t 5 rentedAt Stolen σ ℓ₇ p₇ φ₇) ∧
      R.toRun.N4RosterInput ∧
      4 ≤ (4#u64).val ∧
      (∀ s, 1 ≤ s → s ≤ 5 → ¬ R.toTickLog.badSlots s →
        ∃ p : R.toRun.Owner,
          R.toRun.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val s) = some p ∧
          R.toRun.inNet p s ∧
          (let g := MoltPetit.Model.lastHonest R.toTickLog.badSlots (s - 1)
           1 ≤ g → R.toRun.inNet p g)) ∧
      (∀ (p : R.toRun.Owner) (s : Nat), 1 ≤ s → s ≤ 5 →
        (s + 1) * R.toRun.K ≤ R.toRun.post p s + R.toRun.σ_t + 1) ∧
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded (4#u64).val 7 2
        (MoltPetit.Model.exposureUpTo R.toRun.exposed 5) ∧
      (4#u64).val + MoltPetit.Model.maxByzantine (4#u64).val +
          (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤
        MoltPetit.Model.quorum (4#u64).val + 7 ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget (4#u64).val) (4#u64).val
        (MoltPetit.Model.badUpTo R.toTickLog.badSlots 5) ∧
      -- The rental is real: the key can be used, and the renter signs a rival block for slot 2
      R.toTickLog.signableByOthers 2 ∧
      (∃ ev ∈ R.events 11, ev.honest = false ∧
        ∃ B ∈ R.tickLog 11, B.slot = 2 ∧
          EventSignsBlock256 R.h256 R.S (symKeyOf (4#u64).val) ev B) ∧
      -- The honest producers' blocks are in the derived log too
      (∀ s, s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5 → (R.tickLog (10 * s)).Nonempty) ∧
      -- Slot 2 is the only bad slot, and every node is always reachable
      (∀ s ≤ 5, R.toTickLog.badSlots s → s = 2) ∧
      (∀ (v : R.toRun.Owner) (s : Nat), R.toRun.inNet v s) := by
  refine ⟨exCtxL8 mode, 3#u64, symExRun mode hEra, fun v r => v = 2 ∧ r = 1, fun _ _ => False,
    0, 7, 5, 2, symEx_N7 mode hEra, exN4 mode hEra, by decide, ?_, ?_, by decide, ?_, ?_, ?_, ?_,
    ?_, ?_, fun s hs h => symEx_bad mode hEra ⟨hs, h⟩, fun _ _ => True.intro⟩
  · intro s _ _ _
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    have hown : exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val s) =
        some (⟨s % 4, hlt⟩ : Fin 4) := dif_pos hlt
    exact ⟨(⟨s % 4, hlt⟩ : Fin 4), hown, True.intro, fun _ => True.intro⟩
  · intro _ s _ _
    change (s + 1) * 10 ≤ 10 * s + 9 + 0 + 1
    omega
  · intro v
    refine Nat.le_trans (Finset.card_le_card (t := {2}) fun s hs => ?_) (by decide)
    replace hs := symEx_mem_filter _ hs
    obtain ⟨_, _, _, _, _, _, h⟩ := hs
    rcases h with h | ⟨_, _, h, _⟩
    · exact absurd h (exOwner_ne_none s)
    · exact Finset.mem_singleton.mpr h
  · have hK : (symExRun mode hEra).toRun.K = 10 := rfl
    have hσ : (symExRun mode hEra).toRun.σ_t = 0 := rfl
    have h4 : (4#u64 : U64).val = 4 := rfl
    rw [hK, hσ, h4]
    decide
  · exact exBudget_of_bad_eq_two fun s hs => symEx_bad mode hEra hs
  · refine ⟨10, ⟨rfl, rfl⟩, ?_, ?_⟩
    · change (2 + 1) * 10 + 0 ≤ 10 + 4 * 10
      omega
    · change 10 < (2 + 1) * 10 + 0
      omega
  · exact ⟨symExEvent mode .a2, symEx_event_mem mode .a2, rfl,
      toModelBlock (symExBlk mode .a2), symEx_tickLog_mem mode hEra .a2, rfl,
      symEx_signs mode .a2⟩
  · rintro s (h | h | h | h) <;> subst h
    · exact ⟨_, symEx_tickLog_mem mode hEra .a1⟩
    · exact ⟨_, symEx_tickLog_mem mode hEra .a3⟩
    · exact ⟨_, symEx_tickLog_mem mode hEra .a4⟩
    · exact ⟨_, symEx_tickLog_mem mode hEra .a5⟩

end Rust
