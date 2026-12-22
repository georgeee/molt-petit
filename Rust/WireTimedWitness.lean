import Rust.SelectWireTimed

/-!
# Concrete Joint Witness for `rust_select_wire_chain_timed_liveness`

Provides one concrete, unbounded `TimedSyncRun` (`witRun`, using `mkWitnessRun`
with `n = 4`, `delta = 2`, `.Plain`, `wBad s := s % 4 = 3`) and a matching
`RustWireSignedTimedExecution` (`witExec`) over horizon `witH = 8` for
`rust_select_wire_chain_timed_liveness`, with every premise discharged —
including `hAdmEq` (`r.Adm (toModelBlock b) ↔ DSigned I crypto n g (toModelBlock b)`),
non-empty wire receive lists, runtime rejection of a tampered wire block carrying
a valid signature of another block (`wire_timed_rejected_bad_sig`), and runtime
acceptance of an honest wire chain changing a node's chain
(`wire_timed_accepted_changes_chain`).

Note on the witness cryptography: `witCrypto.verify` is a rule that accepts
exactly the listed honest `(block, signature)` pairs and ignores keys; it is not
a real signature scheme. So in `wit_adm_eq_dsigned`, the direction
`DSigned → Adm` needs only the `RustSigned` half, while the direction
`Adm → DSigned` proves both halves (`RustSigned` and `RustFormed`). Likewise,
`witBlockId` is injective only on honest non-genesis blocks and sends every
other input at a slot to one fixed value.
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model.RunWitness

namespace WireTimed

/-! ## Hashes, Equality Checkers, and Injectivity -/

def hashOfU64 (x : U64) : Hash := ⟨x, 0#u64, 0#u64, 0#u64⟩

def sigOfU64 (s : U64) : Hash := ⟨s, 1#u64, 0#u64, 0#u64⟩

def hashEqb (x y : Hash) : Bool :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

lemma hashEqb_iff {x y : Hash} : hashEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [hashEqb, Bool.and_eq_true, beq_iff_eq]

def optHashEqb : Option Hash → Option Hash → Bool
  | none, none => true
  | some x, some y => hashEqb x y
  | _, _ => false

lemma optHashEqb_iff {x y : Option Hash} : optHashEqb x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [optHashEqb, hashEqb_iff]

def blockEqb (x y : Block) : Bool :=
  x.slot == y.slot && x.height == y.height && optHashEqb x.prev y.prev &&
  hashEqb x.id y.id && hashEqb x.contents_hash y.contents_hash && x.key_index == y.key_index

lemma blockEqb_iff {x y : Block} : blockEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [blockEqb, Bool.and_eq_true, beq_iff_eq, optHashEqb_iff, hashEqb_iff]

def optNatEqb : Option Nat → Option Nat → Bool
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

lemma optNatEqb_iff {x y : Option Nat} : optNatEqb x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [optNatEqb, beq_iff_eq]

lemma hashToNat_hashOfU64 (x : U64) : hashToNat (hashOfU64 x) = x.val := by
  simp [hashToNat, hashOfU64]

lemma toModelBlock_inj {a b : Block} (h : toModelBlock a = toModelBlock b) : a = b := by
  rcases a with ⟨sa, ha, pa, ia, ca, ka⟩
  rcases b with ⟨sb, hb, pb, ib, cb, kb⟩
  simp only [toModelBlock, MoltPetit.Model.Block.mk.injEq] at h
  rcases h with ⟨hs, hh, hp, hi, hc, hk⟩
  have hs' : sa = sb := UScalar.eq_of_val_eq hs
  have hh' : ha = hb := UScalar.eq_of_val_eq hh
  have hp' : pa = pb := by
    cases pa <;> cases pb <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hp
    · rfl
    · simp only [Option.some.injEq] at hp
      exact congrArg some (hashToNat_inj hp)
  have hi' : ia = ib := hashToNat_inj hi
  have hc' : ca = cb := hashToNat_inj hc
  have hk' : ka = kb := UScalar.eq_of_val_eq hk
  subst hs' hh' hp' hi' hc' hk'
  rfl

lemma toModelChain_inj {a b : Chain} (h : toModelChain a = toModelChain b) : a = b := by
  induction a generalizing b with
  | Nil =>
    cases b with
    | Nil => rfl
    | Cons _ _ => simp [toModelChain] at h
  | Cons x xs ih =>
    cases b with
    | Nil => simp [toModelChain] at h
    | Cons y ys =>
      simp only [toModelChain, List.cons.injEq] at h
      rw [toModelBlock_inj h.1, ih h.2]

/-! ## Honest Blocks and Model Projection -/

def prevSlot (s : Nat) : Nat :=
  if s % 4 = 0 then s - 2 else s - 1

lemma prevSlot_lt {s : Nat} (hs : 1 ≤ s) : prevSlot s < s := by
  simp only [prevSlot]
  split_ifs <;> omega

lemma prevSlot_good {s : Nat} (_hs : 1 ≤ s) (_hGood : s % 4 ≠ 3) :
    prevSlot s = 0 ∨ prevSlot s % 4 ≠ 3 := by
  simp only [prevSlot]
  split_ifs <;> omega

def wBlkU64 (s : U64) : Block :=
  { slot := s
    height := ⟨s.val - s.val / 4, by scalar_tac⟩
    prev := if h0 : s.val = 0 then none
      else some (hashOfU64 ⟨prevSlot s.val,
        by have := prevSlot_lt (Nat.one_le_iff_ne_zero.mpr h0); scalar_tac⟩)
    id := hashOfU64 s
    contents_hash := hashOfU64 0#u64
    key_index := ⟨s.val / 4, by scalar_tac⟩ }

lemma toModelBlock_wBlkU64 (s : U64) : toModelBlock (wBlkU64 s) = wBlk s.val := by
  by_cases h0 : s.val = 0
  · have hs0 : s = 0#u64 := UScalar.eq_of_val_eq h0
    subst hs0
    rfl
  · have hprev : (wBlkU64 s).prev.map hashToNat = (wBlk s.val).prev := by
      dsimp only [wBlkU64, wBlk]
      rw [dif_neg h0, if_neg h0]
      change some (hashToNat (hashOfU64 _)) = _
      rw [hashToNat_hashOfU64]
      simp only [prevSlot]
      split_ifs <;> rfl
    dsimp only [toModelBlock]
    rw [hprev]
    dsimp only [wBlkU64, wBlk]
    rw [hashToNat_hashOfU64, hashToNat_hashOfU64]
    rfl

def witG : Block := wBlkU64 0#u64
def witSig0 : Hash := sigOfU64 0#u64
def witB1 : Block := wBlkU64 1#u64
def witSig1 : Hash := sigOfU64 1#u64

lemma toModelBlock_witG : toModelBlock witG = wBlk 0 := toModelBlock_wBlkU64 0#u64

/-! ## Decidable Verification Rule, `CryptoD Unit`, and `SigOps` -/

def honestBlockBool (b : Block) : Bool :=
  (b.slot == 0#u64 || (b.slot.val % 4 != 3)) && blockEqb b (wBlkU64 b.slot)

def honestModelBlockBool (B : MoltPetit.Model.Block) : Bool :=
  (B.slot == 0 || (B.slot % 4 != 3)) &&
  Nat.ble B.slot U64.max &&
  (B.height == B.slot - B.slot / 4) &&
  optNatEqb B.prev (if B.slot == 0 then none else some (prevSlot B.slot)) &&
  (B.id == B.slot) &&
  (B.contentsHash == 0) &&
  (B.keyIndex == B.slot / 4)

lemma honestBlockBool_iff {b : Block} :
    honestBlockBool b = true ↔ (b.slot.val = 0 ∨ b.slot.val % 4 ≠ 3) ∧ b = wBlkU64 b.slot := by
  simp only [honestBlockBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    blockEqb_iff]
  constructor
  · rintro ⟨h | h, hb⟩
    · exact ⟨Or.inl (by simp [h]), hb⟩
    · exact ⟨Or.inr h, hb⟩
  · rintro ⟨h | h, hb⟩
    · exact ⟨Or.inl (UScalar.eq_of_val_eq (by simpa using h)), hb⟩
    · exact ⟨Or.inr h, hb⟩

lemma honestModelBlockBool_toModelBlock {b : Block} :
    honestModelBlockBool (toModelBlock b) = honestBlockBool b := by
  apply Bool.eq_iff_iff.mpr
  rw [honestBlockBool_iff]
  simp only [honestModelBlockBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Nat.ble_eq, optNatEqb_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hs, _⟩, hh⟩, hp⟩, hi⟩, hc⟩, hk⟩
    refine ⟨hs, toModelBlock_inj ?_⟩
    rw [toModelBlock_wBlkU64]
    rcases b with ⟨sl, ht, pr, id, ch, ki⟩
    simp only [toModelBlock, wBlk, MoltPetit.Model.Block.mk.injEq] at hh hp hi hc hk ⊢
    refine ⟨trivial, hh, ?_, hi, hc, hk⟩
    rw [hp]
    by_cases h0 : sl.val = 0
    · simp [h0]
    · simp [h0, prevSlot]
  · rintro ⟨hs, hb⟩
    have hm : toModelBlock b = wBlk b.slot.val := by
      rw [hb, toModelBlock_wBlkU64]; rfl
    have hmax : b.slot.val ≤ U64.max := by clear hb; scalar_tac
    refine ⟨⟨⟨⟨⟨⟨hs, hmax⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change (toModelBlock b).height = (toModelBlock b).slot - (toModelBlock b).slot / 4
      rw [hm]; rfl
    · change (toModelBlock b).prev =
        if (toModelBlock b).slot = 0 then none else some (prevSlot (toModelBlock b).slot)
      rw [hm]
      simp only [wBlk, prevSlot]
    · change (toModelBlock b).id = (toModelBlock b).slot
      rw [hm]; rfl
    · change (toModelBlock b).contentsHash = 0
      rw [hm]; rfl
    · change (toModelBlock b).keyIndex = (toModelBlock b).slot / 4
      rw [hm]; rfl

def witBlockId (_ : Unit) (slot height : U64) (prev parent_sig : Option Hash)
    (ch : Hash) (ki : U64) : Result Hash :=
  if h1 : 1 ≤ slot.val then
    let pSlot : U64 := ⟨prevSlot slot.val, by have := prevSlot_lt h1; scalar_tac⟩
    if (slot.val % 4 != 3) &&
       (height.val == slot.val - slot.val / 4) &&
       optHashEqb prev (some (hashOfU64 pSlot)) &&
       optHashEqb parent_sig (some (sigOfU64 pSlot)) &&
       hashEqb ch (hashOfU64 0#u64) &&
       (ki.val == slot.val / 4)
    then ok (hashOfU64 slot)
    else ok ⟨slot, 1#u64, 0#u64, 0#u64⟩
  else ok ⟨slot, 1#u64, 0#u64, 0#u64⟩

def witCrypto : Crypto Unit where
  verify := fun _ _ b s => ok (honestBlockBool b && hashEqb s (sigOfU64 b.slot))
  key_for := fun _ _ _ => ok (hashOfU64 0#u64)
  sign := fun _ _ b => ok (sigOfU64 b.slot)
  cert_verify := fun _ _ => ok false
  cert_claim := fun _ _ => fail .panic

def witCryptoD : CryptoD Unit where
  CryptoInst := witCrypto
  block_id := witBlockId
  cert_tip_sig := fun _ _ => fail .panic
  cert_state := fun _ _ => fail .panic
  cert_floors_state := fun _ _ => fail .panic
  cert_gen := fun _ _ => fail .panic

def witSigOps : MoltPetit.Model.SigOps Hash Unit Unit where
  sign := fun _ B => sigOfU64 ⟨min B.slot U64.max, by scalar_tac⟩
  verify := fun _ B s =>
    honestModelBlockBool B && (s.a.val == B.slot && s.b == 1#u64 && s.c == 0#u64 && s.d == 0#u64)

def witRegistry : MoltPetit.Model.KeyRegistry Unit := fun _ _ => ()

lemma wit_hSig :
    ∀ (n' : U64) (b : Block) (s : Hash),
      0 < n'.val →
      ∃ i key, producer_for_slot n' b.slot = ok i ∧
        witCryptoD.CryptoInst.key_for () i b.key_index = ok key ∧
        witCryptoD.CryptoInst.verify () key b s =
          ok (witSigOps.verify
            (witRegistry (MoltPetit.Model.producerForSlot n'.val b.slot.val) b.key_index.val)
            (toModelBlock b) s) := by
  intro n' b s hn'
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := n') hn'
  refine ⟨i, hashOfU64 0#u64, by simpa [molt_petit.producer_for_slot] using hi, rfl, ?_⟩
  dsimp [witCryptoD, witCrypto, witSigOps]
  rw [honestModelBlockBool_toModelBlock]
  have hsEq : hashEqb s (sigOfU64 b.slot) =
      (s.a.val == (toModelBlock b).slot && s.b == 1#u64 && s.c == 0#u64 && s.d == 0#u64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hashEqb, sigOfU64, Bool.and_eq_true, beq_iff_eq, toModelBlock]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      exact ⟨⟨⟨by rw [ha], hb⟩, hc⟩, hd⟩
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      exact ⟨⟨⟨UScalar.eq_of_val_eq ha, hb⟩, hc⟩, hd⟩
  rw [hsEq]

lemma sigOn_wBlkU64 (s : U64) (hs : s.val = 0 ∨ s.val % 4 ≠ 3) :
    SigOn witCryptoD.CryptoInst () 4#u64 (wBlkU64 s) (sigOfU64 s) := by
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := (wBlkU64 s).slot) (y := 4#u64) (by decide)
  refine ⟨i, hashOfU64 0#u64, by simpa [molt_petit.producer_for_slot] using hi, rfl, ?_⟩
  dsimp [witCryptoD, witCrypto]
  have h1 : honestBlockBool (wBlkU64 s) = true := honestBlockBool_iff.mpr ⟨hs, rfl⟩
  have h2 : hashEqb (sigOfU64 s) (sigOfU64 (wBlkU64 s).slot) = true := hashEqb_iff.mpr rfl
  rw [h1, h2]
  rfl

lemma witBlockId_wBlkU64 (s : U64) (hs : 1 ≤ s.val) (hGood : s.val % 4 ≠ 3) :
    let pSlot : U64 := ⟨prevSlot s.val, by have := prevSlot_lt hs; scalar_tac⟩
    witCryptoD.block_id () (wBlkU64 s).slot (wBlkU64 s).height (wBlkU64 s).prev
      (some (sigOfU64 pSlot)) (wBlkU64 s).contents_hash (wBlkU64 s).key_index =
      ok (wBlkU64 s).id := by
  intro pSlot
  dsimp [witCryptoD, witBlockId]
  have hs0 : s.val ≠ 0 := by omega
  have hprev : (wBlkU64 s).prev = some (hashOfU64 pSlot) := by
    dsimp only [wBlkU64]
    rw [dif_neg hs0]
  have hlt : prevSlot (wBlkU64 s).slot.val < (wBlkU64 s).slot.val := prevSlot_lt hs
  change (if h1 : 1 ≤ (wBlkU64 s).slot.val then _ else _) = _
  rw [dif_pos (show 1 ≤ (wBlkU64 s).slot.val from hs), hprev]
  have hc : (((wBlkU64 s).slot.val % 4 != 3) &&
      ((wBlkU64 s).height.val == (wBlkU64 s).slot.val - (wBlkU64 s).slot.val / 4) &&
      optHashEqb (some (hashOfU64 pSlot))
        (some (hashOfU64 ⟨prevSlot (wBlkU64 s).slot.val, by scalar_tac⟩)) &&
      optHashEqb (some (sigOfU64 pSlot))
        (some (sigOfU64 ⟨prevSlot (wBlkU64 s).slot.val, by scalar_tac⟩)) &&
      hashEqb (wBlkU64 s).contents_hash (hashOfU64 0#u64) &&
      ((wBlkU64 s).key_index.val == (wBlkU64 s).slot.val / 4)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, optHashEqb_iff, hashEqb_iff,
      wBlkU64]
    exact ⟨⟨⟨⟨⟨hGood, rfl⟩, rfl⟩, rfl⟩, trivial⟩, rfl⟩
  rw [if_pos hc]
  rfl

lemma formedFrom_wBlkU64 :
    ∀ k : Nat, ∀ (u : U64), u.val = k → (k = 0 ∨ k % 4 ≠ 3) →
      FormedFrom witCryptoD () 4#u64 witG (wBlkU64 u) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u huk hGood
    by_cases hk0 : k = 0
    · have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [huk, hk0]; rfl)
      rw [hu0]
      exact FormedFrom.genesis
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkMod : k % 4 ≠ 3 := hGood.resolve_left hk0
      have hu1 : 1 ≤ u.val := by rw [huk]; exact hk1
      have huMod : u.val % 4 ≠ 3 := by rw [huk]; exact hkMod
      have hpLt : prevSlot k < k := prevSlot_lt hk1
      let p : U64 := ⟨prevSlot u.val, by have := prevSlot_lt hu1; scalar_tac⟩
      have hpVal : p.val = prevSlot k := by change prevSlot u.val = prevSlot k; rw [huk]
      have hpGood : prevSlot k = 0 ∨ prevSlot k % 4 ≠ 3 := prevSlot_good hk1 hkMod
      have hFormP : FormedFrom witCryptoD () 4#u64 witG (wBlkU64 p) :=
        ih (prevSlot k) hpLt p hpVal hpGood
      have hSigP : SigOn witCryptoD.CryptoInst () 4#u64 (wBlkU64 p) (sigOfU64 p) :=
        sigOn_wBlkU64 p (by rw [hpVal]; exact hpGood)
      have hPrev : (wBlkU64 u).prev = some (wBlkU64 p).id := by
        dsimp only [wBlkU64]
        rw [dif_neg (by omega)]
      have hBid : witCryptoD.block_id () (wBlkU64 u).slot (wBlkU64 u).height (wBlkU64 u).prev
          (some (sigOfU64 p)) (wBlkU64 u).contents_hash (wBlkU64 u).key_index =
          ok (wBlkU64 u).id :=
        witBlockId_wBlkU64 u hu1 huMod
      exact FormedFrom.step hFormP hSigP hPrev hBid

/-! ## Unbounded `TimedSyncRun` (`witRun`) and `hAdmEq` -/

def witAdm (B : MoltPetit.Model.Block) : Prop :=
  ∃ s : Nat, 1 ≤ s ∧ s % 4 ≠ 3 ∧ B = wBlk s

def witRun : MoltPetit.Model.TimedSyncRun 4 (toModelMode 4 (fun _ => 0) .Plain) 2 :=
  mkWitnessRun (MoltPetit.Model.ModeSpec.plain 4) (MoltPetit.Model.ModeSpec.plain_ok 4) witAdm
    (fun s _ => wBad s) wBad (fun _ => Iff.rfl)
    (fun _ => rfl) (fun _ _ _ => trivial)
    (fun s hs hGood => ⟨s, hs, hGood, rfl⟩)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => Or.inr h)

lemma witRun_bad_iff (s : Nat) : witRun.bad s ↔ wBad s := by
  simp [MoltPetit.Model.TimedRunCore.bad, MoltPetit.Model.TimedRunCore.extra,
    witRun, mkWitnessRun, mkWitnessCore, wBad]

lemma witRun_budget :
    MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget 4) 4 witRun.bad := by
  intro u
  have hEq : MoltPetit.Model.badSlotsIn witRun.bad u 4 =
      MoltPetit.Model.badSlotsIn wBad u 4 := by
    ext s
    simp only [MoltPetit.Model.badSlotsIn, Finset.mem_filter, witRun_bad_iff]
  rw [hEq]
  exact wBad_budget u

lemma wit_adm_eq_dsigned (b : Block) (hb : toModelBlock b ≠ toModelBlock witG) :
    witRun.Adm (toModelBlock b) ↔ DSigned witCryptoD () 4#u64 witG (toModelBlock b) := by
  change witAdm (toModelBlock b) ↔ DSigned witCryptoD () 4#u64 witG (toModelBlock b)
  constructor
  · rintro ⟨s, hs1, hGood, hEq⟩
    have hsEq : s = b.slot.val := by
      have := congrArg MoltPetit.Model.Block.slot hEq
      simpa [toModelBlock, wBlk] using this.symm
    subst hsEq
    have hbEq : b = wBlkU64 b.slot := toModelBlock_inj (by rw [hEq, toModelBlock_wBlkU64])
    refine ⟨?_, ?_⟩
    · obtain ⟨i, key, hi, hkey, hver⟩ := sigOn_wBlkU64 b.slot (Or.inr hGood)
      rw [← hbEq] at hi hkey hver
      exact ⟨b, i, key, sigOfU64 b.slot, rfl, hi, hkey, hver⟩
    · refine ⟨b, rfl, ?_⟩
      rw [hbEq]
      exact formedFrom_wBlkU64 b.slot.val b.slot rfl (Or.inr hGood)
  · rintro ⟨⟨b', i, key, sig, hbEq, _, _, hVer⟩, _⟩
    have hb' : b' = b := toModelBlock_inj hbEq
    rcases hb' with rfl
    dsimp only [witCryptoD, witCrypto] at hVer
    injection hVer with hVer
    rw [Bool.and_eq_true] at hVer
    obtain ⟨hs, hbEq2⟩ := honestBlockBool_iff.mp hVer.1
    by_cases hb0 : b'.slot.val = 0
    · exfalso
      apply hb
      have hb0' : b'.slot = 0#u64 := UScalar.eq_of_val_eq hb0
      rw [hbEq2, hb0']
      rfl
    · have hGood : b'.slot.val % 4 ≠ 3 := by
        rcases hs with hs0 | hGood
        · exact absurd hs0 hb0
        · exact hGood
      refine ⟨b'.slot.val, Nat.one_le_iff_ne_zero.mpr hb0, hGood, ?_⟩
      have hMod := congrArg toModelBlock hbEq2
      rw [toModelBlock_wBlkU64] at hMod
      exact hMod

/-! ## Wire Chain Builders and Tampered Chain Rejection -/

def wireBlockOfU64 (s : U64) : WireBlock :=
  { slot := s
    height := ⟨s.val - s.val / 4, by scalar_tac⟩
    contents_hash := hashOfU64 0#u64
    key_index := ⟨s.val / 4, by scalar_tac⟩ }

def honSlots : Nat → List Nat
  | 0 => []
  | t + 1 => if (t + 1) % 4 = 3 then honSlots t else honSlots t ++ [t + 1]

def wcFromSlots : List Nat → WireSignedChain
  | [] => .WNil
  | s :: rest =>
    let u : U64 := ⟨min s U64.max, by scalar_tac⟩
    .WCons (wireBlockOfU64 u) (sigOfU64 u) (wcFromSlots rest)

def wcHon (t : Nat) : WireSignedChain := wcFromSlots (honSlots t)

def chainFromSlots : List Nat → Chain
  | [] => .Nil
  | s :: rest =>
    let u : U64 := ⟨min s U64.max, by scalar_tac⟩
    .Cons (wBlkU64 u) (chainFromSlots rest)

def wChainR (t : Nat) : Chain := chainFromSlots (0 :: honSlots t)

def witWb1Bad : WireBlock :=
  { slot := 1#u64
    height := 1#u64
    contents_hash := hashOfU64 1#u64
    key_index := 0#u64 }

def witWcBad : WireSignedChain := .WCons witWb1Bad witSig1 .WNil

def witB1Bad : Block :=
  { slot := 1#u64
    height := 1#u64
    prev := some witG.id
    id := ⟨1#u64, 1#u64, 0#u64, 0#u64⟩
    contents_hash := hashOfU64 1#u64
    key_index := 0#u64 }

def witBuiltBad : SignedChain := .SCons witG witSig0 (.SCons witB1Bad witSig1 .SNil)

def witWcHon1 : WireSignedChain := wcHon 1

def witBuiltHon1 : SignedChain := .SCons witG witSig0 (.SCons witB1 witSig1 .SNil)

lemma witBuild_bad_eq :
    build_full_signed_chain witCryptoD () witG witSig0 witWcBad = ok witBuiltBad := by
  rw [witWcBad, build_full_signed_chain, build_signed_chain_from]
  have hid : witCryptoD.block_id () witWb1Bad.slot witWb1Bad.height (some witG.id)
      (some witSig0) witWb1Bad.contents_hash witWb1Bad.key_index =
      ok ⟨1#u64, 1#u64, 0#u64, 0#u64⟩ := by
    dsimp [witCryptoD, witBlockId, witWb1Bad]
    simp [witG, witSig0, hashOfU64, optHashEqb, hashEqb]
  rw [hid, bind_tc_ok, build_signed_chain_from, bind_tc_ok, clone_block, bind_tc_ok]
  rfl

lemma sigsOk_witBuiltBad :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain witBuiltBad) = false := by
  have hBad : witSigOps.verify
      (witRegistry (MoltPetit.Model.producerForSlot 4 (toModelBlock witB1Bad).slot)
        (toModelBlock witB1Bad).keyIndex) (toModelBlock witB1Bad) witSig1 = false := by
    dsimp [witSigOps]
    rw [honestModelBlockBool_toModelBlock]
    have hb : honestBlockBool witB1Bad = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := (honestBlockBool_iff.mp h).2
      have hch := congrArg Block.contents_hash this
      simp [witB1Bad, wBlkU64, hashOfU64] at hch
    simp [hb]
  simp only [witBuiltBad, toModelSignedChain, MoltPetit.Model.sigsOk, MoltPetit.Model.sigOk,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff]
  right
  exact hBad

lemma witBuild_hon1_eq :
    build_full_signed_chain witCryptoD () witG witSig0 witWcHon1 = ok witBuiltHon1 := by
  rw [witWcHon1, wcHon, honSlots, honSlots]
  simp only [show (1 : Nat) % 4 ≠ 3 from by decide, ↓reduceIte, List.nil_append]
  rw [wcFromSlots.eq_def]
  have h1min : (⟨min 1 U64.max, by scalar_tac⟩ : U64) = 1#u64 :=
    UScalar.eq_of_val_eq (Nat.min_eq_left (by scalar_tac))
  simp only [h1min]
  rw [wcFromSlots.eq_def, build_full_signed_chain, build_signed_chain_from]
  have hid : witCryptoD.block_id () (wireBlockOfU64 1#u64).slot (wireBlockOfU64 1#u64).height
      (some witG.id) (some witSig0) (wireBlockOfU64 1#u64).contents_hash
      (wireBlockOfU64 1#u64).key_index = ok (hashOfU64 1#u64) := by
    dsimp only [witCryptoD, witBlockId, wireBlockOfU64]
    rw [dif_pos (by decide)]
    have hps : prevSlot (1#u64).val = 0 := rfl
    have hc : (((1#u64).val % 4 != 3) &&
        ((⟨(1#u64).val - (1#u64).val / 4, by scalar_tac⟩ : U64).val ==
          (1#u64).val - (1#u64).val / 4) &&
        optHashEqb (some witG.id)
          (some (hashOfU64 ⟨prevSlot (1#u64).val, by rw [hps]; scalar_tac⟩)) &&
        optHashEqb (some witSig0)
          (some (sigOfU64 ⟨prevSlot (1#u64).val, by rw [hps]; scalar_tac⟩)) &&
        hashEqb (hashOfU64 0#u64) (hashOfU64 0#u64) &&
        ((⟨(1#u64).val / 4, by scalar_tac⟩ : U64).val == (1#u64).val / 4)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, optHashEqb_iff, hashEqb_iff]
      refine ⟨⟨⟨⟨⟨by decide, rfl⟩, ?_⟩, ?_⟩, trivial⟩, rfl⟩
      · apply congrArg some; apply congrArg hashOfU64; apply UScalar.eq_of_val_eq; exact hps.symm
      · apply congrArg some; apply congrArg sigOfU64; apply UScalar.eq_of_val_eq; exact hps.symm
    rw [if_pos hc]
  rw [hid, bind_tc_ok, build_signed_chain_from, bind_tc_ok, clone_block, bind_tc_ok]
  rfl

lemma sigsOk_witBuiltHon1 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain witBuiltHon1) = true := by
  have h1 : witSigOps.verify
      (witRegistry (MoltPetit.Model.producerForSlot 4 (toModelBlock witG).slot)
        (toModelBlock witG).keyIndex) (toModelBlock witG) witSig0 = true := by
    dsimp [witSigOps]
    rw [honestModelBlockBool_toModelBlock]
    have hb : honestBlockBool witG = true := honestBlockBool_iff.mpr ⟨Or.inl rfl, rfl⟩
    rw [hb]
    simp [witG, witSig0, sigOfU64, wBlkU64, toModelBlock]
  have h2 : witSigOps.verify
      (witRegistry (MoltPetit.Model.producerForSlot 4 (toModelBlock witB1).slot)
        (toModelBlock witB1).keyIndex) (toModelBlock witB1) witSig1 = true := by
    dsimp [witSigOps]
    rw [honestModelBlockBool_toModelBlock]
    have hb : honestBlockBool witB1 = true :=
      honestBlockBool_iff.mpr ⟨Or.inr (by decide), rfl⟩
    rw [hb]
    simp [witB1, witSig1, sigOfU64, wBlkU64, toModelBlock]
  simp only [witBuiltHon1, toModelSignedChain, MoltPetit.Model.sigsOk, MoltPetit.Model.sigOk,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [h1, h2]
  rfl

/-! ## Generic `wcHon` Build, `sigsOk`, and `wChainR` Proofs -/

private def AdjPrev : List Nat → Prop
  | [] => True
  | [_] => True
  | p :: s :: rest => 1 ≤ s ∧ s % 4 ≠ 3 ∧ p = prevSlot s ∧ AdjPrev (s :: rest)

private lemma adjPrev_append_one {xs : List Nat} {last s : Nat}
    (hAdj : AdjPrev xs) (hLast : xs.getLast? = some last)
    (hs1 : 1 ≤ s) (hsGood : s % 4 ≠ 3) (hp : last = prevSlot s) :
    AdjPrev (xs ++ [s]) := by
  induction xs with
  | nil => simp at hLast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      exact ⟨hs1, hsGood, hp, trivial⟩
    | cons b tl =>
      simp only [List.getLast?_cons_cons] at hLast
      exact ⟨hAdj.1, hAdj.2.1, hAdj.2.2.1, ih hAdj.2.2.2 hLast⟩

private lemma honSlots_getLast (t : Nat) :
    (0 :: honSlots t).getLast? = some (if t % 4 = 3 then t - 1 else t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [honSlots]
    split_ifs with h3
    · have ht3 : t % 4 ≠ 3 := by omega
      simp only [if_neg ht3] at ih
      simpa [h3] using ih
    · rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp

private lemma adjPrev_honSlots (t : Nat) : AdjPrev (0 :: honSlots t) := by
  induction t with
  | zero => exact trivial
  | succ t ih =>
    simp only [honSlots]
    split_ifs with h3
    · exact ih
    · rw [← List.cons_append]
      refine adjPrev_append_one ih (honSlots_getLast t) (by omega) h3 ?_
      simp only [prevSlot]
      split_ifs <;> omega

private lemma mem_honSlots_le (t : Nat) : ∀ s ∈ honSlots t, 1 ≤ s ∧ s % 4 ≠ 3 ∧ s ≤ t := by
  induction t with
  | zero =>
    intro s hs
    simp [honSlots] at hs
  | succ t ih =>
    intro s hs
    simp only [honSlots] at hs
    split_ifs at hs with h3
    · obtain ⟨h1, h2, hle⟩ := ih s hs
      exact ⟨h1, h2, by omega⟩
    · simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · obtain ⟨h1, h2, hle⟩ := ih s hs
        exact ⟨h1, h2, by omega⟩
      · exact ⟨by omega, h3, le_rfl⟩

private lemma toModelChain_wChainR (t : Nat) (ht : t ≤ U64.max) :
    toModelChain (wChainR t) = wChain t := by
  have hGen : ∀ (xs : List Nat), (∀ s ∈ xs, s ≤ U64.max) →
      toModelChain (chainFromSlots xs) = xs.map wBlk := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx : x ≤ U64.max := hxs x (by simp)
      simp only [chainFromSlots, toModelChain, List.map_cons, ih (fun y hy => hxs y (by simp [hy]))]
      congr 1
      rw [toModelBlock_wBlkU64]
      congr 1
      exact Nat.min_eq_left hx
  unfold wChainR
  rw [hGen]
  · induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t ≤ U64.max := by omega
      have ih' := ih ht'
      simp only [honSlots, wChain]
      split_ifs with h3
      · exact ih'
      · rw [← List.cons_append, List.map_append, List.map_singleton, ih']
  · intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · omega
    · exact Nat.le_trans (mem_honSlots_le t s hs).2.2 ht

private lemma build_from_adjPrev :
    ∀ (p : U64) (slots : List Nat),
      AdjPrev (p.val :: slots) →
      (∀ s ∈ slots, s ≤ U64.max) →
      ∃ sc,
        build_signed_chain_from witCryptoD () (hashOfU64 p) (sigOfU64 p)
          (wcFromSlots slots) = ok sc ∧
        MoltPetit.Model.stripSigs (toModelSignedChain sc) = slots.map wBlk ∧
        (∀ sb ∈ toModelSignedChain sc,
          witSigOps.verify (witRegistry (MoltPetit.Model.producerForSlot 4 sb.block.slot)
            sb.block.keyIndex) sb.block sb.sig = true) := by
  intro p slots
  induction slots generalizing p with
  | nil =>
    intro _ _
    refine ⟨.SNil, by rw [wcFromSlots, build_signed_chain_from], rfl, ?_⟩
    intro sb hsb
    simp [toModelSignedChain] at hsb
  | cons s rest ih =>
    intro hAdj hsMax
    obtain ⟨hs1, hsGood, hpPrev, hAdjRest⟩ := hAdj
    have hsLe : s ≤ U64.max := hsMax s (by simp)
    let u : U64 := ⟨min s U64.max, by scalar_tac⟩
    have huVal : u.val = s := Nat.min_eq_left hsLe
    obtain ⟨scRest, hBuildRest, hStripRest, hSigsRest⟩ :=
      ih u (by simpa [huVal] using hAdjRest) (fun y hy => hsMax y (by simp [hy]))
    have hpSlot : (⟨prevSlot u.val,
        by have := prevSlot_lt (s := u.val) (by omega); scalar_tac⟩ : U64) = p := by
      apply UScalar.eq_of_val_eq
      change prevSlot u.val = p.val
      rw [huVal, hpPrev]
    have hBid : witCryptoD.block_id () (wireBlockOfU64 u).slot (wireBlockOfU64 u).height
        (some (hashOfU64 p)) (some (sigOfU64 p))
        (wireBlockOfU64 u).contents_hash (wireBlockOfU64 u).key_index =
        ok (hashOfU64 u) := by
      dsimp [witCryptoD, witBlockId, wireBlockOfU64]
      change (if h1 : 1 ≤ u.val then _ else _) = _
      rw [dif_pos (by omega)]
      have hc : ((u.val % 4 != 3) &&
          ((⟨u.val - u.val / 4, by scalar_tac⟩ : U64).val == u.val - u.val / 4) &&
          optHashEqb (some (hashOfU64 p))
            (some (hashOfU64 ⟨prevSlot u.val, by
              have := prevSlot_lt (s := u.val) (by omega); scalar_tac⟩)) &&
          optHashEqb (some (sigOfU64 p))
            (some (sigOfU64 ⟨prevSlot u.val, by
              have := prevSlot_lt (s := u.val) (by omega); scalar_tac⟩)) &&
          hashEqb (hashOfU64 0#u64) (hashOfU64 0#u64) &&
          ((⟨u.val / 4, by scalar_tac⟩ : U64).val == u.val / 4)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, optHashEqb_iff, hashEqb_iff,
          huVal]
        refine ⟨⟨⟨⟨⟨hsGood, rfl⟩, ?_⟩, ?_⟩, trivial⟩, rfl⟩
        · apply congrArg some; apply congrArg hashOfU64; apply UScalar.eq_of_val_eq
          change p.val = prevSlot s; rw [hpPrev]
        · apply congrArg some; apply congrArg sigOfU64; apply UScalar.eq_of_val_eq
          change p.val = prevSlot s; rw [hpPrev]
      rw [if_pos hc]
    have hBlockEq :
        ({ slot := (wireBlockOfU64 u).slot
           height := (wireBlockOfU64 u).height
           prev := some (hashOfU64 p)
           id := hashOfU64 u
           contents_hash := (wireBlockOfU64 u).contents_hash
           key_index := (wireBlockOfU64 u).key_index } : Block) = wBlkU64 u := by
      dsimp only [wireBlockOfU64, wBlkU64]
      rw [dif_neg (by omega)]
      congr 2
      exact congrArg hashOfU64 hpSlot.symm
    have hBuild :
        build_signed_chain_from witCryptoD () (hashOfU64 p) (sigOfU64 p)
          (wcFromSlots (s :: rest)) =
          ok (.SCons (wBlkU64 u) (sigOfU64 u) scRest) := by
      rw [wcFromSlots.eq_def, build_signed_chain_from]
      change (do
        let id ← witCryptoD.block_id () (wireBlockOfU64 u).slot (wireBlockOfU64 u).height
          (some (hashOfU64 p)) (some (sigOfU64 p)) (wireBlockOfU64 u).contents_hash
          (wireBlockOfU64 u).key_index
        let sc ← build_signed_chain_from witCryptoD () id (sigOfU64 u) (wcFromSlots rest)
        ok (SignedChain.SCons _ (sigOfU64 u) sc)) = _
      rw [hBid, bind_tc_ok, hBuildRest, bind_tc_ok, hBlockEq]
    refine ⟨SignedChain.SCons (wBlkU64 u) (sigOfU64 u) scRest, hBuild, ?_, ?_⟩
    · simp only [toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons, toModelBlock_wBlkU64,
        huVal]
      exact congrArg (wBlk s :: ·) hStripRest
    · intro sb hMem
      simp only [toModelSignedChain, List.mem_cons] at hMem
      rcases hMem with rfl | hMem
      · dsimp [witSigOps]
        rw [honestModelBlockBool_toModelBlock]
        have hb : honestBlockBool (wBlkU64 u) = true :=
          honestBlockBool_iff.mpr ⟨Or.inr (by dsimp only [wBlkU64]; rw [huVal]; exact hsGood), rfl⟩
        rw [hb]
        simp [wBlkU64, sigOfU64, toModelBlock]
      · exact hSigsRest sb hMem

private lemma sigsOk_of_all_verify {n : Nat} {sc : MoltPetit.Model.SignedChain Hash}
    (h : ∀ sb ∈ sc,
      witSigOps.verify (witRegistry (MoltPetit.Model.producerForSlot n sb.block.slot)
        sb.block.keyIndex) sb.block sb.sig = true) :
    MoltPetit.Model.sigsOk n witSigOps witRegistry sc = true := by
  induction sc with
  | nil => rfl
  | cons sb rest ih =>
    simp only [MoltPetit.Model.sigsOk, List.all_cons, Bool.and_eq_true]
    exact ⟨h sb List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private lemma wBlk0_cons_map_honSlots (t : Nat) :
    wBlk 0 :: (honSlots t).map wBlk = wChain t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [honSlots, wChain]
    split_ifs with h3
    · exact ih
    · rw [List.map_append, List.map_singleton, ← List.cons_append, ih]

private lemma build_wcHon (t : Nat) (ht : t ≤ U64.max) :
    ∃ sc,
      build_full_signed_chain witCryptoD () witG witSig0 (wcHon t) = ok sc ∧
      MoltPetit.Model.stripSigs (toModelSignedChain sc) = wChain t ∧
      MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain sc) = true := by
  have hSeq : AdjPrev ((0#u64).val :: honSlots t) := adjPrev_honSlots t
  have hMem : ∀ s ∈ honSlots t, s ≤ U64.max := fun s hs =>
    Nat.le_trans (mem_honSlots_le t s hs).2.2 ht
  obtain ⟨scTail, hBuildTail, hStripTail, hSigsTail⟩ :=
    build_from_adjPrev 0#u64 (honSlots t) hSeq hMem
  refine ⟨.SCons witG witSig0 scTail, ?_, ?_, ?_⟩
  · rw [wcHon, build_full_signed_chain]
    have hgId : witG.id = hashOfU64 0#u64 := rfl
    have hgSig : witSig0 = sigOfU64 0#u64 := rfl
    rw [hgId, hgSig, hBuildTail, bind_tc_ok, clone_block, bind_tc_ok]
  · simp only [toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons, toModelBlock_witG]
    rw [show List.map MoltPetit.Model.SignedBlock.block (toModelSignedChain scTail) =
      MoltPetit.Model.stripSigs (toModelSignedChain scTail) from rfl, hStripTail]
    exact wBlk0_cons_map_honSlots t
  · apply sigsOk_of_all_verify
    intro sb hMemSc
    simp only [toModelSignedChain, List.mem_cons] at hMemSc
    rcases hMemSc with rfl | hMemSc
    · dsimp [witSigOps]
      rw [honestModelBlockBool_toModelBlock]
      have hb : honestBlockBool witG = true := honestBlockBool_iff.mpr ⟨Or.inl rfl, rfl⟩
      rw [hb]
      simp [witG, witSig0, sigOfU64, wBlkU64, toModelBlock]
    · exact hSigsTail sb hMemSc

private lemma forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

private lemma select_wire_chain_list_to_fold
    {C : Type} (I : CryptoD C) (crypto : C) (n delta now : U64)
    (mode : SelectMode) (g : Block) (sG : Hash) :
    ∀ {wcs : List WireSignedChain} {scs : List SignedChain} (cur : Chain),
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc) wcs scs →
      select_wire_chain_list I n delta now mode g sG crypto cur (toWireChainList wcs) =
        selectSignedChainFold I.CryptoInst n delta now mode g crypto cur scs
  | [], [], cur, .nil => by
    rw [toWireChainList, select_wire_chain_list, selectSignedChainFold]
  | wc :: wcs, sc :: scs, cur, .cons hBuild hRest => by
    rw [toWireChainList, select_wire_chain_list, selectSignedChainFold]
    rw [select_wire_chain_eq I n delta now mode g sG crypto cur wc hBuild]
    cases hstep : select_signed_chain I.CryptoInst n delta now mode g crypto cur sc with
    | ok next =>
      simp only [bind_tc_ok]
      exact select_wire_chain_list_to_fold I crypto n delta now mode g sG next hRest
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]

private lemma wChain_chainNoOverflow {t : Nat} (ht : t + 1 + 4 ≤ U64.max) :
    ChainNoOverflow 4#u64 (wChain t) := by
  refine ⟨?_, ?_⟩
  · calc (wChain t).length
        = t + 1 - (t + 1) / 4 := wChain_length t
      _ ≤ t + 1 := Nat.sub_le _ _
      _ ≤ U64.max := by omega
  · intro B hB
    obtain ⟨j, hj, _, rfl⟩ := wChain_mem_iff.mp hB
    simp only [wBlk]
    have hSub : j - j / 4 ≤ j := Nat.sub_le j (j / 4)
    have hj1 : j + 1 + 4 ≤ U64.max := by omega
    have hj2 : j - j / 4 + 1 ≤ t + 1 + 4 := by omega
    exact ⟨hj1, Nat.le_trans hj2 ht⟩

private lemma wChain_rustSigned {t : Nat} (ht : t ≤ U64.max) :
    ∀ B ∈ wChain t, B = wBlk 0 ∨ RustSigned witCryptoD.CryptoInst () 4#u64 B := by
  intro B hB
  obtain ⟨j, hj, hjGood, rfl⟩ := wChain_mem_iff.mp hB
  by_cases hj0 : j = 0
  · left; rw [hj0]
  · right
    let ju : U64 := ⟨j, by scalar_tac⟩
    obtain ⟨i, key, hi, hkey, hver⟩ := sigOn_wBlkU64 ju (Or.inr hjGood)
    exact ⟨wBlkU64 ju, i, key, sigOfU64 ju, toModelBlock_wBlkU64 ju, hi, hkey, hver⟩

private lemma foldl_sel_wChain_keep_prefix (s : Nat) :
    ∀ m ≤ s,
      ((List.range (m + 1)).map wChain).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 (fun _ => 0) .Plain)
          (wBlk 0) (RustSigned witCryptoD.CryptoInst () 4#u64))
        (wChain s) = wChain s := by
  intro m hm
  induction m with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    dsimp only [MoltPetit.Model.sel]
    rw [if_neg]
    intro hc
    have hLen := wChain_length_mono (Nat.zero_le s)
    have hTip : MoltPetit.Model.tipSlotD (wChain 0) ≤ MoltPetit.Model.tipSlotD (wChain s) := by
      rw [wChain_tipSlot, wChain_tipSlot]
      split_ifs <;> omega
    rcases hc.2.2.2.2.2.2.2 with hGt | ⟨_, hTipGt⟩ <;> omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [MoltPetit.Model.sel]
    rw [if_neg]
    intro hc
    have hLen := wChain_length_mono (show m + 1 ≤ s by omega)
    have hTip : MoltPetit.Model.tipSlotD (wChain (m + 1)) ≤
        MoltPetit.Model.tipSlotD (wChain s) := by
      rw [wChain_tipSlot, wChain_tipSlot]
      split_ifs <;> omega
    rcases hc.2.2.2.2.2.2.2 with hGt | ⟨_, hTipGt⟩ <;> omega

private lemma foldl_sel_wChain_step (s : Nat) (hs : s + 1 ≤ U64.max) :
    ((List.range (s + 2)).map wChain).foldl
      (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 (fun _ => 0) .Plain)
        (wBlk 0) (RustSigned witCryptoD.CryptoInst () 4#u64))
      (wChain s) = wChain (s + 1) := by
  rw [List.range_succ, List.map_append, List.foldl_append, foldl_sel_wChain_keep_prefix s s le_rfl]
  simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
  by_cases h3 : (s + 1) % 4 = 3
  · have hEq : wChain (s + 1) = wChain s := by simp [wChain, h3]
    rw [hEq]
    dsimp only [MoltPetit.Model.sel]
    split_ifs <;> rfl
  · dsimp only [MoltPetit.Model.sel]
    rw [if_pos]
    have hTip : MoltPetit.Model.tipSlotD (wChain (s + 1)) = s + 1 := by
      rw [wChain_tipSlot, if_neg h3]
    refine ⟨wChain_valid (s + 1), rfl, wChain_head (s + 1), ?_,
      by omega, by omega, fun _ _ => by omega, Or.inl (wChain_length_lt (Nat.lt_succ_self s) h3)⟩
    intro B hB
    rcases wChain_rustSigned hs B hB with rfl | hSig
    · exact Or.inl rfl
    · exact Or.inr ⟨hSig, trivial⟩

/-! ## Execution Witness `witExec` (`H = 8`) -/

def witH : Nat := 8

def witRecvPreWire (_ : witRun.Owner) (_ : Nat) : List WireSignedChain := [witWcBad]

def witRecvPostWire (_ : witRun.Owner) (s : Nat) : List WireSignedChain :=
  witWcBad :: (List.range (s + 1)).map wcHon

def witExec :
    RustWireSignedTimedExecution (n := 4#u64) (delta := 2#u64) (mode := .Plain)
      (rosterGen := fun _ => 0) witCryptoD () witSigOps witRegistry
      witRun.toTimedRunCore witG witSig0 witH where
  hG := toModelBlock_witG.symm
  hAdmEq := wit_adm_eq_dsigned
  recvPreWire := witRecvPreWire
  recvPostWire := witRecvPostWire
  hRecvPre := fun _ _ _ _ => by
    refine ⟨[witBuiltBad], List.Forall₂.cons witBuild_bad_eq List.Forall₂.nil, ?_⟩
    change List.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))
        (List.filter (fun sc => MoltPetit.Model.sigsOk 4 witSigOps witRegistry
          (toModelSignedChain sc)) [witBuiltBad]) = []
    simp [sigsOk_witBuiltBad]
  hRecvPost := fun _ s _ hs => by
    have hs8 : s ≤ 8 := hs
    have hBuilt : ∃ built,
        List.Forall₂ (fun wc sc => build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
          ((List.range (s + 1)).map wcHon) built ∧
        (built.filter (fun sc => MoltPetit.Model.sigsOk 4 witSigOps witRegistry
          (toModelSignedChain sc))).map
          (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) =
          (List.range (s + 1)).map wChain := by
      have hGen : ∀ m, m ≤ s + 1 → ∃ built,
          List.Forall₂ (fun wc sc => build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
            ((List.range m).map wcHon) built ∧
          (built.filter (fun sc => MoltPetit.Model.sigsOk 4 witSigOps witRegistry
            (toModelSignedChain sc))).map
            (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) =
            (List.range m).map wChain := by
        intro m hm
        induction m with
        | zero => exact ⟨[], List.Forall₂.nil, rfl⟩
        | succ m ih =>
          obtain ⟨bRest, hF, hM⟩ := ih (by omega)
          obtain ⟨scM, hBM, hSM, hSigsM⟩ := build_wcHon m (by scalar_tac)
          refine ⟨bRest ++ [scM], ?_, ?_⟩
          · rw [List.range_succ, List.map_append, List.map_singleton]
            exact forall₂_append hF (List.Forall₂.cons hBM List.Forall₂.nil)
          · rw [List.filter_append, List.map_append, hM, List.range_succ, List.map_append,
              List.map_singleton]
            congr 1
            simp only [List.filter_cons, hSigsM, ↓reduceIte, List.filter_nil, List.map_cons,
              List.map_nil, hSM]
      exact hGen (s + 1) le_rfl
    obtain ⟨built, hF, hM⟩ := hBuilt
    refine ⟨witBuiltBad :: built, List.Forall₂.cons witBuild_bad_eq hF, ?_⟩
    have h4 : (4#u64).val = 4 := rfl
    simp only [h4, List.filter_cons, sigsOk_witBuiltBad, Bool.false_eq_true,
      ↓reduceIte, hM]
    rfl
  hPreOv := fun _ _ _ _ wc hwc sc hBuild hSigs => by
    simp only [witRecvPreWire, List.mem_singleton] at hwc
    subst hwc
    rw [witBuild_bad_eq] at hBuild
    injection hBuild with hEq
    subst hEq
    rw [show (4#u64).val = 4 from rfl, sigsOk_witBuiltBad] at hSigs
    cases hSigs
  hPostOv := fun _ s _ hs wc hwc sc hBuild hSigs => by
    have hs8 : s ≤ 8 := hs
    simp only [witRecvPostWire, List.mem_cons, List.mem_map, List.mem_range] at hwc
    rcases hwc with rfl | ⟨j, hj, rfl⟩
    · rw [witBuild_bad_eq] at hBuild
      injection hBuild with hEq
      subst hEq
      rw [show (4#u64).val = 4 from rfl, sigsOk_witBuiltBad] at hSigs
      cases hSigs
    · obtain ⟨scJ, hBJ, hSJ, _⟩ := build_wcHon j (by scalar_tac)
      rw [hBJ] at hBuild
      injection hBuild with hEq
      subst hEq
      rw [hSJ]
      exact wChain_chainNoOverflow (by scalar_tac)
  hPreFilter := fun _ _ _ _ _ _ _ _ _ _ _ => by
    dsimp [toModelMode, MoltPetit.Model.ModeSpec.plain]; exact Or.inr trivial
  hPostFilter := fun _ _ _ _ _ _ _ _ _ _ _ => by
    dsimp [toModelMode, MoltPetit.Model.ModeSpec.plain]; exact Or.inr trivial
  rustPre := fun _ s => wChainR (s - 1)
  rustPost := fun _ s => wChainR s
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 _ _ => by
    simp only [witRecvPreWire, toWireChainList, select_wire_chain_list]
    rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 su64 .Plain witG witSig0 ()
      (wChainR s) witWcBad witBuild_bad_eq]
    rw [select_signed_chain]
    have hStrip : strip_sigs witBuiltBad = ok (.Cons witG (.Cons witB1Bad .Nil)) := by
      simp [witBuiltBad, strip_sigs]
    have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
      (n := 4#u64) (by decide) witBuiltBad
    have h4 : (4#u64).val = 4 := rfl
    simp only [h4, sigsOk_witBuiltBad] at hSigs
    rw [hStrip, bind_tc_ok, hSigs, bind_tc_ok]
    rfl
  hStepPost := fun _ s sp1 hs hsp1 => by
    have hs8 : s + 1 ≤ 8 := hs
    simp only [witRecvPostWire, toWireChainList, select_wire_chain_list, Nat.add_sub_cancel]
    rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 sp1 .Plain witG witSig0 ()
      (wChainR s) witWcBad witBuild_bad_eq]
    have hStrip : strip_sigs witBuiltBad = ok (.Cons witG (.Cons witB1Bad .Nil)) := by
      simp [witBuiltBad, strip_sigs]
    have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
      (n := 4#u64) (by decide) witBuiltBad
    have h4 : (4#u64).val = 4 := rfl
    simp only [h4, sigsOk_witBuiltBad] at hSigs
    have hRej : select_signed_chain witCryptoD.CryptoInst 4#u64 2#u64 sp1 .Plain witG ()
        (wChainR s) witBuiltBad = ok (wChainR s) := by
      rw [select_signed_chain, hStrip, bind_tc_ok, hSigs, bind_tc_ok]; rfl
    rw [hRej, bind_tc_ok]
    have hSpec : ∀ m, m ≤ s + 2 → ∃ scs,
        List.Forall₂ (fun wc sc => build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
          ((List.range m).map wcHon) scs ∧
        (∀ sc ∈ scs, MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry
          (toModelSignedChain sc) = true) ∧
        (∀ sc ∈ scs, ChainNoOverflow 4#u64 (MoltPetit.Model.stripSigs (toModelSignedChain sc))) ∧
        scs.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) =
          (List.range m).map wChain := by
      intro m hm
      induction m with
      | zero => exact ⟨[], List.Forall₂.nil, by simp, by simp, rfl⟩
      | succ m ih =>
        obtain ⟨scs, hF, hSigs, hOv, hMap⟩ := ih (by omega)
        obtain ⟨scM, hBM, hSM, hSigsM⟩ := build_wcHon m (by scalar_tac)
        refine ⟨scs ++ [scM], ?_, ?_, ?_, ?_⟩
        · rw [List.range_succ, List.map_append, List.map_singleton]
          exact forall₂_append hF (List.Forall₂.cons hBM List.Forall₂.nil)
        · intro sc hsc
          simp only [List.mem_append, List.mem_singleton] at hsc
          rcases hsc with hsc | rfl
          · exact hSigs sc hsc
          · rw [show (4#u64).val = 4 from rfl]; exact hSigsM
        · intro sc hsc
          simp only [List.mem_append, List.mem_singleton] at hsc
          rcases hsc with hsc | rfl
          · exact hOv sc hsc
          · rw [hSM]
            exact wChain_chainNoOverflow (by scalar_tac)
        · simp only [List.map_append, List.map_singleton, hMap, List.range_succ, hSM]
    obtain ⟨scs, hF, hSigsAll, hOvAll, hMap⟩ := hSpec (s + 2) le_rfl
    rw [select_wire_chain_list_to_fold witCryptoD () 4#u64 2#u64 sp1 .Plain witG witSig0
      (wChainR s) hF]
    have hCurLen : (toModelChain (wChainR s)).length ≤ U64.max := by
      rw [toModelChain_wChainR s (by scalar_tac), wChain_length]
      scalar_tac
    obtain ⟨res, hRes, hResM⟩ := selectSignedChainFold_equiv witCryptoD.CryptoInst () witSigOps
      witRegistry wit_hSig (n := 4#u64) (delta := 2#u64) (now := sp1) (by decide) (by scalar_tac)
      (mode := .Plain) (rosterGen := fun _ => 0) (fun _ h => nomatch h)
      (g := witG) scs (wChainR s) hSigsAll (fun _ _ _ _ => Or.inr trivial) hOvAll hCurLen
    have hResModel : toModelChain res = toModelChain (wChainR (s + 1)) := by
      rw [hResM, hMap, toModelChain_wChainR s (by scalar_tac),
        toModelChain_wChainR (s + 1) (by scalar_tac),
        toModelBlock_witG, show (4#u64).val = 4 from rfl,
        show (2#u64).val = 2 from rfl, hsp1]
      exact foldl_sel_wChain_step s (by scalar_tac)
    rw [hRes, toModelChain_inj hResModel]

end WireTimed

/-! ## Public Witness Theorems -/

open WireTimed

/-- **(a) Accepted wire chain**: at slot `1 ≤ witH`, `witWcHon1 ∈ witExec.recvPostWire 0 1`
builds to `witBuiltHon1`, passes `sigs_ok`, and `select_wire_chain` switches the node's chain
from `wChainR 0` (`[witG]`) to `wChainR 1` (`[witG, witB1]`). -/
theorem wire_timed_accepted_changes_chain :
    1 ≤ witH ∧
    witWcHon1 ∈ witExec.recvPostWire (0 : Fin 3) 1 ∧
    build_full_signed_chain witCryptoD () witG witSig0 witWcHon1 = ok witBuiltHon1 ∧
    sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltHon1 = ok true ∧
    select_wire_chain witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
      (wChainR 0) witWcHon1 = ok (wChainR 1) ∧
    wChainR 1 ≠ wChainR 0 := by
  have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
    (n := 4#u64) (by decide) witBuiltHon1
  have h4 : (4#u64).val = 4 := rfl
  simp only [h4, sigsOk_witBuiltHon1] at hSigs
  have hMem : witWcHon1 ∈ witExec.recvPostWire (0 : Fin 3) 1 := by
    simp only [witExec, witRecvPostWire, List.mem_cons]
    right
    exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by decide), rfl⟩
  refine ⟨by decide, hMem, witBuild_hon1_eq, hSigs, ?_, by intro h; cases h⟩
  rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
    (wChainR 0) witWcHon1 witBuild_hon1_eq]
  have hHonSigs4 : MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry
      (toModelSignedChain witBuiltHon1) = true := by
    rw [h4]; exact sigsOk_witBuiltHon1
  have hStrip : MoltPetit.Model.stripSigs (toModelSignedChain witBuiltHon1) = wChain 1 := by
    simp only [witBuiltHon1, toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons,
      List.map_nil, toModelBlock_witG, witB1, toModelBlock_wBlkU64]
    rfl
  obtain ⟨res, hSel, hResM⟩ := select_signed_chain_equiv witCryptoD.CryptoInst () witSigOps
    witRegistry wit_hSig (n := 4#u64) (delta := 2#u64) (now := 1#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := fun _ => 0) (fun _ h => nomatch h)
    (g := witG) (cur := wChainR 0) (cand := witBuiltHon1)
    hHonSigs4 (fun _ _ => Or.inr trivial)
    (by
      rw [toModelChain_wChainR 0 (by scalar_tac)]
      simp only [wChain, List.length_singleton]
      scalar_tac)
    (by rw [hStrip]; exact wChain_chainNoOverflow (by scalar_tac))
  have hResEq : toModelChain res = toModelChain (wChainR 1) := by
    rw [hResM, toModelChain_wChainR 0 (by scalar_tac), toModelChain_wChainR 1 (by scalar_tac),
      toModelBlock_witG, h4, show (2#u64).val = 2 from rfl,
      show (1#u64).val = 1 from rfl, hStrip]
    dsimp only [MoltPetit.Model.sel]
    rw [if_pos]
    refine ⟨wChain_valid 1, rfl, wChain_head 1, ?_, by simp [wChain_tipSlot],
      by simp [wChain_tipSlot], fun _ _ => by omega,
      Or.inl (wChain_length_lt Nat.zero_lt_one (by decide))⟩
    intro B hB
    rcases wChain_rustSigned (by scalar_tac) B hB with rfl | hSig
    · exact Or.inl rfl
    · exact Or.inr ⟨hSig, trivial⟩
  rw [hSel, toModelChain_inj hResEq]

/-- **(b) Rejected wire chain**: `witSig1` is a valid signature of `witB1`, while
`witWcBad` pairs `witSig1` with the tampered wire block `witWb1Bad` (`witB1Bad ≠ witB1`)
and is present in `witExec.recvPreWire 0 1` (processed at `now = 0`) and in
`witExec.recvPostWire 0 1` (processed at `now = 1`), both at slot `1 ≤ witH`.
After `build_full_signed_chain`, `sigs_ok` returns `ok false` and `select_wire_chain` rejects
`witWcBad`, keeping `wChainR 0` when evaluated at `now = 1`. -/
theorem wire_timed_rejected_bad_sig :
    1 ≤ witH ∧
    SigOn witCryptoD.CryptoInst () 4#u64 witB1 witSig1 ∧
    witB1Bad ≠ witB1 ∧
    witWcBad ∈ witExec.recvPreWire (0 : Fin 3) 1 ∧
    witWcBad ∈ witExec.recvPostWire (0 : Fin 3) 1 ∧
    build_full_signed_chain witCryptoD () witG witSig0 witWcBad = ok witBuiltBad ∧
    sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltBad = ok false ∧
    select_wire_chain witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
      (wChainR 0) witWcBad = ok (wChainR 0) := by
  have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
    (n := 4#u64) (by decide) witBuiltBad
  have h4 : (4#u64).val = 4 := rfl
  simp only [h4, sigsOk_witBuiltBad] at hSigs
  have hNe : witB1Bad ≠ witB1 := by
    intro h
    have hch := congrArg Block.contents_hash h
    simp [witB1Bad, witB1, wBlkU64, hashOfU64] at hch
  refine ⟨by decide, sigOn_wBlkU64 1#u64 (Or.inr (by decide)), hNe,
    by simp [witExec, witRecvPreWire],
    by simp only [witExec, witRecvPostWire]; exact List.Mem.head _,
    witBuild_bad_eq, hSigs, ?_⟩
  rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
    (wChainR 0) witWcBad witBuild_bad_eq]
  rw [select_signed_chain]
  have hStrip : strip_sigs witBuiltBad = ok (.Cons witG (.Cons witB1Bad .Nil)) := by
    simp [witBuiltBad, strip_sigs]
  rw [hStrip, bind_tc_ok, hSigs, bind_tc_ok]
  rfl

/-- Every received wire list in `witExec` is non-empty. -/
theorem wire_timed_recv_nonempty (p : witRun.Owner) (s : Nat) :
    witExec.recvPreWire p s ≠ [] ∧ witExec.recvPostWire p s ≠ [] := by
  change witRecvPreWire p s ≠ [] ∧ witRecvPostWire p s ≠ []
  simp [witRecvPreWire, witRecvPostWire]

/-- Concrete unbounded `TimedSyncRun` + horizon-`8` `RustWireSignedTimedExecution` joint
witness applying `rust_select_wire_chain_timed_liveness` itself with every premise discharged
and non-trivial growth at honest slot `8` (`1 + honestSlotsIn witRun.bad 1 8 = 7 > 1`). -/
theorem rust_select_wire_chain_timed_liveness_witness :
    (1 ≤ 8 ∧ ¬ witRun.bad 8 ∧ 1 + MoltPetit.Model.honestSlotsIn witRun.bad 1 8 = 7) ∧
    (∃ (p : witRun.Owner) (b : MoltPetit.Model.Block),
      witRun.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val 8) = some p ∧ witRun.inNet p 8 ∧
      witRun.produced p 8 = some b ∧
      MoltPetit.Model.validChain (4#u64).val (toModelChain (witExec.rustPre p 8) ++ [b]) = true ∧
      (toModelMode (4#u64).val (fun _ => 0) .Plain).chainCheck
        (toModelChain (witExec.rustPre p 8) ++ [b]) = true) ∧
    ∀ v : witRun.Owner,
      MoltPetit.Model.validChain (4#u64).val (toModelChain (witExec.rustPost v 8)) = true ∧
      (toModelMode (4#u64).val (fun _ => 0) .Plain).chainCheck
        (toModelChain (witExec.rustPost v 8)) = true ∧
      (toModelChain (witExec.rustPost v 8)).length ≥
        1 + MoltPetit.Model.honestSlotsIn witRun.bad 1 8 := by
  have hLiveness := rust_select_wire_chain_timed_liveness
    witCryptoD () witSigOps witRegistry wit_hSig
    (n := 4#u64) (delta := 2#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := fun _ => 0) (fun _ h => nomatch h)
    witRun (g := witG) (sG := witSig0) (H := witH) (by dsimp only [witH]; scalar_tac)
    witExec (by
      rw [show (4#u64).val = 4 from rfl, show (2#u64).val = 2 from rfl, MoltPetit.Model.c_max]
      decide)
    witRun_budget 8 (by decide)
  have hNotBad : ¬ witRun.bad 8 := by
    rw [witRun_bad_iff]; simp [wBad]
  have hGrowth : 1 + MoltPetit.Model.honestSlotsIn witRun.bad 1 8 = 7 := by
    classical
    have hFilt : (Finset.Ico 1 (1 + 8)).filter (fun s => ¬ witRun.bad s) =
        ({1, 2, 4, 5, 6, 8} : Finset Nat) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
        witRun_bad_iff, wBad]
      omega
    simp only [MoltPetit.Model.honestSlotsIn]
    rw [hFilt]
    decide
  refine ⟨⟨by decide, hNotBad, hGrowth⟩, hLiveness.1 (by decide) hNotBad, ?_⟩
  intro v
  have hv := hLiveness.2 v
  exact ⟨hv.1, hv.2.1, hv.2.2 (fun _ => trivial)⟩

end Rust
