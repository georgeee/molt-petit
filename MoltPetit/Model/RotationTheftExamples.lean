import MoltPetit.Model.SchedExposure
import MoltPetit.Model.KeyStealingLockstepTheft
import MoltPetit.Model.KeyStealingLockstepTheftWitness

/-!
# Concrete Two-Version Key-Theft Examples for Rotation Modes 2 and 3

Two fully checked certified-chain examples (`n = 4`, `f = maxByzantine 4 = 1`, `q = quorum 4 = 3`)
showing that the certified finality theorems for rotation mode 2
(`MoltPetit.Model.sched_exposure_certified_finality`, aliased by
`MoltPaper.sched_exposure_certified_finality`) and rotation mode 3
(`MoltPetit.Model.lockstep_theft_certified_finality`, aliased by
`MoltPaper.lockstep_theft_certified_finality`) genuinely apply when **two different validators**
lose keys of **two different versions** (version 0 and version 1) alongside a **timed rental**,
the stolen keys themselves drive deep forks (depth 2 in mode 2; depth 4 across a rotation in
mode 3), and the total number of validators with some stolen key across all versions is
`2 > maxByzantine 4 = 1`.
-/

namespace MoltPetit.Model

/-! ## Shared Helpers -/

private theorem card_ico_mod_four_le_one (v p : Nat) :
    ((Finset.Ico v (v + 4)).filter fun s => s % 4 = p).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rcases Finset.mem_filter.mp ha with ⟨haI, haP⟩
  rcases Finset.mem_filter.mp hb with ⟨hbI, hbP⟩
  rcases Finset.mem_Ico.mp haI with ⟨haLo, haHi⟩
  rcases Finset.mem_Ico.mp hbI with ⟨hbLo, hbHi⟩
  omega

private theorem signedDeclared_of_tOps (B : Block) : SignedDeclared 4 tOps tReg B :=
  ⟨1, by simp [tOps, tReg, producerForSlot]⟩

/-! ## Mode 2 Example (`sched_exposure_certified_finality`, Depth-2 Fork) -/

section Mode2TwoVersionTheft

/-- Mode 2 schedule: version 0 for slots `0..3`, rotating to version 1 from slot `4` onward. -/
def mSched (s : Nat) : Nat := if s < 4 then 0 else 1

/-- Mode 2 rental: validator 2 is controlled (rented) by the adversary at real slot `r = 6`. -/
def mControlled (v r : Nat) : Prop := v = 2 ∧ r = 6

/-- Mode 2 key thefts: validator 1's version-0 key is stolen (eternally, from `r = 0`), and
validator 3's version-1 key is stolen from real slot `r = 14` onward. -/
def mStolen (v j r : Nat) : Prop := (v = 1 ∧ j = 0) ∨ (v = 3 ∧ j = 1 ∧ 14 ≤ r)

/-- Unfiltered exposure (ignoring the schedule version floor `schedule s ≤ j`): every stolen
version counts for every slot of that validator. -/
def mUnfilteredExposed : Exposure :=
  fun s r => mControlled (producerForSlot 4 s) r ∨ ∃ j, mStolen (producerForSlot 4 s) j r

/-- Trunk block at slot `k` (height `k`, version `mSched k`). -/
def mBlk (k : Nat) : Block :=
  { slot := k
    height := k
    prev := if k = 0 then none else some (k - 1)
    id := k
    contentsHash := 0
    keyIndex := mSched k }

/-- Genesis block at slot 0, height 0, key version 0. -/
def mG : Block := mBlk 0

/-- Conflicting slot-6 block signed by rented validator 2 at real time `r = 6` alongside `mBlk 6`
(an equivocation impossible for an honest signer). -/
def mB6Alt : Block :=
  { slot := 6, height := 6, prev := some 5, id := 106, contentsHash := 1, keyIndex := 1 }

/-- Fork block at slot 15, height 14 (skipping slot 14, building on `mBlk 13`), signed at real time
`r = 14` by the thief using validator 3's stolen version-1 key (early for `σ = 0`). -/
def mB15Fork : Block :=
  { slot := 15, height := 14, prev := some 13, id := 115, contentsHash := 1, keyIndex := 1 }

/-- Honest block at slot 16, height 15, signed by unexposed validator 0 at real time `r = 16`,
extending the thief's fork `mB15Fork`. -/
def mB16Fork : Block :=
  { slot := 16, height := 15, prev := some 115, id := 116, contentsHash := 0, keyIndex := 1 }

/-- Timed signing log for the mode-2 example.
* `r = 0`: thief uses stolen `(1, 0)` to sign `mBlk 1` (slot 1, early for `σ = 0`).
* `r = 1`: empty (validator 1 never signs `mBlk 1` honestly).
* `r = 2..5`: honest blocks `mBlk 2..5` (rotation `0 → 1` takes effect at slot 4).
* `r = 6`: rented validator 2 signs both `mBlk 6` and conflicting `mB6Alt`.
* `r = 7..13`: honest blocks `mBlk 7..13`.
* `r = 14`: honest `mBlk 14`, plus thief using stolen `(3, 1)` to sign `mB15Fork` (slot 15,
  parent `mBlk 13`, early for `σ = 0`).
* `r = 15`: `mBlk 15` (slot 15, parent `mBlk 14`, signed while `(3, 1)` is stolen).
* `r = 16`: honest validator 0 signs `mB16Fork` (slot 16, parent `mB15Fork`). -/
def mLog : TimedLog := fun r =>
  if r = 0 then {mBlk 1}
  else if r = 1 then ∅
  else if r = 6 then {mBlk 6, mB6Alt}
  else if r = 14 then {mBlk 14, mB15Fork}
  else if r = 16 then {mB16Fork}
  else if 2 ≤ r ∧ r ≤ 15 then {mBlk r}
  else ∅

def mPref1 : Chain := (List.range 13).map mBlk
def mSuf1 : Chain := [mBlk 13, mBlk 14, mBlk 15]
def mChain1 : Chain := mPref1 ++ mSuf1

def mClaim1 : CertClaim :=
  { tipId := 12, tipSlot := 12, tipHeight := 12
    tail := [mBlk 10, mBlk 11, mBlk 12] }

def mPref2 : Chain := (List.range 14).map mBlk
def mSuf2 : Chain := [mB15Fork, mB16Fork]
def mChain2 : Chain := mPref2 ++ mSuf2

def mClaim2 : CertClaim :=
  { tipId := 13, tipSlot := 13, tipHeight := 13
    tail := [mBlk 11, mBlk 12, mBlk 13] }

private def mAllBlocks : List Block :=
  (List.range 16).map mBlk ++ [mB6Alt, mB15Fork, mB16Fork]

private theorem mLog_mem_iff {r : Nat} {B : Block} :
    B ∈ mLog r ↔
      (r = 0 ∧ B = mBlk 1) ∨
      (r = 6 ∧ (B = mBlk 6 ∨ B = mB6Alt)) ∨
      (r = 14 ∧ (B = mBlk 14 ∨ B = mB15Fork)) ∨
      (r = 16 ∧ B = mB16Fork) ∨
      (2 ≤ r ∧ r ≤ 15 ∧ r ≠ 6 ∧ r ≠ 14 ∧ B = mBlk r) := by
  unfold mLog
  split_ifs with h0 h1 h6 h14 h16 h215
  · subst h0; simp
  · subst h1; simp
  · subst h6; simp
  · subst h14; simp
  · subst h16; simp
  · simp [h215.1, h215.2, h6, h14, show r ≠ 0 by omega, show r ≠ 16 by omega]
  · constructor
    · intro hB; simp at hB
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h2, h15, _, _, _⟩)
      · exact absurd rfl h0
      · exact absurd rfl h6
      · exact absurd rfl h14
      · exact absurd rfl h16
      · exact absurd ⟨h2, h15⟩ h215

private theorem mBlk_mem_all {k : Nat} (hk : k ≤ 15) : mBlk k ∈ mAllBlocks :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)

private theorem mSignedEver_mem {C : Block} (hC : SignedEver mLog mG C) : C ∈ mAllBlocks := by
  rcases hC with rfl | ⟨r, hr⟩
  · exact mBlk_mem_all (by omega)
  · rcases mLog_mem_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨_, h15, _, _, rfl⟩
    · exact mBlk_mem_all (by omega)
    · exact mBlk_mem_all (by omega)
    · decide
    · exact mBlk_mem_all (by omega)
    · decide
    · decide
    · exact mBlk_mem_all h15

private theorem mAllBlocks_id_inj :
    ∀ B ∈ mAllBlocks, ∀ B' ∈ mAllBlocks, B.id = B'.id → B = B' := by
  decide

private theorem mBlk_avail {k : Nat} (hk : k ≤ 15) : AvailableAt mLog mG (mBlk k) k := by
  by_cases h0 : k = 0
  · subst h0; exact Or.inl rfl
  · by_cases h1 : k = 1
    · subst h1; exact Or.inr ⟨0, by omega, mLog_mem_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · by_cases h6 : k = 6
      · subst h6; exact Or.inr ⟨6, by omega, mLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
      · by_cases h14 : k = 14
        · subst h14
          exact Or.inr ⟨14, by omega,
            mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
        · exact Or.inr ⟨k, by omega, mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by omega, hk, h6, h14, rfl⟩))))⟩

private theorem mUnexposed_eq {r : Nat} {B : Block}
    (hB : B ∈ mLog r) (hGood : ¬ schedExposed 4 mSched mControlled mStolen B.slot r) :
    (B = mBlk r ∧ 2 ≤ r ∧ r ≤ 14) ∨ (r = 16 ∧ B = mB16Fork) := by
  rcases mLog_mem_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨h2, h15, _, _, rfl⟩
  · exfalso; exact hGood (Or.inr ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩)
  · exfalso; exact hGood (Or.inl ⟨rfl, rfl⟩)
  · exfalso; exact hGood (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · exfalso; exact hGood (Or.inr ⟨1, by decide, Or.inr ⟨rfl, rfl, by omega⟩⟩)
  · exact Or.inr ⟨rfl, rfl⟩
  · by_cases h15' : r = 15
    · subst h15'
      exfalso; exact hGood (Or.inr ⟨1, by decide, Or.inr ⟨rfl, rfl, by omega⟩⟩)
    · exact Or.inl ⟨rfl, h2, by omega⟩

private theorem mExec :
    SigningExecutionOn (fun B => SchedAdmissible 4 mSched tOps tReg B ∧ True)
      (schedExposed 4 mSched mControlled mStolen) mLog mG where
  honest_once := by
    intro r r' B B' hB hB' _ _ hSlot hGood hGood'
    rw [hSlot] at hGood'
    rcases mUnexposed_eq hB hGood with ⟨rfl, _, h14⟩ | ⟨rfl, rfl⟩ <;>
    rcases mUnexposed_eq hB' hGood' with ⟨rfl, _, h14'⟩ | ⟨rfl, rfl⟩
    · have hrr : r = r' := by simpa [mBlk] using hSlot
      subst hrr; rfl
    · simp [mBlk, mB16Fork] at hSlot; omega
    · simp [mBlk, mB16Fork] at hSlot; omega
    · rfl
  chain_order := by
    intro r B C hB _ hC _ hPrev
    have hCm : C ∈ mAllBlocks := mSignedEver_mem hC
    rcases mLog_mem_iff.mp hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h2, h15, _, _, rfl⟩
    · simp only [mBlk] at hPrev; injection hPrev with hCid
      have hEq : C = mG := mAllBlocks_id_inj C hCm mG (by decide) hCid.symm
      subst hEq; exact Or.inl rfl
    · simp only [mBlk] at hPrev; injection hPrev with hCid
      have hEq : C = mBlk 5 := mAllBlocks_id_inj C hCm (mBlk 5) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · simp only [mB6Alt] at hPrev; injection hPrev with hCid
      have hEq : C = mBlk 5 := mAllBlocks_id_inj C hCm (mBlk 5) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · simp only [mBlk] at hPrev; injection hPrev with hCid
      have hEq : C = mBlk 13 := mAllBlocks_id_inj C hCm (mBlk 13) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · simp only [mB15Fork] at hPrev; injection hPrev with hCid
      have hEq : C = mBlk 13 := mAllBlocks_id_inj C hCm (mBlk 13) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · simp only [mB16Fork] at hPrev; injection hPrev with hCid
      have hEq : C = mB15Fork := mAllBlocks_id_inj C hCm mB15Fork (by decide) hCid.symm
      subst hEq
      exact Or.inr ⟨14, by omega, mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))⟩
    · have hr0 : r ≠ 0 := by omega
      simp only [mBlk, hr0, ↓reduceIte] at hPrev; injection hPrev with hCid
      have hEq : C = mBlk (r - 1) :=
        mAllBlocks_id_inj C hCm (mBlk (r - 1)) (mBlk_mem_all (by omega)) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (mBlk_avail (by omega))
  id_inj := by
    intro B B' hB hB' _ _ hId
    exact mAllBlocks_id_inj B (mSignedEver_mem hB) B' (mSignedEver_mem hB') hId

private theorem mClock :
    HonestClockOn (fun B => SchedAdmissible 4 mSched tOps tReg B ∧ True) 0
      (schedExposed 4 mSched mControlled mStolen) mLog := by
  intro r B hB _ hGood
  rcases mUnexposed_eq hB hGood with ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩
  · simp [mBlk]
  · simp [mB16Fork]

private theorem mLag :
    HonestLagOn (fun B => SchedAdmissible 4 mSched tOps tReg B ∧ True) 0
      (schedExposed 4 mSched mControlled mStolen) mLog mG := by
  intro r B hB _ _ hGood
  rcases mUnexposed_eq hB hGood with ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩
  · simp [mBlk]
  · simp [mB16Fork]

open Classical in
private theorem mBudget :
    ExposureBounded 4 3 1 (schedExposed 4 mSched mControlled mStolen) := by
  intro v
  have hMax : maxByzantine 4 = 1 := by decide
  rw [hMax]
  by_cases hv1 : v ≤ 1
  · refine le_trans
      (Finset.card_le_card (t := (Finset.Ico v (v + 4)).filter fun s => s % 4 = 1) ?_)
      (card_ico_mod_four_le_one v 1)
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsI, r, hlo, hhi, hExp⟩
    refine Finset.mem_filter.mpr ⟨hsI, ?_⟩
    rcases hExp with ⟨hv2, hr6⟩ | ⟨j, _, ⟨hv1', _⟩ | ⟨_, _, hr14⟩⟩
    · omega
    · simpa [producerForSlot] using hv1'
    · omega
  · by_cases hv9 : v ≤ 9
    · refine le_trans
        (Finset.card_le_card (t := (Finset.Ico v (v + 4)).filter fun s => s % 4 = 2) ?_)
        (card_ico_mod_four_le_one v 2)
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsI, r, hlo, hhi, hExp⟩
      rcases Finset.mem_Ico.mp hsI with ⟨hsLo, _⟩
      refine Finset.mem_filter.mpr ⟨hsI, ?_⟩
      rcases hExp with ⟨hv2, _⟩ | ⟨j, hge, ⟨hv1', hj0⟩ | ⟨_, _, hr14⟩⟩
      · simpa [producerForSlot] using hv2
      · exfalso
        have hsMod : s % 4 = 1 := by simpa [producerForSlot] using hv1'
        have hsGe4 : 4 ≤ s := by omega
        simp [mSched, show ¬ s < 4 by omega, hj0] at hge
      · omega
    · refine le_trans
        (Finset.card_le_card (t := (Finset.Ico v (v + 4)).filter fun s => s % 4 = 3) ?_)
        (card_ico_mod_four_le_one v 3)
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsI, r, hlo, hhi, hExp⟩
      rcases Finset.mem_Ico.mp hsI with ⟨hsLo, _⟩
      refine Finset.mem_filter.mpr ⟨hsI, ?_⟩
      rcases hExp with ⟨_, hr6⟩ | ⟨j, hge, ⟨_, hj0⟩ | ⟨hv3, _, _⟩⟩
      · omega
      · exfalso
        simp [mSched, show ¬ s < 4 by omega, hj0] at hge
      · simpa [producerForSlot] using hv3

open Classical in
/-- Set of validators in `0..3` that lose a key in some version at some time (mode 2). -/
noncomputable def mStolenValidators : Finset Nat :=
  (Finset.range 4).filter fun v => ∃ j r, mStolen v j r

open Classical in
private theorem mTwoStolenValidators : mStolenValidators.card = 2 := by
  have hEq : mStolenValidators = {1, 3} := by
    ext v
    simp only [mStolenValidators, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, mStolen]
    constructor
    · rintro ⟨_, j, r, ⟨rfl, _⟩ | ⟨rfl, _, _⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, 0, 0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨by omega, 1, 14, Or.inr ⟨rfl, rfl, by omega⟩⟩
  rw [hEq]
  decide

open Classical in
private theorem mUnfilteredBudgetFails : ¬ ExposureBounded 4 3 1 mUnfilteredExposed := by
  intro hB
  have h14 := hB 14
  have hSub : ({15, 17} : Finset Nat) ⊆
      (Finset.Ico 14 (14 + 4)).filter fun s =>
        ∃ r, 14 ≤ r + 3 ∧ r < 14 + 4 + 1 ∧ mUnfilteredExposed s r := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        14, by omega, by omega, Or.inr ⟨1, Or.inr ⟨by decide, rfl, by omega⟩⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        14, by omega, by omega, Or.inr ⟨0, Or.inl ⟨by decide, rfl⟩⟩⟩
  have hCard : ({15, 17} : Finset Nat).card ≤
      ((Finset.Ico 14 (14 + 4)).filter fun s =>
        ∃ r, 14 ≤ r + 3 ∧ r < 14 + 4 + 1 ∧ mUnfilteredExposed s r).card :=
    Finset.card_le_card hSub
  have hTwo : ({15, 17} : Finset Nat).card = 2 := by decide
  have hMax : maxByzantine 4 = 1 := by decide
  omega

private theorem mGrounded1 :
    GroundedHistorySched 4 mSched (fun B => SignedDeclared 4 tOps tReg B ∧ True)
      mG mClaim1 mPref1 where
  valid := by decide
  pinned := by decide
  head := by decide
  tip := ⟨mBlk 12, by decide, rfl, rfl, rfl⟩
  tail_eq := by decide
  len_eq := by decide
  signed := fun B _ => ⟨signedDeclared_of_tOps B, trivial⟩

private theorem mGrounded2 :
    GroundedHistorySched 4 mSched (fun B => SignedDeclared 4 tOps tReg B ∧ True)
      mG mClaim2 mPref2 where
  valid := by decide
  pinned := by decide
  head := by decide
  tip := ⟨mBlk 13, by decide, rfl, rfl, rfl⟩
  tail_eq := by decide
  len_eq := by decide
  signed := fun B _ => ⟨signedDeclared_of_tOps B, trivial⟩

private theorem mAgree_lt14 : ∀ h < 14, blockAt? mChain1 h = blockAt? mChain2 h := by
  intro h hh
  have hall : ∀ k ∈ List.range 14, blockAt? mChain1 k = blockAt? mChain2 k := by decide
  exact hall h (List.mem_range.mpr hh)

private theorem mB16Fork_not_avail_15 : ¬ AvailableAt mLog mG mB16Fork 15 := by
  rintro (hG | ⟨r, hr15, hMem⟩)
  · have := congrArg Block.id hG; simp [mB16Fork, mG, mBlk] at this
  · rcases mLog_mem_iff.mp hMem with ⟨rfl, hEq⟩ | ⟨rfl, hEq | hEq⟩ | ⟨rfl, hEq | hEq⟩ |
        ⟨rfl, _⟩ | ⟨_, _, _, _, hEq⟩
    · have := congrArg Block.id hEq; simp [mB16Fork, mBlk] at this
    · have := congrArg Block.id hEq; simp [mB16Fork, mBlk] at this
    · have := congrArg Block.id hEq; simp [mB16Fork, mB6Alt] at this
    · have := congrArg Block.id hEq; simp [mB16Fork, mBlk] at this
    · have := congrArg Block.id hEq; simp [mB16Fork, mB15Fork] at this
    · omega
    · have := congrArg Block.id hEq; simp [mB16Fork, mBlk] at this; omega

/-- **Mode 2 two-version key-theft example (depth-2 fork)** (`sched_exposure_certified_finality`,
aliased by `MoltPaper.sched_exposure_certified_finality`).

* **Setup**: `n = 4` validators (`f = 1`, `q = 3`), `σ = 0`, `δ_s = 0`, `ℓ = 3`, `φ = 1`.
  The public schedule `mSched` uses version 0 on slots `0..3` and rotates to version 1 from
  slot 4 onward.
* **Two stolen keys in two versions**: Validator 1 loses its version-0 key (`mStolen 1 0 r` for
  all `r`). The thief uses it at `r = 0` to sign `mBlk 1` (slot 1, early for `σ = 0`; not in
  `mLog 1`), and `mBlk 1` sits on both certified chains. Validator 3 loses its version-1 key from
  `r = 14` onward (`mStolen 3 1 r` for `r ≥ 14`). At `r = 14`, the thief uses `(3, 1)` to build
  `mB15Fork` (slot 15, height 14, parent `mBlk 13`, skipping slot 14; early for `σ = 0` and not
  in `mLog 15`), starting a fork on Chain 2 only.
* **Honest extension of the attacker's fork**: At `r = 16`, honest (unexposed) validator 0 signs
  `mB16Fork` (slot 16, height 15, parent `mB15Fork`), extending the thief's fork to depth 2.
* **Rental**: Validator 2 is rented at `r = 6` (`mControlled 2 6`) and equivocates at slot 6,
  signing both `mBlk 6` (on both chains) and conflicting `mB6Alt` in `mLog 6`.
* **Two clients at different times**: Client 1 checks at `R = 15` with certified prefix `mPref1`
  (`mBlk 0..12`) and suffix `mSuf1 = [mBlk 13, mBlk 14, mBlk 15]` (tip height `H = 15`, slot 15).
  Client 2 checks at `R' = 16` with certified prefix `mPref2` (`mBlk 0..13`) and suffix
  `mSuf2 = [mB15Fork, mB16Fork]` (tip height `15`, slot 16; `mB16Fork` is not yet available at
  `R = 15`). Both chains agree on heights `0..13` and first differ at height 14, differing at
  both height 14 (`mBlk 14` vs `mB15Fork`) and height 15 (`mBlk 15` vs `mB16Fork`).
* **Budget, rotation, and finality**: `ExposureBounded 4 3 1` holds across all windows, even
  though 2 validators (`{1, 3}`) lose a key across versions (`2 > maxByzantine 4 = 1`) and
  dropping the schedule version floor (`mUnfilteredExposed`) breaks `ExposureBounded 4 3 1`.
  Applying `sched_exposure_certified_finality` proves both chains agree at every height `h` with
  `h + 4 ≤ 15` (heights `0..11`, including heights above 0). -/
theorem mode2_two_version_theft_example :
    -- 1. Real rotation from version 0 to version 1
    mSched 1 = 0 ∧ mSched 4 = 1 ∧ (mBlk 1).keyIndex = 0 ∧ (mBlk 4).keyIndex = 1 ∧
    -- 2. Two distinct validators lose version-0 and version-1 keys, and both stolen keys are used
    mStolen 1 0 0 ∧ mStolen 3 1 14 ∧
    mBlk 1 ∈ mLog 0 ∧ mBlk 1 ∉ mLog 1 ∧ producerForSlot 4 (mBlk 1).slot = 1 ∧
      ¬ ((mBlk 1).slot ≤ 0 + 0) ∧
    mB15Fork ∈ mLog 14 ∧ mB15Fork ∉ mLog 15 ∧ producerForSlot 4 mB15Fork.slot = 3 ∧
      mB15Fork.keyIndex = 1 ∧ ¬ (mB15Fork.slot ≤ 14 + 0) ∧
    -- 3. Honest validator 0 extends the attacker's fork at slot 16
    mB16Fork ∈ mLog 16 ∧ mB16Fork.prev = some mB15Fork.id ∧
      ¬ schedExposed 4 mSched mControlled mStolen mB16Fork.slot 16 ∧
    -- 4. Rental of validator 2 at r = 6 used to sign a conflicting block at slot 6
    mControlled 2 6 ∧ mBlk 6 ∈ mLog 6 ∧ mB6Alt ∈ mLog 6 ∧ mB6Alt ≠ mBlk 6 ∧
      mB6Alt.slot = (mBlk 6).slot ∧ producerForSlot 4 mB6Alt.slot = 2 ∧
    -- 5. Availability of each chain at its own check time (R = 15, R' = 16; tip 16' not at R = 15)
    (∀ B ∈ mChain1, AvailableAt mLog mG B 15) ∧
    (∀ B ∈ mChain2, AvailableAt mLog mG B 16) ∧
    ¬ AvailableAt mLog mG mB16Fork 15 ∧
    -- 6. Chains differ, exceed genesis, and match all docstring memberships
    mChain1 ≠ mChain2 ∧ 1 < mChain1.length ∧ 1 < mChain2.length ∧
    mBlk 1 ∈ mChain1 ∧ mBlk 1 ∈ mChain2 ∧
    mBlk 6 ∈ mChain1 ∧ mBlk 6 ∈ mChain2 ∧
    mB15Fork ∉ mChain1 ∧ mB15Fork ∈ mChain2 ∧ mB16Fork ∈ mChain2 ∧
    -- 7. Depth-2 fork: first differing height is 14 (agree on 0..13, differ at 14 and 15)
    (∀ h < 14, blockAt? mChain1 h = blockAt? mChain2 h) ∧
    blockAt? mChain1 14 ≠ blockAt? mChain2 14 ∧
    blockAt? mChain1 15 ≠ blockAt? mChain2 15 ∧
    -- 8. Full budget holds, yet 2 > maxByzantine 4 validators lose keys and unfiltered budget fails
    ExposureBounded 4 3 1 (schedExposed 4 mSched mControlled mStolen) ∧
    mStolenValidators.card = 2 ∧ maxByzantine 4 < 2 ∧
    ¬ ExposureBounded 4 3 1 mUnfilteredExposed ∧
    -- 9. Finality conclusion from sched_exposure_certified_finality up to H - n = 11 (above 0)
    (∃ h, 0 < h ∧ h + 4 ≤ 15) ∧
    (∀ h, h + 4 ≤ 15 → blockAt? mChain1 h = blockAt? mChain2 h) := by
  have hDense1 : ∀ u : Nat, (mClaim1.tipSlot : Int) + 2 - 4 ≤ (u : Int) →
      u + 4 ≤ (mBlk 15).slot + 1 → quorum 4 ≤ windowCount (mClaim1.tail ++ mSuf1) u 4 := by
    intro u hu1 hu2
    simp only [mClaim1, mBlk] at hu1 hu2
    have hu : u = 10 ∨ u = 11 ∨ u = 12 := by omega
    rcases hu with rfl | rfl | rfl <;> decide
  have hDense2 : ∀ u : Nat, (mClaim2.tipSlot : Int) + 2 - 4 ≤ (u : Int) →
      u + 4 ≤ mB16Fork.slot + 1 → quorum 4 ≤ windowCount (mClaim2.tail ++ mSuf2) u 4 := by
    intro u hu1 hu2
    simp only [mClaim2, mB16Fork] at hu1 hu2
    have hu : u = 11 ∨ u = 12 ∨ u = 13 := by omega
    rcases hu with rfl | rfl | rfl <;> decide
  have hSigned1 : ∀ B ∈ mSuf1, SchedAdmissible 4 mSched tOps tReg B ∧ True := by
    intro B hB
    simp only [mSuf1, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> exact ⟨⟨signedDeclared_of_tOps _, by decide⟩, trivial⟩
  have hSigned2 : ∀ B ∈ mSuf2, SchedAdmissible 4 mSched tOps tReg B ∧ True := by
    intro B hB
    simp only [mSuf2, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> exact ⟨⟨signedDeclared_of_tOps _, by decide⟩, trivial⟩
  have hAvail1 : ∀ B ∈ mPref1 ++ mSuf1, AvailableAt mLog mG B 15 := by
    intro B hB
    simp only [mPref1, mSuf1, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · exact mBlk_avail (by omega)
  have hAvail2 : ∀ B ∈ mPref2 ++ mSuf2, AvailableAt mLog mG B 16 := by
    intro B hB
    simp only [mPref2, mSuf2, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl
    · exact availableAt_mono (by omega) (mBlk_avail (by omega))
    · exact Or.inr ⟨14, by omega, mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))⟩
    · exact Or.inr ⟨16, by omega, mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hUnexp16 : ¬ schedExposed 4 mSched mControlled mStolen mB16Fork.slot 16 := by
    rintro (⟨h0, _⟩ | ⟨_, _, ⟨h0, _⟩ | ⟨h0, _, _⟩⟩) <;>
      simp [mB16Fork, producerForSlot] at h0
  have hAgree : ∀ h, h + 4 ≤ 15 → blockAt? mChain1 h = blockAt? mChain2 h := by
    intro h hDeep
    exact sched_exposure_certified_finality
      (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 1) (schedule := mSched)
      (by decide) (ops := tOps) (registry := tReg)
      (Controlled := mControlled) (Stolen := mStolen) (Formed := fun _ => True)
      mExec mClock mLag (by decide) mBudget (by decide)
      (R := 15) (R' := 16) (cl := mClaim1) (cl' := mClaim2)
      (s₁ := mBlk 13) (s₁' := mB15Fork) (srest := [mBlk 14, mBlk 15]) (srest' := [mB16Fork])
      (sTip := mBlk 15) (sTip' := mB16Fork)
      rfl rfl
      ⟨by decide, by decide, by decide⟩ (by decide) hDense1
      ⟨by decide, by decide, by decide⟩ (by decide) hDense2
      hSigned1 hSigned2
      (by dsimp [mBlk]; omega) (by dsimp [mB16Fork]; omega)
      (c := mPref1) (c' := mPref2) mGrounded1 mGrounded2
      hAvail1 hAvail2 (by dsimp [mBlk, mB16Fork]; omega) hDeep
  refine ⟨by decide, by decide, by decide, by decide,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl, by omega⟩,
    mLog_mem_iff.mpr (Or.inl ⟨rfl, rfl⟩), ?_, by decide, by decide,
    mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))), ?_, by decide, rfl, by decide,
    mLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl, hUnexp16,
    ⟨rfl, rfl⟩,
    mLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)),
    mLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)),
    by decide, rfl, by decide,
    hAvail1, hAvail2, mB16Fork_not_avail_15,
    by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    mAgree_lt14, by decide, by decide,
    mBudget, mTwoStolenValidators, by decide, mUnfilteredBudgetFails,
    ⟨1, by omega, by omega⟩, hAgree⟩
  · intro h
    rcases mLog_mem_iff.mp h with ⟨h0, _⟩ | ⟨h6, _⟩ | ⟨h14, _⟩ | ⟨h16, _⟩ | ⟨h2, _, _, _, _⟩ <;>
      omega
  · intro h
    rcases mLog_mem_iff.mp h with ⟨h0, _⟩ | ⟨h6, _⟩ | ⟨h14, _⟩ | ⟨h16, _⟩ | ⟨_, _, _, _, hEq⟩
    · omega
    · omega
    · omega
    · omega
    · have := congrArg Block.id hEq; simp [mB15Fork, mBlk] at this

end Mode2TwoVersionTheft

/-! ## Mode 3 Example (`lockstep_theft_certified_finality`, Depth-4 Fork Across a Rotation) -/

section Mode3TwoVersionTheft

/-- Mode 3 roster generations: version 0 in grid windows `W ≤ 3` (slots `0..15`), rotating to
version 1 from grid window `W = 4` onward (slots `16..`). -/
def lRosterGen (W : Nat) : Nat := if W ≤ 3 then 0 else 1

/-- Mode 3 key thefts: validator 2 loses version-0 key (`lStolen 2 0`), and validator 0 loses
version-1 key (`lStolen 0 1`). -/
def lStolen (v j : Nat) : Prop := (v = 2 ∧ j = 0) ∨ (v = 0 ∧ j = 1)

/-- Mode 3 timed rental: validator 2 is rented at real time `r = 6`. Since `4 * W ≤ 6 + 7` holds
only for `W ≤ 3` (where validator 2 is already the single bad validator via `lStolen 2 0`), this
rental stays within `LockstepTheftBudget`, yet lets the renter sign `lB6Rent` under version 1
(which is not stolen: `¬ lStolen 2 1`). -/
def lRent (v r : Nat) : Prop := v = 2 ∧ r = 6

/-- Common trunk block at slot `k` (for `k ≤ 12`: height `k`, version `0`). -/
def lBlk (k : Nat) : Block :=
  { slot := k
    height := k
    prev := if k = 0 then none else some (k - 1)
    id := k
    contentsHash := 0
    keyIndex := lRosterGen (k / 4) }

/-- Genesis block at slot 0, height 0, key version 0. -/
def lG : Block := lBlk 0

/-- Block signed at `r = 6` by rented validator 2 under key version 1 (conflicting with `lBlk 6`
at slot 6, and impossible under stolen keys alone because `¬ lStolen 2 1`). -/
def lB6Rent : Block :=
  { slot := 6, height := 6, prev := some 5, id := 106, contentsHash := 1, keyIndex := 1 }

/-- Chain 1 fork blocks after common prefix `0..12`: slots `13, 14, 16, 17` (skips slot 15).
`lC1_13` (v1, gen 0) and `lC1_17` (v1, gen 1) are honest. -/
def lC1_13 : Block :=
  { slot := 13, height := 13, prev := some 12, id := 13, contentsHash := 0, keyIndex := 0 }

def lC1_14 : Block :=
  { slot := 14, height := 14, prev := some 13, id := 14, contentsHash := 0, keyIndex := 0 }

def lC1_16 : Block :=
  { slot := 16, height := 15, prev := some 14, id := 16, contentsHash := 0, keyIndex := 1 }

def lC1_17 : Block :=
  { slot := 17, height := 16, prev := some 16, id := 17, contentsHash := 0, keyIndex := 1 }

/-- Chain 2 fork blocks after common prefix `0..12`: slots `14, 15, 16, 18` (skips slots 13, 17).
* `lC2_14`: signed at `r = 13` with stolen version-0 key `(2, 0)` (early for `σ = 0`).
* `lC2_15`: signed honestly at `r = 15` by validator 3 (gen 0).
* `lC2_16`: signed at `r = 15` with stolen version-1 key `(0, 1)` (early for `σ = 0`).
* `lC2_18`: signed honestly at `r = 18` by validator 2 under its uncompromised version-1 key. -/
def lC2_14 : Block :=
  { slot := 14, height := 13, prev := some 12, id := 114, contentsHash := 1, keyIndex := 0 }

def lC2_15 : Block :=
  { slot := 15, height := 14, prev := some 114, id := 115, contentsHash := 0, keyIndex := 0 }

def lC2_16 : Block :=
  { slot := 16, height := 15, prev := some 115, id := 116, contentsHash := 1, keyIndex := 1 }

def lC2_18 : Block :=
  { slot := 18, height := 16, prev := some 116, id := 118, contentsHash := 0, keyIndex := 1 }

/-- Timed signing log for the mode-3 example.
* `r = 1..5, 7..12`: trunk blocks `lBlk r` (gen 0).
* `r = 6`: rented validator 2 signs `lBlk 6` (gen 0) and `lB6Rent` (gen 1, impossible from theft).
* `r = 13`: honest `lC1_13` (v1, gen 0) and thief's `lC2_14` using stolen `(2, 0)` (early).
* `r = 14`: `lC1_14` (slot 14, gen 0, Chain 1).
* `r = 15`: honest `lC2_15` (v3, gen 0) and thief's `lC2_16` using stolen `(0, 1)` (early).
* `r = 16`: `lC1_16` (slot 16, gen 1, Chain 1, crossing rotation at grid boundary `W = 4`).
* `r = 17`: honest `lC1_17` (v1, gen 1, tip of Chain 1).
* `r = 18`: honest `lC2_18` (v2, gen 1, tip of Chain 2). -/
def lLog : TimedLog := fun r =>
  if r = 6 then {lBlk 6, lB6Rent}
  else if r = 13 then {lC1_13, lC2_14}
  else if r = 14 then {lC1_14}
  else if r = 15 then {lC2_15, lC2_16}
  else if r = 16 then {lC1_16}
  else if r = 17 then {lC1_17}
  else if r = 18 then {lC2_18}
  else if 1 ≤ r ∧ r ≤ 12 then {lBlk r}
  else ∅

def lPref1 : Chain := (List.range 13).map lBlk
def lSuf1 : Chain := [lC1_13, lC1_14, lC1_16, lC1_17]
def lChain1 : Chain := lPref1 ++ lSuf1

def lClaim1 : CertClaim :=
  { tipId := 12, tipSlot := 12, tipHeight := 12
    tail := [lBlk 10, lBlk 11, lBlk 12] }

def lPref2 : Chain := (List.range 12).map lBlk
def lSuf2 : Chain := [lBlk 12, lC2_14, lC2_15, lC2_16, lC2_18]
def lChain2 : Chain := lPref2 ++ lSuf2

def lClaim2 : CertClaim :=
  { tipId := 11, tipSlot := 11, tipHeight := 11
    tail := [lBlk 9, lBlk 10, lBlk 11] }

private def lAllBlocks : List Block :=
  (List.range 13).map lBlk ++
    [lB6Rent, lC1_13, lC1_14, lC1_16, lC1_17, lC2_14, lC2_15, lC2_16, lC2_18]

private theorem lLog_mem_iff {r : Nat} {B : Block} :
    B ∈ lLog r ↔
      (r = 6 ∧ (B = lBlk 6 ∨ B = lB6Rent)) ∨
      (r = 13 ∧ (B = lC1_13 ∨ B = lC2_14)) ∨
      (r = 14 ∧ B = lC1_14) ∨
      (r = 15 ∧ (B = lC2_15 ∨ B = lC2_16)) ∨
      (r = 16 ∧ B = lC1_16) ∨
      (r = 17 ∧ B = lC1_17) ∨
      (r = 18 ∧ B = lC2_18) ∨
      (1 ≤ r ∧ r ≤ 12 ∧ r ≠ 6 ∧ B = lBlk r) := by
  unfold lLog
  split_ifs with h6 h13 h14 h15 h16 h17 h18 h112
  · subst h6; simp
  · subst h13; simp
  · subst h14; simp
  · subst h15; simp
  · subst h16; simp
  · subst h17; simp
  · subst h18; simp
  · simp [h112.1, h112.2, h6, show r ≠ 13 by omega, show r ≠ 14 by omega,
      show r ≠ 15 by omega, show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega]
  · constructor
    · intro hB; simp at hB
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨h1, h12, _, _⟩)
      · exact absurd rfl h6
      · exact absurd rfl h13
      · exact absurd rfl h14
      · exact absurd rfl h15
      · exact absurd rfl h16
      · exact absurd rfl h17
      · exact absurd rfl h18
      · exact absurd ⟨h1, h12⟩ h112

private theorem lBlk_mem_all {k : Nat} (hk : k ≤ 12) : lBlk k ∈ lAllBlocks :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)

private theorem lSignedEver_mem {C : Block} (hC : SignedEver lLog lG C) : C ∈ lAllBlocks := by
  rcases hC with rfl | ⟨r, hr⟩
  · exact lBlk_mem_all (by omega)
  · rcases lLog_mem_iff.mp hr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h12, _, rfl⟩
    · exact lBlk_mem_all (by omega)
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact lBlk_mem_all h12

private theorem lAllBlocks_id_inj :
    ∀ B ∈ lAllBlocks, ∀ B' ∈ lAllBlocks, B.id = B'.id → B = B' := by
  decide

private theorem lBlk_avail {k : Nat} (hk : k ≤ 12) : AvailableAt lLog lG (lBlk k) k := by
  by_cases h0 : k = 0
  · subst h0; exact Or.inl rfl
  · by_cases h6 : k = 6
    · subst h6; exact Or.inr ⟨6, by omega, lLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact Or.inr ⟨k, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega, hk, h6, rfl⟩)))))))⟩

private theorem lGood_eq {r : Nat} {B : Block}
    (hB : B ∈ lLog r) (hGood : ¬ badLockTheft 4 lRent lStolen B r) :
    (1 ≤ r ∧ r ≤ 12 ∧ r ≠ 6 ∧ B = lBlk r) ∨
    (r = 13 ∧ B = lC1_13) ∨
    (r = 15 ∧ B = lC2_15) ∨
    (r = 17 ∧ B = lC1_17) ∨
    (r = 18 ∧ B = lC2_18) := by
  rcases lLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h12, hn6, rfl⟩
  · exfalso; exact hGood (Or.inl ⟨by decide, rfl⟩)
  · exfalso; exact hGood (Or.inl ⟨by decide, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exfalso; exact hGood (Or.inr (Or.inl ⟨by decide, by decide⟩))
  · exfalso; exact hGood (Or.inr (Or.inl ⟨by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exfalso; exact hGood (Or.inr (Or.inr ⟨by decide, by decide⟩))
  · exfalso; exact hGood (Or.inr (Or.inr ⟨by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Or.inl ⟨h1, h12, hn6, rfl⟩

private theorem lGood_slot {r : Nat} {B : Block}
    (hB : B ∈ lLog r) (hGood : ¬ badLockTheft 4 lRent lStolen B r) : B.slot = r := by
  rcases lGood_eq hB hGood with ⟨_, _, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem lExec :
    LockstepTheftExecutionOn (SignedDeclared 4 tOps tReg)
      4 lRosterGen lRent lStolen 0 0 lLog lG where
  honest_once := by
    intro r r' B B' hB hB' _ _ hSlot hGood hGood'
    have hr : r = r' := by rw [← lGood_slot hB hGood, ← lGood_slot hB' hGood', hSlot]
    subst hr
    rcases lGood_eq hB hGood with ⟨_, h12, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lGood_eq hB' hGood' with ⟨_, h12', _, rfl⟩ | ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩ |
        ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩ <;> first | rfl | omega
  chain_order := by
    intro r B C hB _ hC _ hPrev
    have hCm : C ∈ lAllBlocks := lSignedEver_mem hC
    rcases lLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h12, _, rfl⟩
    · simp only [lBlk] at hPrev; injection hPrev with hCid
      have hEq : C = lBlk 5 := lAllBlocks_id_inj C hCm (lBlk 5) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · simp only [lB6Rent] at hPrev; injection hPrev with hCid
      have hEq : C = lBlk 5 := lAllBlocks_id_inj C hCm (lBlk 5) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · simp only [lC1_13] at hPrev; injection hPrev with hCid
      have hEq : C = lBlk 12 := lAllBlocks_id_inj C hCm (lBlk 12) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · simp only [lC2_14] at hPrev; injection hPrev with hCid
      have hEq : C = lBlk 12 := lAllBlocks_id_inj C hCm (lBlk 12) (by decide) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · simp only [lC1_14] at hPrev; injection hPrev with hCid
      have hEq : C = lC1_13 := lAllBlocks_id_inj C hCm lC1_13 (by decide) hCid.symm
      subst hEq; exact Or.inr ⟨13, by omega, lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
    · simp only [lC2_15] at hPrev; injection hPrev with hCid
      have hEq : C = lC2_14 := lAllBlocks_id_inj C hCm lC2_14 (by decide) hCid.symm
      subst hEq; exact Or.inr ⟨13, by omega, lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
    · simp only [lC2_16] at hPrev; injection hPrev with hCid
      have hEq : C = lC2_15 := lAllBlocks_id_inj C hCm lC2_15 (by decide) hCid.symm
      subst hEq
      exact Or.inr ⟨15, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩
    · simp only [lC1_16] at hPrev; injection hPrev with hCid
      have hEq : C = lC1_14 := lAllBlocks_id_inj C hCm lC1_14 (by decide) hCid.symm
      subst hEq
      exact Or.inr ⟨14, by omega, lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · simp only [lC1_17] at hPrev; injection hPrev with hCid
      have hEq : C = lC1_16 := lAllBlocks_id_inj C hCm lC1_16 (by decide) hCid.symm
      subst hEq
      exact Or.inr ⟨16, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    · simp only [lC2_18] at hPrev; injection hPrev with hCid
      have hEq : C = lC2_16 := lAllBlocks_id_inj C hCm lC2_16 (by decide) hCid.symm
      subst hEq
      exact Or.inr ⟨15, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩
    · have hr0 : r ≠ 0 := by omega
      simp only [lBlk, hr0, ↓reduceIte] at hPrev; injection hPrev with hCid
      have hEq : C = lBlk (r - 1) :=
        lAllBlocks_id_inj C hCm (lBlk (r - 1)) (lBlk_mem_all (by omega)) hCid.symm
      subst hEq; exact availableAt_mono (by omega) (lBlk_avail (by omega))
  id_inj := by
    intro B B' hB hB' _ _ hId
    exact lAllBlocks_id_inj B (lSignedEver_mem hB) B' (lSignedEver_mem hB') hId
  clock := by
    intro r B hB _ hGood
    rw [lGood_slot hB hGood]; omega
  lag := by
    intro r B hB _ _ hGood
    rw [lGood_slot hB hGood]; omega
  declared := by
    intro r B hB _ _ hGood
    rcases lGood_eq hB hGood with ⟨_, _, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

open Classical in
private theorem lBudget : LockstepTheftBudget 4 lRosterGen 7 4 lRent lStolen where
  windowBound := by
    intro W
    have hMax : maxByzantine 4 = 1 := by decide
    rw [hMax]
    by_cases hW3 : W ≤ 3
    · have hSub :
          ((Finset.range 4).filter fun v =>
            (∃ r, W * 4 ≤ r + 7 ∧ r < W * 4 + 4 + 4 ∧ lRent v r) ∨
              lStolen v (lRosterGen W)) ⊆ {2} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨r, _, _, hv2, _⟩ | ⟨hv2, _⟩ | ⟨_, hj1⟩⟩
        · simp [hv2]
        · simp [hv2]
        · simp [lRosterGen, hW3] at hj1
      have hCard := Finset.card_le_card hSub
      have hOne : ({2} : Finset Nat).card = 1 := by decide
      omega
    · have hSub :
          ((Finset.range 4).filter fun v =>
            (∃ r, W * 4 ≤ r + 7 ∧ r < W * 4 + 4 + 4 ∧ lRent v r) ∨
              lStolen v (lRosterGen W)) ⊆ {0} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨r, hlo, _, _, hr6⟩ | ⟨_, hj0⟩ | ⟨hv0, _⟩⟩
        · omega
        · simp [lRosterGen, hW3] at hj0
        · simp [hv0]
      have hCard := Finset.card_le_card hSub
      have hOne : ({0} : Finset Nat).card = 1 := by decide
      omega
  genBound := by
    intro j
    have hMax : maxByzantine 4 = 1 := by decide
    rw [hMax]
    by_cases hj0 : j = 0
    · subst hj0
      have hSub : ((Finset.range 4).filter fun v => lStolen v 0) ⊆ {2} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨hv2, _⟩ | ⟨_, h1⟩⟩
        · simp [hv2]
        · omega
      have hCard := Finset.card_le_card hSub
      have hOne : ({2} : Finset Nat).card = 1 := by decide
      omega
    · by_cases hj1 : j = 1
      · subst hj1
        have hSub : ((Finset.range 4).filter fun v => lStolen v 1) ⊆ {0} := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, ⟨_, h0⟩ | ⟨hv0, _⟩⟩
          · omega
          · simp [hv0]
        have hCard := Finset.card_le_card hSub
        have hOne : ({0} : Finset Nat).card = 1 := by decide
        omega
      · have hEmpty : ((Finset.range 4).filter fun v => lStolen v j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ h
          rcases h with ⟨_, h0⟩ | ⟨_, h1⟩
          · exact hj0 h0
          · exact hj1 h1
        rw [hEmpty]
        decide

open Classical in
/-- Set of validators in `0..3` that lose a key in some version (mode 3). -/
noncomputable def lStolenValidators : Finset Nat :=
  (Finset.range 4).filter fun v => ∃ j, lStolen v j

open Classical in
private theorem lTwoStolenValidators : lStolenValidators.card = 2 := by
  have hEq : lStolenValidators = {0, 2} := by
    ext v
    simp only [lStolenValidators, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, lStolen]
    constructor
    · rintro ⟨_, j, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, 1, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨by omega, 0, Or.inl ⟨rfl, rfl⟩⟩
  rw [hEq]
  decide

private theorem lGrounded1 :
    GroundedHistoryLock 4 (SignedDeclared 4 tOps tReg) lG lClaim1 0 lPref1 where
  valid := by decide
  lock := by decide
  head := by decide
  tip := ⟨lBlk 12, by decide, rfl, rfl, rfl, by decide⟩
  tail_eq := by decide
  len_eq := by decide
  signed := fun B _ => signedDeclared_of_tOps B
  gen_max := by
    intro B hB
    simp only [lPref1, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    simp [lBlk, lRosterGen, show k / 4 ≤ 3 by omega]
  win_const := by
    intro B hB _
    simp only [lPref1, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    simp [lBlk, lRosterGen, show k / 4 ≤ 3 by omega]

private theorem lGrounded2 :
    GroundedHistoryLock 4 (SignedDeclared 4 tOps tReg) lG lClaim2 0 lPref2 where
  valid := by decide
  lock := by decide
  head := by decide
  tip := ⟨lBlk 11, by decide, rfl, rfl, rfl, by decide⟩
  tail_eq := by decide
  len_eq := by decide
  signed := fun B _ => signedDeclared_of_tOps B
  gen_max := by
    intro B hB
    simp only [lPref2, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    simp [lBlk, lRosterGen, show k / 4 ≤ 3 by omega]
  win_const := by
    intro B hB _
    simp only [lPref2, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    simp [lBlk, lRosterGen, show k / 4 ≤ 3 by omega]

private theorem lAgree_lt13 : ∀ h < 13, blockAt? lChain1 h = blockAt? lChain2 h := by
  intro h hh
  have hall : ∀ k ∈ List.range 13, blockAt? lChain1 k = blockAt? lChain2 k := by decide
  exact hall h (List.mem_range.mpr hh)

private theorem lC2_18_not_avail_17 : ¬ AvailableAt lLog lG lC2_18 17 := by
  rintro (hG | ⟨r, hr17, hMem⟩)
  · have := congrArg Block.id hG; simp [lC2_18, lG, lBlk] at this
  · rcases lLog_mem_iff.mp hMem with ⟨rfl, hEq | hEq⟩ | ⟨rfl, hEq | hEq⟩ | ⟨rfl, hEq⟩ |
        ⟨rfl, hEq | hEq⟩ | ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hEq⟩
    · have := congrArg Block.id hEq; simp [lC2_18, lBlk] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lB6Rent] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC1_13] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC2_14] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC1_14] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC2_15] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC2_16] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC1_16] at this
    · have := congrArg Block.id hEq; simp [lC2_18, lC1_17] at this
    · omega
    · have := congrArg Block.id hEq; simp [lC2_18, lBlk] at this; omega

/-- **Mode 3 two-version key-theft example (depth-4 fork across a rotation)**
(`lockstep_theft_certified_finality`, aliased by `MoltPaper.lockstep_theft_certified_finality`).

* **Setup**: `n = 4` validators (`f = 1`, `q = 3`), `σ = 0`, `δ_s = 0`, `ℓ = 7`, `p = 4`, `φ = 1`.
  The roster rotates once at the grid boundary slot 16 (`W = 4`): `lRosterGen W = 0` for
  `W ≤ 3` (slots `0..15`), and `lRosterGen W = 1` for `W ≥ 4` (slots `16..`).
* **Two stolen keys build a depth-4 fork across the rotation**: Validator 2 loses its version-0
  key (`lStolen 2 0`) and validator 0 loses its version-1 key (`lStolen 0 1`). After the shared
  trunk `lBlk 0..12`, Chain 1 continues `13, 14, 16, 17` (skipping slot 15; honest `lC1_13` and
  `lC1_17`), while Chain 2 skips slots 13 and 17 and runs `14', 15', 16', 18'`:
  - `lC2_14` (slot 14, height 13, gen 0): signed at `r = 13` with stolen `(2, 0)` (early for
    `σ = 0`; not in `lLog 14`).
  - `lC2_15` (slot 15, height 14, gen 0): signed honestly at `r = 15` by validator 3.
  - `lC2_16` (slot 16, height 15, gen 1): signed at `r = 15` with stolen `(0, 1)` (early for
    `σ = 0`; not in `lLog 16`), crossing the `0 → 1` rotation.
  - `lC2_18` (slot 18, height 16, gen 1): signed honestly at `r = 18` by validator 2 under its
    uncompromised version-1 key.
  Both stolen-key blocks (`lC2_14` and `lC2_16`) lie on Chain 2 only.
* **Rental**: Validator 2 is rented at `r = 6` (`lRent 2 6`). Because `r = 6` lies outside the
  lookback/pushback stretch of every window `W ≥ 4`, the rental stays within the budget while
  allowing the renter to sign `lB6Rent` at slot 6 under key version 1 (not covered by
  `lStolen 2 0`, since `¬ lStolen 2 1`).
* **Two clients at different times**: Client 1 checks at `R = 17` with certified prefix `lPref1`
  (`lBlk 0..12`, `g = 0`) and suffix `lSuf1 = [lC1_13, lC1_14, lC1_16, lC1_17]` (tip height
  `H = 16`, slot 17). Client 2 checks at `R' = 18` with certified prefix `lPref2` (`lBlk 0..11`,
  `g' = 0`) and suffix `lSuf2 = [lBlk 12, lC2_14, lC2_15, lC2_16, lC2_18]` (tip height `16`,
  slot 18; `lC2_18` is not yet available at `R = 17`). Both chains agree on heights `0..12` and
  first differ at height 13, differing across all 4 heights `13, 14, 15, 16`.
* **Budget, rotation, and finality**: `LockstepTheftBudget 4 lRosterGen 7 4 lRent lStolen` holds
  across all grid windows and key versions even though 2 validators (`{0, 2}`) lose a key across
  versions (`2 > maxByzantine 4 = 1`). Applying `lockstep_theft_certified_finality` proves both
  chains agree at every height `h` with `h + 2 * 4 ≤ 16` (heights `0..8`, including heights
  above 0). -/
theorem mode3_two_version_theft_example :
    -- 1. Real rotation 0 → 1 at grid boundary W = 4 (slot 16)
    lRosterGen 3 = 0 ∧ lRosterGen 4 = 1 ∧
    lC1_13.keyIndex = 0 ∧ lC1_16.keyIndex = 1 ∧
    lC2_14.keyIndex = 0 ∧ lC2_16.keyIndex = 1 ∧
    -- 2. Two distinct validators lose v0 and v1 keys; both stolen keys sign Chain-2 fork blocks
    lStolen 2 0 ∧ lStolen 0 1 ∧
    lC2_14 ∈ lLog 13 ∧ lC2_14 ∉ lLog 14 ∧ producerForSlot 4 lC2_14.slot = 2 ∧
      ¬ (lC2_14.slot ≤ 13 + 0) ∧
    lC2_16 ∈ lLog 15 ∧ lC2_16 ∉ lLog 16 ∧ producerForSlot 4 lC2_16.slot = 0 ∧
      ¬ (lC2_16.slot ≤ 15 + 0) ∧
    -- 3. Honest blocks on both forks (lC1_13, lC1_17 on Chain 1; lC2_15, lC2_18 on Chain 2)
    lC1_13 ∈ lLog 13 ∧ ¬ badLockTheft 4 lRent lStolen lC1_13 13 ∧
    lC1_17 ∈ lLog 17 ∧ ¬ badLockTheft 4 lRent lStolen lC1_17 17 ∧
    lC2_15 ∈ lLog 15 ∧ ¬ badLockTheft 4 lRent lStolen lC2_15 15 ∧
    lC2_18 ∈ lLog 18 ∧ ¬ badLockTheft 4 lRent lStolen lC2_18 18 ∧
    -- 4. Rental of validator 2 at r = 6 used to sign lB6Rent under uncompromised version 1
    lRent 2 6 ∧ lB6Rent ∈ lLog 6 ∧ lBlk 6 ∈ lLog 6 ∧ lB6Rent ≠ lBlk 6 ∧
      lB6Rent.slot = (lBlk 6).slot ∧ producerForSlot 4 lB6Rent.slot = 2 ∧
      lB6Rent.keyIndex = 1 ∧ ¬ lStolen 2 1 ∧
    -- 5. Availability of each chain at its own check time (R = 17, R' = 18; tip 18' not at R = 17)
    (∀ B ∈ lChain1, AvailableAt lLog lG B 17) ∧
    (∀ B ∈ lChain2, AvailableAt lLog lG B 18) ∧
    ¬ AvailableAt lLog lG lC2_18 17 ∧
    -- 6. Chains differ, exceed genesis, and both stolen-key blocks lie on Chain 2 only
    lChain1 ≠ lChain2 ∧ 1 < lChain1.length ∧ 1 < lChain2.length ∧
    lC2_14 ∉ lChain1 ∧ lC2_14 ∈ lChain2 ∧
    lC2_16 ∉ lChain1 ∧ lC2_16 ∈ lChain2 ∧
    lC1_13 ∈ lChain1 ∧ lC1_17 ∈ lChain1 ∧ lC2_15 ∈ lChain2 ∧ lC2_18 ∈ lChain2 ∧
    -- 7. Depth-4 fork: first differing height is 13 (agree on 0..12, differ at 13, 14, 15, 16)
    (∀ h < 13, blockAt? lChain1 h = blockAt? lChain2 h) ∧
    blockAt? lChain1 13 ≠ blockAt? lChain2 13 ∧
    blockAt? lChain1 14 ≠ blockAt? lChain2 14 ∧
    blockAt? lChain1 15 ≠ blockAt? lChain2 15 ∧
    blockAt? lChain1 16 ≠ blockAt? lChain2 16 ∧
    -- 8. Full budget holds, yet 2 > maxByzantine 4 validators have some stolen key across versions
    LockstepTheftBudget 4 lRosterGen 7 4 lRent lStolen ∧
    lStolenValidators.card = 2 ∧ maxByzantine 4 < 2 ∧
    -- 9. Finality conclusion from lockstep_theft_certified_finality up to H - 2n = 8 (above 0)
    (∃ h, 0 < h ∧ h + 2 * 4 ≤ 16) ∧
    (∀ h, h + 2 * 4 ≤ 16 → blockAt? lChain1 h = blockAt? lChain2 h) := by
  have hDense1 : ∀ u : Nat, (lClaim1.tipSlot : Int) + 2 - 4 ≤ (u : Int) →
      u + 4 ≤ lC1_17.slot + 1 → quorum 4 ≤ windowCount (lClaim1.tail ++ lSuf1) u 4 := by
    intro u hu1 hu2
    simp only [lClaim1, lC1_17] at hu1 hu2
    have hu : u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
  have hDense2 : ∀ u : Nat, (lClaim2.tipSlot : Int) + 2 - 4 ≤ (u : Int) →
      u + 4 ≤ lC2_18.slot + 1 → quorum 4 ≤ windowCount (lClaim2.tail ++ lSuf2) u 4 := by
    intro u hu1 hu2
    simp only [lClaim2, lC2_18] at hu1 hu2
    have hu : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hAvail1 : ∀ B ∈ lPref1 ++ lSuf1, AvailableAt lLog lG B 17 := by
    intro B hB
    simp only [lPref1, lSuf1, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
    · exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · exact Or.inr ⟨13, by omega, lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
    · exact Or.inr ⟨14, by omega, lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact Or.inr ⟨16, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    · exact Or.inr ⟨17, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
  have hAvail2 : ∀ B ∈ lPref2 ++ lSuf2, AvailableAt lLog lG B 18 := by
    intro B hB
    simp only [lPref2, lSuf2, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · exact availableAt_mono (by omega) (lBlk_avail (by omega))
    · exact Or.inr ⟨13, by omega, lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
    · exact Or.inr ⟨15, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩
    · exact Or.inr ⟨15, by omega,
        lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩
    · exact Or.inr ⟨18, by omega,
        lLog_mem_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
  have hHonC1_13 : ¬ badLockTheft 4 lRent lStolen lC1_13 13 := by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [lC1_13, producerForSlot] at h
  have hHonC1_17 : ¬ badLockTheft 4 lRent lStolen lC1_17 17 := by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [lC1_17, producerForSlot] at h
  have hHonC2_15 : ¬ badLockTheft 4 lRent lStolen lC2_15 15 := by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [lC2_15, producerForSlot] at h
  have hHonC2_18 : ¬ badLockTheft 4 lRent lStolen lC2_18 18 := by
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · omega
    · simp [lC2_18] at h
    · simp [lC2_18, producerForSlot] at h
  have hNotStolen21 : ¬ lStolen 2 1 := by
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega
  have hAgree : ∀ h, h + 2 * 4 ≤ 16 → blockAt? lChain1 h = blockAt? lChain2 h := by
    intro h hDeep
    exact lockstep_theft_certified_finality
      (n := 4) (σ := 0) (δ_s := 0) (ℓ := 7) (p := 4) (φ := 1)
      (by decide) (rosterGen := lRosterGen) (rentedAt := lRent) (Stolen := lStolen)
      (Signed := SignedDeclared 4 tOps tReg) (log := lLog) (G := lG)
      rfl lExec (by decide) lBudget (by decide) (by decide)
      (R := 17) (R' := 18) (cl := lClaim1) (cl' := lClaim2) (g := 0) (g' := 0)
      (s₁ := lC1_13) (s₁' := lBlk 12)
      (srest := [lC1_14, lC1_16, lC1_17])
      (srest' := [lC2_14, lC2_15, lC2_16, lC2_18])
      (sTip := lC1_17) (sTip' := lC2_18)
      rfl rfl
      ⟨by decide, by decide, by decide⟩ (by decide) hDense1 (by decide)
      ⟨by decide, by decide, by decide⟩ (by decide) hDense2 (by decide)
      (fun B _ => signedDeclared_of_tOps B) (fun B _ => signedDeclared_of_tOps B)
      (by dsimp [lC1_17]; omega) (by dsimp [lC2_18]; omega)
      (c := lPref1) (c' := lPref2) lGrounded1 lGrounded2
      hAvail1 hAvail2 (by dsimp [lC1_17, lC2_18]; omega) hDeep
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
    lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)), ?_, by decide, by decide,
    lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))), ?_,
    by decide, by decide,
    lLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)), hHonC1_13,
    lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), hHonC1_17,
    lLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))), hHonC2_15,
    lLog_mem_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))), hHonC2_18,
    ⟨rfl, rfl⟩,
    lLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩),
    lLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
    by decide, rfl, by decide, rfl, hNotStolen21,
    hAvail1, hAvail2, lC2_18_not_avail_17,
    by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    lAgree_lt13, by decide, by decide, by decide, by decide,
    lBudget, lTwoStolenValidators, by decide,
    ⟨1, by omega, by omega⟩, hAgree⟩
  · intro h
    rcases lLog_mem_iff.mp h with ⟨h6, _⟩ | ⟨h13, _⟩ | ⟨_, hEq⟩ | ⟨h15, _⟩ |
        ⟨h16, _⟩ | ⟨h17, _⟩ | ⟨h18, _⟩ | ⟨_, h12, _, _⟩
    · omega
    · omega
    · have := congrArg Block.id hEq; simp [lC2_14, lC1_14] at this
    · omega
    · omega
    · omega
    · omega
    · omega
  · intro h
    rcases lLog_mem_iff.mp h with ⟨h6, _⟩ | ⟨h13, _⟩ | ⟨h14, _⟩ | ⟨h15, _⟩ |
        ⟨_, hEq⟩ | ⟨h17, _⟩ | ⟨h18, _⟩ | ⟨_, h12, _, _⟩
    · omega
    · omega
    · omega
    · omega
    · have := congrArg Block.id hEq; simp [lC2_16, lC1_16] at this
    · omega
    · omega
    · omega

end Mode3TwoVersionTheft

end MoltPetit.Model
