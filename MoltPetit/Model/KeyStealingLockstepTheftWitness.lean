import MoltPetit.Model.KeyStealingLockstepTheft

/-!
# Joint Non-Vacuity Witness for Mode 3 under Key Theft and Timed Rentals

Concrete witness (`n = 4, f = 1, q = 3, σ = 0, δ_s = 0, φ = 1, ℓ = 7, p = 4`) satisfying
all premises of `thm_lockstep_theft_finality` at once:
* Version change: `rosterGen W = 0` for `W ≤ 1`, `1` for `W ≥ 2`.
* Stolen key `Stolen 0 0`: used by the thief to sign `tBlk 4` (slot 4, producer 0,
  `keyIndex = 0`) at real time `r = 3` (impossible for an honest `v0` since `σ = 0`).
  `tBlk 4` lies on both accepted chains.
* Rental `rentedAt 1 12`: at `r = 12`, the renter signs both `tB13Rent` (for slot `13 ≠ 12`,
  on `tSignedChain2`) and unformed arbitrary data `tRawData` (`¬ tFormed tRawData`,
  verifying under `tOps.verify (tReg 1 1)`).
* Distinct check times `R = 14`, `R' = 15` and chains genuinely forking at heights 13 and 14
  while agreeing at heights `0..12` (in particular `0..6 = H - 2n`).
-/

namespace MoltPetit.Model

section LockstepTheftWitness

def tRosterGen (W : Nat) : Nat := if W ≤ 1 then 0 else 1

def tRent (v r : Nat) : Prop := v = 1 ∧ r = 12

def tStolen (v j : Nat) : Prop := v = 0 ∧ j = 0

def tBlk (k : Nat) : Block :=
  { slot := k
    height := k
    prev := if k = 0 then none else some (k - 1)
    id := k
    contentsHash := 0
    keyIndex := tRosterGen (k / 4) }

def tG : Block := tBlk 0

def tB13Rent : Block :=
  { slot := 13, height := 13, prev := some 12, id := 113, contentsHash := 1, keyIndex := 1 }

def tB15Fork : Block :=
  { slot := 15, height := 14, prev := some 113, id := 115, contentsHash := 0, keyIndex := 1 }

/-- Unformed block representing arbitrary data signed by rented `v1` at `r = 12`
(`SigOps.verify` only accepts `Block`, so arbitrary raw payloads are modelled as unformed
`Block` values with `¬ tFormed`). -/
def tRawData : Block :=
  { slot := 1, height := 99, prev := some 999, id := 999, contentsHash := 777, keyIndex := 1 }

def tFormed (B : Block) : Prop :=
  B = tG ∨ (∃ k ≤ 14, 1 ≤ k ∧ B = tBlk k) ∨ B = tB13Rent ∨ B = tB15Fork

def tOps : SigOps Nat (Nat × Nat) (Nat × Nat) where
  sign key b := if key.1 = b.slot % 4 ∧ key.2 = b.keyIndex then 1 else 0
  verify key b sig := decide (sig = 1 ∧ key.1 = b.slot % 4 ∧ key.2 = b.keyIndex)

def tReg : KeyRegistry (Nat × Nat) := fun i j => (i, j)

def tChain1 : Chain := (List.range 15).map tBlk

def tChain2 : Chain := (List.range 13).map tBlk ++ [tB13Rent, tB15Fork]

def tSignedChain1 : SignedChain Nat := tChain1.map fun b => ⟨b, 1⟩

def tSignedChain2 : SignedChain Nat := tChain2.map fun b => ⟨b, 1⟩

def tLog : TimedLog := fun r =>
  if r = 3 then {tBlk 3, tBlk 4}
  else if r = 4 then ∅
  else if r = 12 then {tBlk 12, tB13Rent, tRawData}
  else if r = 15 then {tB15Fork}
  else if 1 ≤ r ∧ r ≤ 14 then {tBlk r}
  else ∅

private theorem tLog_mem_iff {r : Nat} {B : Block} :
    B ∈ tLog r ↔
      (r = 3 ∧ (B = tBlk 3 ∨ B = tBlk 4)) ∨
      (r = 12 ∧ (B = tBlk 12 ∨ B = tB13Rent ∨ B = tRawData)) ∨
      (r = 15 ∧ B = tB15Fork) ∨
      (1 ≤ r ∧ r ≤ 14 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 12 ∧ B = tBlk r) := by
  unfold tLog
  split_ifs with h3 h4 h12 h15 h14
  · subst h3; simp
  · subst h4; simp
  · subst h12; simp
  · subst h15; simp
  · simp [h14.1, h14.2, h3, h4, h12, show r ≠ 15 by omega]
  · constructor
    · intro hB; simp at hB
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h14', _, _, _, _⟩)
      · exact absurd rfl h3
      · exact absurd rfl h12
      · exact absurd rfl h15
      · exact absurd ⟨h1, h14'⟩ h14

private theorem tSignedEver_cases {C : Block} (hC : SignedEver tLog tG C) :
    (∃ k ≤ 14, C = tBlk k) ∨ C = tB13Rent ∨ C = tB15Fork ∨ C = tRawData := by
  rcases hC with rfl | ⟨r, hr⟩
  · exact Or.inl ⟨0, by omega, rfl⟩
  · rcases tLog_mem_iff.mp hr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨h1, h14, _, _, _, rfl⟩
    · exact Or.inl ⟨3, by omega, rfl⟩
    · exact Or.inl ⟨4, by omega, rfl⟩
    · exact Or.inl ⟨12, by omega, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl ⟨r, h14, rfl⟩

private theorem tFormed_not_raw : ¬ tFormed tRawData := by
  intro h
  rcases h with h | ⟨k, _, _, hk⟩ | h | h
  · have := congrArg Block.id h; simp [tRawData, tG, tBlk] at this
  · have := congrArg Block.id hk; simp [tRawData, tBlk] at this; omega
  · have := congrArg Block.id h; simp [tRawData, tB13Rent] at this
  · have := congrArg Block.id h; simp [tRawData, tB15Fork] at this

private theorem tBlk_id_inj {k k' : Nat} (h : (tBlk k).id = (tBlk k').id) : k = k' := by
  simpa [tBlk] using h

private theorem tBlk_ne_b13 {k : Nat} (hk : k ≤ 14) : (tBlk k).id ≠ tB13Rent.id := by
  simp [tBlk, tB13Rent]; omega

private theorem tBlk_ne_b15 {k : Nat} (hk : k ≤ 14) : (tBlk k).id ≠ tB15Fork.id := by
  simp [tBlk, tB15Fork]; omega

private theorem tExec :
    LockstepTheftExecutionOn (fun B => SignedDeclared 4 tOps tReg B ∧ tFormed B)
      4 tRosterGen tRent tStolen 0 0 tLog tG where
  honest_once := by
    intro r r' B B' hB hB' hAdm hAdm' hSlot hGood hGood'
    rcases tLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h1, h14, hn3, hn4, hn12, rfl⟩
    · rcases tLog_mem_iff.mp hB' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨h1', h14', _, _, _, rfl⟩ <;>
      first | rfl | exact absurd hAdm'.2 tFormed_not_raw |
        (exfalso; apply hGood'; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
        (simp [tBlk, tB15Fork] at hSlot; try omega)
    · exfalso; exact hGood (Or.inr ⟨rfl, rfl⟩)
    · rcases tLog_mem_iff.mp hB' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨h1', h14', _, _, _, rfl⟩ <;>
      first | rfl | exact absurd hAdm'.2 tFormed_not_raw |
        (exfalso; apply hGood'; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
        (simp [tBlk, tB15Fork] at hSlot; try omega)
    · exfalso; exact hGood (Or.inl ⟨rfl, rfl⟩)
    · exact absurd hAdm.2 tFormed_not_raw
    · rcases tLog_mem_iff.mp hB' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨h1', h14', _, _, _, rfl⟩ <;>
      first | rfl | exact absurd hAdm'.2 tFormed_not_raw |
        (exfalso; apply hGood'; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
        (simp [tBlk, tB15Fork] at hSlot; try omega)
    · rcases tLog_mem_iff.mp hB' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨h1', h14', _, _, _, rfl⟩ <;>
      first | exact absurd hAdm'.2 tFormed_not_raw |
        (exfalso; apply hGood'; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
        (have hrr : r = r' := by simpa [tBlk] using hSlot
         subst hrr; rfl) |
        (simp [tBlk, tB15Fork] at hSlot; omega)
  chain_order := by
    intro r B C hB hAdm hC hCAdm hPrev
    have hCEver : (∃ k ≤ 14, C = tBlk k) ∨ C = tB13Rent ∨ C = tB15Fork := by
      rcases tSignedEver_cases hC with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases hCAdm with hG | hAdmC
        · exact absurd hG
            (by intro h; have := congrArg Block.id h; simp [tRawData, tG, tBlk] at this)
        · exact absurd hAdmC.2 tFormed_not_raw
    rcases tLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h1, h14, hn3, hn4, hn12, rfl⟩
    · simp only [tBlk] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · have : k = 2 := tBlk_id_inj hCid.symm
        subst this
        exact Or.inr ⟨2, by omega,
          tLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr
            ⟨by omega, by omega, by omega, by omega, by omega, rfl⟩)))⟩
      · exact absurd hCid.symm (tBlk_ne_b13 (by omega)).symm
      · exact absurd hCid.symm (tBlk_ne_b15 (by omega)).symm
    · simp only [tBlk] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · have : k = 3 := tBlk_id_inj hCid.symm
        subst this; exact Or.inr ⟨3, by omega, tLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
      · exact absurd hCid.symm (tBlk_ne_b13 (by omega)).symm
      · exact absurd hCid.symm (tBlk_ne_b15 (by omega)).symm
    · simp only [tBlk] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · have : k = 11 := tBlk_id_inj hCid.symm
        subst this
        exact Or.inr ⟨11, by omega,
          tLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr
            ⟨by omega, by omega, by omega, by omega, by omega, rfl⟩)))⟩
      · exact absurd hCid.symm (tBlk_ne_b13 (by omega)).symm
      · exact absurd hCid.symm (tBlk_ne_b15 (by omega)).symm
    · simp only [tB13Rent] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · have : k = 12 := tBlk_id_inj hCid.symm
        subst this
        exact Or.inr ⟨12, by omega, tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
      · exact absurd hCid.symm (tBlk_ne_b13 (by omega)).symm
      · exact absurd hCid.symm (tBlk_ne_b15 (by omega)).symm
    · exact absurd hAdm.2 tFormed_not_raw
    · simp only [tB15Fork] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · exact absurd hCid.symm (tBlk_ne_b13 hk)
      · exact Or.inr ⟨12, by omega, tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩
      · simp [tB15Fork] at hCid
    · have hrne0 : r ≠ 0 := by omega
      simp only [tBlk, hrne0, ↓reduceIte] at hPrev
      injection hPrev with hCid
      rcases hCEver with ⟨k, hk, rfl⟩ | rfl | rfl
      · have hk_eq : k = r - 1 := tBlk_id_inj hCid.symm
        subst hk_eq
        by_cases hr1 : r = 1
        · subst hr1; exact Or.inl rfl
        · by_cases hr4 : r - 1 = 3
          · have : r = 4 := by omega
            omega
          · by_cases hr5 : r = 5
            · subst hr5; exact Or.inr ⟨3, by omega, tLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
            · by_cases hr13 : r = 13
              · subst hr13
                exact Or.inr ⟨12, by omega,
                  tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
              · exact Or.inr ⟨r - 1, by omega, tLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr
                  ⟨by omega, by omega, by omega, by omega, by omega, rfl⟩)))⟩
      · exact absurd hCid.symm (tBlk_ne_b13 (by omega)).symm
      · exact absurd hCid.symm (tBlk_ne_b15 (by omega)).symm
  id_inj := by
    intro B B' hB hB' hBAdm hB'Adm hId
    have clean : ∀ {X : Block}, SignedEver tLog tG X →
        (X = tG ∨ SignedDeclared 4 tOps tReg X ∧ tFormed X) →
        (∃ k ≤ 14, X = tBlk k) ∨ X = tB13Rent ∨ X = tB15Fork := by
      intro X hX hXAdm
      rcases tSignedEver_cases hX with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases hXAdm with hG | hAX
        · exact absurd hG
            (by intro h; have := congrArg Block.id h; simp [tRawData, tG, tBlk] at this)
        · exact absurd hAX.2 tFormed_not_raw
    rcases clean hB hBAdm with ⟨k, hk, rfl⟩ | rfl | rfl <;>
    rcases clean hB' hB'Adm with ⟨k', hk', rfl⟩ | rfl | rfl
    · have := tBlk_id_inj hId; subst this; rfl
    · exact absurd hId (tBlk_ne_b13 hk)
    · exact absurd hId (tBlk_ne_b15 hk)
    · exact absurd hId.symm (tBlk_ne_b13 hk')
    · rfl
    · simp [tB13Rent, tB15Fork] at hId
    · exact absurd hId.symm (tBlk_ne_b15 hk')
    · simp [tB15Fork, tB13Rent] at hId
    · rfl
  clock := by
    intro r B hB hAdm hGood
    rcases tLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h1, h14, hn3, hn4, hn12, rfl⟩ <;>
    first | exact absurd hAdm.2 tFormed_not_raw |
      (exfalso; apply hGood; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
      (dsimp [tBlk, tB15Fork]; omega)
  lag := by
    intro r B hB hAdm hNeG hGood
    rcases tLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h1, h14, hn3, hn4, hn12, rfl⟩ <;>
    first | exact absurd hAdm.2 tFormed_not_raw |
      (exfalso; apply hGood; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
      (dsimp [tBlk, tB15Fork]; omega)
  declared := by
    intro r B hB hAdm hNeG hGood
    rcases tLog_mem_iff.mp hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨h1, h14, hn3, hn4, hn12, rfl⟩ <;>
    first | exact absurd hAdm.2 tFormed_not_raw |
      (exfalso; apply hGood; first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩) |
      rfl

open Classical in
private theorem tBudget : LockstepTheftBudget 4 tRosterGen 7 4 tRent tStolen where
  windowBound := by
    intro W
    by_cases hW1 : W ≤ 1
    · have hSub :
          ((Finset.range 4).filter fun v =>
            (∃ r, W * 4 ≤ r + 7 ∧ r < W * 4 + 4 + 4 ∧ tRent v r) ∨
              tStolen v (tRosterGen W)) ⊆ {0} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨r, _, hhi, hv1, hr12⟩ | ⟨hv0, _⟩⟩
        · omega
        · simp [hv0]
      have hCard := Finset.card_le_card hSub
      have hMax : maxByzantine 4 = 1 := by decide
      have hOne : ({0} : Finset Nat).card = 1 := by decide
      omega
    · by_cases hW4 : W ≤ 4
      · have hSub :
            ((Finset.range 4).filter fun v =>
              (∃ r, W * 4 ≤ r + 7 ∧ r < W * 4 + 4 + 4 ∧ tRent v r) ∨
                tStolen v (tRosterGen W)) ⊆ {1} := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, ⟨r, _, _, hv1, _⟩ | ⟨_, hj0⟩⟩
          · simp [hv1]
          · simp [tRosterGen, show ¬ W ≤ 1 by omega] at hj0
        have hCard := Finset.card_le_card hSub
        have hMax : maxByzantine 4 = 1 := by decide
        have hOne : ({1} : Finset Nat).card = 1 := by decide
        omega
      · have hEmpty :
            ((Finset.range 4).filter fun v =>
              (∃ r, W * 4 ≤ r + 7 ∧ r < W * 4 + 4 + 4 ∧ tRent v r) ∨
                tStolen v (tRosterGen W)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ h
          rcases h with ⟨r, hlo, _, _, hr12⟩ | ⟨_, hj0⟩
          · omega
          · simp [tRosterGen, show ¬ W ≤ 1 by omega] at hj0
        rw [hEmpty]
        decide
  genBound := by
    intro j
    have hSub : ((Finset.range 4).filter fun v => tStolen v j) ⊆ {0} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hv0, _⟩
      simp [hv0]
    have hCard := Finset.card_le_card hSub
    have hMax : maxByzantine 4 = 1 := by decide
    have hOne : ({0} : Finset Nat).card = 1 := by decide
    omega

/-- **Joint example satisfying all premises of `thm_lockstep_theft_finality` at once:**
version change (`tRosterGen`), stolen key `(0, 0)` signing `tBlk 4` on both chains at
impossible honest time `r = 3`, rental `tRent 1 12` signing `tB13Rent` for slot 13 on
`tSignedChain2` and arbitrary unformed payload `tRawData`, different check times `R = 14`
and `R' = 15`, and two chains forking at heights 13 and 14 while agreeing at heights `0..12`
(and `0..6 = H - 2n` via `lockstep_theft_finality`). -/
theorem lockstep_theft_joint_witness :
    tStolen 0 0 ∧ tRent 1 12 ∧
    tBlk 4 ∈ tLog 3 ∧ tBlk 4 ∉ tLog 4 ∧ tBlk 4 ∈ tChain1 ∧ tBlk 4 ∈ tChain2 ∧
    tB13Rent ∈ tLog 12 ∧ tB13Rent ∈ tChain2 ∧
    tRawData ∈ tLog 12 ∧ ¬ tFormed tRawData ∧
    tOps.verify (tReg 1 1) tRawData 1 = true ∧
    blockAt? (stripSigs tSignedChain1) 13 ≠ blockAt? (stripSigs tSignedChain2) 13 ∧
    blockAt? (stripSigs tSignedChain1) 14 ≠ blockAt? (stripSigs tSignedChain2) 14 ∧
    (∀ h, h + 2 * 4 ≤ 14 →
      blockAt? (stripSigs tSignedChain1) h = blockAt? (stripSigs tSignedChain2) h) := by
  have hStrip1 : stripSigs tSignedChain1 = tChain1 := by
    simp [tSignedChain1, stripSigs, List.map_map, Function.comp_def]
  have hStrip2 : stripSigs tSignedChain2 = tChain2 := by
    simp [tSignedChain2, stripSigs, List.map_map, Function.comp_def]
  have hVal1 : validSignedChainLock 4 tOps tReg tSignedChain1 = true := by decide
  have hVal2 : validSignedChainLock 4 tOps tReg tSignedChain2 = true := by decide
  have hHead1 : blockAt? (stripSigs tSignedChain1) 0 = some tG := by rw [hStrip1]; decide
  have hHead2 : blockAt? (stripSigs tSignedChain2) 0 = some tG := by rw [hStrip2]; decide
  have hTip1 : (stripSigs tSignedChain1).getLast? = some (tBlk 14) := by rw [hStrip1]; decide
  have hTip2 : (stripSigs tSignedChain2).getLast? = some tB15Fork := by rw [hStrip2]; decide
  have hFormed1 : ∀ B ∈ stripSigs tSignedChain1, B ≠ tG → tFormed B := by
    rw [hStrip1]
    intro B hB hne
    simp only [tChain1, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    by_cases hk0 : k = 0
    · subst hk0; exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨k, by omega, by omega, rfl⟩)
  have hFormed2 : ∀ B ∈ stripSigs tSignedChain2, B ≠ tG → tFormed B := by
    rw [hStrip2]
    intro B hB hne
    simp only [tChain2, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl
    · by_cases hk0 : k = 0
      · subst hk0; exact absurd rfl hne
      · exact Or.inr (Or.inl ⟨k, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hBlkAvail : ∀ k ≤ 14, AvailableAt tLog tG (tBlk k) 14 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl rfl
    · by_cases hk4 : k = 4
      · subst hk4; exact Or.inr ⟨3, by omega, tLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      · by_cases hk3 : k = 3
        · subst hk3; exact Or.inr ⟨3, by omega, tLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · by_cases hk12 : k = 12
          · subst hk12
            exact Or.inr ⟨12, by omega, tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
          · exact Or.inr ⟨k, by omega, tLog_mem_iff.mpr (Or.inr (Or.inr (Or.inr
              ⟨by omega, by omega, hk3, hk4, hk12, rfl⟩)))⟩
  have hAvail1 : ∀ B ∈ stripSigs tSignedChain1, AvailableAt tLog tG B 14 := by
    rw [hStrip1]
    intro B hB
    simp only [tChain1, List.mem_map, List.mem_range] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    exact hBlkAvail k (by omega)
  have hAvail2 : ∀ B ∈ stripSigs tSignedChain2, AvailableAt tLog tG B 15 := by
    rw [hStrip2]
    intro B hB
    simp only [tChain2, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hB
    rcases hB with ⟨k, hk, rfl⟩ | rfl | rfl
    · exact availableAt_mono (by omega) (hBlkAvail k (by omega))
    · exact Or.inr ⟨12, by omega, tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩
    · exact Or.inr ⟨15, by omega, tLog_mem_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hAgree : ∀ h, h + 2 * 4 ≤ 14 →
      blockAt? (stripSigs tSignedChain1) h = blockAt? (stripSigs tSignedChain2) h := by
    intro h hDeep
    exact lockstep_theft_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 7) (p := 4) (φ := 1)
      (by decide) (by rfl) tExec (by decide) tBudget (by decide) (by decide)
      hVal1 hVal2 hHead1 hHead2 hFormed1 hFormed2 hTip1 hTip2
      (by dsimp [tBlk]; omega) (by dsimp [tB15Fork]; omega)
      hAvail1 hAvail2 (by dsimp [tBlk, tB15Fork]; omega) hDeep
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    tLog_mem_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩), ?_, ?_, ?_,
    tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)), ?_,
    tLog_mem_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)),
    tFormed_not_raw, (by decide), ?_, ?_, hAgree⟩
  · intro h
    rcases tLog_mem_iff.mp h with ⟨h3, _⟩ | ⟨h12, _⟩ | ⟨h15, _⟩ | ⟨_, _, _, hn4, _, _⟩
    · omega
    · omega
    · omega
    · exact hn4 rfl
  · exact List.mem_map.mpr ⟨4, List.mem_range.mpr (by decide), rfl⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨4, List.mem_range.mpr (by decide), rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  · rw [hStrip1, hStrip2]; decide
  · rw [hStrip1, hStrip2]; decide

end LockstepTheftWitness

end MoltPetit.Model
