import MoltPetit.Model.ExposureCert
import MoltPetit.Model.KeyStealingSchedule
import MoltPetit.Model.KeyStealingScheduleCert
import MoltPetit.Model.KeyRotationLossSchedLock
import Spec.Model

/-!
# Mode 2 (scheduled rotation) against theft, from `exposure_agreement_on`

Mode 2's validator admits a block only if it verifies under its declared key
version *and* that version meets the public schedule's floor:
`schedule B.slot ≤ B.keyIndex`. A key stolen before the schedule retires it can
therefore sign only stamps whose floor it still meets; once the schedule moves
past it, no validator admits what it signs.

So the custody claim (`SigningExecutionOn`) only has to hold for
*admissible* blocks (`SigningExecutionOn SchedAdmissible`), and the natural
exposure is `schedExposed`: stamp `s` is exposed at real slot `r` when its
seat is controlled at `r`, or some version of that seat's key that still meets
`s`'s floor has been stolen by `r`. The budget is the same windowed, timed
`ExposureBounded` as in `exposure_agreement_on`: a stolen key counts only for
the stamps it can still sign, and only while it is held.

Both theorems below are instances of the admissibility-restricted core
(`exposure_agreement_on`, `exposure_certified_agreement_on`).

The statements of `sched_exposure_agreement` and
`sched_exposure_certified_agreement` are pinned in `Molt/AxiomsExposureOn.lean`.
-/

namespace MoltPetit.Model

theorem schedAdmissible_of_mem_sched {Sig sk pk : Type} {n : Nat} {schedule : Nat → Nat}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {sc : SignedChain Sig}
    (h : validSignedChainSched n schedule ops registry sc = true)
    {B : Block} (hB : B ∈ stripSigs sc) :
    SchedAdmissible n schedule ops registry B := by
  obtain ⟨sb, hsbmem, rfl⟩ := List.mem_map.mp hB
  obtain ⟨hverify, hpin⟩ := rotated_key_dead_sched h hsbmem
  exact ⟨⟨sb.sig, hverify⟩, hpin⟩

theorem groundedCert_of_sched {n : Nat} {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop} {G : Block} {cl : CertClaim}
    (h : GroundedCertSched n schedule (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl) :
    GroundedCert n (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) G cl := by
  induction h with
  | genesis hG hSlot _ _ =>
    exact GroundedCert.genesis hG hSlot
  | extend cl b _ hH hS hP hSig hPin hD ih =>
    exact GroundedCert.extend cl b ih hH hS hP ⟨⟨hSig.1, hPin⟩, hSig.2⟩ hD

theorem groundedHistory_of_sched {n : Nat} {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop} {G : Block} {cl : CertClaim} {c : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl c) :
    GroundedHistory n (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) G cl c where
  valid   := hc.valid
  head    := hc.head
  tip     := hc.tip
  tail_eq := hc.tail_eq
  len_eq  := hc.len_eq
  signed  := fun B hB => by
    have hsig := hc.signed B hB
    have hpin : schedule B.slot ≤ B.keyIndex := by
      have hp := hc.pinned
      rw [schedPinned, List.all_eq_true] at hp
      have hB' := hp B hB
      rw [decide_eq_true_eq] at hB'
      exact hB'
    exact Or.inr ⟨⟨hsig.1, hpin⟩, hsig.2⟩

private lemma sched_exposure_extract {n : Nat} {schedule : Nat → Nat} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop} {sc : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B) :
    ValidChain n (stripSigs sc) ∧
    (∀ B ∈ stripSigs sc, B ≠ G → SchedAdmissible n schedule ops registry B ∧ Formed B) :=
  ⟨validChain_of_validSignedChainSched hVal,
   fun B hB hne => ⟨schedAdmissible_of_mem_sched hVal hB, hFormed B hB hne⟩⟩

/-- **Mode 2 against theft: timed agreement for the mode-2 validator.** -/
theorem sched_exposure_agreement {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R ≤ tip'.slot + φ)
    (hAvail : ∀ B ∈ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ stripSigs sc', AvailableAt log G B R)
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  obtain ⟨hVS, hAdm⟩ := sched_exposure_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_exposure_extract hVal' hFormed'
  exact exposure_agreement_on hn hexec hClock hBudget hL' hVS hVS'
    hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 2 against theft: cross-time finality (by tip height).** -/
theorem sched_exposure_finality {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R' ≤ tip'.slot + φ)
    (hAvail : ∀ B ∈ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ stripSigs sc', AvailableAt log G B R')
    (hHeightLe : tip.height ≤ tip'.height)
    {h : Nat}
    (hDeep : h + n ≤ tip.height) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  obtain ⟨hVS, hAdm⟩ := sched_exposure_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_exposure_extract hVal' hFormed'
  exact exposure_agreement_cross_time_height_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- **Mode 2 against theft: symmetric cross-time agreement.** -/
theorem sched_exposure_cross_agreement {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R' ≤ tip'.slot + φ)
    (hAvail : ∀ B ∈ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ stripSigs sc', AvailableAt log G B R')
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  obtain ⟨hVS, hAdm⟩ := sched_exposure_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_exposure_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 2 against theft: slot-order cross-time finality companion.** -/
theorem sched_exposure_finality_slot {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R' ≤ tip'.slot + φ)
    (hAvail : ∀ B ∈ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ stripSigs sc', AvailableAt log G B R')
    (hTipLe : tip.slot ≤ tip'.slot)
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  obtain ⟨hVS, hAdm⟩ := sched_exposure_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_exposure_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hTipLe hDeep

/-- **Mode 2 against theft: timed certified agreement.** The light client holds
a scheduled certificate claim whose claim is grounded in a valid history
(`GroundedHistorySched`, every grounded block pinned) plus a suffix of admissible blocks. -/
theorem sched_exposure_certified_agreement {n σ ℓ φ : Nat} {schedule : Nat → Nat}
    (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest, SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h :=
  exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent'
    (groundedHistory_of_sched hc) (groundedHistory_of_sched hc') hAvail hAvail' hDeep hDeep'

/-- **Mode 2 against theft: cross-time certified finality (by tip height).** -/
theorem sched_exposure_certified_finality {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
    (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest, SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h :=
  exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent'
    (groundedHistory_of_sched hc) (groundedHistory_of_sched hc') hAvail hAvail' hHeightLe hDeep

/-- **Mode 2 against theft: symmetric cross-time certified agreement.** -/
theorem sched_exposure_certified_cross_agreement {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
    (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest, SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h :=
  exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent'
    (groundedHistory_of_sched hc) (groundedHistory_of_sched hc') hAvail hAvail' hDeep hDeep'

/-- **Mode 2 against theft: slot-order cross-time certified finality companion.** -/
theorem sched_exposure_certified_finality_slot {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
    (hn : 1 ≤ n)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : TimedLog} {G : Block} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B)
      (schedExposed n schedule Controlled Stolen) log G)
    (hClock : HonestClockOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) σ
      (schedExposed n schedule Controlled Stolen) log)
    (hLag : HonestLagOn (fun B => SchedAdmissible n schedule ops registry B ∧ Formed B) δ_s
      (schedExposed n schedule Controlled Stolen) log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest, SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', SchedAdmissible n schedule ops registry B ∧ Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => SignedDeclared n ops registry B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hTipLe : sTip.slot ≤ sTip'.slot)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h :=
  exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent'
    (groundedHistory_of_sched hc) (groundedHistory_of_sched hc') hAvail hAvail' hTipLe hDeep

end MoltPetit.Model
