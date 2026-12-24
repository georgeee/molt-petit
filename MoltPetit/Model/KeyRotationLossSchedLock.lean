import MoltPetit.Model.KeyRotationLoss
import MoltPetit.Model.KeyStealingSchedule
import MoltPetit.Model.KeyStealingLockstepGen

/-!
# Modes 2 and 3 against key loss

The mode-2 and mode-3 analogues of `keyrot_loss_agreement`: loss changes none
of the hypotheses of the timed light-client theorem, so two chains accepted by
the scheduled validator `validSignedChainSched` (resp. the lockstep validator
`validSignedChainLock`), both recent at real slot `R`, agree at every height at
least `n` below both tips. Together with `keyrot_loss_agreement`, every
rotation mode inherits `exposure_agreement_on` when keys can be lost but not stolen.

The statements of `sched_loss_agreement` and `lockstep_loss_agreement` are
pinned in `Molt/AxiomsRotationLoss.lean`.
-/

namespace MoltPetit.Model

private lemma sched_loss_extract {n : Nat} {schedule : Nat → Nat} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop} {sc : SignedChain Sig}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B) :
    ValidChain n (stripSigs sc) ∧
    (∀ B ∈ stripSigs sc, B ≠ G → SignedDeclared n ops registry B ∧ Formed B) :=
  ⟨validChain_of_validSignedChainSched hVal,
   fun B hB hne => ⟨signedDeclared_of_mem_sched hVal hB, hFormed B hB hne⟩⟩

private lemma lock_loss_extract {n : Nat} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop} {sc : SignedChain Sig}
    (hVal : validSignedChainLock n ops registry sc = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B) :
    ValidChain n (stripSigs sc) ∧
    (∀ B ∈ stripSigs sc, B ≠ G → SignedDeclared n ops registry B ∧ Formed B) := by
  have hVS : ValidChain n (stripSigs sc) := by
    have h2 := hVal
    rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true] at h2
    exact (validChainK_sound h2.1.2).1
  exact ⟨hVS, fun B hB hne => ⟨signedDeclared_of_mem_lock hVal hB, hFormed B hB hne⟩⟩

/-- **Mode 2 against key loss: timed agreement for the scheduled validator.** -/
theorem sched_loss_agreement {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
  obtain ⟨hVS, hAdm⟩ := sched_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_loss_extract hVal' hFormed'
  exact exposure_agreement_on hn hexec hClock hBudget hL' hVS hVS'
    hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 2 against key loss: cross-time finality (by tip height).** -/
theorem sched_loss_finality {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
  obtain ⟨hVS, hAdm⟩ := sched_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_height_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- **Mode 2 against key loss: symmetric cross-time agreement.** -/
theorem sched_loss_cross_agreement {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
  obtain ⟨hVS, hAdm⟩ := sched_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 2 against key loss: slot-order cross-time finality companion.** -/
theorem sched_loss_finality_slot {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
  obtain ⟨hVS, hAdm⟩ := sched_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := sched_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hTipLe hDeep

/-- **Mode 3 against key loss: timed agreement for the lockstep validator.** -/
theorem lockstep_loss_agreement {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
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
  obtain ⟨hVS, hAdm⟩ := lock_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := lock_loss_extract hVal' hFormed'
  exact exposure_agreement_on hn hexec hClock hBudget hL' hVS hVS'
    hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 3 against key loss: cross-time finality (by tip height).** -/
theorem lockstep_loss_finality {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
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
  obtain ⟨hVS, hAdm⟩ := lock_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := lock_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_height_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- **Mode 3 against key loss: symmetric cross-time agreement.** -/
theorem lockstep_loss_cross_agreement {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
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
  obtain ⟨hVS, hAdm⟩ := lock_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := lock_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Mode 3 against key loss: slot-order cross-time finality companion.** -/
theorem lockstep_loss_finality_slot {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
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
  obtain ⟨hVS, hAdm⟩ := lock_loss_extract hVal hFormed
  obtain ⟨hVS', hAdm'⟩ := lock_loss_extract hVal' hFormed'
  exact exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hTipLe hDeep

end MoltPetit.Model
