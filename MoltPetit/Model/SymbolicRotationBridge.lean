import Spec.SymbolicCryptoExt
import Spec.Statements
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.ExposureCert
import MoltPetit.Model.KeyRotationLoss
import MoltPetit.Model.KeyRotationLossSchedLock
import MoltPetit.Model.SchedExposure
import MoltPetit.Model.KeyStealingLockstep
import MoltPetit.Model.KeyStealingLockstepGen
import MoltPetit.Model.KeyStealingLockstepCert
import MoltPetit.Model.KeyStealingLockstepCertGen
import MoltPetit.Model.KeyStealingLockstepTimed
import MoltPetit.Model.Pass28

/-!
# Symbolic Rotation Bridge (I3 Key-Rotation + I4/I5a Mode-3 Theft)

Proves the 5 **I3** key-rotation symbolic corollaries (deriving `(C1)`–`(C3)` from
`SymbolicExecution` + `sigsOk symSigOps symRegistry` + `SymSignedChainAt`) and
the 13 **I4/I5a** Mode-3 key-theft symbolic corollaries (deriving `ChainsIdInjective`
and `SignedHashInjective` from `SymGenesisHashed` / `SymHashed` / `SymChainHashed`
while retaining `LockstepPackage*`).
-/

namespace MoltPetit.Model

/-! ## Local Helpers -/

private def SigningExecutionOn.weaken' {Adm Signed : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    SigningExecutionOn Signed exposed log G where
  honest_once _ _ _ _ hB hB' hSB hSB' hSlot hU hU' :=
    hexec.honest_once hB hB' (hSub hSB) (hSub hSB') hSlot hU hU'
  chain_order _ _ _ hB hSB hSC hC hPrev :=
    hexec.chain_order hB (hSub hSB) hSC (hC.elim Or.inl (fun h => Or.inr (hSub h))) hPrev
  id_inj _ _ hS hS' hB hB' hId :=
    hexec.id_inj hS hS' (hB.elim Or.inl (fun h => Or.inr (hSub h)))
      (hB'.elim Or.inl (fun h => Or.inr (hSub h))) hId

private def HonestClockOn.weaken' {Adm Signed : Block → Prop} {σ : Nat} {exposed : Exposure}
    {log : TimedLog}
    (hClock : HonestClockOn Adm σ exposed log)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    HonestClockOn Signed σ exposed log :=
  fun _ _ hB hSig hU => hClock hB (hSub hSig) hU

private theorem avail_of_sigsOk {n R : Nat} {Adm : Block → Prop} {exposed : Exposure}
    {G : Block} (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    {sc : SignedChain SymTerm}
    (hAdm : ∀ B ∈ stripSigs sc, B ≠ G → Adm B)
    (hSigs : sigsOk n symSigOps symRegistry sc = true)
    (hSc : SymSignedChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc) :
    ∀ B ∈ stripSigs sc, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := by
  intro B hB
  by_cases hBG : B = G
  · exact sym_availableAt_of_signedAt (gRand := hexec.gRand) hexec.hGFormed.2 (Or.inl hBG)
  · have hFormed : ∀ B' ∈ stripSigs sc, B' ≠ G →
        SymFormed (symKeyOf n) hexec.gidSeed G B' := by
      intro B' hB' hB'G
      have hF := hexec.hAdm (hAdm B' hB' hB'G)
      rwa [hKey] at hF
    have hSigned := symSignedAtNonGen_of_sigsOk hSigs hFormed hSc B hB hBG
    rw [← hKey] at hSigned
    exact sym_availableAt_of_signedAt hexec.hGFormed.2 (Or.inr hSigned)

private theorem symbolic_agreement_of_validSigs
    {n σ ℓ φ R h : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {sc sc' : SignedChain SymTerm}
    (hVS : ValidChain n (stripSigs sc))
    (hVS' : ValidChain n (stripSigs sc'))
    (hSigs : sigsOk n symSigOps symRegistry sc = true)
    (hSigs' : sigsOk n symSigOps symRegistry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hAdm : ∀ B ∈ stripSigs sc, B ≠ G → Adm B)
    (hAdm' : ∀ B ∈ stripSigs sc', B ≠ G → Adm B)
    (hSigSc : SymSignedChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc)
    (hSigSc' : SymSignedChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc')
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R ≤ tip'.slot + φ)
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h :=
  exposure_agreement_on hn hexec.toSigningExecutionOn hClock hBudget hL' hVS hVS'
    hHead hHead' hAdm hAdm'
    (avail_of_sigsOk hexec hKey hAdm hSigs hSigSc)
    (avail_of_sigsOk hexec hKey hAdm' hSigs' hSigSc')
    hTip hTip' hRecent hRecent' hDeep hDeep'

private theorem symbolic_finality_of_validSigs
    {n σ δ_s ℓ φ R R' h : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {sc sc' : SignedChain SymTerm}
    (hVS : ValidChain n (stripSigs sc))
    (hVS' : ValidChain n (stripSigs sc'))
    (hSigs : sigsOk n symSigOps symRegistry sc = true)
    (hSigs' : sigsOk n symSigOps symRegistry sc' = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hAdm : ∀ B ∈ stripSigs sc, B ≠ G → Adm B)
    (hAdm' : ∀ B ∈ stripSigs sc', B ≠ G → Adm B)
    (hSigSc : SymSignedChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc)
    (hSigSc' : SymSignedChainAt n hexec.events hexec.gidSeed hexec.gRand G R' sc')
    {tip tip' : Block}
    (hTip : (stripSigs sc).getLast? = some tip)
    (hTip' : (stripSigs sc').getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ)
    (hRecent' : R' ≤ tip'.slot + φ)
    (hHeightLe : tip.height ≤ tip'.height)
    (hDeep : h + n ≤ tip.height) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h :=
  exposure_agreement_cross_time_height_on hn hexec.toSigningExecutionOn hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm'
    (avail_of_sigsOk hexec hKey hAdm hSigs hSigSc)
    (avail_of_sigsOk hexec hKey hAdm' hSigs' hSigSc')
    hTip hTip' hRecent hRecent' hHeightLe hDeep

private theorem symHashed_of_groundedHistoryLock
    {n gidSeed : Nat} {Sig sk pk : Type} {ops : SigOps Sig sk pk}
    {registry : KeyRegistry pk} {G : Block} {cl : CertClaim} {g : Nat} {c sfx : Chain}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl g c)
    (hSfx : ∀ B ∈ sfx, SignedFormed n ops registry (SymHashed gidSeed) B) :
    ∀ B ∈ c ++ sfx, SymHashed gidSeed B := by
  intro B hB
  rcases List.mem_append.mp hB with hBc | hBs
  · exact (hc.signed B hBc).2
  · exact (hSfx B hBs).2

/-! ## I3: Symbolic Key-Rotation Corollaries (5 Theorems) -/

/-- Symbolic-crypto corollary of `keyrot_loss_agreement`. -/
theorem symbolic_keyrot_loss_agreement :
    MoltPaper.thm_symbolic_keyrot_loss_agreement := by
  intro n σ ℓ φ hn Adm exposed G hexec hKey hClock hBudget hL' R sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' h hDeep hDeep'
  rw [validSignedChainK, Bool.and_eq_true] at hVal hVal'
  exact symbolic_agreement_of_validSigs hn hexec hKey hClock hBudget hL'
    (validChainK_sound hVal.2).1 (validChainK_sound hVal'.2).1
    hVal.1 hVal'.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `keyrot_loss_finality`. -/
theorem symbolic_keyrot_loss_finality :
    MoltPaper.thm_symbolic_keyrot_loss_finality := by
  intro n σ δ_s ℓ φ hn Adm exposed G hexec hKey hClock hLag hLagLt hBudget hL' R R' sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' hHeightLe h hDeep
  rw [validSignedChainK, Bool.and_eq_true] at hVal hVal'
  exact symbolic_finality_of_validSigs hn hexec hKey hClock hLag hLagLt hBudget hL'
    (validChainK_sound hVal.2).1 (validChainK_sound hVal'.2).1
    hVal.1 hVal'.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- Symbolic-crypto corollary of `lockstep_loss_agreement`. -/
theorem symbolic_lockstep_loss_agreement :
    MoltPaper.thm_symbolic_lockstep_loss_agreement := by
  intro n σ ℓ φ hn Adm exposed G hexec hKey hClock hBudget hL' R sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' h hDeep hDeep'
  rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  exact symbolic_agreement_of_validSigs hn hexec hKey hClock hBudget hL'
    (validChainK_sound hVal.1.2).1 (validChainK_sound hVal'.1.2).1
    hVal.1.1 hVal'.1.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_loss_finality`. -/
theorem symbolic_lockstep_loss_finality :
    MoltPaper.thm_symbolic_lockstep_loss_finality := by
  intro n σ δ_s ℓ φ hn Adm exposed G hexec hKey hClock hLag hLagLt hBudget hL' R R' sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' hHeightLe h hDeep
  rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  exact symbolic_finality_of_validSigs hn hexec hKey hClock hLag hLagLt hBudget hL'
    (validChainK_sound hVal.1.2).1 (validChainK_sound hVal'.1.2).1
    hVal.1.1 hVal'.1.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- Symbolic-crypto corollary of `sched_loss_agreement`. -/
theorem symbolic_sched_loss_agreement :
    MoltPaper.thm_symbolic_sched_loss_agreement := by
  intro n σ ℓ φ schedule hn Adm exposed G hexec hKey hClock hBudget hL' R sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' h hDeep hDeep'
  have hVS := validChain_of_validSignedChainSched hVal
  have hVS' := validChain_of_validSignedChainSched hVal'
  rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  exact symbolic_agreement_of_validSigs hn hexec hKey hClock hBudget hL'
    hVS hVS' hVal.1.1 hVal'.1.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `sched_loss_finality`. -/
theorem symbolic_sched_loss_finality :
    MoltPaper.thm_symbolic_sched_loss_finality := by
  intro n σ δ_s ℓ φ schedule hn Adm exposed G hexec hKey hClock hLag hLagLt hBudget hL' R R' sc sc'
    hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' hHeightLe h hDeep
  have hVS := validChain_of_validSignedChainSched hVal
  have hVS' := validChain_of_validSignedChainSched hVal'
  rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  exact symbolic_finality_of_validSigs hn hexec hKey hClock hLag hLagLt hBudget hL'
    hVS hVS' hVal.1.1 hVal'.1.1 hHead hHead' hAdm hAdm' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- Symbolic-crypto corollary of `sched_exposure_agreement`. -/
theorem symbolic_sched_exposure_agreement :
    MoltPaper.thm_symbolic_sched_exposure_agreement := by
  intro n σ ℓ φ schedule hn Adm Controlled Stolen G hexec hKey hClock hBudget hL'
    R sc sc' hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' h hDeep hDeep'
  have hVS := validChain_of_validSignedChainSched hVal
  have hVS' := validChain_of_validSignedChainSched hVal'
  rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  have hPin : ∀ B ∈ stripSigs sc, B ≠ G → Adm B ∧ schedule B.slot ≤ B.keyIndex := by
    intro B hB hBG
    have hp := hVal.2
    rw [schedPinned, List.all_eq_true] at hp
    exact ⟨hAdm B hB hBG, of_decide_eq_true (hp B hB)⟩
  have hPin' : ∀ B ∈ stripSigs sc', B ≠ G → Adm B ∧ schedule B.slot ≤ B.keyIndex := by
    intro B hB hBG
    have hp := hVal'.2
    rw [schedPinned, List.all_eq_true] at hp
    exact ⟨hAdm' B hB hBG, of_decide_eq_true (hp B hB)⟩
  exact symbolic_agreement_of_validSigs hn hexec hKey hClock hBudget hL'
    hVS hVS' hVal.1.1 hVal'.1.1 hHead hHead' hPin hPin' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `sched_exposure_finality`. -/
theorem symbolic_sched_exposure_finality :
    MoltPaper.thm_symbolic_sched_exposure_finality := by
  intro n σ δ_s ℓ φ schedule hn Adm Controlled Stolen G hexec hKey hClock hLag hLagLt hBudget hL'
    R R' sc sc' hVal hVal' hHead hHead' hAdm hAdm' hSigSc hSigSc' tip tip'
    hTip hTip' hRecent hRecent' hHeightLe h hDeep
  have hVS := validChain_of_validSignedChainSched hVal
  have hVS' := validChain_of_validSignedChainSched hVal'
  rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true] at hVal hVal'
  have hPin : ∀ B ∈ stripSigs sc, B ≠ G → Adm B ∧ schedule B.slot ≤ B.keyIndex := by
    intro B hB hBG
    have hp := hVal.2
    rw [schedPinned, List.all_eq_true] at hp
    exact ⟨hAdm B hB hBG, of_decide_eq_true (hp B hB)⟩
  have hPin' : ∀ B ∈ stripSigs sc', B ≠ G → Adm B ∧ schedule B.slot ≤ B.keyIndex := by
    intro B hB hBG
    have hp := hVal'.2
    rw [schedPinned, List.all_eq_true] at hp
    exact ⟨hAdm' B hB hBG, of_decide_eq_true (hp B hB)⟩
  exact symbolic_finality_of_validSigs hn hexec hKey hClock hLag hLagLt hBudget hL'
    hVS hVS' hVal.1.1 hVal'.1.1 hHead hHead' hPin hPin' hSigSc hSigSc'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- Symbolic-crypto corollary of `sched_exposure_certified_agreement`. -/
theorem symbolic_sched_exposure_certified_agreement :
    MoltPaper.thm_symbolic_sched_exposure_certified_agreement := by
  intro n σ ℓ φ schedule hn Adm Controlled Stolen G hexec hKey hClock hBudget hL'
    R cl cl' s₁ s₁' srest srest' sTip sTip' hTipS hTipS'
    hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' c c' hc hc' h hDeep hDeep'
  let S := fun B =>
    SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧
    (Adm B ∧ schedule B.slot ≤ B.keyIndex)
  have hSfx : ∀ B ∈ s₁ :: srest, S B := fun B hB => by
    have hs := hSigned B hB
    refine ⟨?_, hs.2⟩
    simpa [hKey] using hs.1
  have hSfx' : ∀ B ∈ s₁' :: srest', S B := fun B hB => by
    have hs := hSigned' B hB
    refine ⟨?_, hs.2⟩
    simpa [hKey] using hs.1
  have hcG : GroundedHistory n S G cl c :=
    { valid := hc.valid
      head := hc.head
      tip := hc.tip
      tail_eq := hc.tail_eq
      len_eq := hc.len_eq
      signed := fun B hB => by
        rcases hc.signed B hB with rfl | ⟨hs1, hs2⟩
        · exact Or.inl rfl
        · have hp := hc.pinned
          rw [schedPinned, List.all_eq_true] at hp
          have hPin := of_decide_eq_true (hp B hB)
          exact Or.inr ⟨by simpa [hKey] using hs1, ⟨hs2, hPin⟩⟩ }
  have hcG' : GroundedHistory n S G cl' c' :=
    { valid := hc'.valid
      head := hc'.head
      tip := hc'.tip
      tail_eq := hc'.tail_eq
      len_eq := hc'.len_eq
      signed := fun B hB => by
        rcases hc'.signed B hB with rfl | ⟨hs1, hs2⟩
        · exact Or.inl rfl
        · have hp := hc'.pinned
          rw [schedPinned, List.all_eq_true] at hp
          have hPin := of_decide_eq_true (hp B hB)
          exact Or.inr ⟨by simpa [hKey] using hs1, ⟨hs2, hPin⟩⟩ }
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hcG.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSfx B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hcG'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSfx' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weaken' (fun _ hB => hB.2))
    (hClock.weaken' (fun _ hB => hB.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSfx hSfx' hRecent hRecent' hcG hcG' hAvail hAvail' hDeep hDeep'

/-- Symbolic-crypto corollary of `sched_exposure_certified_finality`. -/
theorem symbolic_sched_exposure_certified_finality :
    MoltPaper.thm_symbolic_sched_exposure_certified_finality := by
  intro n σ δ_s ℓ φ schedule hn Adm Controlled Stolen G hexec hKey hClock hLag hLagLt hBudget hL'
    R R' cl cl' s₁ s₁' srest srest' sTip sTip' hTipS hTipS'
    hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' c c' hc hc' hHeightLe h hDeep
  let AdmS := fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex
  have hcG : GroundedHistory n AdmS G cl c :=
    { valid := hc.valid
      head := hc.head
      tip := hc.tip
      tail_eq := hc.tail_eq
      len_eq := hc.len_eq
      signed := fun B hB => by
        rcases hc.signed B hB with rfl | ⟨_, hs2⟩
        · exact Or.inl rfl
        · have hp := hc.pinned
          rw [schedPinned, List.all_eq_true] at hp
          exact Or.inr ⟨hs2, of_decide_eq_true (hp B hB)⟩ }
  have hcG' : GroundedHistory n AdmS G cl' c' :=
    { valid := hc'.valid
      head := hc'.head
      tip := hc'.tip
      tail_eq := hc'.tail_eq
      len_eq := hc'.len_eq
      signed := fun B hB => by
        rcases hc'.signed B hB with rfl | ⟨_, hs2⟩
        · exact Or.inl rfl
        · have hp := hc'.pinned
          rw [schedPinned, List.all_eq_true] at hp
          exact Or.inr ⟨hs2, of_decide_eq_true (hp B hB)⟩ }
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · have hs1 : SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B := by
          simpa [hKey] using hSig.1
        exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hs1)
    · have hs1 : SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B := by
        simpa [hKey] using (hSigned B hBs).1
      exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hs1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B R' := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · have hs1 : SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B := by
          simpa [hKey] using hSig.1
        exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hs1)
    · have hs1 : SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B := by
        simpa [hKey] using (hSigned' B hBs).1
      exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hs1)
  exact exposure_certified_finality_on hn
    hexec.toSigningExecutionOn hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    (fun B hB => (hSigned B hB).2) (fun B hB => (hSigned' B hB).2)
    hRecent hRecent' hcG hcG' hAvail hAvail' hHeightLe hDeep

/-! ## I4/I5a: Symbolic Mode-3 Key-Theft Corollaries (13 Theorems) -/

private theorem symHashed_of_symChainHashed {gidSeed : Nat} {c : Chain}
    (h : SymChainHashed gidSeed c) : ∀ B ∈ c, SymHashed gidSeed B := fun B hB =>
  (Nat.eq_zero_or_pos B.height).elim (fun h0 => Or.inl ((h B hB).1 h0))
    (fun hp => Or.inr ((h B hB).2 hp))

/-- Symbolic-crypto corollary of `lockstepGen_recent_certified_suffix_agreement`. -/
theorem symbolic_lockstepGen_recent_certified_suffix_agreement :
    MoltPaper.thm_symbolic_lockstepGen_recent_certified_suffix_agreement := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G
    gidSeed hG Occurred hP cl cl' g g' hcl hcl' s₁ s₁' srest srest' sTip sTip'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' i i' B B' hB hB' hHeight hDeep hDeep'
  exact lockstepGen_recent_certified_suffix_agreement hn hP
    (sym_signedHashInjective_of_hashed hG)
    hcl hcl' hTipS hTipS' hLink hLinks hDense hLockS hSigned
    hLink' hLinks' hDense' hLockS' hSigned' hRecent hRecent' hB hB' hHeight hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_recent_certified_suffix_agreement`. -/
theorem symbolic_lockstep_recent_certified_suffix_agreement :
    MoltPaper.thm_symbolic_lockstep_recent_certified_suffix_agreement := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G R T
    gidSeed hG Occurred hP cl cl' g g' hcl hcl' s₁ s₁' srest srest' sTip sTip'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' i i' B B' hB hB' hHeight hDeep hDeep'
  exact lockstep_recent_certified_suffix_agreement hn hP
    (sym_signedHashInjective_of_hashed hG)
    hcl hcl' hTipS hTipS' hLink hLinks hDense hLockS hSigned
    hLink' hLinks' hDense' hLockS' hSigned' hRecent hRecent' hB hB' hHeight hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_recent_certified_history_agreement`. -/
theorem symbolic_lockstep_recent_certified_history_agreement :
    MoltPaper.thm_symbolic_lockstep_recent_certified_history_agreement := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G R T
    gidSeed c c' s₁ s₁' srest srest' hP cl cl' g g' hc hc' sTip sTip'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' k hDeep hDeep'
  have hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest') :=
    sym_chainsIdInjective_of_symHashed
      (symHashed_of_groundedHistoryLock hc hSigned)
      (symHashed_of_groundedHistoryLock hc' hSigned')
  exact lockstep_recent_certified_history_agreement hn hP hc hc'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned
    hLink' hLinks' hDense' hLockS' hSigned' hRecent hRecent' hIds hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstepGen_recent_certified_history_agreement`. -/
theorem symbolic_lockstepGen_recent_certified_history_agreement :
    MoltPaper.thm_symbolic_lockstepGen_recent_certified_history_agreement := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G
    gidSeed c c' s₁ s₁' srest srest' hP cl cl' g g' hc hc' sTip sTip'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' k hDeep hDeep'
  have hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest') :=
    sym_chainsIdInjective_of_symHashed
      (symHashed_of_groundedHistoryLock hc hSigned)
      (symHashed_of_groundedHistoryLock hc' hSigned')
  exact lockstepGen_recent_certified_history_agreement hn hP hc hc'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned
    hLink' hLinks' hDense' hLockS' hSigned' hRecent hRecent' hIds hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstepGen_recent_certified_history_agreement_two_readings`. -/
theorem symbolic_lockstepGen_recent_certified_history_agreement_two_readings :
    MoltPaper.thm_symbolic_lockstepGen_recent_certified_history_agreement_two_readings := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now now' Δ G
    gidSeed c c' s₁ s₁' srest srest' hP cl cl' g g' hc hc' sTip sTip'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' k hDeep hDeep'
  have hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest') :=
    sym_chainsIdInjective_of_symHashed
      (symHashed_of_groundedHistoryLock hc hSigned)
      (symHashed_of_groundedHistoryLock hc' hSigned')
  exact lockstepGen_recent_certified_history_agreement_two_readings hn hP hc hc'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned
    hLink' hLinks' hDense' hLockS' hSigned' hRecent hRecent' hIds hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_recent_tip_ancestor_mem`. -/
theorem symbolic_lockstep_recent_tip_ancestor_mem :
    MoltPaper.thm_symbolic_lockstep_recent_tip_ancestor_mem := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G R T
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' hHead hHead' sTip sTip'
    hTipS hTipS' hRecent hRecent' hLong hLe B hB
  exact lockstep_recent_tip_ancestor_mem_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hHead hHead' hTipS hTipS' hRecent hRecent' hLong hLe hB

/-- Symbolic-crypto corollary of `lockstepGen_recent_genesis_agreement`. -/
theorem symbolic_lockstepGen_recent_genesis_agreement :
    MoltPaper.thm_symbolic_lockstepGen_recent_genesis_agreement := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' hLong hLong'
  exact lockstepGen_recent_genesis_agreement_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hLong hLong'

/-- Symbolic-crypto corollary of `lockstepGen_recent_tip_ancestor_mem`. -/
theorem symbolic_lockstepGen_recent_tip_ancestor_mem :
    MoltPaper.thm_symbolic_lockstepGen_recent_tip_ancestor_mem := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' hLong hLe B hB
  exact lockstepGen_recent_tip_ancestor_mem_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hLong hLe hB

/-- Symbolic-crypto corollary of `lockstepGen_shared_prefix_sharp`. -/
theorem symbolic_lockstepGen_shared_prefix_sharp :
    MoltPaper.thm_symbolic_lockstepGen_shared_prefix_sharp := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' hle k B hB hDeep
  exact lockstepGen_shared_prefix_sharp_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hle hB hDeep

/-- Symbolic-crypto corollary of `lockstepGen_shared_prefix_symmetric`. -/
theorem symbolic_lockstepGen_shared_prefix_symmetric :
    MoltPaper.thm_symbolic_lockstepGen_shared_prefix_symmetric := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' h hDeep hDeep'
  exact lockstepGen_shared_prefix_symmetric_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_client_safety`. -/
theorem symbolic_lockstep_client_safety :
    MoltPaper.thm_symbolic_lockstep_client_safety := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ G R T
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' hHead hHead' sTip sTip'
    hTipS hTipS' hRecent hRecent' h hDeep hDeep'
  exact lockstep_recent_prefix_agreement_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hHead hHead' hTipS hTipS' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_client_safety_gen`. -/
theorem symbolic_lockstep_client_safety_gen :
    MoltPaper.thm_symbolic_lockstep_client_safety_gen := by
  intro n hn rosterGen Sig sk pk ops registry rented Stolen honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' h hDeep hDeep'
  exact lockstepGen_shared_prefix_symmetric_on hn hP hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `lockstep_client_safety_timed`. -/
theorem symbolic_lockstep_client_safety_timed :
    MoltPaper.thm_symbolic_lockstep_client_safety_timed := by
  intro n hn rosterGen Sig sk pk ops registry rented stolenAt honestSigned now Δ
    gidSeed sc sc' hP hVal hVal' hHashed hHashed' sTip sTip'
    hTipS hTipS' hRecent hRecent' h hDeep hDeep'
  exact lockstepGen_shared_prefix_symmetric_on hn (LockstepPackageTimed.toGen hP) hVal hVal'
    (fun X hX => ⟨Or.inl hX, symHashed_of_symChainHashed hHashed X hX⟩)
    (fun X hX => ⟨Or.inr hX, symHashed_of_symChainHashed hHashed' X hX⟩)
    (sym_chainsIdInjective_of_hashed hHashed hHashed')
    hTipS hTipS' hRecent hRecent' hDeep hDeep'

end MoltPetit.Model
