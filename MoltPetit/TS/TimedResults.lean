import MoltPetit.TS.Results
import MoltPetit.Model.ExposureCert
import Spec.Statements

/-!
# Timed certified light-client safety for the TypeScript validator

The TypeScript form of `exposure_certified_agreement`: two certified chains the TS
`validateCertifiedChain` accepts, checked by a verifier at real slot `R` within
`n` real slots of both tips, agree at every height at least `n` below both tips,
over every history the two certificates' groundings attest. The signature
assumption is the unforgeability assumption `hbridge` over `TSSigned`.

THE STATEMENT OF `ts_timed_certified_agreement` IS FIXED. Its exact type is
pinned by `Molt/AxiomsTSTimed.lean`. Prove it; do not change it.
-/

namespace MoltPetit.Model

/-- `toTSChain` is injective. -/
theorem toTSChain_injective : Function.Injective toTSChain := by
  intro c1
  induction c1 with
  | nil =>
    intro c2 h
    cases c2 with
    | nil => rfl
    | cons b rest => cases h
  | cons b1 rest1 ih =>
    intro c2 h
    cases c2 with
    | nil => cases h
    | cons b2 rest2 =>
      injection h with hslot hheight hprev hid hcontents hkey hrest
      have hrest_eq : rest1 = rest2 := ih hrest
      have hslot_eq : b1.slot = b2.slot := by exact_mod_cast hslot
      have hheight_eq : b1.height = b2.height := by exact_mod_cast hheight
      have hid_eq : b1.id = b2.id := by exact_mod_cast hid
      have hcontents_eq : b1.contentsHash = b2.contentsHash := by exact_mod_cast hcontents
      have hkey_eq : b1.keyIndex = b2.keyIndex := by exact_mod_cast hkey
      have hprev_eq : b1.prev = b2.prev := by
        match h1 : b1.prev, h2 : b2.prev with
        | none, none => rfl
        | none, some _ => rw [h1, h2] at hprev; contradiction
        | some _, none => rw [h1, h2] at hprev; contradiction
        | some p1, some p2 =>
          rw [h1, h2] at hprev
          injection hprev with hp
          injection hp with hp'
          subst hp'; rfl
      cases b1; cases b2
      dsimp at hslot_eq hheight_eq hid_eq hcontents_eq hkey_eq hprev_eq
      subst hslot_eq hheight_eq hid_eq hcontents_eq hkey_eq hprev_eq hrest_eq
      rfl

/-- `toTSClaim` is injective. -/
theorem toTSClaim_injective : Function.Injective toTSClaim := by
  intro cl1 cl2 h
  match cl1, cl2 with
  | ⟨id1, slot1, h1, tail1⟩, ⟨id2, slot2, h2, tail2⟩ =>
    simp only [toTSClaim, MoltPetit.CertClaim.mk.injEq] at h
    obtain ⟨hId, hSlot, hHeight, hTail⟩ := h
    have hTail' := toTSChain_injective hTail
    have hId' : id1 = id2 := by exact_mod_cast hId
    have hSlot' : slot1 = slot2 := by exact_mod_cast hSlot
    have hHeight' : h1 = h2 := by exact_mod_cast hHeight
    subst hId' hSlot' hHeight' hTail'
    rfl

private lemma ts_timed_certified_extract {n : Nat} {G : Block}
    {sigOps : MoltPetit.SigOps} {Formed : Block → Prop}
    {certOps : MoltPetit.CertOps}
    {h : MoltPetit.RawCertificate} {sc : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hval : MoltPetit.validateCertifiedChain n sigOps certOps
              (.cc h (toTSSigned sc)) = true)
    {s₁ : Block} {srest : Chain}
    (hsc : stripSigs sc = s₁ :: srest)
    {sTip : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hFormedS : ∀ B ∈ s₁ :: srest, Formed B)
    {cl : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl) :
    (s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId) ∧
    linksOk (s₁ :: srest) = true ∧
    (∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n) ∧
    (∀ B ∈ s₁ :: srest, TSSigned n sigOps B ∧ Formed B) := by
  obtain ⟨hcv, hsg, hsfx⟩ := ts_validateCertifiedChain_sound hval
  rw [hsc] at hsfx
  obtain ⟨cl0, hclEq, _⟩ := hUnf hcv
  have hcl0_eq : cl0 = cl := toTSClaim_injective (hclEq.symm.trans hcl)
  subst hcl0_eq
  rw [hcl] at hsfx
  have hSigned : ∀ B ∈ s₁ :: srest, TSSigned n sigOps B ∧ Formed B := by
    have hs := ts_sigsOk_signed hsg
    rw [hsc] at hs
    intro B hB
    exact ⟨hs B hB, hFormedS B hB⟩
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound hTipS hsfx
  exact ⟨hLink, hLinks, hDense, hSigned⟩

/-- **Timed certified light-client safety, TypeScript validator.** -/
theorem ts_timed_certified_agreement {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R : Nat}
    {sigOps : MoltPetit.SigOps} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ Formed B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hUnf' : certOps'.verify h' = true →
      ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hval : MoltPetit.validateCertifiedChain n sigOps certOps
              (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateCertifiedChain n sigOps certOps'
              (.cc h' (toTSSigned sc')) = true)
    {s₁ s₁' : Block} {srest srest' : Chain}
    (hsc : stripSigs sc = s₁ :: srest)
    (hsc' : stripSigs sc' = s₁' :: srest')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hFormedS : ∀ B ∈ s₁ :: srest, Formed B)
    (hFormedS' : ∀ B ∈ s₁' :: srest', Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R)
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length)
    (hDeep' : k + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  obtain ⟨hLink, hLinks, hDense, hSigned⟩ :=
    ts_timed_certified_extract hUnf hval hsc hTipS hFormedS hcl
  obtain ⟨hLink', hLinks', hDense', hSigned'⟩ :=
    ts_timed_certified_extract hUnf' hval' hsc' hTipS' hFormedS' hcl'
  exact exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Cross-time certified light-client finality (by tip height), TypeScript validator.** -/
theorem ts_timed_certified_finality {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hUnf' : certOps'.verify h' = true →
      ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hval : MoltPetit.validateCertifiedChain n sigOps certOps
              (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateCertifiedChain n sigOps certOps'
              (.cc h' (toTSSigned sc')) = true)
    {s₁ s₁' : Block} {srest srest' : Chain}
    (hsc : stripSigs sc = s₁ :: srest)
    (hsc' : stripSigs sc' = s₁' :: srest')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hFormedS : ∀ B ∈ s₁ :: srest, Formed B)
    (hFormedS' : ∀ B ∈ s₁' :: srest', Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {k : Nat}
    (hDeep : k + n ≤ sTip.height) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  obtain ⟨hLink, hLinks, hDense, hSigned⟩ :=
    ts_timed_certified_extract hUnf hval hsc hTipS hFormedS hcl
  obtain ⟨hLink', hLinks', hDense', hSigned'⟩ :=
    ts_timed_certified_extract hUnf' hval' hsc' hTipS' hFormedS' hcl'
  exact exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time certified agreement, TypeScript validator.** -/
theorem ts_timed_certified_cross_agreement {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hUnf' : certOps'.verify h' = true →
      ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hval : MoltPetit.validateCertifiedChain n sigOps certOps
              (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateCertifiedChain n sigOps certOps'
              (.cc h' (toTSSigned sc')) = true)
    {s₁ s₁' : Block} {srest srest' : Chain}
    (hsc : stripSigs sc = s₁ :: srest)
    (hsc' : stripSigs sc' = s₁' :: srest')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hFormedS : ∀ B ∈ s₁ :: srest, Formed B)
    (hFormedS' : ∀ B ∈ s₁' :: srest', Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length)
    (hDeep' : k + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  obtain ⟨hLink, hLinks, hDense, hSigned⟩ :=
    ts_timed_certified_extract hUnf hval hsc hTipS hFormedS hcl
  obtain ⟨hLink', hLinks', hDense', hSigned'⟩ :=
    ts_timed_certified_extract hUnf' hval' hsc' hTipS' hFormedS' hcl'
  exact exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time certified finality companion, TypeScript validator.** -/
theorem ts_timed_certified_finality_slot {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps} {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ Formed B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hUnf' : certOps'.verify h' = true →
      ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ Formed B) G cl)
    (hval : MoltPetit.validateCertifiedChain n sigOps certOps
              (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateCertifiedChain n sigOps certOps'
              (.cc h' (toTSSigned sc')) = true)
    {s₁ s₁' : Block} {srest srest' : Chain}
    (hsc : stripSigs sc = s₁ :: srest)
    (hsc' : stripSigs sc' = s₁' :: srest')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hFormedS : ∀ B ∈ s₁ :: srest, Formed B)
    (hFormedS' : ∀ B ∈ s₁' :: srest', Formed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ Formed B) G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hTipLe : sTip.slot ≤ sTip'.slot)
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  obtain ⟨hLink, hLinks, hDense, hSigned⟩ :=
    ts_timed_certified_extract hUnf hval hsc hTipS hFormedS hcl
  obtain ⟨hLink', hLinks', hDense', hSigned'⟩ :=
    ts_timed_certified_extract hUnf' hval' hsc' hTipS' hFormedS' hcl'
  exact exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hTipLe hDeep


theorem lengthOfSigned_toTSSigned (sc : SignedChain MoltPetit.RawSignature) :
    MoltPetit.lengthOfSigned (toTSSigned sc) = (sc.length : Int) := by
  induction sc with
  | nil => rfl
  | cons sb rest ih =>
    rw [show toTSSigned (sb :: rest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig (toTSSigned rest) from rfl]
    dsimp [MoltPetit.lengthOfSigned]
    rw [ih]
    omega

/-- Consecutive blocks of `tl` link backwards, starting from `prevId`. -/
def TSChainLinks (prevId : Nat) : Chain → Prop
  | [] => True
  | b :: tl => b.prev = some prevId ∧ TSChainLinks b.id tl

theorem ts_chainLinks_of_linksOk {s1 : Block} {tipId : Nat} :
    ∀ (tl_sub : Chain),
    s1.prev = some tipId →
    linksOk (s1 :: tl_sub) = true →
    TSChainLinks tipId (s1 :: tl_sub)
  | [], hprev, _ => ⟨hprev, trivial⟩
  | s2 :: rest, hprev, hlinks => by
    dsimp [linksOk] at hlinks
    rw [Bool.and_eq_true] at hlinks
    have hchild := of_decide_eq_true hlinks.1
    have hs2_prev := hchild.2.2
    refine ⟨hprev, ?_⟩
    exact ts_chainLinks_of_linksOk rest hs2_prev hlinks.2

theorem ts_sigsOk_cons {n : Nat} {sigOps : MoltPetit.SigOps}
    {sb : SignedBlock MoltPetit.RawSignature} {rest : SignedChain MoltPetit.RawSignature}
    (h : MoltPetit.sigsOk n sigOps (toTSSigned (sb :: rest)) = true) :
    TSSigOn n sigOps sb.block sb.sig ∧ MoltPetit.sigsOk n sigOps (toTSSigned rest) = true := by
  rw [show toTSSigned (sb :: rest) =
    .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
      sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig (toTSSigned rest) from rfl,
    MoltPetit.sigsOk] at h
  rw [Bool.and_eq_true, ts_producerForSlot] at h
  exact ⟨h.1, h.2⟩

theorem ts_idsOk_formed {n : Nat} {sigOps : MoltPetit.SigOps} {G : Block} :
    ∀ (T : Block) (ts : MoltPetit.RawSignature) (sc : SignedChain MoltPetit.RawSignature),
      TSFormed n sigOps G T →
      TSSigOn n sigOps T ts →
      MoltPetit.sigsOk n sigOps (toTSSigned sc) = true →
      MoltPetit.idsOk sigOps ts (toTSSigned sc) = true →
      TSChainLinks T.id (stripSigs sc) →
      ∀ B ∈ stripSigs sc, TSFormed n sigOps G B := by
  intro T ts sc
  induction sc generalizing T ts with
  | nil =>
    intro _ _ _ _ _ B hB
    cases hB
  | cons sb rest ih =>
    intro hT hSigT hsig hids hlinks B hB
    rw [show toTSSigned (sb :: rest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig
        (toTSSigned rest) from rfl] at hids
    dsimp [MoltPetit.idsOk] at hids
    simp only [Bool.and_eq_true, beq_iff_eq] at hids
    obtain ⟨hid, hids_rest⟩ := hids
    obtain ⟨hSig_b, hsig_rest⟩ := ts_sigsOk_cons hsig
    obtain ⟨hprev, hlinks_rest⟩ := hlinks
    have hb_formed : TSFormed n sigOps G sb.block :=
      TSFormed.step hT hSigT hprev hid
    simp only [stripSigs, List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_rest
    · exact hb_formed
    · exact ih sb.block sb.sig hb_formed hSig_b hsig_rest hids_rest hlinks_rest B hB_rest

private theorem getD_getLast_cons {g tip : Block} {rest : Chain}
    (f : Block → Nat) (hTip : (g :: rest).getLast? = some tip) :
    ((rest.getLast?.map f).getD (f g)) = f tip := by
  cases rest with
  | nil =>
    simp at hTip
    simp [hTip]
  | cons b2 rest2 =>
    rw [List.getLast?_cons_cons] at hTip
    simp [hTip]

private lemma ts_deployed_extract
    {n φ : Nat} {G : Block} {R : Nat} {sigOps : MoltPetit.SigOps}
    {Δ now lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    {certOps : MoltPetit.CertOps}
    {h : MoltPetit.RawCertificate} {sc : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
        TSTipSigned n sigOps G cl (certOps.tipSig h))
    (hval : MoltPetit.validateDeployed n now Δ lead sigOps certOps
      (.cc h (toTSSigned sc)) = true)
    {cl : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl) :
    ∃ (sb : SignedBlock MoltPetit.RawSignature) (sbrest : SignedChain MoltPetit.RawSignature)
      (sTip : Block),
      sc = sb :: sbrest ∧
      (sb.block :: stripSigs sbrest).getLast? = some sTip ∧
      MoltPetit.validateCertifiedChain n sigOps certOps (.cc h (toTSSigned (sb :: sbrest))) = true ∧
      R ≤ sTip.slot + φ ∧
      (∀ B ∈ sb.block :: stripSigs sbrest, TSFormed n sigOps G B) ∧
      (sb.block.height = cl.tipHeight + 1 ∧ cl.tipSlot < sb.block.slot ∧
        sb.block.prev = some cl.tipId) ∧
      linksOk (sb.block :: stripSigs sbrest) = true ∧
      (∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ sb.block :: stripSigs sbrest) u n) ∧
      (∀ B ∈ sb.block :: stripSigs sbrest, TSSigned n sigOps B ∧ TSFormed n sigOps G B) := by
  dsimp [MoltPetit.validateDeployed] at hval
  simp only [Bool.and_eq_true] at hval
  obtain ⟨⟨⟨⟨hvalCC, hlen⟩, hids⟩, hrec⟩, -⟩ := hval
  have hlen_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc) := of_decide_eq_true hlen
  rw [lengthOfSigned_toTSSigned] at hlen_int
  have hlen_sc : 0 < sc.length := by omega
  have hsc_ne : sc ≠ [] := fun h_nil => by subst h_nil; simp at hlen_sc
  obtain ⟨sb, sbrest, rfl⟩ := List.exists_cons_of_ne_nil hsc_ne
  let s₁ := sb.block
  let srest := stripSigs sbrest
  have ⟨sTip, hTipS⟩ : ∃ t, (s₁ :: srest).getLast? = some t := by
    cases h_t : (s₁ :: srest).getLast? with
    | some t => exact ⟨t, rfl⟩
    | none => simp at h_t
  obtain ⟨hcv, hsig, hsfx⟩ := ts_validateCertifiedChain_sound hvalCC
  obtain ⟨cl0, hcl0_eq, _, hTipSig⟩ := hUnf hcv
  have hcl_same : cl0 = cl := toTSClaim_injective (hcl0_eq.symm.trans hcl)
  cases hcl_same
  obtain ⟨T, hT_id, -, -, hT_formed, hT_sig⟩ := hTipSig
  rw [hcl] at hsfx
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound hTipS hsfx
  have hs1_prev : s₁.prev = some T.id := by rw [hLink.2.2, hT_id]
  have hlinks : TSChainLinks T.id (s₁ :: srest) :=
    ts_chainLinks_of_linksOk srest hs1_prev hLinks
  have hFormedS : ∀ B ∈ s₁ :: srest, TSFormed n sigOps G B := fun B hB =>
    ts_idsOk_formed T (certOps.tipSig h) (sb :: sbrest) hT_formed hT_sig hsig hids hlinks B hB
  have hSigned : ∀ B ∈ s₁ :: srest, TSSigned n sigOps B ∧ TSFormed n sigOps G B := by
    have hs := ts_sigsOk_signed hsig
    intro B hB
    exact ⟨hs B hB, hFormedS B hB⟩
  have hRecent : R ≤ sTip.slot + φ := by
    simp only [MoltPetit.recentOk] at hrec
    have hrec_le :
        now ≤ MoltPetit.tipSlotFrom (certOps.claim h).tipSlot
          (MoltPetit.stripSigs (toTSSigned (sb :: sbrest))) + Δ :=
      of_decide_eq_true hrec
    rw [show toTSSigned (sb :: sbrest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig
        (toTSSigned sbrest) from rfl] at hrec_le
    dsimp [MoltPetit.stripSigs, MoltPetit.tipSlotFrom] at hrec_le
    rw [ts_stripSigs, ts_tipSlotFrom, getD_getLast_cons Block.slot hTipS] at hrec_le
    omega
  exact ⟨sb, sbrest, sTip, rfl, hTipS, hvalCC, hRecent, hFormedS, hLink, hLinks, hDense, hSigned⟩

/-- **Deployed certified light-client safety, TypeScript validator.** -/
theorem ts_deployed_agreement : MoltPaper.thm_ts_deployed_agreement := by
  intro σ ℓ φ n hn exposed log G R R' sigOps hexec hClock hBudget hL'
        Δ now now' lead hClk hClk' certOps certOps' h h' sc sc'
        hUnf hUnf' hval hval' cl cl' hcl hcl' c c' hc hc' hAvail hAvail' k hDeep hDeep'
  have hClk_max : (max R R' : Nat) + Δ ≤ now + φ := by rw [Nat.cast_max]; exact hClk
  have hClk'_max : (max R R' : Nat) + Δ ≤ now' + φ := by rw [Nat.cast_max]; exact hClk'
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, hvalCC, hRecent, hFormedS, _, _, _, _⟩ :=
    ts_deployed_extract hClk_max hUnf hval hcl
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', hvalCC', hRecent', hFormedS', _, _, _, _⟩ :=
    ts_deployed_extract hClk'_max hUnf' hval' hcl'
  have hUnf_w : certOps.verify h = true →
      ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl :=
    fun hcv => let ⟨cl_u, h1, h2, _⟩ := hUnf hcv; ⟨cl_u, h1, h2⟩
  have hUnf'_w : certOps'.verify h' = true →
      ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl :=
    fun hcv => let ⟨cl_u, h1, h2, _⟩ := hUnf' hcv; ⟨cl_u, h1, h2⟩
  have hAvail_max : ∀ B ∈ c ++ sb.block :: stripSigs sbrest,
      AvailableAt log G B (max R R') :=
    fun B hB => availableAt_mono (le_max_left R R') (hAvail B hB)
  have hAvail'_max : ∀ B ∈ c' ++ sb'.block :: stripSigs sbrest',
      AvailableAt log G B (max R R') :=
    fun B hB => availableAt_mono (le_max_right R R') (hAvail' B hB)
  exact ts_timed_certified_agreement hn hexec hClock hBudget hL'
    hUnf_w hUnf'_w hvalCC hvalCC' rfl rfl hTipS hTipS' hFormedS hFormedS'
    hRecent hRecent' hcl hcl' hc hc' hAvail_max hAvail'_max hDeep hDeep'

/-- **Cross-time deployed certified finality (by tip height), TypeScript validator.** -/
theorem ts_deployed_finality : MoltPaper.thm_ts_deployed_finality := by
  intro σ δ_s ℓ φ n hn exposed log G R R' sigOps hexec hClock hLag hLagLt hBudget hL'
        Δ now now' lead hClk hClk' certOps certOps' h h' sc sc'
        hUnf hUnf' hval hval' cl cl' hcl hcl' c c' hc hc' hAvail hAvail' hHeightLe k hDeep
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, _, hRecent, _, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_extract hClk hUnf hval hcl
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', _, hRecent', _, hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_extract hClk' hUnf' hval' hcl'
  have hTipFull : (c ++ sb.block :: stripSigs sbrest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]; rfl
  have hTipFull' : (c' ++ sb'.block :: stripSigs sbrest').getLast? = some sTip' := by
    rw [List.getLast?_append, hTipS']; rfl
  have hTH : tipHeightD (c ++ sb.block :: stripSigs sbrest) = sTip.height := by
    simp [tipHeightD, hTipFull]
  have hTH' : tipHeightD (c' ++ sb'.block :: stripSigs sbrest') = sTip'.height := by
    simp [tipHeightD, hTipFull']
  rw [show stripSigs (sb :: sbrest) = sb.block :: stripSigs sbrest from rfl] at hHeightLe hDeep ⊢
  rw [show stripSigs (sb' :: sbrest') = sb'.block :: stripSigs sbrest' from rfl] at hHeightLe ⊢
  rw [hTH, hTH'] at hHeightLe
  rw [hTH] at hDeep
  exact exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time deployed certified agreement, TypeScript validator.** -/
theorem ts_deployed_cross_agreement : MoltPaper.thm_ts_deployed_cross_agreement := by
  intro σ δ_s ℓ φ n hn exposed log G R R' sigOps hexec hClock hLag hLagLt hBudget hL'
        Δ now now' lead hClk hClk' certOps certOps' h h' sc sc'
        hUnf hUnf' hval hval' cl cl' hcl hcl' c c' hc hc' hAvail hAvail' k hDeep hDeep'
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, _, hRecent, _, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_extract hClk hUnf hval hcl
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', _, hRecent', _, hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_extract hClk' hUnf' hval' hcl'
  exact exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time deployed certified finality companion, TypeScript validator.** -/
theorem ts_deployed_finality_slot : MoltPaper.thm_ts_deployed_finality_slot := by
  intro σ δ_s ℓ φ n hn exposed log G R R' sigOps hexec hClock hLag hLagLt hBudget hL'
        Δ now now' lead hClk hClk' certOps certOps' h h' sc sc'
        hUnf hUnf' hval hval' cl cl' hcl hcl' c c' hc hc' hAvail hAvail' hTipLe k hDeep
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, _, hRecent, _, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_extract hClk hUnf hval hcl
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', _, hRecent', _, hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_extract hClk' hUnf' hval' hcl'
  have hTipFull : (c ++ sb.block :: stripSigs sbrest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]; rfl
  have hTipFull' : (c' ++ sb'.block :: stripSigs sbrest').getLast? = some sTip' := by
    rw [List.getLast?_append, hTipS']; rfl
  have hTS : tipSlotD (c ++ sb.block :: stripSigs sbrest) = sTip.slot := by
    simp [tipSlotD, hTipFull]
  have hTS' : tipSlotD (c' ++ sb'.block :: stripSigs sbrest') = sTip'.slot := by
    simp [tipSlotD, hTipFull']
  rw [show stripSigs (sb :: sbrest) = sb.block :: stripSigs sbrest from rfl] at hTipLe hDeep ⊢
  rw [show stripSigs (sb' :: sbrest') = sb'.block :: stripSigs sbrest' from rfl] at hTipLe ⊢
  rw [hTS, hTS'] at hTipLe
  exact exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hTipLe hDeep

end MoltPetit.Model
