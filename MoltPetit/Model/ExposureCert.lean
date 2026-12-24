import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.Grounded

/-!
# Certified light-client safety under key exposure

The certificate form of `exposure_agreement`: what a light client
actually holds is a recursive certificate claim plus a suffix of signed blocks.
Every history the certificate's grounding attests, extended by its suffix, agrees
with the other presentation's at every height that is at least `n` below both
tips. No block needs to be *exposed* in either suffix: the conclusion is about the
attested histories themselves.

The signature bridge `hbridge` is the unforgeability assumption (ideal signatures;
EUF-CMA for a concrete scheme): a signature the verifier accepts at real slot `R`
was produced (logged) at some real slot no later than `R`.

The statement of `exposure_certified_agreement` is pinned in
`Molt/AxiomsExposureCert.lean`.
-/

namespace MoltPetit.Model

private lemma cert_chain_extract {n : Nat} {Signed : Block → Prop} {G : Block}
    {cl : CertClaim} {s₁ : Block} {srest : Chain} {sTip : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    {c : Chain} (hc : GroundedHistory n Signed G cl c) :
    ValidChain n (c ++ s₁ :: srest) ∧
    blockAt? (c ++ s₁ :: srest) 0 = some G ∧
    (c ++ s₁ :: srest).getLast? = some sTip ∧
    (∀ B ∈ c ++ s₁ :: srest, B ≠ G → Signed B) := by
  have hVS : ValidChain n (c ++ s₁ :: srest) :=
    validChain_sound (grounded_suffix_history_of hc hTipS hLink hLinks hDense)
  have hcLen : 0 < c.length := by
    have := hc.len_eq
    omega
  have hHead : blockAt? (c ++ s₁ :: srest) 0 = some G := by
    unfold blockAt?
    rw [List.getElem?_append_left hcLen]
    exact hc.head
  have hTip : (c ++ s₁ :: srest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]
    rfl
  have hAdm : ∀ B ∈ c ++ s₁ :: srest, B ≠ G → Signed B := by
    intro B hB hBG
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · contradiction
      · exact hSig
    · exact hSigned B hBs
  exact ⟨hVS, hHead, hTip, hAdm⟩

/-- **Timed certified light-client safety.** -/
theorem exposure_certified_agreement {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hClock : HonestClock σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Signed : Block → Prop} {R : Nat}
    {cl cl' : CertClaim}
    (hcl : GroundedCert n Signed G cl)
    (hcl' : GroundedCert n Signed G cl')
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
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  obtain ⟨hVS, hHead, hTip, _⟩ := cert_chain_extract hTipS hLink hLinks hDense hSigned hc
  obtain ⟨hVS', hHead', hTip', _⟩ := cert_chain_extract hTipS' hLink' hLinks' hDense' hSigned' hc'
  exact exposure_agreement hn hexec hClock hBudget hL' hVS hVS'
    hHead hHead' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Timed certified light-client safety, admissibility-restricted.** Custody and
the honest clock are assumed only for blocks satisfying `Signed`. -/
theorem exposure_certified_agreement_on {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  obtain ⟨hVS, hHead, hTip, hAdm⟩ := cert_chain_extract hTipS hLink hLinks hDense hSigned hc
  obtain ⟨hVS', hHead', hTip', hAdm'⟩ := cert_chain_extract hTipS' hLink' hLinks' hDense' hSigned' hc'
  exact exposure_agreement_on hn hexec hClock hBudget hL' hVS hVS'
    hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Cross-time certified light-client finality (by tip height).**
If a light client accepts a certified chain at real time `R` with tip height `H = sTip.height`
and `h + n ≤ H` (in particular `h = H - n` when `n ≤ H`), then its block at height `h`
agrees with ANY recent certified chain accepted at ANY real time `R'` whose tip height is at
least `H` (`sTip.height ≤ sTip'.height`), under `ExposureBounded n ℓ φ` with `φ` independent
of `|R' - R|`, provided unexposed honest blocks satisfy `HonestLagOn` with `δ_s < φ`. -/
theorem exposure_certified_finality_on {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  obtain ⟨hVS, hHead, hTip, hAdm⟩ := cert_chain_extract hTipS hLink hLinks hDense hSigned hc
  obtain ⟨hVS', hHead', hTip', hAdm'⟩ := cert_chain_extract hTipS' hLink' hLinks' hDense' hSigned' hc'
  exact exposure_agreement_cross_time_height_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- **Symmetric cross-time certified light-client agreement.**
Two recent certified chains accepted at arbitrary real times `R, R'` agree at every height
`h` at least `n` below both tips, provided `HonestLagOn` holds with `δ_s < φ`. -/
theorem exposure_certified_cross_agreement_on {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  obtain ⟨hVS, hHead, hTip, hAdm⟩ := cert_chain_extract hTipS hLink hLinks hDense hSigned hc
  obtain ⟨hVS', hHead', hTip', hAdm'⟩ := cert_chain_extract hTipS' hLink' hLinks' hDense' hSigned' hc'
  exact exposure_agreement_cross_time_on hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- **Slot-order cross-time certified light-client finality companion.**
If `sTip.slot ≤ sTip'.slot` and `h + n < (c ++ s₁ :: srest).length`, agreement holds
across arbitrary time gaps `R, R'` without a depth premise on the second chain. -/
theorem exposure_certified_finality_slot_on {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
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
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hTipLe : sTip.slot ≤ sTip'.slot)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  obtain ⟨hVS, hHead, hTip, hAdm⟩ := cert_chain_extract hTipS hLink hLinks hDense hSigned hc
  obtain ⟨hVS', hHead', hTip', hAdm'⟩ := cert_chain_extract hTipS' hLink' hLinks' hDense' hSigned' hc'
  exact exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
    hVS hVS' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hTipLe hDeep

end MoltPetit.Model
