import MoltPetit.TS.TimedResults

/-!
# Pinned statement and axiom audit for the TypeScript timed certified theorem

The `example` fixes the exact type of
`MoltPetit.Model.ts_timed_certified_agreement`; the guard fails the build if the
proof is incomplete or uses any non-classical axiom.
-/

open MoltPetit.Model in
example {σ ℓ φ : Nat}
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
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k :=
  ts_timed_certified_agreement hn hexec hClock hBudget hL' hUnf hUnf' hval hval' hsc hsc' hTipS hTipS' hFormedS hFormedS' hRecent hRecent' hcl hcl' hc hc' hAvail hAvail' hDeep hDeep'

/-- info: 'MoltPetit.Model.ts_timed_certified_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_timed_certified_agreement

/-- info: 'MoltPetit.Model.ts_timed_certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_timed_certified_finality

/-- info: 'MoltPetit.Model.ts_deployed_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_deployed_finality
