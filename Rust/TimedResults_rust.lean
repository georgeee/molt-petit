import Rust.Results_rust
import MoltPetit.Model.ExposureCert

/-!
# Timed certified light-client safety for the shipped Rust validator

The Rust form of `MoltPetit.Model.exposure_certified_agreement`: two certified
chains the Rust `validate_certified_chain` accepts, checked by a verifier at
real slot `R` within `n` real slots of both tips, agree at every height that
is at least `n` below both tips, over every history the two certificates'
groundings attest. No exposure hypothesis, no `SigUnforgeableRecent` residue:
the signature assumption is the unforgeability assumption `hbridge` over the
Rust signature predicate.

THE STATEMENT OF `rust_timed_certified_agreement` IS FIXED. Its exact type is
pinned by `Rust/AxiomsTimed.lean`. Prove it; do not change it.
-/

open Aeneas Std Result

namespace Rust

/-- `GroundedHistory` is monotone in its signature predicate. -/
theorem groundedHistory_mono {n : Nat} {S₁ S₂ : MoltPetit.Model.Block → Prop}
    {G : MoltPetit.Model.Block} (hmono : ∀ b, S₁ b → S₂ b)
    {cl : MoltPetit.Model.CertClaim} {c : MoltPetit.Model.Chain}
    (hc : MoltPetit.Model.GroundedHistory n S₁ G cl c) :
    MoltPetit.Model.GroundedHistory n S₂ G cl c :=
  ⟨hc.valid, hc.head, hc.tip, hc.tail_eq, hc.len_eq,
   fun B hB => match hc.signed B hB with
     | Or.inl hG => Or.inl hG
     | Or.inr hS => Or.inr (hmono B hS)⟩

private lemma rust_timed_certified_extract
    {n : Std.U64} {C} (I : molt_petit.Crypto C) (crypto : C)
    {G : MoltPetit.Model.Block} {Formed : MoltPetit.Model.Block → Prop}
    {S : MoltPetit.Model.Block → Prop}
    (hSub : ∀ b, (RustSigned I crypto n b ∧ Formed b) → S b)
    {cert : molt_petit.Hash} {suffix : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl))
    (hval : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    {sr1 : molt_petit.Block} {srtl : molt_petit.Chain}
    (hstr : molt_petit.strip_sigs suffix = ok (.Cons sr1 srtl))
    {sTip : MoltPetit.Model.Block}
    (hTipS : (toModelBlock sr1 :: toModelChain srtl).getLast? = some sTip)
    (hFormedS : ∀ B ∈ toModelBlock sr1 :: toModelChain srtl, Formed B)
    {cl : molt_petit.CertClaim}
    (hcl : I.cert_claim crypto cert = ok cl)
    {c : MoltPetit.Model.Chain}
    (hc : MoltPetit.Model.GroundedHistory n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl) c) :
    ((toModelBlock sr1).height = (toModelClaim cl).tipHeight + 1 ∧
      (toModelClaim cl).tipSlot < (toModelBlock sr1).slot ∧
      (toModelBlock sr1).prev = some (toModelClaim cl).tipId) ∧
    MoltPetit.Model.linksOk (toModelBlock sr1 :: toModelChain srtl) = true ∧
    (∀ u : Nat, ((toModelClaim cl).tipSlot : Int) + 2 - n.val ≤ (u : Int) →
      u + n.val ≤ sTip.slot + 1 →
      MoltPetit.Model.quorum n.val ≤
        MoltPetit.Model.windowCount ((toModelClaim cl).tail ++ toModelBlock sr1 :: toModelChain srtl) u n.val) ∧
    (∀ B ∈ toModelBlock sr1 :: toModelChain srtl, S B) ∧
    MoltPetit.Model.GroundedHistory n.val S G (toModelClaim cl) c := by
  obtain ⟨cl0, stripped, hcl0, hstrip, hcv, hsg, hsfx⟩ :=
    validate_certified_chain_sound hval
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip
  rw [hcl] at hcl0; injection hcl0 with hcl0; subst hcl0
  obtain ⟨clm, hclEq, _⟩ := hUnf hcv
  rw [hcl] at hclEq; injection hclEq with hclEq; subst hclEq
  have hSigned0 := sigs_ok_signed suffix hsg hstr
  rw [toModelChain_cons] at hSigned0
  have hSigned : ∀ B ∈ toModelBlock sr1 :: toModelChain srtl, S B :=
    fun B hB => hSub B ⟨hSigned0 B hB, hFormedS B hB⟩
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound hTipS hsfx
  exact ⟨hLink, hLinks, hDense, hSigned, groundedHistory_mono hSub hc⟩

/-- **Timed certified light-client safety, Rust validator.** -/
theorem rust_timed_certified_agreement {σ ℓ φ : Nat}
    {n : Std.U64} (hn : 1 ≤ n.val)
    {C} (I : molt_petit.Crypto C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : MoltPetit.Model.Block} {R : Nat}
    {Formed : MoltPetit.Model.Block → Prop}
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) exposed log G)
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {cert cert' : molt_petit.Hash} {suffix suffix' : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl))
    (hUnf' : I.cert_verify crypto' cert' = ok true →
      ∃ cl, I.cert_claim crypto' cert' = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => RustSigned I crypto' n B ∧ Formed B) G (toModelClaim cl))
    (hval  : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    (hval' : molt_petit.validate_certified_chain I n crypto' (.CC cert' suffix') = ok true)
    {sr1 sr1' : molt_petit.Block} {srtl srtl' : molt_petit.Chain}
    (hstr  : molt_petit.strip_sigs suffix  = ok (.Cons sr1 srtl))
    (hstr' : molt_petit.strip_sigs suffix' = ok (.Cons sr1' srtl'))
    {sTip sTip' : MoltPetit.Model.Block}
    (hTipS  : (toModelBlock sr1  :: toModelChain srtl).getLast?  = some sTip)
    (hTipS' : (toModelBlock sr1' :: toModelChain srtl').getLast? = some sTip')
    (hFormedS  : ∀ B ∈ toModelBlock sr1  :: toModelChain srtl,  Formed B)
    (hFormedS' : ∀ B ∈ toModelBlock sr1' :: toModelChain srtl', Formed B)
    (hRecent  : R ≤ sTip.slot  + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {cl cl' : molt_petit.CertClaim}
    (hcl  : I.cert_claim crypto  cert  = ok cl)
    (hcl' : I.cert_claim crypto' cert' = ok cl')
    {c c' : MoltPetit.Model.Chain}
    (hc  : MoltPetit.Model.GroundedHistory n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl) c)
    (hc' : MoltPetit.Model.GroundedHistory n.val
      (fun B => RustSigned I crypto' n B ∧ Formed B) G
      (toModelClaim cl') c')
    (hAvail  : ∀ B ∈ c  ++ toModelBlock sr1  :: toModelChain srtl,  MoltPetit.Model.AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ toModelBlock sr1' :: toModelChain srtl', MoltPetit.Model.AvailableAt log G B R)
    {h : Nat}
    (hDeep  : h + n.val < (c  ++ toModelBlock sr1  :: toModelChain srtl).length)
    (hDeep' : h + n.val < (c' ++ toModelBlock sr1' :: toModelChain srtl').length) :
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
      MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h := by
  obtain ⟨hLink, hLinks, hDense, hSigned, hc0⟩ :=
    rust_timed_certified_extract I crypto
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inl h.1, h.2⟩)
      hUnf hval hstr hTipS hFormedS hcl hc
  obtain ⟨hLink', hLinks', hDense', hSigned', hc0'⟩ :=
    rust_timed_certified_extract I crypto'
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inr h.1, h.2⟩)
      hUnf' hval' hstr' hTipS' hFormedS' hcl' hc'
  exact MoltPetit.Model.exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc0 hc0' hAvail hAvail' hDeep hDeep'

/-- **Cross-time certified light-client finality (by tip height), Rust validator.** -/
theorem rust_timed_certified_finality {σ δ_s ℓ φ : Nat}
    {n : Std.U64} (hn : 1 ≤ n.val)
    {C} (I : molt_petit.Crypto C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : MoltPetit.Model.Block} {R R' : Nat}
    {Formed : MoltPetit.Model.Block → Prop}
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) exposed log G)
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {cert cert' : molt_petit.Hash} {suffix suffix' : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl))
    (hUnf' : I.cert_verify crypto' cert' = ok true →
      ∃ cl, I.cert_claim crypto' cert' = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => RustSigned I crypto' n B ∧ Formed B) G (toModelClaim cl))
    (hval  : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    (hval' : molt_petit.validate_certified_chain I n crypto' (.CC cert' suffix') = ok true)
    {sr1 sr1' : molt_petit.Block} {srtl srtl' : molt_petit.Chain}
    (hstr  : molt_petit.strip_sigs suffix  = ok (.Cons sr1 srtl))
    (hstr' : molt_petit.strip_sigs suffix' = ok (.Cons sr1' srtl'))
    {sTip sTip' : MoltPetit.Model.Block}
    (hTipS  : (toModelBlock sr1  :: toModelChain srtl).getLast?  = some sTip)
    (hTipS' : (toModelBlock sr1' :: toModelChain srtl').getLast? = some sTip')
    (hFormedS  : ∀ B ∈ toModelBlock sr1  :: toModelChain srtl,  Formed B)
    (hFormedS' : ∀ B ∈ toModelBlock sr1' :: toModelChain srtl', Formed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : molt_petit.CertClaim}
    (hcl  : I.cert_claim crypto  cert  = ok cl)
    (hcl' : I.cert_claim crypto' cert' = ok cl')
    {c c' : MoltPetit.Model.Chain}
    (hc  : MoltPetit.Model.GroundedHistory n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl) c)
    (hc' : MoltPetit.Model.GroundedHistory n.val
      (fun B => RustSigned I crypto' n B ∧ Formed B) G
      (toModelClaim cl') c')
    (hAvail  : ∀ B ∈ c  ++ toModelBlock sr1  :: toModelChain srtl,  MoltPetit.Model.AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ toModelBlock sr1' :: toModelChain srtl', MoltPetit.Model.AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n.val ≤ sTip.height) :
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
      MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h := by
  obtain ⟨hLink, hLinks, hDense, hSigned, hc0⟩ :=
    rust_timed_certified_extract I crypto
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inl h.1, h.2⟩)
      hUnf hval hstr hTipS hFormedS hcl hc
  obtain ⟨hLink', hLinks', hDense', hSigned', hc0'⟩ :=
    rust_timed_certified_extract I crypto'
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inr h.1, h.2⟩)
      hUnf' hval' hstr' hTipS' hFormedS' hcl' hc'
  exact MoltPetit.Model.exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc0 hc0' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time certified agreement, Rust validator.** -/
theorem rust_timed_certified_cross_agreement {σ δ_s ℓ φ : Nat}
    {n : Std.U64} (hn : 1 ≤ n.val)
    {C} (I : molt_petit.Crypto C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : MoltPetit.Model.Block} {R R' : Nat}
    {Formed : MoltPetit.Model.Block → Prop}
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) exposed log G)
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {cert cert' : molt_petit.Hash} {suffix suffix' : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl))
    (hUnf' : I.cert_verify crypto' cert' = ok true →
      ∃ cl, I.cert_claim crypto' cert' = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => RustSigned I crypto' n B ∧ Formed B) G (toModelClaim cl))
    (hval  : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    (hval' : molt_petit.validate_certified_chain I n crypto' (.CC cert' suffix') = ok true)
    {sr1 sr1' : molt_petit.Block} {srtl srtl' : molt_petit.Chain}
    (hstr  : molt_petit.strip_sigs suffix  = ok (.Cons sr1 srtl))
    (hstr' : molt_petit.strip_sigs suffix' = ok (.Cons sr1' srtl'))
    {sTip sTip' : MoltPetit.Model.Block}
    (hTipS  : (toModelBlock sr1  :: toModelChain srtl).getLast?  = some sTip)
    (hTipS' : (toModelBlock sr1' :: toModelChain srtl').getLast? = some sTip')
    (hFormedS  : ∀ B ∈ toModelBlock sr1  :: toModelChain srtl,  Formed B)
    (hFormedS' : ∀ B ∈ toModelBlock sr1' :: toModelChain srtl', Formed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : molt_petit.CertClaim}
    (hcl  : I.cert_claim crypto  cert  = ok cl)
    (hcl' : I.cert_claim crypto' cert' = ok cl')
    {c c' : MoltPetit.Model.Chain}
    (hc  : MoltPetit.Model.GroundedHistory n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl) c)
    (hc' : MoltPetit.Model.GroundedHistory n.val
      (fun B => RustSigned I crypto' n B ∧ Formed B) G
      (toModelClaim cl') c')
    (hAvail  : ∀ B ∈ c  ++ toModelBlock sr1  :: toModelChain srtl,  MoltPetit.Model.AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ toModelBlock sr1' :: toModelChain srtl', MoltPetit.Model.AvailableAt log G B R')
    {h : Nat}
    (hDeep  : h + n.val < (c  ++ toModelBlock sr1  :: toModelChain srtl).length)
    (hDeep' : h + n.val < (c' ++ toModelBlock sr1' :: toModelChain srtl').length) :
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
      MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h := by
  obtain ⟨hLink, hLinks, hDense, hSigned, hc0⟩ :=
    rust_timed_certified_extract I crypto
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inl h.1, h.2⟩)
      hUnf hval hstr hTipS hFormedS hcl hc
  obtain ⟨hLink', hLinks', hDense', hSigned', hc0'⟩ :=
    rust_timed_certified_extract I crypto'
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inr h.1, h.2⟩)
      hUnf' hval' hstr' hTipS' hFormedS' hcl' hc'
  exact MoltPetit.Model.exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc0 hc0' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time certified finality companion, Rust validator.** -/
theorem rust_timed_certified_finality_slot {σ δ_s ℓ φ : Nat}
    {n : Std.U64} (hn : 1 ≤ n.val)
    {C} (I : molt_petit.Crypto C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : MoltPetit.Model.Block} {R R' : Nat}
    {Formed : MoltPetit.Model.Block → Prop}
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) exposed log G)
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {cert cert' : molt_petit.Hash} {suffix suffix' : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl))
    (hUnf' : I.cert_verify crypto' cert' = ok true →
      ∃ cl, I.cert_claim crypto' cert' = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => RustSigned I crypto' n B ∧ Formed B) G (toModelClaim cl))
    (hval  : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    (hval' : molt_petit.validate_certified_chain I n crypto' (.CC cert' suffix') = ok true)
    {sr1 sr1' : molt_petit.Block} {srtl srtl' : molt_petit.Chain}
    (hstr  : molt_petit.strip_sigs suffix  = ok (.Cons sr1 srtl))
    (hstr' : molt_petit.strip_sigs suffix' = ok (.Cons sr1' srtl'))
    {sTip sTip' : MoltPetit.Model.Block}
    (hTipS  : (toModelBlock sr1  :: toModelChain srtl).getLast?  = some sTip)
    (hTipS' : (toModelBlock sr1' :: toModelChain srtl').getLast? = some sTip')
    (hFormedS  : ∀ B ∈ toModelBlock sr1  :: toModelChain srtl,  Formed B)
    (hFormedS' : ∀ B ∈ toModelBlock sr1' :: toModelChain srtl', Formed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {cl cl' : molt_petit.CertClaim}
    (hcl  : I.cert_claim crypto  cert  = ok cl)
    (hcl' : I.cert_claim crypto' cert' = ok cl')
    {c c' : MoltPetit.Model.Chain}
    (hc  : MoltPetit.Model.GroundedHistory n.val (fun B => RustSigned I crypto n B ∧ Formed B) G (toModelClaim cl) c)
    (hc' : MoltPetit.Model.GroundedHistory n.val
      (fun B => RustSigned I crypto' n B ∧ Formed B) G
      (toModelClaim cl') c')
    (hAvail  : ∀ B ∈ c  ++ toModelBlock sr1  :: toModelChain srtl,  MoltPetit.Model.AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ toModelBlock sr1' :: toModelChain srtl', MoltPetit.Model.AvailableAt log G B R')
    (hTipLe : sTip.slot ≤ sTip'.slot)
    {h : Nat}
    (hDeep : h + n.val < (c ++ toModelBlock sr1 :: toModelChain srtl).length) :
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
      MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h := by
  obtain ⟨hLink, hLinks, hDense, hSigned, hc0⟩ :=
    rust_timed_certified_extract I crypto
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inl h.1, h.2⟩)
      hUnf hval hstr hTipS hFormedS hcl hc
  obtain ⟨hLink', hLinks', hDense', hSigned', hc0'⟩ :=
    rust_timed_certified_extract I crypto'
      (S := fun B => (RustSigned I crypto n B ∨ RustSigned I crypto' n B) ∧ Formed B)
      (fun _ h => ⟨Or.inr h.1, h.2⟩)
      hUnf' hval' hstr' hTipS' hFormedS' hcl' hc'
  exact MoltPetit.Model.exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc0 hc0' hAvail hAvail' hTipLe hDeep

end Rust
