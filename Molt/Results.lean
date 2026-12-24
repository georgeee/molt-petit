import Molt.Assumptions
import MoltPetit.Results.Results
import MoltPetit.Model.ExposureCert
import MoltPetit.TS.TimedResults
import Spec.Model

/-!
# What the theorems guarantee: safety and no early signing (paper §6.1–6.2)

The two headline theorems of the timed exposure model, restated in the
paper's vocabulary and transported from the core development:

* `timed_light_client_safety` ← `MoltPetit.Model.exposure_certified_agreement_on`
* `no_early_signing`          ← `MoltPetit.Model.exposure_no_early_signing_on`

Per-implementation corollaries (`Rust.rust_timed_certified_agreement`,
`MoltPetit.Model.ts_timed_certified_agreement`) live with the pipelines they
attach to.
-/

namespace Molt

/-- What was signed at each **real** slot: `log r` is the set of blocks
whose producer signature was created at real slot `r`. -/
abbrev TimedLog := MoltPetit.Model.TimedLog

/-- The adversary's slot budget (untimed model). -/
abbrev ByzantineBounded := MoltPetit.Model.ByzantineBounded

/-- Key exposure: `exposed s r` — at real slot `r` someone other than its
honest holder can sign under the key that verifies stamp `s`. -/
abbrev Exposure := MoltPetit.Model.Exposure

/-- The exposure budget with freshness `φ`. -/
abbrev ExposureBounded := MoltPetit.Model.ExposureBounded

/-- The cumulative exposure budget: every exposure before the window's
freshness deadline counts, however early. -/
abbrev ExposureBoundedEver := MoltPetit.Model.ExposureBoundedEver

/-- Causal parent-first signing order for admissible blocks (and the genesis):
an admissible block was signed no earlier than its parent. -/
abbrev ChainOrderOn := MoltPetit.Model.ChainOrderOn

/-- Custody and collision resistance without causal order. -/
abbrev SigningCustodyIdOn := MoltPetit.Model.SigningCustodyIdOn

/-- The signing execution restricted to blocks satisfying an admissibility
predicate `Adm` (custody is claimed only for admissible blocks). -/
abbrev SigningExecutionOn := MoltPetit.Model.SigningExecutionOn

/-- Honest clocks, for admissible blocks only. -/
abbrev HonestClockOn := MoltPetit.Model.HonestClockOn

/-- Honest signing lag bound, for admissible non-genesis blocks only. -/
abbrev HonestLagOn := MoltPetit.Model.HonestLagOn

/-- `B` is the genesis or occurs in the log at some real slot. -/
abbrev SignedEver := MoltPetit.Model.SignedEver

/-- Semantic grounded history of a certificate claim. -/
abbrev GroundedHistory := MoltPetit.Model.GroundedHistory

/-- The block at a given height (list indexing). -/
def blockAt? (c : Chain) (h : Nat) : Option Block := getElem? c h

/-! ## The timed model (paper §6.2) -/

/-- `B` exists by real slot `R`: it is the genesis or was signed at some
real slot `≤ R`. -/
def AvailableAt (log : TimedLog) (G : Block) (B : Block) (R : Nat) : Prop :=
  B = G ∨ ∃ r ≤ R, B ∈ log r

/-- The signing execution: per-stamp honest uniqueness while unexposed,
id formation (`chain_order`), collision resistance over occurring blocks. -/
abbrev SigningExecution := MoltPetit.Model.SigningExecution

/-- Honest clocks run at most `σ` slots ahead of real time. -/
abbrev HonestClock := MoltPetit.Model.HonestClock

theorem availableAt_eq_core : AvailableAt = MoltPetit.Model.AvailableAt := rfl
theorem blockAt?_eq_core : blockAt? = MoltPetit.Model.blockAt? := rfl

/-! ## Theorem 1: light-client safety -/

/-- **Timed certified light-client safety** (paper §6.1). What a light client
actually holds is a recursive certificate claim plus a suffix of signed blocks.
Every history the certificate's grounding attests, extended by its suffix, agrees
with the other presentation's at every height that is at least `n` below both
tips. No block needs to be *exposed* in either suffix: the conclusion is about
the attested histories themselves.

Transported from `MoltPetit.Model.exposure_certified_agreement_on`. -/
theorem timed_light_client_safety {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + faultBudget n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest).getLast?  = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned  : ∀ B ∈ s₁ :: srest,  Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent  : R ≤ sTip.slot  + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc  : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail  : ∀ B ∈ c  ++ s₁  :: srest,  AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R)
    {h : Nat}
    (hDeep  : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  rw [linksOk_eq_core] at hLinks hLinks'
  exact MoltPetit.Model.exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Cross-time certified light-client finality (new main `thm:lc`, by tip height).**
Transported from `MoltPetit.Model.exposure_certified_finality_on`. -/
theorem timed_light_client_finality {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + faultBudget n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest).getLast?  = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned  : ∀ B ∈ s₁ :: srest,  Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc  : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail  : ∀ B ∈ c  ++ s₁  :: srest,  AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  rw [linksOk_eq_core] at hLinks hLinks'
  exact MoltPetit.Model.exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time certified light-client agreement.**
Transported from `MoltPetit.Model.exposure_certified_cross_agreement_on`. -/
theorem timed_light_client_cross_agreement {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + faultBudget n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest).getLast?  = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned  : ∀ B ∈ s₁ :: srest,  Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc  : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail  : ∀ B ∈ c  ++ s₁  :: srest,  AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    {h : Nat}
    (hDeep  : h + n < (c  ++ s₁  :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  rw [linksOk_eq_core] at hLinks hLinks'
  exact MoltPetit.Model.exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time certified light-client finality companion.**
Transported from `MoltPetit.Model.exposure_certified_finality_slot_on`. -/
theorem timed_light_client_finality_slot {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hLag : HonestLagOn Signed δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + faultBudget n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest).getLast?  = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
        quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned  : ∀ B ∈ s₁ :: srest,  Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc  : GroundedHistory n Signed G cl c)
    (hc' : GroundedHistory n Signed G cl' c')
    (hAvail  : ∀ B ∈ c  ++ s₁  :: srest,  AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hTipLe : sTip.slot ≤ sTip'.slot)
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  rw [linksOk_eq_core] at hLinks hLinks'
  exact MoltPetit.Model.exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hTipLe hDeep

/-! ## Forged chains cannot run ahead of real time (`lem:forge`) -/

/-- **No early signing** (`lem:forge`): no block of a valid chain is
signed more than the budget's lookback `ℓ` slots before its stamp.

Transported from `MoltPetit.Model.exposure_no_early_signing_on`. -/
alias no_early_signing := MoltPetit.Model.exposure_no_early_signing_on

/-- Full-chain form of `exposure_agreement` under the cumulative budget (no clock
hypothesis). -/
alias exposure_agreement_ever := MoltPetit.Model.exposure_agreement_ever

/-- No early signing under the cumulative budget. -/
alias exposure_no_early_signing_ever := MoltPetit.Model.exposure_no_early_signing_ever

/-- Timed certified safety for the TypeScript validator (`thm:lc`). -/
alias ts_timed_certified_agreement := MoltPetit.Model.ts_timed_certified_agreement

alias ts_timed_certified_finality := MoltPetit.Model.ts_timed_certified_finality

alias ts_timed_certified_cross_agreement := MoltPetit.Model.ts_timed_certified_cross_agreement

alias ts_timed_certified_finality_slot := MoltPetit.Model.ts_timed_certified_finality_slot

/-! ## Admissibility-restricted forms -/

/-- Core timed agreement (`thm:lc`) with custody and clocks assumed only for admissible
blocks. -/
alias exposure_agreement_on := MoltPetit.Model.exposure_agreement_on

/-- Theorem 2 with custody and clocks assumed only for admissible blocks. -/
alias exposure_no_early_signing_on := MoltPetit.Model.exposure_no_early_signing_on

/-- Theorem 1 (certificate form) with custody and clocks assumed only for
blocks satisfying the signature predicate. -/
alias exposure_certified_agreement_on := MoltPetit.Model.exposure_certified_agreement_on

/-- Theorem 1, full-chain form under the cumulative budget with custody and
collision resistance assumed only for admissible blocks (`SigningCustodyIdOn`,
no causal order or clock assumption). -/
alias exposure_agreement_ever_on := MoltPetit.Model.exposure_agreement_ever_on

/-- No early signing under the cumulative budget with causal order and clocks
assumed only for admissible blocks (`ChainOrderOn`, `HonestClockOn`). -/
alias exposure_no_early_signing_ever_on := MoltPetit.Model.exposure_no_early_signing_ever_on

end Molt
