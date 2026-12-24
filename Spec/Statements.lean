import Spec.Model
import Spec.SymbolicCrypto
import Spec.SymbolicCryptoExt
import Spec.RustBridge
import Spec.SymbolicCrypto256
import Spec.SymbolicCrypto256H
import Spec.SymbolicWire256H

/-!
# The paper's results, as statements

One `def thm_xxx : Prop` per result `paper/molt.tex` cites as `\code{xxx}`,
plus a few related results it does not cite by name (their docstrings say so);
`Paper/Proofs.lean` proves each as `theorem MoltPaper.xxx : thm_xxx`. Each
docstring names the paper label(s) at which the result is stated or cited.
Every statement is the source text of the development's theorem, so the proof
is the development's theorem itself, checked by Lean up to unfolding of
`thm_xxx` (three mode-3 statements also rewrite the `Molt.*` names to the
core definitions).

Like every file in `Spec/`, this one holds no proof and imports nothing
but `Spec/`, Mathlib and Aeneas (checked by `tools/paper-check.sh`).
-/

set_option linter.unusedVariables false

namespace MoltPaper

/-! ## The protocol model -/

section
open MoltPetit.Model

/-- Paper: ass:rotation-honest. -/
def thm_badSched_single_key_safe_not_enough : Prop :=
  ∃ (n : Nat) (schedule : Nat → Nat) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (s j : Nat),
    ¬ rented s ∧ ¬ Stolen (producerForSlot n s) j ∧
    badSched n schedule rented Stolen s

/-- Paper: cited in sec:lc. -/
def thm_exposure_agreement_ever_on : Prop :=
  ∀ {n φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length),
    blockAt? c h = blockAt? c' h

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_exposure_agreement_on : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length),
    blockAt? c h = blockAt? c' h

/-- Paper: not cited by name; same statement as `thm_timed_light_client_safety` (`thm:lc`), in `sec:lc`.
Availability is scoped to blocks on the two compared certified chains (`hAvail`, `hAvail'`). -/
def thm_exposure_certified_agreement_on : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: cited in sec:timed; related results in sec:lc. -/
def thm_exposure_no_early_signing_ever_on : Prop :=
  ∀ {n σ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G) (hSlot : n - 1 ≤ B.slot)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + (n + maxByzantine n + σ + 1 - quorum n)

/-- Paper: cited in sec:assumptions; same statement as `thm_no_early_signing` (`lem:forge`), in `sec:timed`. -/
def thm_exposure_no_early_signing_on : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + ℓ

/-- Paper: not cited by name; related results in sec:liveness. -/
def thm_global_liveness : Prop :=
  ∀ {n : Nat} {g : Block} {ss : List Nat}
    (hGen : genesisOk g = true)
    (hChain : List.IsChain (· < ·) (g.slot :: ss))
    (hBudget : ∀ u, u + n ≤ (g.slot :: ss).getLast (List.cons_ne_nil _ _) + 1 →
    (badSlotsIn (fun s => s ∉ g.slot :: ss) u n).card ≤ maxByzantine n),
    validChain n (buildChain g ss) = true ∧
    (buildChain g ss).length = ss.length + 1

/-- Paper: not cited by name; synchronous counterpart of thm:live and of
`thm_global_liveness`, alongside
it: in a synchronous execution under the budget `livenessBudget n`, every honest
slot `t ≥ 1` produces, every honest node's chain validates, and its length is at
least `1 + honestSlotsIn bad 1 t`. -/
def thm_global_liveness_sync : Prop :=
  ∀ {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ bad t → ProdSucceeds exec t) ∧
      ∀ v : exec.Honest,
        validChain n (exec.postChain v t) = true ∧
        (exec.postChain v t).length ≥ 1 + honestSlotsIn bad 1 t

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_groundedCertLock_gen_of_tail : Prop :=
  ∀ {n : Nat} (hn2 : 2 ≤ n) {Signed : Block → Prop}
    {G : Block} {cl : CertClaim} {g : Nat}
    (h : GroundedCertLock n Signed G cl g),
    ∃ t ∈ cl.tail, t.slot = cl.tipSlot ∧ t.keyIndex = g

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_groundedCertLock_gen_unique : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {Signed : Block → Prop}
    {G : Block} {cl : CertClaim} {g : Nat}
    (h : GroundedCertLock n Signed G cl g)
    {t : Block} (ht : t ∈ cl.tail) (hslot : t.slot = cl.tipSlot),
    t.keyIndex = g

/-- Paper: thm:keyloss (same-time companion). Availability is scoped to blocks on the two compared chains. -/
def thm_keyrot_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B)
    exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainK n ops registry sc = true)
    (hVal' : validSignedChainK n ops registry sc' = true)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: thm:keyloss (cross-time finality by tip height).
Any height `h` with `h + n ≤ tip.height` on a recent mode-1 chain at real time `R`
agrees with any recent mode-1 chain at arbitrary real time `R'` having `tip.height ≤ tip'.height`,
provided honest unexposed signing satisfies `HonestLagOn` with `δ_s < φ`. -/
def thm_keyrot_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B)
    exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainK n ops registry sc = true)
    (hVal' : validSignedChainK n ops registry sc' = true)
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
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 1 against key loss: symmetric cross-time agreement (arbitrary tip order, depth `n` on both chains). -/
def thm_keyrot_loss_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B)
    exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainK n ops registry sc = true)
    (hVal' : validSignedChainK n ops registry sc' = true)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 1 against key loss: slot-order cross-time finality companion (`tip.slot ≤ tip'.slot`). -/
def thm_keyrot_loss_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : SigningExecutionOn (fun B => SignedDeclared n ops registry B ∧ Formed B)
    exposed log G)
    (hClock : HonestClockOn (fun B => SignedDeclared n ops registry B ∧ Formed B) σ exposed log)
    (hLag : HonestLagOn (fun B => SignedDeclared n ops registry B ∧ Formed B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain Sig}
    (hVal : validSignedChainK n ops registry sc = true)
    (hVal' : validSignedChainK n ops registry sc' = true)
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
    (hDeep : h + n < (stripSigs sc).length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: not cited by name; related results in sec:opmodel, sec:rotation, sec:liveness. -/
def thm_liveness_produce_blockK : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {bad : ByzantineSlots}
    {c : Chain} {tip : Block}
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
    (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hValidK   : validChainK n c = true)
    (hTipEq    : c.getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
    ∀ s, ¬ bad s → u ≤ s → s < u + n → s = slot ∨ ∃ B ∈ c, B.slot = s)
    (hFloor    : keyFloor n c me ≤ keyIndex),
    produceBlock? n me slot newId contentsHash keyIndex c
    = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validChainK n (c ++ [nextBlock slot newId contentsHash keyIndex tip]) = true

/-- Paper: not cited by name; related results in sec:opmodel, sec:rotation, sec:liveness.
Synchronous counterpart of `thm_liveness_produce_blockK`, alongside it. -/
def thm_liveness_produce_blockK_sync : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {bad : ByzantineSlots}
    {c : Chain} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hValidK   : validChainK n c = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : c = exec.preChain p slot)
    (hTipEq    : c.getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hFloor    : keyFloor n c me ≤ keyIndex),
    produceBlock? n me slot newId contentsHash keyIndex c
    = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validChainK n (c ++ [nextBlock slot newId contentsHash keyIndex tip]) = true

/-- Paper: cited in sec:rotation. -/
def thm_lockstepGen_recent_certified_suffix_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    {Occurred : Block → Prop}
    (hP : LockstepPackageGenOn (fun B => Occurred B ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hHash : SignedHashInjective (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + 2 * n < (s₁ :: srest).length)
    (hDeep' : i' + 2 * n < (s₁' :: srest').length),
    B = B'

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_lockstep_cert_gen_pinned : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop} {R T : Nat}
    (hP : LockstepPackageOn Formed n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    {cl : CertClaim} {g : Nat}
    (hcl : GroundedCertLock n (SignedFormed n ops registry Formed) G cl g)
    {s₁ : Block} {srest : Chain} {sTip : Block} (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hMat : ∃ D ∈ s₁ :: srest, (cl.tipSlot / n) * n + n ≤ D.slot + 1),
    g = rosterGen (cl.tipSlot / n)

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_lockstep_declares_rosterGen : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block} {R T : Nat}
    {sc : SignedChain Sig}
    (hP : LockstepPackageOn (fun B => B ∈ stripSigs sc)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hHead : blockAt? (stripSigs sc) 0 = some G)
    (hRecent : ∃ t, (stripSigs sc).getLast? = some t ∧ now ≤ t.slot + Δ),
    ∀ W, ∀ B ∈ stripSigs sc, B.slot / n = W →
    (∃ D ∈ stripSigs sc, W * n + n ≤ D.slot + 1) →
    B.keyIndex = rosterGen W

/-- Paper: cited in sec:rotation (same-time companion). Availability is scoped to the two compared chains. -/
def thm_lockstep_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 3 against key loss: cross-time finality (by tip height).
Requires `HonestLagOn` with `δ_s < φ` and `tip.height ≤ tip'.height`; concludes agreement
at every height `h` with `h + n ≤ tip.height` across arbitrary check times `R, R'`. -/
def thm_lockstep_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 3 against key loss: symmetric cross-time agreement. -/
def thm_lockstep_loss_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 3 against key loss: slot-order cross-time finality companion (`tip.slot ≤ tip'.slot`). -/
def thm_lockstep_loss_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n < (stripSigs sc).length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: cited in sec:rotation. -/
def thm_lockstep_recent_certified_suffix_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop} {R T : Nat}
    {Occurred : Block → Prop}
    (hP : LockstepPackageOn (fun B => Occurred B ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hHash : SignedHashInjective (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + n < (s₁ :: srest).length)
    (hDeep' : i' + n < (s₁' :: srest').length),
    B = B'

/-- Paper: thm:lock. -/
def thm_lockstep_recent_tip_ancestor_mem : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block} {R T : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block}
    (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - n) = some B),
    ∃ i', i' + n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B

/-- Paper: lem:forge. -/
def thm_no_early_signing : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + ℓ

/-- Paper: thm:live. -/
def thm_production_liveness : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {bad : ByzantineSlots}
    {c : Chain} {tip : Block}
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
    (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hValid    : validChain n c = true)
    (hTipEq    : c.getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
    ∀ s, ¬ bad s → u ≤ s → s < u + n → s = slot ∨ ∃ B ∈ c, B.slot = s),
    produceBlock? n me slot newId contentsHash keyIndex c
    = some (nextBlock slot newId contentsHash keyIndex tip)

/-- Paper: not cited by name; synchronous counterpart of thm:live and of
`thm_production_liveness`, alongside it: `hCover` and the `maxByzantine n` budget are
replaced by a synchronous execution `exec` under the budget `livenessBudget n`, with
the chain tied to the honest producer's pre-slot chain (`hChain`). `hValid` is
dropped: `hChain` and `hSlot` imply it (`exec.pre_step`). -/
def thm_production_liveness_sync : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {bad : ByzantineSlots}
    {c : Chain} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : c = exec.preChain p slot)
    (hTipEq    : c.getLast? = some tip)
    (hMine     : producerForSlot n slot = me),
    produceBlock? n me slot newId contentsHash keyIndex c
    = some (nextBlock slot newId contentsHash keyIndex tip)

/-- Paper: cited in sec:rotation. -/
def thm_same_block_same_prefix : Prop :=
  ∀ {record : SlotRecord} (hId : IdInjective record)
    {c c' : Chain}
    (hRec : ChainInRecord record c) (hRec' : ChainInRecord record c')
    (hP : ParentLinked c) (hP' : ParentLinked c'),
    ∀ {m : Nat} {B : Block},
    blockAt? c m = some B →
    blockAt? c' m = some B →
    ∀ {k : Nat}, k ≤ m →
    ∃ P : Block, blockAt? c k = some P ∧ blockAt? c' k = some P

/-- Paper: thm:sched (same-time companion). Availability is scoped to the two compared chains. -/
def thm_sched_exposure_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: thm:sched (cross-time finality by tip height).
Across arbitrary check times `R, R'`, if `tip.height ≤ tip'.height` and `h + n ≤ tip.height`,
both mode-2 chains agree at height `h`, provided `HonestLagOn` holds with `δ_s < φ`. -/
def thm_sched_exposure_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 2 against theft: symmetric cross-time agreement. -/
def thm_sched_exposure_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 2 against theft: slot-order cross-time finality companion (`tip.slot ≤ tip'.slot`). -/
def thm_sched_exposure_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n < (stripSigs sc).length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: thm:sched (certified same-time companion). Availability is scoped to the two compared certified chains. -/
def thm_sched_exposure_certified_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat}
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
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: thm:sched (certified cross-time finality by tip height).
Across arbitrary check times `R, R'`, if `sTip.height ≤ sTip'.height` and `h + n ≤ sTip.height`,
both certified mode-2 chains agree at height `h`, provided `HonestLagOn` holds with `δ_s < φ`. -/
def thm_sched_exposure_certified_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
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
    (hDeep : h + n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Mode 2 against theft: symmetric cross-time certified agreement. -/
def thm_sched_exposure_certified_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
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
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Mode 2 against theft: slot-order cross-time certified finality companion (`sTip.slot ≤ sTip'.slot`). -/
def thm_sched_exposure_certified_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat}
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
    (hDeep : h + n < (c ++ s₁ :: srest).length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: cited in sec:rotation (same-time companion). Availability is scoped to the two compared chains. -/
def thm_sched_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 2 against key loss: cross-time finality (by tip height). -/
def thm_sched_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 2 against key loss: symmetric cross-time agreement. -/
def thm_sched_loss_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 2 against key loss: slot-order cross-time finality companion (`tip.slot ≤ tip'.slot`). -/
def thm_sched_loss_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n < (stripSigs sc).length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: not cited by name; related results in sec:rotation. -/
def thm_sched_oldkey_fork_stale : Prop :=
  ∀ {σ sk pk : Type} {n : Nat} {schedule : Nat → Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {sc : SignedChain σ}
    {J now Δ : Nat}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hEraOver : ∀ s, schedule s ≤ J → s + Δ < now)
    {t : Block} (hTip : (stripSigs sc).getLast? = some t)
    (hJt : t.keyIndex ≤ J),
    ¬ now ≤ t.slot + Δ

/-- Paper: cited in sec:impl (same-time companion). Certificate soundness is scoped to the held
certificates `h`, `h'`, and availability is scoped to the two compared certified chains. -/
def thm_ts_timed_certified_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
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
    (hDeep' : k + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: cited in sec:impl (cross-time finality by tip height, TypeScript certified validator). -/
def thm_ts_timed_certified_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep : k + n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- TypeScript timed certified validator: symmetric cross-time agreement. -/
def thm_ts_timed_certified_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep' : k + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- TypeScript timed certified validator: slot-order cross-time finality companion (`sTip.slot ≤ sTip'.slot`). -/
def thm_ts_timed_certified_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep : k + n < (c ++ s₁ :: srest).length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: cited in sec:rotation. -/
def thm_window_shared_prefix : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n)
    {bad : ByzantineSlots} {record : SlotRecord} {u : Nat}
    (hHonest : HonestSlotsUniqueOn u n bad record)
    (hId : IdInjective record)
    {c c' : Chain}
    (hValid : ValidChain n c) (hValid' : ValidChain n c')
    (hRec : ChainInRecord record c) (hRec' : ChainInRecord record c')
    {tip tip' : Block} (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hMat : u + n ≤ tip.slot + 1) (hMat' : u + n ≤ tip'.slot + 1)
    (hBudgetU : (badSlotsIn bad u n).card ≤ maxByzantine n)
    {k : Nat} {B : Block} (hB : blockAt? c k = some B) (hBu : B.slot < u),
    ∃ P : Block, blockAt? c k = some P ∧ blockAt? c' k = some P

/-- Paper: cited in sec:rotation. Like `lockstep_recent_certified_suffix_agreement`, but for any histories
behind the two certificates: every block at least n below the tip of the
full chain, certified prefix included. -/
def thm_lockstep_recent_certified_history_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop} {R T : Nat}
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest'))
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length)
    (hDeep' : k + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: cited in sec:rotation. Like `lockstepGen_recent_certified_suffix_agreement`, but for any histories
behind the two certificates: every block at least 2 * n below the tip of the
full chain, certified prefix included. -/
def thm_lockstepGen_recent_certified_history_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageGenOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest'))
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: not cited by name; used in sec:assumptions (Assumption ass:cert). A grounded
certificate has a history: a valid chain from the genesis behind the claim. -/
def thm_groundedCert_history : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {G : Block} {cl : CertClaim}
    (h : GroundedCert n Signed G cl),
    ∃ c : Chain, GroundedHistory n Signed G cl c

/-- Paper: not cited by name; used in sec:assumptions (Assumption ass:cert). The mode-1 twin of `groundedCert_history`. -/
def thm_groundedCertK_history : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {G : Block} {cl : CertClaim} {fl : Nat → Nat}
    (h : GroundedCertK n Signed G cl fl),
    ∃ c : Chain, GroundedHistoryK n Signed G cl fl c

/-- Paper: not cited by name; used in sec:assumptions. The mode-2 twin of `groundedCert_history`. -/
def thm_groundedCertSched_history : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Signed : Block → Prop} {G : Block} {cl : CertClaim}
    (h : GroundedCertSched n schedule Signed G cl),
    ∃ c : Chain, GroundedHistorySched n schedule Signed G cl c

/-- Paper: not cited by name; used in sec:assumptions. The mode-3 twin of `groundedCert_history`. -/
def thm_groundedCertLock_history : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {Signed : Block → Prop}
    {G : Block} {cl : CertClaim} {g : Nat}
    (h : GroundedCertLock n Signed G cl g),
    ∃ c : Chain, GroundedHistoryLock n Signed G cl g c

/-- Paper: not cited by name; related results in sec:impl. Soundness of the TypeScript key-version check at
the certificate boundary. -/
def thm_ts_validateSuffixK_sound : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {cl : CertClaim}
    {fl : MoltPetit.FloorList} {g : Nat → Nat}
    {s₁ : Block} {srest : Chain} {sTip : Block}
    (hTip : (s₁ :: srest).getLast? = some sTip)
    (hden : ∀ j : Nat, j < n → MoltPetit.floorLookup fl j = (g j : Int))
    (h : MoltPetit.validateSuffixK n (toTSClaim cl) fl (toTSChain (s₁ :: srest)) = true),
    ((s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId) ∧
     linksOk (s₁ :: srest) = true ∧
     (∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
       quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)) ∧
    keyMonoFrom n g (s₁ :: srest) = true

end

section
open MoltPetit.Model Classical

/-- Not cited in the paper (the paper cites `toGen_of_low` and the timed `toGen`). -/
def LockstepPackage.thm_toGen : Prop :=
  ∀ {InScope : Block → Prop} {n : Nat} {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {R T : Nat} (hn : 0 < n)
    (hP : LockstepPackageOn InScope n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hSurj : ∀ j, ∃ W, rosterGen W = j),
    LockstepPackageGenOn InScope n rosterGen ops registry rented Stolen honestSigned now Δ

/-- Paper: cited in sec:rotation. -/
def thm_genBound_of_preRetirementBound : Prop :=
  ∀ {n : Nat} {rosterGen : Nat → Nat}
    {stolenAt : Nat → Nat → Nat → Prop} {T : Nat}
    (hEr : ErasureTimedLock n rosterGen stolenAt)
    (hLive : ∀ j, (preRetirementTheftProducers n rosterGen stolenAt j).card ≤ T),
    ∀ j : Nat, ((Finset.range n).filter (fun i => stolenOf stolenAt i j)).card ≤ T

/-- Paper: thm:lock-gen. -/
def thm_lockstepGen_recent_genesis_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong : 2 * n < (stripSigs sc).length) (hLong' : 2 * n < (stripSigs sc').length),
    ∃ P : Block, blockAt? (stripSigs sc) 0 = some P ∧ blockAt? (stripSigs sc') 0 = some P

/-- Paper: thm:lock-gen. -/
def thm_lockstepGen_recent_tip_ancestor_mem : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong : 2 * n < (stripSigs sc).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block} (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - 2 * n) = some B),
    ∃ i', i' + 2 * n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B

/-- Paper: cited in sec:rotation. -/
def thm_lockstepGen_shared_prefix_sharp : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hle : sTip.slot ≤ sTip'.slot)
    {k : Nat} {B : Block} (hB : blockAt? (stripSigs sc) k = some B)
    (hDeep : k + n + (sTip.slot + 1) % n < (stripSigs sc).length),
    ∃ P : Block, blockAt? (stripSigs sc) k = some P ∧ blockAt? (stripSigs sc') k = some P

/-- Paper: cited in thm:lock-gen (sec:rotation). Symmetric sharp prefix
agreement for mode 3 per generation (no `hle`, no `G`/`Formed` exemption). -/
def thm_lockstepGen_shared_prefix_symmetric : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: cited in sec:rotation. -/
def thm_lockstep_window_declares_rosterGen : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    {sc : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hRecent : ∃ t, (stripSigs sc).getLast? = some t ∧ now ≤ t.slot + Δ)
    (W : Nat) (hW : now + 2 ≤ (W + 2) * n + Δ)
    (hMat : ∃ D ∈ stripSigs sc, W * n + n ≤ D.slot + 1)
    {B : Block} (hB : B ∈ stripSigs sc) (hBW : B.slot / n = W),
    B.keyIndex = rosterGen W

end

section
open MoltPetit.Model MoltPetit.Model.ProverTiming

/-- Paper: cited in sec:liveness. -/
def thm_slot_time_necessary : Prop :=
  ∀ {n baseline perBlock τ : ℚ}
    (hn : 0 < n) (hpb0 : 0 ≤ perBlock) (hpb : perBlock < τ)
    (hτ : τ < recommendedSlot n baseline perBlock)
    {u : ℚ} (hsteady : nextBacklog baseline perBlock τ u = u),
    n < peakSuffix baseline perBlock τ u

/-- Paper: cited in sec:liveness. -/
def thm_slot_time_sufficient : Prop :=
  ∀ {n baseline perBlock τ : ℚ}
    (hn : 0 < n) (hb : 0 ≤ baseline) (hpb : 0 ≤ perBlock) (hτpos : 0 < τ)
    (hτ : recommendedSlot n baseline perBlock ≤ τ)
    {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (hub₀ : u₀ ≤ n / 2),
    ∀ j, backlog baseline perBlock τ u₀ j ≤ n / 2 ∧
    peakSuffix baseline perBlock τ (backlog baseline perBlock τ u₀ j) ≤ n

end

/-! ## Bad-schedule loss and lockstep client safety -/

section
open MoltPetit.Model

/-- Paper: not cited by name; used in sec:rotation. -/
def thm_badSched_lossOnly : Prop :=
  ∀ (n : Nat) (schedule : Nat → Nat)
    (rented : ByzantineSlots),
    badSched n schedule rented (fun _ _ => False) = rented

/-- Paper: thm:lock. -/
def thm_lockstep_client_safety : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat} {G : Block} {R T : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n < (stripSigs sc ).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: thm:lock-gen. -/
def thm_lockstep_client_safety_gen : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: cited in sec:rotation. -/
def thm_lockstep_client_safety_timed : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {stolenAt : Nat → Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageTimedOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented stolenAt honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: thm:lc (same-time companion). Availability is scoped to the two compared certified chains. -/
def thm_timed_light_client_safety : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Signed exposed log G)
    (hClock : HonestClockOn Signed σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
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
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: new main thm:lc (cross-time finality by tip height).
If a light client accepts a certified chain at real time `R` with tip height `H = sTip.height`
and `h + n ≤ H` (in particular `h = H - n` when `n ≤ H`), then the block at height `h`
agrees with ANY recent certified chain accepted at ANY real time `R'` whose tip height is
at least `H` (`sTip.height ≤ sTip'.height`), under `ExposureBounded n ℓ φ` with `φ` NOT
growing with `|R' - R|`, provided unexposed honest blocks satisfy `HonestLagOn` with `δ_s < φ`. -/
def thm_timed_light_client_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Symmetric cross-time certified light-client agreement (arbitrary tip order, depth `n` on both chains). -/
def thm_timed_light_client_cross_agreement : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep  : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Slot-order cross-time certified light-client finality companion (`sTip.slot ≤ sTip'.slot`). -/
def thm_timed_light_client_finality_slot : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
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
    (hDeep : h + n < (c ++ s₁ :: srest).length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

end

/-! ## The Rust implementation -/

section
open Aeneas Std Result Rust

/-- Paper: cited in sec:impl; related results in sec:opmodel, sec:results (same-time companion).
Certificate soundness is scoped to the held certificates `cert`, `cert'`, and availability
is scoped to the two compared certified chains. -/
def thm_rust_timed_certified_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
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
    (hDeep' : h + n.val < (c' ++ toModelBlock sr1' :: toModelChain srtl').length),
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
    MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h

/-- Cross-time certified finality (by tip height), Rust validator. -/
def thm_rust_timed_certified_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep : h + n.val ≤ sTip.height),
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
    MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h

/-- Symmetric cross-time certified agreement, Rust validator. -/
def thm_rust_timed_certified_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep' : h + n.val < (c' ++ toModelBlock sr1' :: toModelChain srtl').length),
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
    MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h

/-- Slot-order cross-time certified finality companion (`sTip.slot ≤ sTip'.slot`), Rust validator. -/
def thm_rust_timed_certified_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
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
    (hDeep : h + n.val < (c ++ toModelBlock sr1 :: toModelChain srtl).length),
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
    MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h

/-- Paper: cited in sec:impl. -/
def thm_rust_valid_chain_k_sound : Prop :=
  ∀ {n : Std.U64} {c : molt_petit.Chain}
    (hn : 0 < n.val)
    (h : molt_petit.valid_chain_k n c = ok true),
    MoltPetit.Model.ValidChain n.val (toModelChain c) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (toModelChain c)

/-- Paper: cited in sec:impl. -/
def thm_rust_valid_chain_sound : Prop :=
  ∀ {n : Std.U64} {c : molt_petit.Chain}
    (h : molt_petit.valid_chain n c = ok true),
    MoltPetit.Model.ValidChain n.val (toModelChain c)

end

section
open Aeneas Std Result Rust molt_petit

/-- Paper: cited in sec:impl. -/
def thm_valid_chain_be_validChain : Prop :=
  ∀ {n q : U64} {c : Chain}
    (hq : quorum n = ok q)
    (h : valid_chain_be UB () n q (toChainG c) = ok true),
    MoltPetit.Model.ValidChain n.val (toModelChain c)

/-- Paper: not cited by name; related results in sec:impl. Soundness of the Rust key-version check at the
certificate boundary (`validate_suffix_k` against a floor snapshot). -/
def thm_validate_suffix_k_sound : Prop :=
  ∀ {n : U64} (hn : 1 ≤ n.val)
    {cl : molt_petit.CertClaim} {fl : molt_petit.FloorList} {g : Nat → Nat}
    {s1 : molt_petit.Block} {tl : molt_petit.Chain} {sTip : MoltPetit.Model.Block}
    (hTipS : (toModelBlock s1 :: toModelChain tl).getLast? = some sTip)
    (hden : ∀ j : U64, j.val < n.val →
      ∃ f, molt_petit.floor_lookup fl j = ok f ∧ f.val = g j.val)
    (h : molt_petit.validate_suffix_k n cl fl (.Cons s1 tl) = ok true),
    (((toModelBlock s1).height = (toModelClaim cl).tipHeight + 1 ∧
      (toModelClaim cl).tipSlot < (toModelBlock s1).slot ∧
      (toModelBlock s1).prev = some (toModelClaim cl).tipId) ∧
     MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl) = true ∧
     (∀ u : Nat, ((toModelClaim cl).tipSlot : Int) + 2 - n.val ≤ (u : Int) →
        u + n.val ≤ sTip.slot + 1 →
        MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount
          ((toModelClaim cl).tail ++ toModelBlock s1 :: toModelChain tl) u n.val)) ∧
    MoltPetit.Model.keyMonoFrom n.val g (toModelBlock s1 :: toModelChain tl) = true

end

section
open MoltPetit.Model Classical

/-- Paper: not cited by name; related results in sec:liveness. Mode 2's validator does not stop an honest
producer: if its signature verifies under its registered key at the version it
states, that version meets the schedule, and the windows it
completes are covered by honest blocks, then its block extends the accepted
signed chain to an accepted signed chain. -/
def thm_sched_liveness_produce_block : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat} {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {sig : Sig}
    {bad : ByzantineSlots}
    {sc : SignedChain Sig} {tip : Block}
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hVal      : validSignedChainSched n schedule ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s)
    (hSched    : schedule slot ≤ keyIndex)
    (hSig      : ops.verify (registry me keyIndex)
      (nextBlock slot newId contentsHash keyIndex tip) sig = true),
    produceBlock? n me slot newId contentsHash keyIndex (stripSigs sc)
      = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validSignedChainSched n schedule ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip, sig⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Synchronous
counterpart of `thm_sched_liveness_produce_block`, alongside it. -/
def thm_sched_liveness_produce_block_sync : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat} {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {sig : Sig}
    {bad : ByzantineSlots}
    {sc : SignedChain Sig} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hVal      : validSignedChainSched n schedule ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hSched    : schedule slot ≤ keyIndex)
    (hSig      : ops.verify (registry me keyIndex)
      (nextBlock slot newId contentsHash keyIndex tip) sig = true),
    produceBlock? n me slot newId contentsHash keyIndex (stripSigs sc)
      = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validSignedChainSched n schedule ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip, sig⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Mode 3's validator does not stop an honest
producer whose version is at least every version on the chain and equals every
version already stated in its own grid window (`hGen`). `hGen` is where an
attacker can interfere: a block in the current grid window at another
generation makes it false, and the honest producer must build around it. -/
def thm_lockstep_liveness_produce_block : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {sig : Sig}
    {bad : ByzantineSlots}
    {sc : SignedChain Sig} {tip : Block}
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hVal      : validSignedChainLock n ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s)
    (hGen      : ∀ b ∈ stripSigs sc, b.keyIndex ≤ keyIndex ∧
      (b.slot / n = slot / n → b.keyIndex = keyIndex))
    (hSig      : ops.verify (registry me keyIndex)
      (nextBlock slot newId contentsHash keyIndex tip) sig = true),
    produceBlock? n me slot newId contentsHash keyIndex (stripSigs sc)
      = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validSignedChainLock n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip, sig⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Synchronous
counterpart of `thm_lockstep_liveness_produce_block`, alongside it; `hGen` is
kept. -/
def thm_lockstep_liveness_produce_block_sync : Prop :=
  ∀ {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {sig : Sig}
    {bad : ByzantineSlots}
    {sc : SignedChain Sig} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hVal      : validSignedChainLock n ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hGen      : ∀ b ∈ stripSigs sc, b.keyIndex ≤ keyIndex ∧
      (b.slot / n = slot / n → b.keyIndex = keyIndex))
    (hSig      : ops.verify (registry me keyIndex)
      (nextBlock slot newId contentsHash keyIndex tip) sig = true),
    produceBlock? n me slot newId contentsHash keyIndex (stripSigs sc)
      = some (nextBlock slot newId contentsHash keyIndex tip) ∧
    validSignedChainLock n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip, sig⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Signed liveness under the mode-free validator: with a
correct signature scheme, the honest producer's signed block is produced. -/
def thm_liveness_produce_signed_block : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hValid    : validSignedChain n ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩

/-- Paper: not cited by name; related results in sec:liveness. Synchronous
counterpart of `thm_liveness_produce_signed_block`, alongside it. -/
def thm_liveness_produce_signed_block_sync : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hValid    : validSignedChain n ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩

/-- Paper: sec:rotation, sec:liveness. Mode 1, signed: with a correct signature scheme and
a version at least the producer's floor, the signed block is produced and the
signed extension passes mode 1's signed validator. -/
def thm_liveness_produce_signed_blockK : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hValidK   : validSignedChainK n ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s)
    (hFloor    : keyFloor n (stripSigs sc) me ≤ keyIndex),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainK n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: not cited by name; related results in sec:rotation, sec:liveness.
Synchronous counterpart of
`thm_liveness_produce_signed_blockK`, alongside it. -/
def thm_liveness_produce_signed_blockK_sync : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hValidK   : validSignedChainK n ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hFloor    : keyFloor n (stripSigs sc) me ≤ keyIndex),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainK n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: sec:liveness. Mode 2, signed: with a correct signature scheme and a
version that meets the schedule, the signed block is produced and the signed
extension passes mode 2's signed validator. -/
def thm_sched_liveness_produce_signed_block : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {schedule : Nat → Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hVal      : validSignedChainSched n schedule ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s)
    (hSched    : schedule slot ≤ keyIndex),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainSched n schedule ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Synchronous counterpart of
`thm_sched_liveness_produce_signed_block`, alongside it. -/
def thm_sched_liveness_produce_signed_block_sync : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {schedule : Nat → Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hVal      : validSignedChainSched n schedule ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hSched    : schedule slot ≤ keyIndex),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainSched n schedule ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: sec:liveness. Mode 3, signed: with a correct signature scheme and a
version at least every version on the chain and equal to every version already
stated in its own grid window, the signed block is produced and the signed
extension passes mode 3's signed validator. -/
def thm_lockstep_liveness_produce_signed_block : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        (badSlotsIn bad u n).card ≤ maxByzantine n)
    (hVal      : validSignedChainLock n ops registry sc = true)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hTipLt    : tip.slot < slot)
    (hMine     : producerForSlot n slot = me)
    (hCover    : ∀ u, tip.slot + 1 < u + n → u + n ≤ slot + 1 →
        ∀ s, ¬ bad s → u ≤ s → s < u + n →
          s = slot ∨ ∃ B ∈ stripSigs sc, B.slot = s)
    (hGen      : ∀ b ∈ stripSigs sc, b.keyIndex ≤ keyIndex ∧
      (b.slot / n = slot / n → b.keyIndex = keyIndex)),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainLock n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: not cited by name; related results in sec:liveness. Synchronous counterpart of
`thm_lockstep_liveness_produce_signed_block`, alongside it. -/
def thm_lockstep_liveness_produce_signed_block_sync : Prop :=
  ∀ {σ sk pk : Type} {n me slot newId : Nat} {contentsHash keyIndex : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {keyPair : Nat → Nat → sk}
    {bad : ByzantineSlots}
    {sc : SignedChain σ} {tip : Block}
    (hn        : 4 ≤ n)
    (exec      : SyncExecution n bad)
    (hSig      : SigCorrect n ops registry keyPair)
    (hBudget   : ByzantineBoundedG (livenessBudget n) n bad)
    (hVal      : validSignedChainLock n ops registry sc = true)
    (hSlot     : 1 ≤ slot)
    (hHon      : ¬ bad slot)
    {p : exec.Honest}
    (hp        : exec.honestOf (producerForSlot n slot) = some p)
    (hChain    : stripSigs sc = exec.preChain p slot)
    (hTipEq    : (stripSigs sc).getLast? = some tip)
    (hMine     : producerForSlot n slot = me)
    (hGen      : ∀ b ∈ stripSigs sc, b.keyIndex ≤ keyIndex ∧
      (b.slot / n = slot / n → b.keyIndex = keyIndex)),
    produceSignedBlock? n me slot newId contentsHash keyIndex ops registry (keyPair me keyIndex) sc =
      some ⟨nextBlock slot newId contentsHash keyIndex tip,
            ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩ ∧
    validSignedChainLock n ops registry
      (sc ++ [⟨nextBlock slot newId contentsHash keyIndex tip,
              ops.sign (keyPair me keyIndex) (nextBlock slot newId contentsHash keyIndex tip)⟩]) = true

/-- Paper: cited in sec:rotation. The timed lockstep package gives the
per-generation one, so every per-generation theorem (unequal heights,
genesis agreement, certificate and history forms) applies to it. -/
def LockstepPackageTimed.thm_toGen : Prop :=
  ∀ {InScope : Block → Prop} {n : Nat} {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {stolenAt : Nat → Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat}
    (hP : LockstepPackageTimedOn InScope n rosterGen ops registry rented stolenAt
      honestSigned now Δ),
    LockstepPackageGenOn InScope n rosterGen ops registry rented (stolenOf stolenAt)
      honestSigned now Δ

/-- Paper: cited in sec:rotation. The thin package gives the per-generation
one with no surjectivity: window 0 already bounds every generation from the
genesis counter on, so only generations below it need their own bound. -/
def LockstepPackage.thm_toGen_of_low : Prop :=
  ∀ {InScope : Block → Prop} {n : Nat} {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block} {R T : Nat}
    (hn : 0 < n)
    (hP : LockstepPackageOn InScope n rosterGen ops registry rented Stolen
      honestSigned now Δ G R T)
    (hLow : ∀ j, j < rosterGen 0 →
      ((Finset.range n).filter (fun i => Stolen i j)).card ≤ T),
    LockstepPackageGenOn InScope n rosterGen ops registry rented Stolen
      honestSigned now Δ

end


section
open Aeneas Std Result Rust molt_petit

/-- Paper: cited in sec:impl. The mode-1 fold step the
certificate circuit runs, folded from the genesis over signed blocks, yields
a `GroundedCertK` claim whose floor is the floors the certificate exposes. -/
def thm_cert_fold_k_sound : Prop :=
  ∀ {n q : U64} {G : Block} {bs : List Block} {out : FloorsG U64}
    {Signed : MoltPetit.Model.Block → Prop}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hSig : ∀ b ∈ bs, Signed (toModelBlock b))
    (hFold : FoldK n q (genesisState n.val G) (initFloors n.val G.key_index) bs out),
    MoltPetit.Model.GroundedCertK n.val Signed (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) (bs.map toModelBlock)) (floorsFun out)

/-- Paper: cited in sec:impl. The mode-2 fold
step, under the schedule `slot / era`, yields a `GroundedCertSched` claim. -/
def thm_cert_fold_sched_sound : Prop :=
  ∀ {n q era : U64} {G : Block} {bs : List Block}
    {Signed : MoltPetit.Model.Block → Prop}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q) (hera : 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hSig : ∀ b ∈ bs, Signed (toModelBlock b))
    (hFold : FoldSched n q era (genesisState n.val G) bs),
    MoltPetit.Model.GroundedCertSched n.val (fun s => s / era.val) Signed
      (toModelBlock G) (modelClaimOf n.val (toModelBlock G) (bs.map toModelBlock))

/-- Paper: cited in sec:impl. The mode-3 fold
step yields a `GroundedCertLock` claim at the tip's key index. -/
def thm_cert_fold_lock_sound : Prop :=
  ∀ {n q : U64} {G : Block} {bs : List Block}
    {Signed : MoltPetit.Model.Block → Prop}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hSig : ∀ b ∈ bs, Signed (toModelBlock b))
    (hFold : FoldLock n q (genesisState n.val G) G.key_index bs),
    MoltPetit.Model.GroundedCertLock n.val Signed (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) (bs.map toModelBlock))
      ((G :: bs).getLast (List.cons_ne_nil _ _)).key_index.val

end

section
open Aeneas Std Result Rust molt_petit

/-- Paper: not cited by name; related results in sec:impl, sec:rotation. Mode 1's
certificate boundary with the floors the certificate exposes. `hFoldK` is what
a verifying fold certificate attests (the circuit's knowledge soundness, with
`cert_claim` / `cert_floors` decoding its public state): some signed history
folds from the genesis to the exposed state and floors. Then the client's
claim agrees in view with a `GroundedCertK` claim whose floor is the
certificate's, and the suffix the client accepted satisfies the boundary
conditions and the monotone key rule against that claim and that floor. -/
def thm_cert_fold_k_client : Prop :=
  ∀ {n q : U64} {G : Block} {Signed : MoltPetit.Model.Block → Prop}
    {C} (IK : CryptoK C) (crypto : C)
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hFoldK : ∀ cert : Hash, IK.CryptoInst.cert_verify crypto cert = ok true →
      ∃ (bs : List Block) (stO : CertStateG U64) (out : FloorsG U64)
        (cl : CertClaim) (fl : FloorList),
        (∀ b ∈ bs, Signed (toModelBlock b)) ∧
        FoldKOut n q (genesisState n.val G) (initFloors n.val G.key_index) bs stO out ∧
        IK.CryptoInst.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO ∧
        IK.cert_floors crypto cert = ok fl ∧
        (∀ j : U64, j.val < n.val →
          ∃ f, floor_lookup fl j = ok f ∧ f.val = floorsFun out j.val))
    {cert : Hash} {suffix : SignedChain} {s1 : Block} {tl : Chain}
    {sTip : MoltPetit.Model.Block}
    (hval : validate_certified_chain_k IK n crypto (.CC cert suffix) = ok true)
    (hstr : strip_sigs suffix = ok (.Cons s1 tl))
    (hTipS : (toModelBlock s1 :: toModelChain tl).getLast? = some sTip),
    ∃ (cl₀ : MoltPetit.Model.CertClaim) (g : Nat → Nat) (cl : CertClaim) (fl : FloorList),
      IK.CryptoInst.cert_claim crypto cert = ok cl ∧
      IK.cert_floors crypto cert = ok fl ∧
      (∀ j : U64, j.val < n.val → ∃ f, floor_lookup fl j = ok f ∧ f.val = g j.val) ∧
      MoltPetit.Model.GroundedCertK n.val Signed (toModelBlock G) cl₀ g ∧
      MoltPetit.Model.claimView cl₀ = MoltPetit.Model.claimView (toModelClaim cl) ∧
      (((toModelBlock s1).height = cl₀.tipHeight + 1 ∧
        cl₀.tipSlot < (toModelBlock s1).slot ∧
        (toModelBlock s1).prev = some cl₀.tipId) ∧
       MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl) = true ∧
       (∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n.val ≤ (u : Int) →
          u + n.val ≤ sTip.slot + 1 →
          MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount
            (cl₀.tail ++ toModelBlock s1 :: toModelChain tl) u n.val)) ∧
      MoltPetit.Model.keyMonoFrom n.val g (toModelBlock s1 :: toModelChain tl) = true

/-- Paper: not cited by name; related results in sec:impl, sec:rotation. A
verifying mode-2 fold certificate's claim agrees in view with a
`GroundedCertSched` claim. -/
def thm_cert_fold_sched_client : Prop :=
  ∀ {n q era : U64} {G : Block} {Signed : MoltPetit.Model.Block → Prop}
    {C} (I : Crypto C) (crypto : C)
    (hn : 1 ≤ n.val) (hq : quorum n = ok q) (hera : 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hFold : ∀ cert : Hash, I.cert_verify crypto cert = ok true →
      ∃ (bs : List Block) (stO : CertStateG U64) (cl : CertClaim),
        (∀ b ∈ bs, Signed (toModelBlock b)) ∧
        FoldSchedOut n q era (genesisState n.val G) bs stO ∧
        I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO)
    {cert : Hash} (hver : I.cert_verify crypto cert = ok true),
    ∃ (cl₀ : MoltPetit.Model.CertClaim) (cl : CertClaim),
      I.cert_claim crypto cert = ok cl ∧
      MoltPetit.Model.GroundedCertSched n.val (fun s => s / era.val) Signed (toModelBlock G) cl₀ ∧
      MoltPetit.Model.claimView cl₀ = MoltPetit.Model.claimView (toModelClaim cl)

/-- Paper: not cited by name; related results in sec:impl, sec:rotation. A
verifying mode-3 fold certificate's claim agrees in view with a
`GroundedCertLock` claim at the generation the certificate exposes. -/
def thm_cert_fold_lock_client : Prop :=
  ∀ {n q : U64} {G : Block} {Signed : MoltPetit.Model.Block → Prop}
    {C} (I : Crypto C) (crypto : C)
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : Signed (toModelBlock G))
    (hFold : ∀ cert : Hash, I.cert_verify crypto cert = ok true →
      ∃ (bs : List Block) (stO : CertStateG U64) (gO : U64) (cl : CertClaim),
        (∀ b ∈ bs, Signed (toModelBlock b)) ∧
        FoldLockOut n q (genesisState n.val G) G.key_index bs stO gO ∧
        I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO)
    {cert : Hash} (hver : I.cert_verify crypto cert = ok true),
    ∃ (cl₀ : MoltPetit.Model.CertClaim) (cl : CertClaim) (gO : U64),
      I.cert_claim crypto cert = ok cl ∧
      MoltPetit.Model.GroundedCertLock n.val Signed (toModelBlock G) cl₀ gO.val ∧
      MoltPetit.Model.claimView cl₀ = MoltPetit.Model.claimView (toModelClaim cl)

end


/-! ## The deployed client

Each theorem quantifies over the histories a certificate attests: any signed,
formed history that folds from the genesis to the certificate's public state
(knowledge soundness of the circuit says one exists:
`thm_rust_deployed_ks`). The validator checks the claim (decoded from the
public state), the tail's links, density, signatures, ids, recency and the
mode's key-version rule; none of these is a hypothesis. -/

section
open Aeneas Std Result Rust molt_petit

/-- Paper: Theorem thm:lc, end to end (same-time companion). Two clients with independent
verifiers `crypto, crypto'` that accept with `validate_deployed` at clock readings `now`,
`now'` agree on every block `n` deep in their full chains; availability is scoped to the
two compared chains. -/
def thm_rust_deployed_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: new main Theorem thm:lc, end to end (cross-time finality by tip height).
Two clients with independent verifiers `crypto, crypto'` accepting at arbitrary real times
`R, R'` with `tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs' tl')` agree at any
height `h` with `h + n.val ≤ tipHeightD (fullChain G bs tl)`, under `ExposureBounded n.val ℓ φ`
with `φ` independent of `|R' - R|`, provided `HonestLagOn` holds with `δ_s < φ`. -/
def thm_rust_deployed_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Symmetric cross-time agreement for `validate_deployed`. -/
def thm_rust_deployed_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Slot-order cross-time finality companion (`tipSlotD ... ≤ tipSlotD ...`) for `validate_deployed`. -/
def thm_rust_deployed_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hTipLe : MoltPetit.Model.tipSlotD (fullChain G bs tl) ≤
      MoltPetit.Model.tipSlotD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val < (fullChain G bs tl).length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: mode 1 end to end (same-time companion). As `rust_deployed_agreement`, with the
mode-1 validator, whose floors come from the certificate; in addition each full chain satisfies
the monotone key rule. -/
def thm_rust_deployed_k_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Mode 1 deployed cross-time finality (by tip height). -/
def thm_rust_deployed_k_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Mode 1 deployed symmetric cross-time agreement. -/
def thm_rust_deployed_k_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Mode 1 deployed slot-order cross-time finality companion. -/
def thm_rust_deployed_k_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hTipLe : MoltPetit.Model.tipSlotD (fullChain G bs tl) ≤
      MoltPetit.Model.tipSlotD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val < (fullChain G bs tl).length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Paper: mode 2 end to end (Theorem thm:sched on the shipped validator, same-time companion).
Exposure is read at the schedule `slot / era`; two clients use independent verifiers
`crypto, crypto'`, and availability is scoped to the two compared chains. Each full chain is pinned. -/
def thm_rust_deployed_sched_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : MoltPetit.Model.TimedLog} {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex)
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) σ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Mode 2 deployed cross-time finality (by tip height). -/
def thm_rust_deployed_sched_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : MoltPetit.Model.TimedLog} {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex)
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) σ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) δ_s
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Mode 2 deployed symmetric cross-time agreement. -/
def thm_rust_deployed_sched_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : MoltPetit.Model.TimedLog} {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex)
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) σ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) δ_s
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Mode 2 deployed slot-order cross-time finality companion. -/
def thm_rust_deployed_sched_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {log : MoltPetit.Model.TimedLog} {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex)
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) σ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => (DSigned I crypto n G B ∨ DSigned I crypto' n G B) ∧ B.slot / era.val ≤ B.keyIndex) δ_s
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen) log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hTipLe : MoltPetit.Model.tipSlotD (fullChain G bs tl) ≤
      MoltPetit.Model.tipSlotD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val < (fullChain G bs tl).length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Paper: mode 3 end to end (Theorem thm:lock-gen on the shipped validator).
The package is over the Rust signature check (`rustOps`, `rustRegistry`) at
the earlier of the two clock readings. Agreement at depth `2n` in the full
chains. -/
def thm_rust_deployed_lock_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageGenOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented Stolen honestSigned (min now.val now'.val) Δ.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (hIds : MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl'))
    {h : Nat}
    (hDeep  : h + 2 * n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + 2 * n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: cited in sec:rotation, sec:impl. Mode 3 deployed client under timed erasure
(`LockstepPackageTimedOn`): two clients that accept with `validate_deployed_lock`
agree on every block `2n` deep in their full chains. -/
def thm_rust_deployed_lock_timed_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {stolenAt : Nat → Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageTimedOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented stolenAt honestSigned (min now.val now'.val) Δ.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (hIds : MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl'))
    {h : Nat}
    (hDeep  : h + 2 * n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + 2 * n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: cited in sec:rotation, sec:impl. Mode 3 deployed client under the lifetime theft
budget (`LockstepPackageOn`, Theorem thm:lock): two clients that accept with
`validate_deployed_lock` agree on every block `n` deep in their full chains. -/
def thm_rust_deployed_lock_lifetime_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64} {R T : Nat}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented Stolen honestSigned (min now.val now'.val) Δ.val (toModelBlock G) R T)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (hIds : MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl'))
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: cited in sec:rotation, sec:impl (same-time companion). Mode 2 deployed client under
key loss only (no theft): two clients with independent verifiers `crypto, crypto'` that
accept with `validate_deployed_sched` agree on every block `n` deep in their full chains;
availability is scoped to the two compared chains. -/
def thm_rust_deployed_sched_loss_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 2 deployed client under key loss only: cross-time finality (by tip height). -/
def thm_rust_deployed_sched_loss_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 2 deployed client under key loss only: symmetric cross-time agreement. -/
def thm_rust_deployed_sched_loss_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 2 deployed client under key loss only: slot-order cross-time finality companion. -/
def thm_rust_deployed_sched_loss_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hTipLe : MoltPetit.Model.tipSlotD (fullChain G bs tl) ≤
      MoltPetit.Model.tipSlotD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val < (fullChain G bs tl).length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: cited in sec:rotation, sec:impl (same-time companion). Mode 3 deployed client under
key loss only (no theft): two clients with independent verifiers `crypto, crypto'` that
accept with `validate_deployed_lock` agree on every block `n` deep in their full chains;
availability is scoped to the two compared chains. -/
def thm_rust_deployed_lock_loss_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 3 deployed client under key loss only: cross-time finality (by tip height). -/
def thm_rust_deployed_lock_loss_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 3 deployed client under key loss only: symmetric cross-time agreement. -/
def thm_rust_deployed_lock_loss_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Mode 3 deployed client under key loss only: slot-order cross-time finality companion. -/
def thm_rust_deployed_lock_loss_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      exposed log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) σ exposed log)
    (hLag : MoltPetit.Model.HonestLagOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B) δ_s exposed log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hTipLe : MoltPetit.Model.tipSlotD (fullChain G bs tl) ≤
      MoltPetit.Model.tipSlotD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val < (fullChain G bs tl).length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: cited in lem:forge (sec:timed). No block on a chain accepted by `validate_deployed`
is signed more than `ℓ` slots ahead of real time; availability is scoped to `fullChain G bs tl`. -/
def thm_rust_deployed_no_early_signing : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {G : Block} {R : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hOrd : MoltPetit.Model.ChainOrderOn (DSigned I crypto n G) log (toModelBlock G))
    (hClock : MoltPetit.Model.HonestClockOn (DSigned I crypto n G) σ exposed log)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL : n.val ≤ ℓ + 1)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed I n now Δ lead crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {bs : List (Block × Hash)} {ts : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts)
    {stO : CertStateG U64}
    (hst : I.cert_state crypto cert = ok stO)
    (hA : AttestsCore I crypto n q G sG bs stO ts)
    (hAvail : ∀ B ∈ fullChain G bs tl, MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    {B : MoltPetit.Model.Block} (hB : B ∈ fullChain G bs tl) (hBG : B ≠ toModelBlock G)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + ℓ

/-- Paper: cited in sec:impl. Mode 1's fold attestation implies the mode-free
core attestation (`AttestsCore`). -/
def thm_attestsK_core : Prop :=
  ∀ {n q : U64} {C} {I : CryptoD C} {crypto : C} {G : Block} {sG : Hash}
    {bs : List (Block × Hash)} {stO : CertStateG U64} {out : FloorsG U64} {ts : Hash},
    AttestsK I crypto n q G sG bs stO out ts →
    AttestsCore I crypto n q G sG bs stO ts

/-- Paper: cited in sec:impl. Mode 2's fold attestation implies the mode-free
core attestation (`AttestsCore`). -/
def thm_attestsSched_core : Prop :=
  ∀ {n q era : U64} {C} {I : CryptoD C} {crypto : C} {G : Block} {sG : Hash}
    {bs : List (Block × Hash)} {stO : CertStateG U64} {ts : Hash},
    AttestsSched I crypto n q era G sG bs stO ts →
    AttestsCore I crypto n q G sG bs stO ts

/-- Paper: cited in sec:impl. Mode 3's fold attestation implies the mode-free
core attestation (`AttestsCore`). -/
def thm_attestsLock_core : Prop :=
  ∀ {n q : U64} {C} {I : CryptoD C} {crypto : C} {G : Block} {sG : Hash}
    {bs : List (Block × Hash)} {stO : CertStateG U64} {gO : U64} {ts : Hash},
    AttestsLock I crypto n q G sG bs stO gO ts →
    AttestsCore I crypto n q G sG bs stO ts

/-- Paper: cited in sec:impl. Knowledge soundness supplies an attested
mode-free history (`AttestsCore`) for `validate_deployed`: if every
verifying certificate has a fold history satisfying `AttestsCore`,
`cert_state` and `cert_tip_sig`, a certificate that `validate_deployed`
accepts has one. -/
def thm_rust_deployed_core_ks : Prop :=
  ∀ {n q : U64} {C} (I : CryptoD C) (crypto : C) {G : Block} {sG : Hash}
    (hFold : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (ts : Hash),
        AttestsCore I crypto n q G sG bs stO ts ∧ I.cert_state crypto cert = ok stO ∧
        I.cert_tip_sig crypto cert = ok ts)
    {now Δ lead : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed I n now Δ lead crypto cert suffix = ok true),
    ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (ts : Hash),
      AttestsCore I crypto n q G sG bs stO ts ∧ I.cert_state crypto cert = ok stO ∧
      I.cert_tip_sig crypto cert = ok ts

/-- Paper: sec:impl. Knowledge soundness supplies an attested history: given
the circuit's knowledge soundness (`hFold`: a verifying certificate's public
state, and tip signature, are the output of a fold of some signed history
chained from the genesis signature `sG`), a certificate that the deployed
client accepts has an attested history, so the deployed theorems apply. -/
def thm_rust_deployed_ks : Prop :=
  ∀ {n q : U64} {C} (I : CryptoD C) (crypto : C) {G : Block} {sG : Hash}
    (hFold : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (out : FloorsG U64) (ts : Hash),
        AttestsK I crypto n q G sG bs stO out ts ∧ I.cert_state crypto cert = ok stO ∧
        I.cert_floors_state crypto cert = ok out ∧ I.cert_tip_sig crypto cert = ok ts)
    {now Δ lead : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed I n now Δ lead crypto cert suffix = ok true ∨
      validate_deployed_k I n now Δ lead crypto cert suffix = ok true),
    ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (out : FloorsG U64) (ts : Hash),
      AttestsK I crypto n q G sG bs stO out ts ∧ I.cert_state crypto cert = ok stO ∧
      I.cert_floors_state crypto cert = ok out ∧ I.cert_tip_sig crypto cert = ok ts

/-- Paper: sec:impl. As `rust_deployed_ks`, for the mode-2 fold and client. -/
def thm_rust_deployed_sched_ks : Prop :=
  ∀ {n q era : U64} {C} (I : CryptoD C) (crypto : C) {G : Block} {sG : Hash}
    (hFold : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (ts : Hash),
        AttestsSched I crypto n q era G sG bs stO ts ∧ I.cert_state crypto cert = ok stO ∧
        I.cert_tip_sig crypto cert = ok ts)
    {now Δ lead : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed_sched I n era now Δ lead crypto cert suffix = ok true),
    ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (ts : Hash),
      AttestsSched I crypto n q era G sG bs stO ts ∧ I.cert_state crypto cert = ok stO ∧
      I.cert_tip_sig crypto cert = ok ts

/-- Paper: sec:impl. As `rust_deployed_ks`, for the mode-3 fold and client. -/
def thm_rust_deployed_lock_ks : Prop :=
  ∀ {n q : U64} {C} (I : CryptoD C) (crypto : C) {G : Block} {sG : Hash}
    (hFold : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (gO : U64) (ts : Hash),
        AttestsLock I crypto n q G sG bs stO gO ts ∧ I.cert_state crypto cert = ok stO ∧
        I.cert_gen crypto cert = ok gO ∧ I.cert_tip_sig crypto cert = ok ts)
    {now Δ lead : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed_lock I n now Δ lead crypto cert suffix = ok true),
    ∃ (bs : List (Block × Hash)) (stO : CertStateG U64) (gO : U64) (ts : Hash),
      AttestsLock I crypto n q G sG bs stO gO ts ∧ I.cert_state crypto cert = ok stO ∧
      I.cert_gen crypto cert = ok gO ∧ I.cert_tip_sig crypto cert = ok ts

/-- Paper: not cited by name; related results in sec:liveness. The deployed producer does not stop an honest
validator: in its own slot after the tip, with a correct signing key, a total
id hash, and every window its block completes dense, it ships a certified
chain that `validate_deployed` accepts at the new slot, whose tail is the old
tail plus its block. -/
def thm_rust_produce_block_deployed_live : Prop :=
  ∀ {n me at_slot Δ lead key_index : U64} {contents sk cert : Hash} {suffix : SignedChain}
    {C} (I : CryptoD C) (crypto : C)
    {st : CertStateG U64} {cl : CertClaim} {tl : Chain} {tipS tipH : U64} {ts : Hash}
    (hn : 1 ≤ n.val)
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hcl : claim_of_state n st = ok cl)
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hstr : strip_sigs suffix = ok tl)
    (hsig : sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : ids_ok I crypto (some ts) suffix = ok true)
    (hsuf : validate_suffix n cl tl = ok true)
    (hMine : producer_for_slot n at_slot = ok me)
    (htipS : tip_slot_from cl.tip_slot tl = ok tipS)
    (htipH : signed_tip_height_from cl.tip_height suffix = ok tipH)
    (hLt : tipS.val < at_slot.val)
    (hH : tipH.val + 1 < 2 ^ 64)
    (hsmall : n.val < 2 ^ 62) (hS : at_slot.val < 2 ^ 62)
    (htail : ∀ B ∈ toModelChain cl.tail, B.slot ≤ cl.tip_slot.val)
    (hlen : (toModelChain cl.tail).length + (toModelChain tl).length < 2 ^ 62)
    (hSign : ∀ b : Block, b.key_index = key_index →
      (∃ s0 h0 p0 ps0 c0, I.block_id crypto s0 h0 p0 ps0 c0 key_index = ok b.id) →
      ∃ key s, I.CryptoInst.key_for crypto me key_index = ok key ∧
      I.CryptoInst.sign crypto sk b = ok s ∧ I.CryptoInst.verify crypto key b s = ok true)
    (hId : ∀ s h p ps c k, ∃ id, I.block_id crypto s h p ps c k = ok id)
    (hDense : ∀ u : Nat, tipS.val + 2 ≤ u + n.val → u + n.val ≤ at_slot.val + 1 →
      MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount
        ((toModelClaim cl).tail ++ toModelChain tl ++
          [{ slot := at_slot.val, height := 0, prev := none, id := 0, contentsHash := 0,
             keyIndex := 0 }]) u n.val),
    ∃ (suffix' : SignedChain) (tl' : Chain) (nb : Block),
      produce_block_deployed I n me at_slot Δ lead contents key_index sk crypto cert suffix =
        ok (CertifiedChain.CC cert suffix') ∧
      validate_deployed I n at_slot Δ lead crypto cert suffix' = ok true ∧
      strip_sigs suffix' = ok tl' ∧
      toModelChain tl' = toModelChain tl ++ [toModelBlock nb] ∧
      nb.slot = at_slot ∧ nb.key_index = key_index ∧ nb.contents_hash = contents

/-- Paper: sec:impl. As `rust_produce_block_deployed_live`, with the density
derived: at most `maxByzantine n` bad slots in any `n` (`hBudget`), and every
honest slot of each window the new block completes holds a block of the chain
the producer has, or is the new slot (`hCover`, Assumption ass:delivery). -/
def thm_rust_produce_block_deployed_live_budget : Prop :=
  ∀ {n me at_slot Δ lead key_index : U64} {contents sk cert : Hash} {suffix : SignedChain}
    {C} (I : CryptoD C) (crypto : C)
    {st : CertStateG U64} {cl : CertClaim} {tl : Chain} {tipS tipH : U64} {ts : Hash}
    (hn : 1 ≤ n.val)
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hcl : claim_of_state n st = ok cl)
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hstr : strip_sigs suffix = ok tl)
    (hsig : sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : ids_ok I crypto (some ts) suffix = ok true)
    (hsuf : validate_suffix n cl tl = ok true)
    (hMine : producer_for_slot n at_slot = ok me)
    (htipS : tip_slot_from cl.tip_slot tl = ok tipS)
    (htipH : signed_tip_height_from cl.tip_height suffix = ok tipH)
    (hLt : tipS.val < at_slot.val)
    (hH : tipH.val + 1 < 2 ^ 64)
    (hsmall : n.val < 2 ^ 62) (hS : at_slot.val < 2 ^ 62)
    (htail : ∀ B ∈ toModelChain cl.tail, B.slot ≤ cl.tip_slot.val)
    (hlen : (toModelChain cl.tail).length + (toModelChain tl).length < 2 ^ 62)
    (hSign : ∀ b : Block, b.key_index = key_index →
      (∃ s0 h0 p0 ps0 c0, I.block_id crypto s0 h0 p0 ps0 c0 key_index = ok b.id) →
      ∃ key s, I.CryptoInst.key_for crypto me key_index = ok key ∧
      I.CryptoInst.sign crypto sk b = ok s ∧ I.CryptoInst.verify crypto key b s = ok true)
    (hId : ∀ s h p ps c k, ∃ id, I.block_id crypto s h p ps c k = ok id)
    {bad : MoltPetit.Model.ByzantineSlots}
    (hBudget : MoltPetit.Model.ByzantineBounded n.val bad)
    (hCover : ∀ u : Nat, tipS.val + 2 ≤ u + n.val → u + n.val ≤ at_slot.val + 1 →
      ∀ s, ¬ bad s → u ≤ s → s < u + n.val →
        s = at_slot.val ∨ ∃ B ∈ (toModelClaim cl).tail ++ toModelChain tl, B.slot = s),
    ∃ (suffix' : SignedChain) (tl' : Chain) (nb : Block),
      produce_block_deployed I n me at_slot Δ lead contents key_index sk crypto cert suffix =
        ok (CertifiedChain.CC cert suffix') ∧
      validate_deployed I n at_slot Δ lead crypto cert suffix' = ok true ∧
      strip_sigs suffix' = ok tl' ∧
      toModelChain tl' = toModelChain tl ++ [toModelBlock nb] ∧
      nb.slot = at_slot ∧ nb.key_index = key_index ∧ nb.contents_hash = contents

/-- Paper: sec:impl. Mode 2: the producer runs the mode-free check only, but
with the schedule pin on the tail and on the new version, its output passes
`validate_deployed_sched`. -/
def thm_rust_produce_block_deployed_sched_live : Prop :=
  ∀ {n me at_slot Δ lead key_index : U64} {contents sk cert : Hash} {suffix : SignedChain}
    {C} (I : CryptoD C) (crypto : C)
    {st : CertStateG U64} {cl : CertClaim} {tl : Chain} {tipS tipH : U64} {ts : Hash}
    (hn : 1 ≤ n.val)
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hcl : claim_of_state n st = ok cl)
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hstr : strip_sigs suffix = ok tl)
    (hsig : sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : ids_ok I crypto (some ts) suffix = ok true)
    (hsuf : validate_suffix n cl tl = ok true)
    (hMine : producer_for_slot n at_slot = ok me)
    (htipS : tip_slot_from cl.tip_slot tl = ok tipS)
    (htipH : signed_tip_height_from cl.tip_height suffix = ok tipH)
    (hLt : tipS.val < at_slot.val)
    (hH : tipH.val + 1 < 2 ^ 64)
    (hsmall : n.val < 2 ^ 62) (hS : at_slot.val < 2 ^ 62)
    (htail : ∀ B ∈ toModelChain cl.tail, B.slot ≤ cl.tip_slot.val)
    (hlen : (toModelChain cl.tail).length + (toModelChain tl).length < 2 ^ 62)
    (hSign : ∀ b : Block, b.key_index = key_index →
      (∃ s0 h0 p0 ps0 c0, I.block_id crypto s0 h0 p0 ps0 c0 key_index = ok b.id) →
      ∃ key s, I.CryptoInst.key_for crypto me key_index = ok key ∧
      I.CryptoInst.sign crypto sk b = ok s ∧ I.CryptoInst.verify crypto key b s = ok true)
    (hId : ∀ s h p ps c k, ∃ id, I.block_id crypto s h p ps c k = ok id)
    {bad : MoltPetit.Model.ByzantineSlots}
    (hBudget : MoltPetit.Model.ByzantineBounded n.val bad)
    (hCover : ∀ u : Nat, tipS.val + 2 ≤ u + n.val → u + n.val ≤ at_slot.val + 1 →
      ∀ s, ¬ bad s → u ≤ s → s < u + n.val →
        s = at_slot.val ∨ ∃ B ∈ (toModelClaim cl).tail ++ toModelChain tl, B.slot = s)
    {era : U64} (hera : 0 < era.val)
    (hPinOld : sched_pin_ok era tl = ok true)
    (hPinNew : at_slot.val / era.val ≤ key_index.val),
    ∃ suffix' : SignedChain,
      produce_block_deployed I n me at_slot Δ lead contents key_index sk crypto cert suffix =
        ok (CertifiedChain.CC cert suffix') ∧
      validate_deployed_sched I n era at_slot Δ lead crypto cert suffix' = ok true

/-- Paper: sec:impl. Mode 3: with the lockstep rule on the tail, and the new
version at least the certificate's generation and every tail version, and equal
to those in its own grid window, the output passes `validate_deployed_lock`. -/
def thm_rust_produce_block_deployed_lock_live : Prop :=
  ∀ {n me at_slot Δ lead key_index : U64} {contents sk cert : Hash} {suffix : SignedChain}
    {C} (I : CryptoD C) (crypto : C)
    {st : CertStateG U64} {cl : CertClaim} {tl : Chain} {tipS tipH : U64} {ts : Hash}
    (hn : 1 ≤ n.val)
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hcl : claim_of_state n st = ok cl)
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hstr : strip_sigs suffix = ok tl)
    (hsig : sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : ids_ok I crypto (some ts) suffix = ok true)
    (hsuf : validate_suffix n cl tl = ok true)
    (hMine : producer_for_slot n at_slot = ok me)
    (htipS : tip_slot_from cl.tip_slot tl = ok tipS)
    (htipH : signed_tip_height_from cl.tip_height suffix = ok tipH)
    (hLt : tipS.val < at_slot.val)
    (hH : tipH.val + 1 < 2 ^ 64)
    (hsmall : n.val < 2 ^ 62) (hS : at_slot.val < 2 ^ 62)
    (htail : ∀ B ∈ toModelChain cl.tail, B.slot ≤ cl.tip_slot.val)
    (hlen : (toModelChain cl.tail).length + (toModelChain tl).length < 2 ^ 62)
    (hSign : ∀ b : Block, b.key_index = key_index →
      (∃ s0 h0 p0 ps0 c0, I.block_id crypto s0 h0 p0 ps0 c0 key_index = ok b.id) →
      ∃ key s, I.CryptoInst.key_for crypto me key_index = ok key ∧
      I.CryptoInst.sign crypto sk b = ok s ∧ I.CryptoInst.verify crypto key b s = ok true)
    (hId : ∀ s h p ps c k, ∃ id, I.block_id crypto s h p ps c k = ok id)
    {bad : MoltPetit.Model.ByzantineSlots}
    (hBudget : MoltPetit.Model.ByzantineBounded n.val bad)
    (hCover : ∀ u : Nat, tipS.val + 2 ≤ u + n.val → u + n.val ≤ at_slot.val + 1 →
      ∀ s, ¬ bad s → u ≤ s → s < u + n.val →
        s = at_slot.val ∨ ∃ B ∈ (toModelClaim cl).tail ++ toModelChain tl, B.slot = s)
    {g : U64} (hgen : I.cert_gen crypto cert = ok g)
    (hLockOld : lockstep_from n st.tip_slot g tl = ok true)
    (hLockNew : g.val ≤ key_index.val ∧
      (st.tip_slot.val / n.val = at_slot.val / n.val → g = key_index) ∧
      ∀ B ∈ toModelChain tl, B.keyIndex ≤ key_index.val ∧
        (B.slot / n.val = at_slot.val / n.val → B.keyIndex = key_index.val)),
    ∃ suffix' : SignedChain,
      produce_block_deployed I n me at_slot Δ lead contents key_index sk crypto cert suffix =
        ok (CertifiedChain.CC cert suffix') ∧
      validate_deployed_lock I n at_slot Δ lead crypto cert suffix' = ok true

/-- Paper: sec:impl. Mode 1: with the certificate's floors well shaped and the
monotone rule on the tail, and the new version at least the producer's floor
and every version it stated on the tail, the output passes `validate_deployed_k`. -/
def thm_rust_produce_block_deployed_k_live : Prop :=
  ∀ {n me at_slot Δ lead key_index : U64} {contents sk cert : Hash} {suffix : SignedChain}
    {C} (I : CryptoD C) (crypto : C)
    {st : CertStateG U64} {cl : CertClaim} {tl : Chain} {tipS tipH : U64} {ts : Hash}
    (hn : 1 ≤ n.val)
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hcl : claim_of_state n st = ok cl)
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hstr : strip_sigs suffix = ok tl)
    (hsig : sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : ids_ok I crypto (some ts) suffix = ok true)
    (hsuf : validate_suffix n cl tl = ok true)
    (hMine : producer_for_slot n at_slot = ok me)
    (htipS : tip_slot_from cl.tip_slot tl = ok tipS)
    (htipH : signed_tip_height_from cl.tip_height suffix = ok tipH)
    (hLt : tipS.val < at_slot.val)
    (hH : tipH.val + 1 < 2 ^ 64)
    (hsmall : n.val < 2 ^ 62) (hS : at_slot.val < 2 ^ 62)
    (htail : ∀ B ∈ toModelChain cl.tail, B.slot ≤ cl.tip_slot.val)
    (hlen : (toModelChain cl.tail).length + (toModelChain tl).length < 2 ^ 62)
    (hSign : ∀ b : Block, b.key_index = key_index →
      (∃ s0 h0 p0 ps0 c0, I.block_id crypto s0 h0 p0 ps0 c0 key_index = ok b.id) →
      ∃ key s, I.CryptoInst.key_for crypto me key_index = ok key ∧
      I.CryptoInst.sign crypto sk b = ok s ∧ I.CryptoInst.verify crypto key b s = ok true)
    (hId : ∀ s h p ps c k, ∃ id, I.block_id crypto s h p ps c k = ok id)
    {bad : MoltPetit.Model.ByzantineSlots}
    (hBudget : MoltPetit.Model.ByzantineBounded n.val bad)
    (hCover : ∀ u : Nat, tipS.val + 2 ≤ u + n.val → u + n.val ≤ at_slot.val + 1 →
      ∀ s, ¬ bad s → u ≤ s → s < u + n.val →
        s = at_slot.val ∨ ∃ B ∈ (toModelClaim cl).tail ++ toModelChain tl, B.slot = s)
    {fg : FloorsG U64} {fl : FloorList} {f : U64}
    (hfg : I.cert_floors_state crypto cert = ok fg)
    (hfl : floors_of_state 0#u64 fg = ok fl)
    (hshape : floors_shape_ok n fl = ok true)
    (hKOld : key_mono_from n fl tl = ok true)
    (hf : floor_lookup fl me = ok f)
    (hKNew : f.val ≤ key_index.val ∧
      ∀ B ∈ toModelChain tl, MoltPetit.Model.producerForSlot n.val B.slot = me.val →
        B.keyIndex ≤ key_index.val),
    ∃ suffix' : SignedChain,
      produce_block_deployed I n me at_slot Δ lead contents key_index sk crypto cert suffix =
        ok (CertifiedChain.CC cert suffix') ∧
      validate_deployed_k I n at_slot Δ lead crypto cert suffix' = ok true

/-- Paper: sec:impl. Completeness of the whole-chain circuit's validator: a
chain the model accepts, with small slots and heights, is accepted. -/
def thm_valid_chain_be_complete : Prop :=
  ∀ {n q : U64} {c : Chain}
    (hn : 1 ≤ n.val) (hsmall : n.val < 2 ^ 62) (hq : quorum n = ok q)
    (hbound : ∀ B ∈ toModelChain c, B.slot < 2 ^ 62 ∧ B.height < 2 ^ 62)
    (h : MoltPetit.Model.ValidChain n.val (toModelChain c)),
    valid_chain_be UB () n q (toChainG c) = ok true

/-- Paper: sec:impl. Completeness of the mode-1 fold: a chain valid under
mode 1's full-chain rule, with small slots and heights, folds. -/
def thm_cert_fold_k_complete : Prop :=
  ∀ {n q : U64} {G : Block} {bs : List Block}
    (hn : 1 ≤ n.val) (hsmall : n.val < 2 ^ 62) (hq : quorum n = ok q)
    (hbound : ∀ b ∈ G :: bs, b.slot.val < 2 ^ 62 ∧ b.height.val < 2 ^ 62)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hV : MoltPetit.Model.validChainK n.val ((G :: bs).map toModelBlock) = true),
    ∃ out, FoldK n q (genesisState n.val G) (initFloors n.val G.key_index) bs out

/-- Paper: sec:impl. Completeness of the mode-2 fold. -/
def thm_cert_fold_sched_complete : Prop :=
  ∀ {n q era : U64} {G : Block} {bs : List Block}
    (hn : 1 ≤ n.val) (hsmall : n.val < 2 ^ 62) (hq : quorum n = ok q) (hera : 0 < era.val)
    (hbound : ∀ b ∈ G :: bs, b.slot.val < 2 ^ 62 ∧ b.height.val < 2 ^ 62)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hV : MoltPetit.Model.validChain n.val ((G :: bs).map toModelBlock) = true)
    (hPin : ∀ b ∈ bs, b.slot.val / era.val ≤ b.key_index.val),
    FoldSched n q era (genesisState n.val G) bs

/-- Paper: sec:impl. Completeness of the mode-3 fold. -/
def thm_cert_fold_lock_complete : Prop :=
  ∀ {n q : U64} {G : Block} {bs : List Block}
    (hn : 1 ≤ n.val) (hsmall : n.val < 2 ^ 62) (hq : quorum n = ok q)
    (hbound : ∀ b ∈ G :: bs, b.slot.val < 2 ^ 62 ∧ b.height.val < 2 ^ 62)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hV : MoltPetit.Model.validChain n.val ((G :: bs).map toModelBlock) = true)
    (hLock : MoltPetit.Model.lockstepOk n.val ((G :: bs).map toModelBlock) = true),
    FoldLock n q (genesisState n.val G) G.key_index bs

end


section
open MoltPetit.Model

/-- Paper: Theorem thm:lc for the TypeScript deployed client (same-time companion).
Certificate soundness is scoped to the held certificates `h`, `h'`, and availability
is scoped to the two compared chains. -/
def thm_ts_deployed_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
    ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps.tipSig h))
    (hUnf' : certOps'.verify h' = true →
    ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps'.tipSig h'))
    (hval : MoltPetit.validateDeployed n now Δ lead sigOps certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployed n now' Δ lead sigOps certOps'
    (.cc h' (toTSSigned sc')) = true)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length),
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k

/-- Cross-time deployed finality (by tip height) for the TypeScript `validateDeployed` client. -/
def thm_ts_deployed_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
    ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps.tipSig h))
    (hUnf' : certOps'.verify h' = true →
    ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps'.tipSig h'))
    (hval : MoltPetit.validateDeployed n now Δ lead sigOps certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployed n now' Δ lead sigOps certOps'
    (.cc h' (toTSSigned sc')) = true)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    (hHeightLe : tipHeightD (c ++ stripSigs sc) ≤ tipHeightD (c' ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n ≤ tipHeightD (c ++ stripSigs sc)),
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k

/-- Symmetric cross-time agreement for the TypeScript `validateDeployed` client. -/
def thm_ts_deployed_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
    ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps.tipSig h))
    (hUnf' : certOps'.verify h' = true →
    ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps'.tipSig h'))
    (hval : MoltPetit.validateDeployed n now Δ lead sigOps certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployed n now' Δ lead sigOps certOps'
    (.cc h' (toTSSigned sc')) = true)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length),
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k

/-- Slot-order cross-time finality companion for the TypeScript `validateDeployed` client. -/
def thm_ts_deployed_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
    ∃ cl : CertClaim, certOps.claim h = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps.tipSig h))
    (hUnf' : certOps'.verify h' = true →
    ∃ cl : CertClaim, certOps'.claim h' = toTSClaim cl ∧
    GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
    TSTipSigned n sigOps G cl (certOps'.tipSig h'))
    (hval : MoltPetit.validateDeployed n now Δ lead sigOps certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployed n now' Δ lead sigOps certOps'
    (.cc h' (toTSSigned sc')) = true)
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    (hTipLe : tipSlotD (c ++ stripSigs sc) ≤ tipSlotD (c' ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length),
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k

/-- Paper: cited in sec:impl (Theorem thm:lc for TS `validateDeployedState`, same-time companion).
Two clients use independent Rust verifiers `crypto, crypto'`, per-certificate Rust fold-circuit
attestations (`hA`, `hA'`) via `hAttest`/`hAttest'` and `hSameVerifier`/`hSameVerifier'`, and
availability scoped to the two compared chains. -/
def thm_ts_deployed_state_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n q : Aeneas.Std.U64} (hn : 1 ≤ n.val)
    (hq : molt_petit.quorum n = Aeneas.Std.Result.ok q)
    {C : Type} (I : molt_petit.CryptoD C) (crypto crypto' : C)
    {exposed : Exposure} {log : TimedLog}
    {G : molt_petit.Block} {R R' : Nat}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = Aeneas.Std.Result.ok true)
    {sG : molt_petit.Hash}
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    (hSigG' : Rust.SigOn I.CryptoInst crypto' n G sG)
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      exposed log (Rust.toModelBlock G))
    (hClock : HonestClockOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      σ exposed log)
    (hBudget : ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + maxByzantine n.val + σ + 1 ≤ quorum n.val + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate}
    {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState (n.val : Int) now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState (n.val : Int) now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)}
    {stO stO' : molt_petit.CertStateG Aeneas.Std.U64} {ts ts' : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    (hA' : Rust.AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAttest :
      0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      tsStateView n.val (stateOf h) = Rust.stateView n.val stO ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps.tipSig h)))
    (hAttest' :
      0 ≤ (stateOf' h').tipId ∧ 0 ≤ (stateOf' h').tipSlot ∧ 0 ≤ (stateOf' h').tipHeight ∧
      tsStateView n.val (stateOf' h') = Rust.stateView n.val stO' ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto' n G T →
        Rust.SigOn I.CryptoInst crypto' n T ts' →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps'.tipSig h')))
    (hSameVerifier : ∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hSameVerifier' : ∀ ⦃B : Block⦄, Rust.DSigned I crypto' n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hAvail : ∀ B ∈ (G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc,
      AvailableAt log (Rust.toModelBlock G) B R)
    (hAvail' : ∀ B ∈ (G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc',
      AvailableAt log (Rust.toModelBlock G) B R')
    {k : Nat}
    (hDeep : k + n.val < ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc).length)
    (hDeep' : k + n.val < ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc').length),
    blockAt? ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) k =
    blockAt? ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc') k

/-- Cross-time finality (by tip height) for TS `validateDeployedState` rooted in Rust `AttestsCore`. -/
def thm_ts_deployed_state_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n q : Aeneas.Std.U64} (hn : 1 ≤ n.val)
    (hq : molt_petit.quorum n = Aeneas.Std.Result.ok q)
    {C : Type} (I : molt_petit.CryptoD C) (crypto crypto' : C)
    {exposed : Exposure} {log : TimedLog}
    {G : molt_petit.Block} {R R' : Nat}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = Aeneas.Std.Result.ok true)
    {sG : molt_petit.Hash}
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    (hSigG' : Rust.SigOn I.CryptoInst crypto' n G sG)
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      exposed log (Rust.toModelBlock G))
    (hClock : HonestClockOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      σ exposed log)
    (hLag : HonestLagOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      δ_s exposed log (Rust.toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + maxByzantine n.val + σ + 1 ≤ quorum n.val + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate}
    {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState (n.val : Int) now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState (n.val : Int) now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)}
    {stO stO' : molt_petit.CertStateG Aeneas.Std.U64} {ts ts' : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    (hA' : Rust.AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAttest :
      0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      tsStateView n.val (stateOf h) = Rust.stateView n.val stO ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps.tipSig h)))
    (hAttest' :
      0 ≤ (stateOf' h').tipId ∧ 0 ≤ (stateOf' h').tipSlot ∧ 0 ≤ (stateOf' h').tipHeight ∧
      tsStateView n.val (stateOf' h') = Rust.stateView n.val stO' ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto' n G T →
        Rust.SigOn I.CryptoInst crypto' n T ts' →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps'.tipSig h')))
    (hSameVerifier : ∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hSameVerifier' : ∀ ⦃B : Block⦄, Rust.DSigned I crypto' n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hAvail : ∀ B ∈ (G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc,
      AvailableAt log (Rust.toModelBlock G) B R)
    (hAvail' : ∀ B ∈ (G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc',
      AvailableAt log (Rust.toModelBlock G) B R')
    (hHeightLe : tipHeightD ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) ≤
      tipHeightD ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n.val ≤ tipHeightD ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc)),
    blockAt? ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) k =
    blockAt? ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc') k

/-- Symmetric cross-time agreement for TS `validateDeployedState` rooted in Rust `AttestsCore`. -/
def thm_ts_deployed_state_cross_agreement : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n q : Aeneas.Std.U64} (hn : 1 ≤ n.val)
    (hq : molt_petit.quorum n = Aeneas.Std.Result.ok q)
    {C : Type} (I : molt_petit.CryptoD C) (crypto crypto' : C)
    {exposed : Exposure} {log : TimedLog}
    {G : molt_petit.Block} {R R' : Nat}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = Aeneas.Std.Result.ok true)
    {sG : molt_petit.Hash}
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    (hSigG' : Rust.SigOn I.CryptoInst crypto' n G sG)
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      exposed log (Rust.toModelBlock G))
    (hClock : HonestClockOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      σ exposed log)
    (hLag : HonestLagOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      δ_s exposed log (Rust.toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + maxByzantine n.val + σ + 1 ≤ quorum n.val + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate}
    {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState (n.val : Int) now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState (n.val : Int) now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)}
    {stO stO' : molt_petit.CertStateG Aeneas.Std.U64} {ts ts' : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    (hA' : Rust.AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAttest :
      0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      tsStateView n.val (stateOf h) = Rust.stateView n.val stO ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps.tipSig h)))
    (hAttest' :
      0 ≤ (stateOf' h').tipId ∧ 0 ≤ (stateOf' h').tipSlot ∧ 0 ≤ (stateOf' h').tipHeight ∧
      tsStateView n.val (stateOf' h') = Rust.stateView n.val stO' ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto' n G T →
        Rust.SigOn I.CryptoInst crypto' n T ts' →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps'.tipSig h')))
    (hSameVerifier : ∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hSameVerifier' : ∀ ⦃B : Block⦄, Rust.DSigned I crypto' n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hAvail : ∀ B ∈ (G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc,
      AvailableAt log (Rust.toModelBlock G) B R)
    (hAvail' : ∀ B ∈ (G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc',
      AvailableAt log (Rust.toModelBlock G) B R')
    {k : Nat}
    (hDeep : k + n.val < ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc).length)
    (hDeep' : k + n.val < ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc').length),
    blockAt? ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) k =
    blockAt? ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc') k

/-- Slot-order cross-time finality companion for TS `validateDeployedState` rooted in Rust `AttestsCore`. -/
def thm_ts_deployed_state_finality_slot : Prop :=
  ∀ {σ δ_s ℓ φ : Nat}
    {n q : Aeneas.Std.U64} (hn : 1 ≤ n.val)
    (hq : molt_petit.quorum n = Aeneas.Std.Result.ok q)
    {C : Type} (I : molt_petit.CryptoD C) (crypto crypto' : C)
    {exposed : Exposure} {log : TimedLog}
    {G : molt_petit.Block} {R R' : Nat}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = Aeneas.Std.Result.ok true)
    {sG : molt_petit.Hash}
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    (hSigG' : Rust.SigOn I.CryptoInst crypto' n G sG)
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      exposed log (Rust.toModelBlock G))
    (hClock : HonestClockOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      σ exposed log)
    (hLag : HonestLagOn
      (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
      δ_s exposed log (Rust.toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + maxByzantine n.val + σ + 1 ≤ quorum n.val + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate}
    {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState (n.val : Int) now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState (n.val : Int) now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)}
    {stO stO' : molt_petit.CertStateG Aeneas.Std.U64} {ts ts' : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    (hA' : Rust.AttestsCore I crypto' n q G sG bs' stO' ts')
    (hAttest :
      0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      tsStateView n.val (stateOf h) = Rust.stateView n.val stO ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps.tipSig h)))
    (hAttest' :
      0 ≤ (stateOf' h').tipId ∧ 0 ≤ (stateOf' h').tipSlot ∧ 0 ≤ (stateOf' h').tipHeight ∧
      tsStateView n.val (stateOf' h') = Rust.stateView n.val stO' ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto' n G T →
        Rust.SigOn I.CryptoInst crypto' n T ts' →
        TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps'.tipSig h')))
    (hSameVerifier : ∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hSameVerifier' : ∀ ⦃B : Block⦄, Rust.DSigned I crypto' n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
    (hAvail : ∀ B ∈ (G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc,
      AvailableAt log (Rust.toModelBlock G) B R)
    (hAvail' : ∀ B ∈ (G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc',
      AvailableAt log (Rust.toModelBlock G) B R')
    (hTipLe : tipSlotD ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) ≤
      tipSlotD ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n.val < ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc).length),
    blockAt? ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc) k =
    blockAt? ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ stripSigs sc') k

end

/-! ## Model statements -/

section
open MoltPetit.Model

/-- Paper: sec:rules. The incremental check is the from-genesis check: a
non-empty chain extended by `b` is valid iff the chain is valid, `b` is a
child of its tip, and every window `b` completes is dense. -/
def thm_validChain_snoc : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {c : Chain} {t b : Block}
    (hTip : c.getLast? = some t),
    validChain n (c ++ [b]) = true ↔
      (validChain n c = true ∧ childOk t b = true ∧
       ∀ u : Nat, t.slot + 2 ≤ u + n → u + n ≤ b.slot + 1 →
         quorum n ≤ windowCount (c ++ [b]) u n)

/-- Paper: sec:rotation (untimed mode 3, two clock readings). As
`lockstepGen_recent_certified_history_agreement`, but each client checks
recency at its own reading; the package is at the earlier one. -/
def thm_lockstepGen_recent_certified_history_agreement_two_readings : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now now' Δ : Nat} {G : Block} {Formed : Block → Prop}
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageGenOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned (min now now') Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now' ≤ sTip'.slot + Δ)
    (hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest'))
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: sec:lc. The certificate form of `exposure_agreement_ever_on`:
under the lifetime budget, no clock assumption. Availability is scoped to the two
compared certified chains (`hAvail`, `hAvail'`). -/
def thm_exposure_certified_agreement_ever_on : Prop :=
  ∀ {n φ : Nat} (hn : 1 ≤ n)
    {Signed : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Signed exposed log G)
    (hBudget : ExposureBoundedEver n φ exposed)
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
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: thm:live-run (generic form). -/
def thm_liveness_global_timed : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        spec.chainCheck (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: thm:live-run (mode 1). -/
def thm_liveness_global_timed_k : Prop :=
  ∀ {n Δ : Nat}
    (r : TimedSyncRun n (ModeSpec.mode1 n) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: thm:live-run (mode 2). -/
def thm_liveness_global_timed_sched : Prop :=
  ∀ {n Δ : Nat} {schedule : Nat → Nat}
    (hG0 : schedule 0 = 0)
    (r : TimedSyncRun n (ModeSpec.mode2 n schedule) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          schedPinned schedule (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        schedPinned schedule (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: thm:live-run (mode 3). -/
def thm_liveness_global_timed_lock : Prop :=
  ∀ {n Δ : Nat} {rosterGen : Nat → Nat}
    (hMono : Monotone rosterGen) (hG0 : rosterGen 0 = 0)
    (r : TimedSyncRun n (ModeSpec.mode3 n rosterGen) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true ∧
          lockstepOk n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        lockstepOk n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: cited in sec:liveness (below thm:final). -/
def thm_liveness_finality : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: cited in sec:liveness (below thm:final). -/
def thm_liveness_finality_cross : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: thm:final. Single-node non-reversion for safety-only timed runs under `ExposureBounded` (`fmax`). -/
def thm_timed_safety_finality : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: thm:final. Cross-node, cross-time agreement for safety-only timed runs under `ExposureBounded` (`fmax`). -/
def thm_timed_safety_finality_cross : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: cited in sec:liveness (below thm:final); TimedSyncRun corollary of thm:final. Single-node non-reversion for timed runs under `ExposureBounded` (`fmax`). -/
def thm_timed_run_finality : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: cited in sec:liveness (below thm:final); TimedSyncRun corollary of thm:final. Cross-node, cross-time agreement for timed runs under `ExposureBounded` (`fmax`). -/
def thm_timed_run_finality_cross : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: thm:tight; tightness of `thm_liveness_global_timed`. For every `n ≥ 4`, every recency bound `Δ + 1 ≤ cmax n`, and every sound mode specification, raising the bad-slot budget by one (`livenessBudget n + 1`) falsifies global synchronous liveness. -/
def thm_not_liveness_global_timed_over_budget : Prop :=
  ∀ (n Δ : Nat) (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ cmax n)
    (spec : ModeSpec n) (hMode : ModeSpecOk spec),
    ¬ (∀ (r : TimedSyncRun n spec Δ),
        ByzantineBoundedG (livenessBudget n + 1) n r.bad →
        ∀ t : Nat,
          (1 ≤ t → ¬ r.bad t →
            ∃ (p : r.Owner) (b : Block),
              r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
              r.produced p t = some b ∧
              validChain n (r.preChain p t ++ [b]) = true ∧
              spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
          ∀ v : r.Owner,
            validChain n (r.postChain v t) = true ∧
            spec.chainCheck (r.postChain v t) = true ∧
            ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
              (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t))

/-- Paper: thm:tight; tightness of `thm_liveness_global_timed`. Explicit fresh-tip tie-break attack run for `n ≥ 6` and arbitrary `Δ`, halting permanently at `n + livenessBudget n + 1` (and meeting the safety budgets for `n ≥ 7, n ≠ 9`). -/
def thm_liveness_budget_tight : Prop :=
  ∀ (n Δ : Nat) (hn : 6 ≤ n) (spec : ModeSpec n) (hMode : ModeSpecOk spec),
    ∃ (r : TimedSyncRun n spec Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t)

/-- Paper: thm:tight; tightness of `thm_liveness_global_timed` inside the safety budget (`n ≥ 7, n ≠ 9`). Safety (`ByzantineBounded` and `ExposureBounded`) holds while liveness fails permanently. -/
def thm_liveness_budget_tight_inside_safety : Prop :=
  ∀ (n Δ : Nat) (hn7 : 7 ≤ n) (hne9 : n ≠ 9) (spec : ModeSpec n) (hMode : ModeSpecOk spec),
    ∃ (r : TimedSyncRun n spec Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      ByzantineBounded n r.bad ∧
      (∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t)

/-- Paper: not cited by name; concrete `n = 7, Δ = 0` Plain-mode tightness witness where safety holds and liveness halts at slot `9`. -/
def thm_liveness_budget_tight_n7 : Prop :=
  ∃ (r : TimedSyncRun 7 (ModeSpec.plain 7) 0),
    ByzantineBoundedG (livenessBudget 7 + 1) 7 r.bad ∧
    ByzantineBounded 7 r.bad ∧
    (∀ ℓ φ, ExposureBounded 7 ℓ φ r.exposed) ∧
    ¬ r.bad 9 ∧
    (∀ p : r.Owner, r.produced p 9 = none) ∧
    (∀ v : r.Owner, (r.postChain v 9).length < 1 + honestSlotsIn r.bad 1 9)

/-- Paper: symbolic-crypto corollary of `thm_liveness_global_timed` (`thm:live-run`, generic form); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymFormed`/`SymEventValid`/`SymSignedAtNonGen`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `honest_mapped`, `hMode`, `hExpDecomp`, `hNet`, and `hBudget`. -/
def thm_symbolic_liveness_global_timed : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        spec.chainCheck (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: symbolic-crypto corollary of `thm_timed_safety_finality` (`thm:final`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymFormed`/`SymEventValid`/`SymSignedAtNonGen`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget` and `hL'`. -/
def thm_symbolic_timed_safety_finality : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: symbolic-crypto corollary of `thm_exposure_agreement_on` (full-chain core of `thm:lc`); derives `ChainOrderOn`, `id_inj`, and `hAvail`/`hAvail'` via `sym_availableAt_of_signedAt` from `hSigned`/`hSigned'`, while projecting `honest_once` from `hCustody` + `hHonOnce` and assuming `HonestClockOn`, `ExposureBounded`, and `Adm` on both chains. -/
def thm_symbolic_exposure_agreement_on : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    (hSigned' : ∀ B ∈ c', B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length),
    blockAt? c h = blockAt? c' h

/-- Paper: symbolic-crypto corollary of `thm_no_early_signing` (`lem:forge`); derives `ChainOrderOn` and `hAvail` via `sym_availableAt_of_signedAt` from `hSigned`, while assuming `HonestClockOn`, `ExposureBounded`, and `Adm` on `c`. -/
def thm_symbolic_no_early_signing : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ traceLog hexec.keyOf hexec.events r),
    B.slot ≤ r + ℓ

/-- Paper: symbolic-crypto corollary of `thm_exposure_certified_agreement_on` (`thm:lc`); derives `ChainOrderOn`, `id_inj`, and `hbridge` (`sym_hbridge_nonGen` on `SymSignedAtNonGen`), while projecting `honest_once` from `hCustody` + `hHonOnce` and assuming `HonestClockOn`, `ExposureBounded`, and `Adm` on the certified suffix/history. -/
def thm_symbolic_exposure_certified_agreement_on : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧ s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
      quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B) G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B) G cl' c')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: symbolic-crypto corollary of `thm_timed_light_client_finality` (`thm:lc`, cross-time finality by tip height); derives `ChainOrderOn`, `id_inj`, and `AvailableAt` on the two compared certified chains from `SymbolicExecution`, assuming `HonestLagOn` on `traceLog` and `δ_s < φ`. -/
def thm_symbolic_timed_light_client_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧ s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
      quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B) G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B ∧ Adm B) G cl' c')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: cited in sec:assumptions; non-vacuity of `thm_symbolic_liveness_global_timed` (there exists a `SymbolicSyncRun 4 (ModeSpec.plain 4) 2` meeting `livenessBudget 4`, so all premises of `thm_symbolic_liveness_global_timed` are jointly satisfiable). -/
def thm_symbolic_sync_run_nonvacuous : Prop :=
  ∃ r : SymbolicSyncRun 4 (ModeSpec.plain 4) 2,
    (4 : Nat) ≤ 4 ∧ 2 + 1 ≤ cmax 4 ∧
    ByzantineBoundedG (livenessBudget 4) 4 r.bad

/-! ## Extended Symbolic Cryptography Corollaries (I2a, I3, I4/I5a, I6) -/

/-- Paper: symbolic-crypto corollary of `thm_ts_timed_certified_agreement` (`sec:impl`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` + check-time signature holding (`SymSignedTSChainAt`) + `SymSignedAtNonGen` on the certified history. -/
def thm_symbolic_ts_timed_certified_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block} {R : Nat}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Formed : Block → Prop}
    (hFormedAdm : ∀ ⦃B : Block⦄, Formed B → Adm B)
    {certOps certOps' : MoltPetit.CertOps}
    (hUnf : ∀ hc : MoltPetit.RawCertificate, certOps.verify hc = true →
    ∃ cl : CertClaim, certOps.claim hc = toTSClaim cl ∧
    GroundedCert n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B) G cl)
    (hUnf' : ∀ hc : MoltPetit.RawCertificate, certOps'.verify hc = true →
    ∃ cl : CertClaim, certOps'.claim hc = toTSClaim cl ∧
    GroundedCert n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B) G cl)
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateCertifiedChain n (tsSymSigOps hexec.gidSeed) certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateCertifiedChain n (tsSymSigOps hexec.gidSeed) certOps'
    (.cc h' (toTSSigned sc')) = true)
    (hScSig : SymSignedTSChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc)
    (hScSig' : SymSignedTSChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc')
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
    (hc : GroundedHistory n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B) G cl c)
    (hc' : GroundedHistory n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B) G cl' c')
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length)
    (hDeep' : k + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: symbolic-crypto corollary of `thm_ts_deployed_agreement` (`sec:impl`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` + check-time signature holding (`SymSignedTSChainAt`) + `TSFormed` + `SymSignedAtNonGen` on the certified history. -/
def thm_symbolic_ts_deployed_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block} {R R' : Nat}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    (hFormedAdm : ∀ ⦃B : Block⦄, TSFormed n (tsSymSigOps hexec.gidSeed) G B → Adm B)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    (hUnf : ∀ hc : MoltPetit.RawCertificate, certOps.verify hc = true →
    ∃ cl : CertClaim, certOps.claim hc = toTSClaim cl ∧
    GroundedCert n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl ∧
    TSTipSigned n (tsSymSigOps hexec.gidSeed) G cl (certOps.tipSig hc))
    (hUnf' : ∀ hc : MoltPetit.RawCertificate, certOps'.verify hc = true →
    ∃ cl : CertClaim, certOps'.claim hc = toTSClaim cl ∧
    GroundedCert n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R' B ∧ TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl ∧
    TSTipSigned n (tsSymSigOps hexec.gidSeed) G cl (certOps'.tipSig hc))
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployed n now Δ lead (tsSymSigOps hexec.gidSeed) certOps
    (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployed n now' Δ lead (tsSymSigOps hexec.gidSeed) certOps'
    (.cc h' (toTSSigned sc')) = true)
    (hScSig : SymSignedTSChainAt n hexec.events hexec.gidSeed hexec.gRand G R sc)
    (hScSig' : SymSignedTSChainAt n hexec.events hexec.gidSeed hexec.gRand G R' sc')
    {cl cl' : CertClaim}
    (hcl : certOps.claim h = toTSClaim cl)
    (hcl' : certOps'.claim h' = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl c)
    (hc' : GroundedHistory n (fun B => SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R' B ∧ TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl' c')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length),
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k

/-- Paper: symbolic-crypto corollary of `thm_keyrot_loss_agreement` (`thm:keyloss`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` + check-time signature holding (`SymSignedChainAt`). -/
def thm_symbolic_keyrot_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainK n symSigOps symRegistry sc = true)
    (hVal' : validSignedChainK n symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_keyrot_loss_finality` (`thm:keyloss`, cross-time finality by tip height). -/
def thm_symbolic_keyrot_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainK n symSigOps symRegistry sc = true)
    (hVal' : validSignedChainK n symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_lockstep_loss_agreement` (`sec:rotation`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` + check-time signature holding (`SymSignedChainAt`). -/
def thm_symbolic_lockstep_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainLock n symSigOps symRegistry sc = true)
    (hVal' : validSignedChainLock n symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_lockstep_loss_finality` (`sec:rotation`, cross-time finality by tip height). -/
def thm_symbolic_lockstep_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainLock n symSigOps symRegistry sc = true)
    (hVal' : validSignedChainLock n symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_sched_loss_agreement` (`sec:rotation`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` + check-time signature holding (`SymSignedChainAt`). -/
def thm_symbolic_sched_loss_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainSched n schedule symSigOps symRegistry sc = true)
    (hVal' : validSignedChainSched n schedule symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_sched_loss_finality` (`sec:rotation`, cross-time finality by tip height). -/
def thm_symbolic_sched_loss_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainSched n schedule symSigOps symRegistry sc = true)
    (hVal' : validSignedChainSched n schedule symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_sched_exposure_agreement` (`thm:sched`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` (gated by `schedule B.slot ≤ B.keyIndex`) + check-time signature holding (`SymSignedChainAt`). -/
def thm_symbolic_sched_exposure_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block}
    (hexec : SymbolicExecution (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex)
      (schedExposed n schedule Controlled Stolen) G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) σ
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainSched n schedule symSigOps symRegistry sc = true)
    (hVal' : validSignedChainSched n schedule symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n < (stripSigs sc).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_sched_exposure_finality` (`thm:sched`, cross-time finality by tip height). -/
def thm_symbolic_sched_exposure_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block}
    (hexec : SymbolicExecution (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex)
      (schedExposed n schedule Controlled Stolen) G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) σ
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) δ_s
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ (schedExposed n schedule Controlled Stolen))
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {sc sc' : SignedChain SymTerm}
    (hVal : validSignedChainSched n schedule symSigOps symRegistry sc = true)
    (hVal' : validSignedChainSched n schedule symSigOps symRegistry sc' = true)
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
    {h : Nat}
    (hDeep : h + n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_sched_exposure_certified_agreement` (`thm:sched`); derives `ChainOrderOn`, `id_inj`, and `hbridge` from Dolev–Yao `SymbolicExecution` (gated by `schedule B.slot ≤ B.keyIndex`) + `SymSignedAtNonGen` on the certified suffix/history. -/
def thm_symbolic_sched_exposure_certified_agreement : Prop :=
  ∀ {n σ ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block}
    (hexec : SymbolicExecution (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex)
      (schedExposed n schedule Controlled Stolen) G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) σ
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events))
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
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧
      Adm B ∧ schedule B.slot ≤ B.keyIndex)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧
      Adm B ∧ schedule B.slot ≤ B.keyIndex)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => B = G ∨ (SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => B = G ∨ (SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)) G cl' c')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: symbolic-crypto corollary of `thm_sched_exposure_certified_finality` (`thm:sched`, cross-time certified finality by tip height). -/
def thm_symbolic_sched_exposure_certified_finality : Prop :=
  ∀ {n σ δ_s ℓ φ : Nat} {schedule : Nat → Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop}
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block}
    (hexec : SymbolicExecution (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex)
      (schedExposed n schedule Controlled Stolen) G)
    (hKey : hexec.keyOf = symKeyOf n)
    (hClock : HonestClockOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) σ
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events))
    (hLag : HonestLagOn (fun B => Adm B ∧ schedule B.slot ≤ B.keyIndex) δ_s
      (schedExposed n schedule Controlled Stolen) (traceLog hexec.keyOf hexec.events) G)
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
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧
      Adm B ∧ schedule B.slot ≤ B.keyIndex)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R' B ∧
      Adm B ∧ schedule B.slot ≤ B.keyIndex)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistorySched n schedule
      (fun B => B = G ∨ (SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)) G cl c)
    (hc' : GroundedHistorySched n schedule
      (fun B => B = G ∨ (SymSignedAtNonGen (symKeyOf n) hexec.events hexec.gidSeed hexec.gRand G R' B ∧ Adm B)) G cl' c')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_recent_certified_suffix_agreement` (`sec:rotation`); derives `SignedHashInjective` from `SymGenesisHashed` and `SymHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_recent_certified_suffix_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} (gidSeed : Nat)
    (hG : SymGenesisHashed gidSeed G)
    {Occurred : Block → Prop}
    (hP : LockstepPackageGenOn (fun B => Occurred B ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + 2 * n < (s₁ :: srest).length)
    (hDeep' : i' + 2 * n < (s₁' :: srest').length),
    B = B'

/-- Paper: symbolic-crypto corollary of `thm_lockstep_recent_certified_suffix_agreement` (`sec:rotation`); derives `SignedHashInjective` from `SymGenesisHashed` and `SymHashed` while retaining `LockstepPackageOn`. -/
def thm_symbolic_lockstep_recent_certified_suffix_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {R T : Nat} (gidSeed : Nat)
    (hG : SymGenesisHashed gidSeed G)
    {Occurred : Block → Prop}
    (hP : LockstepPackageOn (fun B => Occurred B ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + n < (s₁ :: srest).length)
    (hDeep' : i' + n < (s₁' :: srest').length),
    B = B'

/-- Paper: symbolic-crypto corollary of `thm_lockstep_recent_certified_history_agreement` (`sec:rotation`); derives `ChainsIdInjective` from `SymHashed` while retaining `LockstepPackageOn`. -/
def thm_symbolic_lockstep_recent_certified_history_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {R T : Nat} (gidSeed : Nat)
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry (SymHashed gidSeed) B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry (SymHashed gidSeed) B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {k : Nat}
    (hDeep : k + n < (c ++ s₁ :: srest).length)
    (hDeep' : k + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_recent_certified_history_agreement` (`sec:rotation`); derives `ChainsIdInjective` from `SymHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_recent_certified_history_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} (gidSeed : Nat)
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageGenOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry (SymHashed gidSeed) B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry (SymHashed gidSeed) B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_recent_certified_history_agreement_two_readings` (`sec:rotation`); derives `ChainsIdInjective` from `SymHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_recent_certified_history_agreement_two_readings : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now now' Δ : Nat} {G : Block} (gidSeed : Nat)
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageGenOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned (min now now') Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry (SymHashed gidSeed)) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry (SymHashed gidSeed) B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
    s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
    u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry (SymHashed gidSeed) B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now' ≤ sTip'.slot + Δ)
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k

/-- Paper: symbolic-crypto corollary of `thm_lockstep_recent_tip_ancestor_mem` (`thm:lock`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageOn`. -/
def thm_symbolic_lockstep_recent_tip_ancestor_mem : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block} {R T : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block}
    (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - n) = some B),
    ∃ i', i' + n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_recent_genesis_agreement` (`thm:lock-gen`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_recent_genesis_agreement : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong : 2 * n < (stripSigs sc).length) (hLong' : 2 * n < (stripSigs sc').length),
    ∃ P : Block, blockAt? (stripSigs sc) 0 = some P ∧ blockAt? (stripSigs sc') 0 = some P

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_recent_tip_ancestor_mem` (`thm:lock-gen`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_recent_tip_ancestor_mem : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong : 2 * n < (stripSigs sc).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block} (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - 2 * n) = some B),
    ∃ i', i' + 2 * n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_shared_prefix_sharp` (`sec:rotation`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_shared_prefix_sharp : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    (hle : sTip.slot ≤ sTip'.slot)
    {k : Nat} {B : Block} (hB : blockAt? (stripSigs sc) k = some B)
    (hDeep : k + n + (sTip.slot + 1) % n < (stripSigs sc).length),
    ∃ P : Block, blockAt? (stripSigs sc) k = some P ∧ blockAt? (stripSigs sc') k = some P

/-- Paper: symbolic-crypto corollary of `thm_lockstepGen_shared_prefix_symmetric` (`thm:lock-gen`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstepGen_shared_prefix_symmetric : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal : validSignedChainLock n ops registry sc = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block} (hTipS : (stripSigs sc).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent : now ≤ sTip.slot + Δ) (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_lockstep_client_safety` (`thm:lock`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageOn`. -/
def thm_symbolic_lockstep_client_safety : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat} {G : Block} {R T : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ G R T)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n < (stripSigs sc ).length)
    (hDeep' : h + n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_lockstep_client_safety_gen` (`thm:lock-gen`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageGenOn`. -/
def thm_symbolic_lockstep_client_safety_gen : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_lockstep_client_safety_timed` (`sec:rotation`); derives `ChainsIdInjective` from `SymChainHashed` while retaining `LockstepPackageTimedOn`. -/
def thm_symbolic_lockstep_client_safety_timed : Prop :=
  ∀ {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {stolenAt : Nat → Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    (gidSeed : Nat)
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageTimedOn (fun B => (B ∈ stripSigs sc ∨ B ∈ stripSigs sc') ∧ SymHashed gidSeed B)
      n rosterGen ops registry rented stolenAt honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hHashed  : SymChainHashed gidSeed (stripSigs sc))
    (hHashed' : SymChainHashed gidSeed (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Paper: symbolic-crypto corollary of `thm_timed_safety_finality_cross` (`thm:final`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymFormed`/`SymEventValid`/`SymSignedAtNonGen`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget` and `hL'`. -/
def thm_symbolic_timed_safety_finality_cross : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: symbolic-crypto corollary of `thm_liveness_finality` (`sec:liveness`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget`. -/
def thm_symbolic_liveness_finality : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: symbolic-crypto corollary of `thm_liveness_finality_cross` (`sec:liveness`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget`. -/
def thm_symbolic_liveness_finality_cross : Prop :=
  ∀ {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: symbolic-crypto corollary of `thm_timed_run_finality` (`sec:liveness`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget` and `hL'`. -/
def thm_symbolic_timed_run_finality : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k

/-- Paper: symbolic-crypto corollary of `thm_timed_run_finality_cross` (`sec:liveness`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun`, while projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget` and `hL'`. -/
def thm_symbolic_timed_run_finality_cross : Prop :=
  ∀ {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length),
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k

/-- Paper: symbolic-crypto corollary of `thm_liveness_global_timed_k` (`thm:live-run`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun` in Mode 1. -/
def thm_symbolic_liveness_global_timed_k : Prop :=
  ∀ {n Δ : Nat}
    (r : SymbolicSyncRun n (ModeSpec.mode1 n) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: symbolic-crypto corollary of `thm_liveness_global_timed_sched` (`thm:live-run`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun` in Mode 2. -/
def thm_symbolic_liveness_global_timed_sched : Prop :=
  ∀ {n Δ : Nat} {schedule : Nat → Nat}
    (hG0 : schedule 0 = 0)
    (r : SymbolicSyncRun n (ModeSpec.mode2 n schedule) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          schedPinned schedule (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        schedPinned schedule (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: symbolic-crypto corollary of `thm_liveness_global_timed_lock` (`thm:live-run`); derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail` from Dolev–Yao `SymbolicSyncRun` in Mode 3. -/
def thm_symbolic_liveness_global_timed_lock : Prop :=
  ∀ {n Δ : Nat} {rosterGen : Nat → Nat}
    (hMono : Monotone rosterGen) (hG0 : rosterGen 0 = 0)
    (r : SymbolicSyncRun n (ModeSpec.mode3 n rosterGen) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ cmax n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad),
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true ∧
          lockstepOk n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        lockstepOk n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)

/-- Paper: symbolic-crypto corollary of `thm_exposure_agreement_ever_on` (`sec:lc`); derives `id_inj` and `hAvail`/`hAvail'` from `SymbolicExecution` + `SymSignedAtNonGen` under `ExposureBoundedEver`. -/
def thm_symbolic_exposure_agreement_ever_on : Prop :=
  ∀ {n φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    (hSigned' : ∀ B ∈ c', B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length),
    blockAt? c h = blockAt? c' h

/-- Paper: symbolic-crypto corollary of `thm_exposure_certified_agreement_ever_on` (`sec:lc`); derives `id_inj` and `hbridge` from `SymbolicExecution` + `SymSignedAtNonGen` under `ExposureBoundedEver`. -/
def thm_symbolic_exposure_certified_agreement_ever_on : Prop :=
  ∀ {n φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hBudget : ExposureBoundedEver n φ exposed)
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
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B) G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B) G cl' c')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

/-- Paper: symbolic-crypto corollary of `thm_exposure_no_early_signing_ever_on` (`sec:lc`); derives `ChainOrderOn` and `hAvail` from `SymbolicExecution` + `SymSignedAtNonGen` under `ExposureBoundedEver`. -/
def thm_symbolic_exposure_no_early_signing_ever_on : Prop :=
  ∀ {n σ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.keyOf hexec.events))
    (hBudget : ExposureBoundedEver n φ exposed)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G → SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G) (hSlot : n - 1 ≤ B.slot)
    {r : Nat} (hr : B ∈ traceLog hexec.keyOf hexec.events r),
    B.slot ≤ r + (n + maxByzantine n + σ + 1 - quorum n)

end

-- BEGIN SYMBOLIC-256 (WP5)
section
open Aeneas Std Result Rust molt_petit

/-- Paper: symbolic-crypto corollary of `thm_rust_timed_certified_agreement` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `SymbolicExecution256` and check-time signature holding on `suffix`/`suffix'`. -/
def thm_symbolic_rust_timed_certified_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n : Std.U64} (hn : 1 ≤ n.val)
    {C} (I : molt_petit.Crypto C) (crypto crypto' : C)
    {exposed : MoltPetit.Model.Exposure}
    {G : MoltPetit.Model.Block} {R : Nat}
    {Adm Formed : MoltPetit.Model.Block → Prop}
    (hexec : MoltPetit.Model.SymbolicExecution256 Adm exposed G)
    (hKey : hexec.keyOf = MoltPetit.Model.symKeyOf n.val)
    (hClock : MoltPetit.Model.HonestClockOn Adm σ exposed
      (MoltPetit.Model.traceLog256 hexec.h256
        (MoltPetit.Model.OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    (hFormedAdm : ∀ ⦃B : MoltPetit.Model.Block⦄, Formed B → Adm B)
    {sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm}
    (hVerify : RustVerify256 I crypto n hexec.h256 sigOfHash)
    (hVerify' : RustVerify256 I crypto' n hexec.h256 sigOfHash)
    {cert cert' : molt_petit.Hash} {suffix suffix' : molt_petit.SignedChain}
    (hUnf : I.cert_verify crypto cert = ok true →
      ∃ cl, I.cert_claim crypto cert = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => MoltPetit.Model.SymSignedAtNonGen256 hexec.h256
            (MoltPetit.Model.OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
            (MoltPetit.Model.symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
          G (toModelClaim cl))
    (hUnf' : I.cert_verify crypto' cert' = ok true →
      ∃ cl, I.cert_claim crypto' cert' = ok cl ∧
        MoltPetit.Model.GroundedCert n.val
          (fun B => MoltPetit.Model.SymSignedAtNonGen256 hexec.h256
            (MoltPetit.Model.OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
            (MoltPetit.Model.symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
          G (toModelClaim cl))
    (hval  : molt_petit.validate_certified_chain I n crypto (.CC cert suffix) = ok true)
    (hval' : molt_petit.validate_certified_chain I n crypto' (.CC cert' suffix') = ok true)
    (hHeld  : SymHeldRustSuffixAt sigOfHash n.val hexec.events hexec.gidSeed hexec.gRand G R suffix)
    (hHeld' : SymHeldRustSuffixAt sigOfHash n.val hexec.events hexec.gidSeed hexec.gRand G R suffix')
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
    (hc  : MoltPetit.Model.GroundedHistory n.val
      (fun B => MoltPetit.Model.SymSignedAtNonGen256 hexec.h256
        (MoltPetit.Model.OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        (MoltPetit.Model.symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
      G (toModelClaim cl) c)
    (hc' : MoltPetit.Model.GroundedHistory n.val
      (fun B => MoltPetit.Model.SymSignedAtNonGen256 hexec.h256
        (MoltPetit.Model.OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        (MoltPetit.Model.symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
      G (toModelClaim cl') c')
    {h : Nat}
    (hDeep  : h + n.val < (c  ++ toModelBlock sr1  :: toModelChain srtl).length)
    (hDeep' : h + n.val < (c' ++ toModelBlock sr1' :: toModelChain srtl').length),
    MoltPetit.Model.blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
    MoltPetit.Model.blockAt? (c' ++ toModelBlock sr1' :: toModelChain srtl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_agreement` (`thm:lc`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_finality` (`thm:lc`, cross-time finality by tip height); takes two verifier states `(crypto, crypto')`, derives `(C2)/(C3)` from `RustDeploySym256`, `hVerify256'`, and check-time signature holding, assuming `HonestLagOn` on `traceLog256` and `δ_s < φ`. -/
def thm_symbolic_rust_deployed_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hLag : MoltPetit.Model.HonestLagOn cfg.Adm δ_s cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events)
      (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_k_agreement` (`thm:keyloss`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_k_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_k_finality` (`thm:keyloss`, cross-time finality by tip height). -/
def thm_symbolic_rust_deployed_k_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hLag : MoltPetit.Model.HonestLagOn cfg.Adm δ_s cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events)
      (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_k I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_k I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {out out' : FloorsG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hfl  : I.cert_floors_state crypto  cert  = ok out)
    (hfl' : I.cert_floors_state crypto' cert' = ok out')
    (hA  : AttestsK I crypto  n q G sG bs  stO  out  ts)
    (hA' : AttestsK I crypto' n q G sG bs' stO' out' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs tl) ∧
    MoltPetit.Model.KeyIndexMonotone n.val (fullChain G bs' tl')

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_sched_agreement` (`thm:sched`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_sched_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hExp : cfg.exposed = MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_sched_finality` (`thm:sched`, cross-time finality by tip height). -/
def thm_symbolic_rust_deployed_sched_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hera : 0 < era.val)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {Controlled : Nat → Nat → Prop} {Stolen : Nat → Nat → Nat → Prop}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hExp : cfg.exposed = MoltPetit.Model.schedExposed n.val (fun s => s / era.val) Controlled Stolen)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hLag : MoltPetit.Model.HonestLagOn cfg.Adm δ_s cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events)
      (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h ∧
    (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
    (∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex)

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_sched_loss_agreement` (`sec:rotation`, `sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_sched_loss_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_sched_loss_finality` (`sec:rotation`, `sec:impl`, cross-time finality by tip height). -/
def thm_symbolic_rust_deployed_sched_loss_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q era Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hLag : MoltPetit.Model.HonestLagOn cfg.Adm δ_s cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events)
      (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_sched I n era now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_sched I n era now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsSched I crypto  n q era G sG bs  stO  ts)
    (hA' : AttestsSched I crypto' n q era G sG bs' stO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_lock_loss_agreement` (`sec:rotation`, `sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_lock_loss_agreement : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : max R R' + Δ.val ≤ now.val + φ)
    (hClk' : max R R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_lock_loss_finality` (`sec:rotation`, `sec:impl`, cross-time finality by tip height). -/
def thm_symbolic_rust_deployed_lock_loss_finality : Prop :=
  ∀ {σ δ_s ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hLag : MoltPetit.Model.HonestLagOn cfg.Adm δ_s cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events)
      (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hHeld  : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R  bs  suffix)
    (hHeld' : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs' suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_no_early_signing` (`lem:forge`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding. -/
def thm_symbolic_rust_deployed_no_early_signing : Prop :=
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {G : Block} {R : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL : n.val ≤ ℓ + 1)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed I n now Δ lead crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {bs : List (Block × Hash)} {ts : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts)
    {stO : CertStateG U64}
    (hst : I.cert_state crypto cert = ok stO)
    (hA : AttestsCore I crypto n q G sG bs stO ts)
    (hHeld : SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix)
    (hAdm : ∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B)
    {B : MoltPetit.Model.Block} (hB : B ∈ fullChain G bs tl) (hBG : B ≠ toModelBlock G)
    {r : Nat} (hr : B ∈ MoltPetit.Model.traceLog256 cfg.h256
      (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
      (MoltPetit.Model.symKeyOf n.val) cfg.events r),
    B.slot ≤ r + ℓ

/-- Paper: symbolic-crypto corollary of `rust_select_chain_timed_safety_finality` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `SymbolicSafetyRun256`. -/
def thm_symbolic_rust_select_chain_timed_safety_finality : Prop :=
  ∀ {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {ℓ φ : Nat}
    (r : MoltPetit.Model.SymbolicSafetyRun256 n.val (toModelMode256 n.val rosterGen mode) delta.val)
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustSafetyTimedExecution r g H)
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ r.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (toModelChain (exec.rustPost v t)).length),
    MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t)) k =
      MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t')) k

/-- Paper: symbolic-crypto corollary of `thm_ts_deployed_state_agreement` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`); (C2)/(C3) derived from `RustDeploySym256` and check-time signature holding decoded via `sigOfHash`. -/
def thm_symbolic_ts_deployed_state_agreement : Prop :=
  ∀ {σ ℓ φ : Nat}
    {n q : Aeneas.Std.U64} (hn : 1 ≤ n.val)
    (hq : molt_petit.quorum n = Aeneas.Std.Result.ok q)
    {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    {G : molt_petit.Block} {R R' : Nat}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = Aeneas.Std.Result.ok true)
    {sG : molt_petit.Hash} (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hClock : MoltPetit.Model.HonestClockOn cfg.Adm σ cfg.exposed
      (MoltPetit.Model.traceLog256 cfg.h256
        (MoltPetit.Model.OccPreimages256 cfg.events cfg.gidSeed (Rust.toModelBlock G) cfg.extra)
        (MoltPetit.Model.symKeyOf n.val) cfg.events))
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate}
    {sc sc' : MoltPetit.Model.SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState (n.val : Int) now Δ lead
      (MoltPetit.Model.tsSymSigOps256 cfg.h256 cfg.sigOfHash) certOps stateOf
      (.cc h (MoltPetit.Model.toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState (n.val : Int) now' Δ lead
      (MoltPetit.Model.tsSymSigOps256 cfg.h256 cfg.sigOfHash) certOps' stateOf'
      (.cc h' (MoltPetit.Model.toTSSigned sc')) = true)
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)}
    {stO stO' : molt_petit.CertStateG Aeneas.Std.U64} {ts ts' : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    (hA' : Rust.AttestsCore I crypto n q G sG bs' stO' ts')
    (hAttest :
      0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      MoltPetit.Model.tsStateView n.val (stateOf h) = Rust.stateView n.val stO)
    (hAttest' :
      0 ≤ (stateOf' h').tipId ∧ 0 ≤ (stateOf' h').tipSlot ∧ 0 ≤ (stateOf' h').tipHeight ∧
      MoltPetit.Model.tsStateView n.val (stateOf' h') = Rust.stateView n.val stO')
    (hHeldBs : ∀ p ∈ bs, toModelBlock p.1 ≠ toModelBlock G →
      ∃ sT : MoltPetit.Model.SymTerm, cfg.sigOfHash p.2 = Option.some sT ∧
        MoltPetit.Model.Derivable
          (MoltPetit.Model.publishedBy cfg.events (MoltPetit.Model.symKeyOf n.val)
            cfg.gidSeed cfg.gRand (toModelBlock G) R) sT)
    (hHeldBs' : ∀ p ∈ bs', toModelBlock p.1 ≠ toModelBlock G →
      ∃ sT : MoltPetit.Model.SymTerm, cfg.sigOfHash p.2 = Option.some sT ∧
        MoltPetit.Model.Derivable
          (MoltPetit.Model.publishedBy cfg.events (MoltPetit.Model.symKeyOf n.val)
            cfg.gidSeed cfg.gRand (toModelBlock G) R') sT)
    (hHeldSc : SymHeldTSChainAt256 cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R sc)
    (hHeldSc' : SymHeldTSChainAt256 cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' sc')
    (hAdm : ∀ B ∈ (G :: bs.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc,
      B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ (G :: bs'.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc',
      B ≠ toModelBlock G → cfg.Adm B)
    {k : Nat}
    (hDeep : k + n.val < ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc).length)
    (hDeep' : k + n.val < ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc').length),
    MoltPetit.Model.blockAt? ((G :: bs.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc) k =
    MoltPetit.Model.blockAt? ((G :: bs'.map Prod.fst).map Rust.toModelBlock ++ MoltPetit.Model.stripSigs sc') k

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_lock_agreement` (`thm:lock-gen`); (C1) assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
def thm_symbolic_rust_deployed_lock_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageGenOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented Stolen honestSigned (min now.val now'.val) Δ.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (gidSeed : Nat) (h256 : MoltPetit.Model.SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hDec  : SymLockSigsDecoded sigOfHash sG bs  suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (h256Inj : MoltPetit.Model.Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'))
    {h : Nat}
    (hDeep  : h + 2 * n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + 2 * n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_lock_timed_agreement` (`sec:rotation`, `sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
def thm_symbolic_rust_deployed_lock_timed_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {stolenAt : Nat → Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageTimedOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented stolenAt honestSigned (min now.val now'.val) Δ.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (gidSeed : Nat) (h256 : MoltPetit.Model.SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hDec  : SymLockSigsDecoded sigOfHash sG bs  suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (h256Inj : MoltPetit.Model.Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'))
    {h : Nat}
    (hDeep  : h + 2 * n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + 2 * n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: symbolic-crypto corollary of `thm_rust_deployed_lock_lifetime_agreement` (`thm:lock`, `sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
def thm_symbolic_rust_deployed_lock_lifetime_agreement : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option MoltPetit.Model.Block}
    {G : Block} {now now' : U64} {R T : Nat}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (hP : MoltPetit.Model.LockstepPackageOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen (rustOps I.CryptoInst crypto) (rustRegistry I.CryptoInst crypto)
      rented Stolen honestSigned (min now.val now'.val) Δ.val (toModelBlock G) R T)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (gidSeed : Nat) (h256 : MoltPetit.Model.SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hDec  : SymLockSigsDecoded sigOfHash sG bs  suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (h256Inj : MoltPetit.Model.Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'))
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

end
-- END SYMBOLIC-256 (WP5)

-- BEGIN SYMBOLIC-256H
/-- Paper: symbolic-crypto corollary of `rust_select_chain_timed_liveness` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
def thm_symbolic_rust_select_chain_timed_liveness : Prop :=
  ∀ {n delta : Aeneas.Std.U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ Aeneas.Std.U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : MoltPetit.Model.SymbolicSyncRun256H n.val (Rust.toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ Aeneas.Std.U64.max)
    (exec : Rust.SymbolicRustTimedExecution r g)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo r.bad H)),
    ∀ (t : Nat) (ht : t ≤ H),
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (Rust.toModelMode256 n.val rosterGen mode).chainCheck
            (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPost v t)) = true ∧
        (Rust.toModelMode256 n.val rosterGen mode).chainCheck
          (Rust.toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t →
            r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (Rust.toModelChain (exec.rustPost v t)).length ≥
            1 + MoltPetit.Model.honestSlotsIn r.bad 1 t)

/-- Paper: symbolic-crypto corollary of `rust_select_chain_timed_finality` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
def thm_symbolic_rust_select_chain_timed_finality : Prop :=
  ∀ {n delta : Aeneas.Std.U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ Aeneas.Std.U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : MoltPetit.Model.SymbolicSyncRun256H n.val (Rust.toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ Aeneas.Std.U64.max)
    (exec : Rust.SymbolicRustTimedExecution r g)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo r.bad H))
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (Rust.toModelChain (exec.rustPost v t)).length),
    MoltPetit.Model.blockAt? (Rust.toModelChain (exec.rustPost v t)) k =
      MoltPetit.Model.blockAt? (Rust.toModelChain (exec.rustPost v t')) k

/-- Paper: symbolic-crypto corollary of `rust_select_signed_chain_timed_liveness` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
def thm_symbolic_rust_select_signed_chain_timed_liveness : Prop :=
  ∀ {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : Aeneas.Std.U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = Aeneas.Std.Result.ok i ∧
        I.key_for crypto i b.key_index = Aeneas.Std.Result.ok key ∧
        I.verify crypto key b s =
          Aeneas.Std.Result.ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (Rust.toModelBlock b) s))
    {n delta : Aeneas.Std.U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ Aeneas.Std.U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : MoltPetit.Model.SymbolicSyncRun256H n.val (Rust.toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ Aeneas.Std.U64.max)
    (exec : Rust.SymbolicRustSignedTimedExecution I crypto sigOps registry r g)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo r.bad H)),
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (Rust.toModelMode256 n.val rosterGen mode).chainCheck
            (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPost v t)) = true ∧
        (Rust.toModelMode256 n.val rosterGen mode).chainCheck
          (Rust.toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t →
            r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (Rust.toModelChain (exec.rustPost v t)).length ≥
            1 + MoltPetit.Model.honestSlotsIn r.bad 1 t)
-- END SYMBOLIC-256H

-- BEGIN SYMBOLIC-WIRE-256H
/-- Paper: 256-bit symbolic-crypto wire-format liveness corollary (`select_wire_chain_list`), eliminating `hPreAdm`/`hPostAdm` via `build_full_signed_chain` reconstruction, check-time holding, and `suffixPreimages256` collision resistance (`Hash256InjOn`). -/
def thm_symbolic_rust_select_wire_chain_timed_liveness : Prop :=
  ∀ {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (hSig : ∀ (n : Aeneas.Std.U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = Aeneas.Std.Result.ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = Aeneas.Std.Result.ok key ∧
        I.CryptoInst.verify crypto key b s =
          Aeneas.Std.Result.ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (Rust.toModelBlock b) s))
    {n delta : Aeneas.Std.U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ Aeneas.Std.U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : MoltPetit.Model.SymbolicSyncRun256H n.val (Rust.toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} {sG : molt_petit.Hash} (hH : H + 1 + n.val ≤ Aeneas.Std.U64.max)
    (exec : Rust.SymbolicRustWireSignedTimedExecution I crypto sigOps registry sigOfHash r g sG)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo r.bad H)),
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (Rust.toModelMode256 n.val rosterGen mode).chainCheck
            (Rust.toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (Rust.toModelChain (exec.rustPost v t)) = true ∧
        (Rust.toModelMode256 n.val rosterGen mode).chainCheck
          (Rust.toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t →
            r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (Rust.toModelChain (exec.rustPost v t)).length ≥
            1 + MoltPetit.Model.honestSlotsIn r.bad 1 t)

/-- Paper: 256-bit symbolic-crypto wire-format finality corollary (`select_wire_chain_list`). -/
def thm_symbolic_rust_select_wire_chain_timed_finality : Prop :=
  ∀ {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (hSig : ∀ (n : Aeneas.Std.U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = Aeneas.Std.Result.ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = Aeneas.Std.Result.ok key ∧
        I.CryptoInst.verify crypto key b s =
          Aeneas.Std.Result.ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (Rust.toModelBlock b) s))
    {n delta : Aeneas.Std.U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ Aeneas.Std.U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : MoltPetit.Model.SymbolicSyncRun256H n.val (Rust.toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} {sG : molt_petit.Hash} (hH : H + 1 + n.val ≤ Aeneas.Std.U64.max)
    (exec : Rust.SymbolicRustWireSignedTimedExecution I crypto sigOps registry sigOfHash r g sG)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo r.bad H))
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (Rust.toModelChain (exec.rustPost v t)).length),
    MoltPetit.Model.blockAt? (Rust.toModelChain (exec.rustPost v t)) k =
      MoltPetit.Model.blockAt? (Rust.toModelChain (exec.rustPost v t')) k
-- END SYMBOLIC-WIRE-256H

/-! ## Mode 3 under key theft and timed rentals -/

section
open MoltPetit.Model

/-- Mode 3 against key theft and timed rentals (full chains): cross-time finality by tip
height. Across arbitrary check times `R, R'`, if one accepted mode-3 chain has tip height
`tip.height ≥ 2 * n` and the other has `tip.height ≤ tip'.height`, they agree at every
height `h` with `h + 2 * n ≤ tip.height`. Paper Theorem `thm:lock-time`. -/
def thm_lockstep_theft_finality : Prop :=
  ∀ {n σ δ_s ℓ p φ : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {log : TimedLog} {G : Block}
    (hGSlot : G.slot = 0)
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Formed : Block → Prop}
    (hexec : LockstepTheftExecutionOn
      (fun B => SignedDeclared n ops registry B ∧ Formed B)
      n rosterGen rentedAt Stolen σ δ_s log G)
    (hLagLt : δ_s < φ)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n - 1 + σ ≤ ℓ)
    (hPushback : n + φ ≤ p + 1)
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
    (hDeep : h + 2 * n ≤ tip.height),
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h

/-- Mode 3 against key theft and timed rentals (certified chains): cross-time finality by
tip height. Across arbitrary check times `R, R'`, if one accepted certified mode-3 chain
has tip height `sTip.height ≥ 2 * n` and the other has `sTip.height ≤ sTip'.height`, they
agree at every height `h` with `h + 2 * n ≤ sTip.height`. Paper Theorem `thm:lock-time`. -/
def thm_lockstep_theft_certified_finality : Prop :=
  ∀ {n σ δ_s ℓ p φ : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Signed : Block → Prop} {log : TimedLog} {G : Block}
    (hGSlot : G.slot = 0)
    (hexec : LockstepTheftExecutionOn Signed n rosterGen rentedAt Stolen σ δ_s log G)
    (hLagLt : δ_s < φ)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n - 1 + σ ≤ ℓ)
    (hPushback : n + φ ≤ p + 1)
    {R R' : Nat}
    {cl cl' : CertClaim} {g g' : Nat}
    {s₁ s₁' : Block} {srest srest' : Chain}
    {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest).getLast?  = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧ s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
      quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned  : ∀ B ∈ s₁ :: srest,  Signed B)
    (hSigned' : ∀ B ∈ s₁' :: srest', Signed B)
    (hRecent  : R  ≤ sTip.slot  + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc  : GroundedHistoryLock n Signed G cl  g  c)
    (hc' : GroundedHistoryLock n Signed G cl' g' c')
    (hAvail  : ∀ B ∈ c  ++ s₁  :: srest,  AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt log G B R')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + 2 * n ≤ sTip.height),
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h

end

section
open Aeneas Std Result Rust molt_petit

/-- Mode 3 deployed Rust client under key theft and timed rentals: cross-time finality by
tip height. Two clients with independent verifiers `crypto, crypto'` accepting with
`validate_deployed_lock` at arbitrary real times `R, R'` with
`tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs' tl')` agree at every height
`h` with `h + 2 * n.val ≤ tipHeightD (fullChain G bs tl)`. Paper Theorem `thm:lock-time`. -/
def thm_rust_deployed_lock_theft_finality : Prop :=
  ∀ {σ δ_s ℓ p φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {log : MoltPetit.Model.TimedLog}
    {G : Block} {R R' : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash}
    (hSigG  : SigOn I.CryptoInst crypto  n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (hexec : MoltPetit.Model.LockstepTheftExecutionOn
      (fun B => DSigned I crypto n G B ∨ DSigned I crypto' n G B)
      n.val rosterGen rentedAt Stolen σ δ_s log (toModelBlock G))
    (hLagLt : δ_s < φ)
    (hBudget : MoltPetit.Model.LockstepTheftBudget n.val rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n.val - 1 + σ ≤ ℓ)
    (hPushback : n.val + φ ≤ p + 1)
    {now now' : U64}
    (hClk  : R  + Δ.val ≤ now.val  + φ)
    (hClk' : R' + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto  cert  = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto' cert' = ok gO')
    (hA  : AttestsLock I crypto  n q G sG bs  stO  gO  ts)
    (hA' : AttestsLock I crypto' n q G sG bs' stO' gO' ts')
    (hAvail  : ∀ B ∈ fullChain G bs  tl,  MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hAvail' : ∀ B ∈ fullChain G bs' tl', MoltPetit.Model.AvailableAt log (toModelBlock G) B R')
    (hHeightLe : MoltPetit.Model.tipHeightD (fullChain G bs tl) ≤
      MoltPetit.Model.tipHeightD (fullChain G bs' tl'))
    {h : Nat}
    (hDeep : h + 2 * n.val ≤ MoltPetit.Model.tipHeightD (fullChain G bs tl)),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

end

end MoltPaper
