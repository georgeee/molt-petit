import Spec.Model
import MoltPetit.Model.Soundness
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.LivenessSync

/-!
# MoltPetit — timed synchronous run core

Core definitions, structures, active selection `sel`, timing lemmas,
`HonestClockOn` derivation, `produceBlock_indep`, and N2 precondition
bridge lemmas for `liveness_global_timed` (WP1).
-/

namespace MoltPetit.Model

/-! ## Mode specification and timed run core -/

/-- Parametric mode specification covering plain, Mode 1 (`K`), Mode 2 (`Sched`),
    and Mode 3 (`Lock`). -/
structure ModeSpec (n : Nat) where
  chainCheck  : Chain → Bool
  blockFilter : Block → Prop
  chooseKi    : (Nat → Nat) → Nat → Chain → Nat
  genesis_ok  : ∀ gid, chainCheck [genesisBlock gid] = true ∧ blockFilter (genesisBlock gid)
  extend_ok   : ∀ (c : Chain) (tip : Block) (s newId ch : Nat) (kiOwn : Nat → Nat),
    validChain n c = true →
    chainCheck c = true →
    (∀ B ∈ c, blockFilter B) →
    c.getLast? = some tip →
    tip.slot < s →
    let b := nextBlock s newId ch (chooseKi kiOwn s c) tip
    chainCheck (c ++ [b]) = true ∧ blockFilter b

/-- Underlying timed execution data without the protocol/timing axioms. -/
structure TimedRunCore (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  Owner          : Type
  ownerOf        : Nat → Option Owner
  inNet          : Owner → Prop
  honestNonempty : Nonempty { p : Owner // inNet p }
  gid            : Nat
  Adm            : Block → Prop
  exposed        : Exposure
  rented         : ByzantineSlots
  advBad         : ByzantineSlots
  offline        : ByzantineSlots
  outOfT         : ByzantineSlots
  honest_mapped  : ∀ s, 1 ≤ s → ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                     ∃ p : Owner, ownerOf (producerForSlot n s) = some p ∧ inNet p
  log            : TimedLog
  K              : Nat
  σ_t            : Nat
  δ_t            : Nat
  d_net          : Nat
  pre            : Owner → Nat → Nat
  post           : Owner → Nat → Nat
  newId          : Owner → Nat → Nat
  ch             : Owner → Nat → Nat
  kiOwn          : Owner → Nat → Nat
  recvPre        : Owner → Nat → List Chain
  recvPost       : Owner → Nat → List Chain

/-- Genesis block of the run. -/
def TimedRunCore.G {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : Block :=
  genesisBlock r.gid

/-- Honest nodes participating in the network. -/
abbrev TimedRunCore.Honest {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : Type :=
  { p : r.Owner // r.inNet p }

open Classical in
/-- Restrict `ownerOf` to honest in-network owners. -/
noncomputable def TimedRunCore.honestOf {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (i : Nat) : Option r.Honest :=
  match r.ownerOf i with
  | some p => if h : r.inNet p then some ⟨p, h⟩ else none
  | none => none

/-- Non-adversarial extra fault slots (`offline` or `outOfT`). -/
def TimedRunCore.extra {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : ByzantineSlots :=
  fun s => r.offline s ∨ r.outOfT s

/-- Combined fault slots (`rented ∨ advBad ∨ extra`). -/
def TimedRunCore.bad {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ r.extra s

/-! ## Active selection (`selCond` and `sel`) -/

/-- Acceptance and lexicographic improvement condition for active chain selection `sel`. -/
def selCond (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain) : Prop :=
  validChain n cand = true ∧
  spec.chainCheck cand = true ∧
  cand.head? = some G ∧
  (∀ B ∈ cand, B = G ∨ (Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD cand ≤ now ∧
  now ≤ tipSlotD cand + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD cand) ∧
  (cand.length > cur.length ∨
    (cand.length = cur.length ∧ tipSlotD cand > tipSlotD cur))

open Classical in
/-- Active chain selection with recency bound `Δ` and guarded L1 clause. -/
noncomputable def sel (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain) : Chain :=
  if selCond n Δ now spec G Adm cur cand then cand else cur

/-! ## Chain evolution, production, signing slot, and accepted records -/

/-- Post-slot chain held by `p` at the end of slot `s`. -/
noncomputable def TimedRunCore.postChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 =>
      let preC := (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (postChain r p s)
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) preC

/-- Pre-slot chain held by `p` before producing in slot `s`. -/
noncomputable def TimedRunCore.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 => (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s)

open Classical in
/-- Block produced by `p` at slot `s`, if `p` is the online owner of `producerForSlot n s`. -/
noncomputable def TimedRunCore.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  if 1 ≤ s ∧ ¬ r.offline s ∧ r.ownerOf (producerForSlot n s) = some p then
    let c := r.preChain p s
    produceBlock? n (producerForSlot n s) s (r.newId p s) (r.ch p s)
      (spec.chooseKi (r.kiOwn p) s c) c
  else none

/-- Witness that `B` was produced honestly at real slot `r_sig = pre p s / K`. -/
def TimedRunCore.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s : Nat), r.produced p s = some B ∧ r.pre p s / r.K = r_sig

open Classical in
/-- Earliest real slot at which `B` was logged (0 for genesis `G`). -/
noncomputable def sigSlot (log : TimedLog) (G B : Block) : Nat :=
  if B = G then 0 else sInf { r : Nat | B ∈ log r }

/-- Chain acceptance predicate at observation slot `now`. -/
def TimedRunCore.Accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  now ≤ tipSlotD c + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD c) ∧
  (∀ B ∈ c, AvailableAt r.log r.G B (now + 1))

/-- Set of blocks appearing in some accepted chain at slot `s` (plus genesis at slot `0`). -/
def TimedRunCore.recordSet {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (s : Nat) : Set Block :=
  { B | B.slot = s ∧ ∃ now c, r.Accepted now c ∧ B ∈ c } ∪ (if s = 0 then {r.G} else ∅)

/-- Per-chain invariant preserved by `sel`, `preChain`, and `postChain`. -/
def RunChainInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (record : SlotRecord) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  ChainInRecord record c

/-! ## Full timed synchronous run structure -/

/-- Timed synchronous run bundling `TimedRunCore` with signing, timing, unforgeability,
    exposure decomposition, and network delivery hypotheses. -/
structure TimedSyncRun (n : Nat) (spec : ModeSpec n) (Δ : Nat)
    extends TimedRunCore n spec Δ where
  hCustodyId     : SigningCustodyIdOn Adm exposed log (genesisBlock gid)
  hChainOrder    : ChainOrderOn Adm log (genesisBlock gid)
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostLo        : ∀ (p : Owner) (s : Nat), 1 ≤ s → (s + 1) * K ≤ post p s + σ_t + 1
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hOrder         : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s ≤ pre p (s + 1)
  hRecvPreAvail  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (pre p s / K)
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (post p s / K)
  hHonLog        : ∀ (p : Owner) (s : Nat) (b : Block),
                     toTimedRunCore.produced p s = some b → b ∈ log (pre p s / K)
  hHonAdm        : ∀ (p : Owner) (s : Nat) (b : Block),
                     toTimedRunCore.produced p s = some b → Adm b
  hUnforge       : ∀ (r_sig : Nat) (B : Block),
                     B ∈ log r_sig → Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     ¬ exposed B.slot r_sig → toTimedRunCore.HonestPart r_sig B
  hExpDecomp     : ∀ (r_sig : Nat) (B : Block),
                     Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     exposed B.slot r_sig →
                     (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  hNet           : ∀ (p : Owner) (s : Nat) (b : Block),
                     1 ≤ s → ¬ outOfT s → toTimedRunCore.produced p s = some b →
                     ∀ (v : Owner), inNet v → ∀ (s' : Nat),
                       pre p s + d_net ≤ post v s' →
                       toTimedRunCore.preChain p s ++ [b] ∈ recvPost v s'

end MoltPetit.Model
