import Spec.Model
import Spec.SymbolicCrypto256H
import MoltPetit.Model.Model
import MoltPetit.Model.Soundness
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.Safety
import MoltPetit.Model.LivenessSync
import MoltPetit.Model.RentedStamp
import MoltPetit.Model.LivenessSyncRunCore
import MoltPetit.Model.LivenessSyncRun

/-!
# Finite-Horizon Synchronous Liveness & Finality (`LivenessSyncHorizon`)

Additive horizon-`H` layer bridging `TimedSyncRunH` to `DynSyncExecutionH` and
extending `DynSyncExecutionH` to `DynSyncExecution` (`LivenessSync.lean`) beyond `H`
with fresh injective ids `M + s` (`s > H`).

Reuses `dyn_liveness_global_sync`, `dyn_sync_finality`, `RentedStamp.rented_exact`,
`RentedStamp.no_forward_dated`, `foldl_sel_mono`, `foldl_sel_ge_mem`, `produceBlock_indep`,
`validChain_genesis`, and `Safety.exists_lastCommonHeight` with zero edits to existing files.
-/

namespace MoltPetit.Model

/-! ## Section 1: Basic `badUpTo` Helpers -/

lemma badUpTo_iff_of_le {bad : ByzantineSlots} {H t : Nat} (ht : t ≤ H) :
    badUpTo bad H t ↔ bad t :=
  ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

lemma lastHonest_badUpTo_eq {bad : ByzantineSlots} {H : Nat} :
    ∀ t : Nat, t ≤ H → lastHonest (badUpTo bad H) t = lastHonest bad t
  | 0, _ => rfl
  | t + 1, ht => by
    have hEq : badUpTo bad H (t + 1) ↔ bad (t + 1) := badUpTo_iff_of_le ht
    unfold lastHonest
    by_cases hGood : ¬ bad (t + 1)
    · have hGood' : ¬ badUpTo bad H (t + 1) := fun h => hGood (hEq.mp h)
      rw [if_pos hGood', if_pos hGood]
    · have hGood' : ¬ ¬ badUpTo bad H (t + 1) := fun h => hGood (fun hBad => h ⟨ht, hBad⟩)
      rw [if_neg hGood', if_neg hGood]
      exact lastHonest_badUpTo_eq t (by omega)

lemma honestSlotsIn_badUpTo_eq {bad : ByzantineSlots} {H : Nat} (a : Nat) :
    ∀ b : Nat, a + b ≤ H + 1 → honestSlotsIn (badUpTo bad H) a b = honestSlotsIn bad a b := by
  intro b hab
  unfold honestSlotsIn
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha, hs⟩, hNot⟩
    exact ⟨⟨ha, hs⟩, fun hBad => hNot ⟨by omega, hBad⟩⟩
  · rintro ⟨⟨ha, hs⟩, hNot⟩
    exact ⟨⟨ha, hs⟩, fun hBad => hNot hBad.2⟩

/-! ## Section 2: `DynSyncExecutionH` and Extension to `DynSyncExecution` -/

/-- Horizon-`H` synchronous execution model (all slot obligations restricted to `≤ H`). -/
structure DynSyncExecutionH (n : Nat) (bad : ByzantineSlots) (H : Nat) where
  Node           : Type
  nodeNonempty   : Nonempty Node
  inNet          : Node → Nat → Prop
  honestOf       : Nat → Nat → Option Node
  honest_mapped  : ∀ s, 1 ≤ s → s ≤ H → ¬ bad s → ∃ p : Node,
                     honestOf s (producerForSlot n s) = some p ∧ inNet p s ∧
                     (1 ≤ lastHonest bad (s - 1) → inNet p (lastHonest bad (s - 1)))
  honestOf_inNet_last : ∀ s p, 1 ≤ s → s ≤ H → ¬ bad s →
                          honestOf s (producerForSlot n s) = some p →
                          inNet p s ∧ (1 ≤ lastHonest bad (s - 1) → inNet p (lastHonest bad (s - 1)))
  genesisId      : Nat
  preChain       : Node → Nat → Chain
  postChain      : Node → Nat → Chain
  record         : SlotRecord
  init_post      : ∀ v : Node,
    validChain n (postChain v 0) = true ∧ tipSlotD (postChain v 0) ≤ 0 ∧
    1 ≤ (postChain v 0).length ∧ ChainInRecord record (postChain v 0)
  genesis_rec    : genesisBlock genesisId ∈ record 0
  head_genesis   : ∀ (v : Node) (t : Nat), t ≤ H →
    (postChain v t).head? = some (genesisBlock genesisId) ∧
    (t + 1 ≤ H → (preChain v (t + 1)).head? = some (genesisBlock genesisId))
  post_valid     : ∀ (v : Node) (t : Nat), t ≤ H →
    validChain n (postChain v t) = true ∧ tipSlotD (postChain v t) ≤ t ∧
    ChainInRecord record (postChain v t)
  pre_step       : ∀ (v : Node) (t : Nat), t + 1 ≤ H →
    validChain n (preChain v (t + 1)) = true ∧ tipSlotD (preChain v (t + 1)) ≤ t + 1 ∧
    ChainInRecord record (preChain v (t + 1)) ∧
    ((postChain v t).length < (preChain v (t + 1)).length ∨
     ((preChain v (t + 1)).length = (postChain v t).length ∧
      tipSlotD (postChain v t) ≤ tipSlotD (preChain v (t + 1))))
  pre_to_post    : ∀ (v : Node) (s : Nat), 1 ≤ s → s ≤ H →
    (preChain v s).length < (postChain v s).length ∨
    ((postChain v s).length = (preChain v s).length ∧
     tipSlotD (preChain v s) ≤ tipSlotD (postChain v s))
  honest_delivery : ∀ (s : Nat) (p : Node) (b : Block) (newId ch ki : Nat),
    1 ≤ s → s ≤ H → ¬ bad s → honestOf s (producerForSlot n s) = some p →
    produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some b →
    ∀ v : Node, inNet v s →
      (postChain v s).length > (preChain p s ++ [b]).length ∨
      ((postChain v s).length = (preChain p s ++ [b]).length ∧
       s ≤ tipSlotD (postChain v s))
  honest_height_invariant : ∀ s, s ≤ H → ¬ bad s → ∀ B ∈ record s,
    ∀ v : Node, (1 ≤ s → inNet v s) → B.height + 1 ≤ (postChain v s).length
  honestSlotsUnique : ∀ ⦃s⦄, s ≤ H → ¬ bad s →
    ∀ ⦃B B' : Block⦄, B ∈ record s → B' ∈ record s → B = B'
  idInjective       : ∀ s t, s ≤ H → t ≤ H → ∀ ⦃B B' : Block⦄,
    B ∈ record s → B' ∈ record t → B.id = B'.id → B = B'
  pre_honest_strict : ∀ (v : Node) (t : Nat), t + 1 ≤ H → ¬ bad (t + 1) →
    tipSlotD (preChain v (t + 1)) ≤ t
  honest_record_from_pre : ∀ (s : Nat) (p : Node) (B : Block), 1 ≤ s → s ≤ H → ¬ bad s →
    honestOf s (producerForSlot n s) = some p → B ∈ record s →
    ∃ newId ch ki, produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some B

attribute [instance] DynSyncExecutionH.nodeNonempty

section ExtDyn

private noncomputable def extAnchor {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) : execH.Node :=
  open Classical in
  if h : 1 ≤ lastHonest bad H then
    Classical.choose (execH.honest_mapped (lastHonest bad H) h
      (lastHonest_le bad H) (lastHonest_not_bad bad H h))
  else
    Classical.arbitrary execH.Node

private lemma extAnchor_inNet {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (h : 1 ≤ lastHonest bad H) :
    execH.inNet (extAnchor execH) (lastHonest bad H) := by
  classical
  unfold extAnchor
  rw [dif_pos h]
  exact (Classical.choose_spec (execH.honest_mapped (lastHonest bad H) h
    (lastHonest_le bad H) (lastHonest_not_bad bad H h))).2.1

private def extIdBound {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) : Nat :=
  1 + (Finset.range (H + 1)).sup (fun u => (execH.record u).sup Block.id)

private lemma id_lt_extIdBound {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) {s : Nat} (hs : s ≤ H) {B : Block}
    (hB : B ∈ execH.record s) : B.id < extIdBound execH := by
  have h1 : B.id ≤ (execH.record s).sup Block.id := Finset.le_sup hB
  have h2 : (execH.record s).sup Block.id ≤
      (Finset.range (H + 1)).sup (fun u => (execH.record u).sup Block.id) :=
    Finset.le_sup (f := fun u => (execH.record u).sup Block.id) (Finset.mem_range.mpr (by omega))
  unfold extIdBound
  omega

private lemma ext_produceBlock_unfold_some
    {n me s newId ch ki : Nat} {c : Chain} {b : Block}
    (h : produceBlock? n me s newId ch ki c = some b) :
    ∃ tip : Block,
      producerForSlot n s = me ∧
      c.getLast? = some tip ∧
      b = nextBlock s newId ch ki tip ∧
      validChain n (c ++ [b]) = true := by
  unfold produceBlock? at h
  by_cases hMe : producerForSlot n s = me
  · rw [if_pos hMe] at h
    cases hTip : c.getLast? with
    | none => simp [hTip] at h
    | some tip =>
      simp only [hTip] at h
      by_cases hV : validChain n (c ++ [nextBlock s newId ch ki tip]) = true
      · rw [if_pos hV] at h; cases h; exact ⟨tip, hMe, by simp [hTip], rfl, hV⟩
      · simp [hV] at h
  · simp [hMe] at h

private def extPostStep {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (p₀ : execH.Node) (M s : Nat)
    (prev : execH.Node → Chain) : execH.Node → Chain :=
  match produceBlock? n (producerForSlot n s) s (M + s) 0 0 (prev p₀) with
  | none => prev
  | some b => fun v =>
      let cand := prev p₀ ++ [b]
      if cand.length > (prev v).length ∨
          (cand.length = (prev v).length ∧ tipSlotD cand > tipSlotD (prev v)) then
        cand
      else prev v

private def extRecStep {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (p₀ : execH.Node) (M s : Nat)
    (prev : execH.Node → Chain) : Finset Block :=
  match produceBlock? n (producerForSlot n s) s (M + s) 0 0 (prev p₀) with
  | none => ∅
  | some b => {b}

private def extPost {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat) :
    Nat → (execH.Node → Chain)
  | 0 => preH1
  | k + 1 => extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k)

private def extPostChain {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (v : execH.Node) (t : Nat) : Chain :=
  if t ≤ H then execH.postChain v t else extPost execH preH1 p₀ M (t - H) v

private def extPreChain {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (v : execH.Node) (t : Nat) : Chain :=
  if t ≤ H then execH.preChain v t
  else if t = H + 1 then preH1 v
  else extPostChain execH preH1 p₀ M v (t - 1)

private def extRecord {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (s : Nat) : Finset Block :=
  if s ≤ H then execH.record s
  else extRecStep execH p₀ M s (extPost execH preH1 p₀ M (s - H - 1))

private lemma extPostChain_gt {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (v : execH.Node) {k : Nat} (hk : 1 ≤ k) :
    extPostChain execH preH1 p₀ M v (H + k) = extPost execH preH1 p₀ M k v := by
  have hGt : ¬ (H + k ≤ H) := by omega
  simp [extPostChain, hGt]

private lemma extPreChain_succ_gt {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (v : execH.Node) (k : Nat) :
    extPreChain execH preH1 p₀ M v (H + k + 1) = extPost execH preH1 p₀ M k v := by
  cases k with
  | zero =>
    have hGt : ¬ (H + 0 + 1 ≤ H) := by omega
    simp [extPreChain, extPost, hGt]
  | succ k' =>
    have hGt : ¬ (H + (k' + 1) + 1 ≤ H) := by omega
    have hNe : H + (k' + 1) + 1 ≠ H + 1 := by omega
    simp only [extPreChain, hGt, hNe, ↓reduceIte, Nat.add_sub_cancel]
    exact extPostChain_gt execH preH1 p₀ M v (Nat.succ_pos k')

private lemma extRecord_gt {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    (k : Nat) :
    extRecord execH preH1 p₀ M (H + k + 1) =
      extRecStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) := by
  have hGt : ¬ (H + k + 1 ≤ H) := by omega
  simp only [extRecord, hGt, ↓reduceIte, show H + k + 1 - H - 1 = k by omega]

private lemma chainInRecord_mono {r₁ r₂ : SlotRecord}
    (hSub : ∀ s B, B ∈ r₁ s → B ∈ r₂ s) {c : Chain}
    (hRec : ChainInRecord r₁ c) : ChainInRecord r₂ c :=
  fun _ _ hAt => hSub _ _ (hRec hAt)

private lemma chainInRecord_extRecord_of_le {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    {c : Chain} (hV : ValidChain n c) (hTip : tipSlotD c ≤ H)
    (hRec : ChainInRecord execH.record c) :
    ChainInRecord (extRecord execH preH1 p₀ M) c := by
  intro i B hAt
  have hBmem := mem_of_blockAt hAt
  have hLe : B.slot ≤ tipSlotD c := by
    cases hLast : c.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp hLast] at hBmem
    | some tip =>
      have hTipAt := blockAt_getLast hLast
      obtain ⟨j, hj⟩ := exists_blockAt_of_mem hBmem
      have hLen : j < c.length := (List.getElem?_eq_some_iff.mp hj).1
      have hSlotLe : B.slot ≤ tip.slot := by
        by_cases hEq : j = c.length - 1
        · rw [hEq, hTipAt] at hj; cases hj; exact le_rfl
        · exact Nat.le_of_lt (strictSlots_lt hV.2.1 hj hTipAt (by omega))
      simpa [tipSlotD, hLast] using hSlotLe
  have hsH : B.slot ≤ H := le_trans hLe hTip
  simp [extRecord, hsH, hRec hAt]

private lemma extPost_inv {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v))
    (p₀ : execH.Node) (M : Nat) :
    ∀ k : Nat, ∀ v : execH.Node,
      validChain n (extPost execH preH1 p₀ M k v) = true ∧
      tipSlotD (extPost execH preH1 p₀ M k v) ≤ H + k ∧
      (extPost execH preH1 p₀ M k v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord (extRecord execH preH1 p₀ M) (extPost execH preH1 p₀ M k v)
  | 0, v => by
    have hV := hPreH1 v
    exact ⟨hV.1, hV.2.1, hV.2.2.1,
      chainInRecord_extRecord_of_le execH preH1 p₀ M (validChain_sound hV.1) hV.2.1 hV.2.2.2⟩
  | k + 1, v => by
    have ihAll := extPost_inv hn execH preH1 hPreH1 p₀ M k
    let prev := extPost execH preH1 p₀ M k
    let s := H + k + 1
    change validChain n (extPostStep execH p₀ M s prev v) = true ∧
      tipSlotD (extPostStep execH p₀ M s prev v) ≤ s ∧
      (extPostStep execH p₀ M s prev v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord (extRecord execH preH1 p₀ M) (extPostStep execH p₀ M s prev v)
    unfold extPostStep
    cases hProd : produceBlock? n (producerForSlot n s) s (M + s) 0 0 (prev p₀) with
    | none =>
      have ihv := ihAll v
      exact ⟨ihv.1, Nat.le_succ_of_le ihv.2.1, ihv.2.2.1, ihv.2.2.2⟩
    | some b =>
      dsimp only
      have ihp := ihAll p₀
      have ihv := ihAll v
      have hUnf := ext_produceBlock_unfold_some hProd
      obtain ⟨tip, _, hTip, hBeq, hCandV⟩ := hUnf
      have hCandHead : (prev p₀ ++ [b]).head? = some (genesisBlock execH.genesisId) := by
        have hNe : prev p₀ ≠ [] := by
          intro hNil; have hh := ihp.2.2.1; change (prev p₀).head? = _ at hh; rw [hNil] at hh; simp at hh
        rw [List.head?_append_of_ne_nil _ hNe]
        exact ihp.2.2.1
      have hBSlot : b.slot = s := by rw [hBeq]; rfl
      have hCandTip : tipSlotD (prev p₀ ++ [b]) ≤ s := by
        simp [tipSlotD, hBSlot]
      have hCandRec : ChainInRecord (extRecord execH preH1 p₀ M) (prev p₀ ++ [b]) := by
        intro i B hAt
        unfold blockAt? at hAt
        by_cases hi : i < (prev p₀).length
        · rw [List.getElem?_append_left hi] at hAt
          exact ihp.2.2.2 hAt
        · have hiGe : (prev p₀).length ≤ i := Nat.le_of_not_lt hi
          rw [List.getElem?_append_right hiGe] at hAt
          have hiEq : i - (prev p₀).length = 0 := by
            cases hsub : i - (prev p₀).length with
            | zero => rfl
            | succ m => simp [hsub] at hAt
          rw [hiEq] at hAt
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
          subst hAt
          rw [hBSlot]
          rw [show s = H + k + 1 from rfl, extRecord_gt]
          unfold extRecStep
          rw [hProd]
          exact Finset.mem_singleton_self b
      split_ifs
      · exact ⟨hCandV, hCandTip, hCandHead, hCandRec⟩
      · exact ⟨ihv.1, Nat.le_succ_of_le ihv.2.1, ihv.2.2.1, ihv.2.2.2⟩

private lemma extRecord_gt_spec {n : Nat} {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) (preH1 : execH.Node → Chain) (p₀ : execH.Node) (M : Nat)
    {s : Nat} (hs : H < s) {B : Block} (hB : B ∈ extRecord execH preH1 p₀ M s) :
    B.slot = s ∧ B.id = M + s ∧
    produceBlock? n (producerForSlot n s) s (M + s) 0 0
      (extPreChain execH preH1 p₀ M p₀ s) = some B ∧
    extRecord execH preH1 p₀ M s = {B} := by
  obtain ⟨k, rfl⟩ : ∃ k, s = H + k + 1 := ⟨s - H - 1, by omega⟩
  rw [extRecord_gt] at hB ⊢
  unfold extRecStep at hB ⊢
  cases hProd : produceBlock? n (producerForSlot n (H + k + 1)) (H + k + 1)
      (M + (H + k + 1)) 0 0 (extPost execH preH1 p₀ M k p₀) with
  | none => simp [hProd] at hB
  | some b =>
    simp only [hProd, Finset.mem_singleton] at hB
    subst hB
    obtain ⟨_, _, _, hBeq, _⟩ := ext_produceBlock_unfold_some hProd
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [hBeq]; rfl
    · rw [hBeq]; rfl
    · rw [extPreChain_succ_gt]; exact hProd

/-- Extend `execH` to a full `DynSyncExecution n (badUpTo bad H)` given custom `preChain` at `H + 1`. -/
noncomputable def DynSyncExecutionH.toDynSyncExecutionWithPre
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H)
    (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) ∧
      ((execH.postChain v H).length < (preH1 v).length ∨
       ((preH1 v).length = (execH.postChain v H).length ∧
        tipSlotD (execH.postChain v H) ≤ tipSlotD (preH1 v))))
    (p₀ : execH.Node)
    (hp₀ : 1 ≤ lastHonest bad H → execH.inNet p₀ (lastHonest bad H)) :
    DynSyncExecution n (badUpTo bad H) := by
  let M := extIdBound execH
  let bad' := badUpTo bad H
  let inNet' : execH.Node → Nat → Prop := fun v s => if s ≤ H then execH.inNet v s else True
  let honestOf' : Nat → Nat → Option execH.Node :=
    fun s i => if s ≤ H then execH.honestOf s i else some p₀
  let pre' := extPreChain execH preH1 p₀ M
  let post' := extPostChain execH preH1 p₀ M
  let rec' := extRecord execH preH1 p₀ M
  have hPreBase : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) :=
    fun v => let h := hPreH1 v; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hLastEq : ∀ u, u ≤ H → lastHonest bad' u = lastHonest bad u :=
    fun u hu => lastHonest_badUpTo_eq u hu
  have hLastGt : ∀ s, H + 1 < s → lastHonest bad' (s - 1) = s - 1 := by
    intro s hs
    obtain ⟨m, hm⟩ : ∃ m, s - 1 = m + 1 := ⟨s - 2, by omega⟩
    rw [hm]
    unfold lastHonest
    have hNot : ¬ bad' (m + 1) := fun h => by have := h.1; omega
    rw [if_pos hNot]
  refine
    { Node := execH.Node
      nodeNonempty := execH.nodeNonempty
      inNet := inNet'
      honestOf := honestOf'
      honest_mapped := by
        intro s hs hGood
        by_cases hsH : s ≤ H
        · obtain ⟨p, hp, hIn, hLast⟩ := execH.honest_mapped s hs hsH (fun h => hGood ⟨hsH, h⟩)
          refine ⟨p, ?_, ?_, ?_⟩
          · simp [honestOf', hsH, hp]
          · simp [inNet', hsH, hIn]
          · intro hg
            have hgEq : lastHonest bad' (s - 1) = lastHonest bad (s - 1) :=
              hLastEq (s - 1) (by omega)
            have hgLe : lastHonest bad (s - 1) ≤ H := le_trans (lastHonest_le bad (s - 1)) (by omega)
            rw [hgEq] at hg ⊢
            simp only [inNet', hgLe, ↓reduceIte]
            exact hLast hg
        · refine ⟨p₀, ?_, ?_, ?_⟩
          · simp [honestOf', hsH]
          · simp [inNet', hsH]
          · intro hg
            by_cases hs1 : s = H + 1
            · subst hs1
              simp only [Nat.add_sub_cancel] at hg ⊢
              rw [hLastEq H le_rfl] at hg ⊢
              have hgLe : lastHonest bad H ≤ H := lastHonest_le bad H
              simp only [inNet', hgLe, ↓reduceIte]
              exact hp₀ hg
            · have hsGt : H + 1 < s := by omega
              rw [hLastGt s hsGt]
              simp only [inNet', show ¬ (s - 1 ≤ H) by omega, ↓reduceIte]
      honestOf_inNet_last := by
        intro s p hs hGood hHon
        by_cases hsH : s ≤ H
        · simp only [honestOf', hsH, ↓reduceIte] at hHon
          obtain ⟨hIn, hLast⟩ := execH.honestOf_inNet_last s p hs hsH
            (fun h => hGood ⟨hsH, h⟩) hHon
          refine ⟨?_, ?_⟩
          · simp [inNet', hsH, hIn]
          · intro hg
            have hgEq : lastHonest bad' (s - 1) = lastHonest bad (s - 1) :=
              hLastEq (s - 1) (by omega)
            have hgLe : lastHonest bad (s - 1) ≤ H := le_trans (lastHonest_le bad (s - 1)) (by omega)
            rw [hgEq] at hg ⊢
            simp only [inNet', hgLe, ↓reduceIte]
            exact hLast hg
        · simp only [honestOf', hsH, ↓reduceIte, Option.some.injEq] at hHon
          subst hHon
          refine ⟨?_, ?_⟩
          · simp [inNet', hsH]
          · intro hg
            by_cases hs1 : s = H + 1
            · subst hs1
              simp only [Nat.add_sub_cancel] at hg ⊢
              rw [hLastEq H le_rfl] at hg ⊢
              have hgLe : lastHonest bad H ≤ H := lastHonest_le bad H
              simp only [inNet', hgLe, ↓reduceIte]
              exact hp₀ hg
            · have hsGt : H + 1 < s := by omega
              rw [hLastGt s hsGt]
              simp only [inNet', show ¬ (s - 1 ≤ H) by omega, ↓reduceIte]
      genesisId := execH.genesisId
      preChain := pre'
      postChain := post'
      record := rec'
      init_post := by
        intro v
        have hI := execH.init_post v
        have hV := validChain_sound hI.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [post', extPostChain, hI.1]
        · simp [post', extPostChain, hI.2.1]
        · simp [post', extPostChain, hI.2.2.1]
        · simpa [post', extPostChain] using
            chainInRecord_extRecord_of_le execH preH1 p₀ M hV (le_trans hI.2.1 (Nat.zero_le H)) hI.2.2.2
      genesis_rec := by simpa [rec', extRecord] using execH.genesis_rec
      head_genesis := by
        intro v t
        refine ⟨?_, ?_⟩
        · by_cases htH : t ≤ H
          · simpa [post', extPostChain, htH] using (execH.head_genesis v t htH).1
          · obtain ⟨k, rfl⟩ : ∃ k, t = H + k := ⟨t - H, by omega⟩
            have hk1 : 1 ≤ k := by omega
            rw [show post' v (H + k) = extPost execH preH1 p₀ M k v from
              extPostChain_gt execH preH1 p₀ M v hk1]
            exact (extPost_inv hn execH preH1 hPreBase p₀ M k v).2.2.1
        · by_cases ht1H : t + 1 ≤ H
          · simpa [pre', extPreChain, ht1H] using (execH.head_genesis v t (by omega)).2 ht1H
          · obtain ⟨k, hk⟩ : ∃ k, t = H + k := ⟨t - H, by omega⟩
            rw [hk]
            dsimp only [pre']
            rw [extPreChain_succ_gt]
            exact (extPost_inv hn execH preH1 hPreBase p₀ M k v).2.2.1
      post_valid := by
        intro v t
        by_cases htH : t ≤ H
        · have hV := execH.post_valid v t htH
          simpa [post', extPostChain, htH] using
            ⟨hV.1, hV.2.1, chainInRecord_extRecord_of_le execH preH1 p₀ M (validChain_sound hV.1) (le_trans hV.2.1 htH) hV.2.2⟩
        · obtain ⟨k, rfl⟩ : ∃ k, t = H + k := ⟨t - H, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hInv := extPost_inv hn execH preH1 hPreBase p₀ M k v
          rw [show post' v (H + k) = extPost execH preH1 p₀ M k v from
            extPostChain_gt execH preH1 p₀ M v hk1]
          exact ⟨hInv.1, hInv.2.1, hInv.2.2.2⟩
      pre_step := by
        intro v t
        by_cases ht1H : t + 1 ≤ H
        · have hP := execH.pre_step v t ht1H
          have hPostEq : post' v t = execH.postChain v t := by simp [post', extPostChain, show t ≤ H by omega]
          have hPreEq : pre' v (t + 1) = execH.preChain v (t + 1) := by simp [pre', extPreChain, ht1H]
          rw [hPostEq, hPreEq]
          exact ⟨hP.1, hP.2.1,
            chainInRecord_extRecord_of_le execH preH1 p₀ M (validChain_sound hP.1) (le_trans hP.2.1 ht1H) hP.2.2.1,
            hP.2.2.2⟩
        · by_cases htH : t = H
          · rw [htH]
            have hPostEq : post' v H = execH.postChain v H := by simp [post', extPostChain]
            have hPreEq : pre' v (H + 1) = preH1 v := by
              have hGt : ¬ (H + 1 ≤ H) := by omega
              simp [pre', extPreChain, hGt]
            have hB := hPreH1 v
            rw [hPostEq, hPreEq]
            exact ⟨hB.1, Nat.le_succ_of_le hB.2.1,
              chainInRecord_extRecord_of_le execH preH1 p₀ M (validChain_sound hB.1) hB.2.1 hB.2.2.2.1,
              hB.2.2.2.2⟩
          · obtain ⟨k, rfl⟩ : ∃ k, t = H + (k + 1) := ⟨t - H - 1, by omega⟩
            have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
            have hPreEq : pre' v (H + (k + 1) + 1) = extPost execH preH1 p₀ M (k + 1) v :=
              extPreChain_succ_gt execH preH1 p₀ M v (k + 1)
            have hPostEq : post' v (H + (k + 1)) = extPost execH preH1 p₀ M (k + 1) v :=
              extPostChain_gt execH preH1 p₀ M v hk1
            have hInv := extPost_inv hn execH preH1 hPreBase p₀ M (k + 1) v
            rw [hPreEq, hPostEq]
            exact ⟨hInv.1, Nat.le_succ_of_le hInv.2.1, hInv.2.2.2, Or.inr ⟨rfl, le_rfl⟩⟩
      pre_to_post := by
        intro v s hs
        by_cases hsH : s ≤ H
        · simpa [pre', post', extPreChain, extPostChain, hsH] using execH.pre_to_post v s hs hsH
        · obtain ⟨k, rfl⟩ : ∃ k, s = H + k + 1 := ⟨s - H - 1, by omega⟩
          dsimp only [pre', post']
          have hPreEq : extPreChain execH preH1 p₀ M v (H + k + 1) = extPost execH preH1 p₀ M k v :=
            extPreChain_succ_gt execH preH1 p₀ M v k
          have hPostEq : extPostChain execH preH1 p₀ M v (H + k + 1) =
              extPost execH preH1 p₀ M (k + 1) v := by
            rw [Nat.add_assoc]; exact extPostChain_gt execH preH1 p₀ M v (Nat.succ_pos k)
          rw [hPreEq, hPostEq]
          change (extPost execH preH1 p₀ M k v).length <
              (extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) v).length ∨
            ((extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) v).length =
              (extPost execH preH1 p₀ M k v).length ∧
             tipSlotD (extPost execH preH1 p₀ M k v) ≤
              tipSlotD (extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) v))
          unfold extPostStep
          cases produceBlock? n (producerForSlot n (H + k + 1)) (H + k + 1)
              (M + (H + k + 1)) 0 0 (extPost execH preH1 p₀ M k p₀) with
          | none => exact Or.inr ⟨rfl, le_rfl⟩
          | some b =>
            dsimp only
            split_ifs with hCond
            · rcases hCond with hGt | ⟨hEq, hTip⟩
              · exact Or.inl hGt
              · exact Or.inr ⟨hEq, Nat.le_of_lt hTip⟩
            · exact Or.inr ⟨rfl, le_rfl⟩
      honest_delivery := by
        intro s p b newId ch ki hs hGood hHon hProdB v hv
        by_cases hsH : s ≤ H
        · simp only [honestOf', hsH, ↓reduceIte] at hHon
          simp only [inNet', hsH, ↓reduceIte] at hv
          simpa [pre', post', extPreChain, extPostChain, hsH] using
            execH.honest_delivery s p b newId ch ki hs hsH (fun h => hGood ⟨hsH, h⟩) hHon
              (by simpa [pre', extPreChain, hsH] using hProdB) v hv
        · simp only [honestOf', hsH, ↓reduceIte, Option.some.injEq] at hHon
          subst hHon
          obtain ⟨k, rfl⟩ : ∃ k, s = H + k + 1 := ⟨s - H - 1, by omega⟩
          dsimp only [pre'] at hProdB ⊢
          rw [extPreChain_succ_gt] at hProdB ⊢
          rw [show post' v (H + k + 1) = extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) v from
            extPostChain_gt execH preH1 p₀ M v (Nat.succ_pos k)]
          obtain ⟨b', hProd', hSlot', hLen'⟩ :=
            produceBlock_indep (newId2 := M + (H + k + 1)) (ch2 := 0) (ki2 := 0) hProdB
          obtain ⟨_, _, _, _, _⟩ := ext_produceBlock_unfold_some hProdB
          have hB'Slot : b'.slot = H + k + 1 := by
            obtain ⟨_, _, _, hBeq', _⟩ := ext_produceBlock_unfold_some hProd'
            rw [hBeq']; rfl
          have hCandTip : tipSlotD (extPost execH preH1 p₀ M k p₀ ++ [b']) = H + k + 1 := by
            simp [tipSlotD, List.getLast?_concat, hB'Slot]
          unfold extPostStep
          rw [hProd']
          dsimp only
          have hPrevTip : tipSlotD (extPost execH preH1 p₀ M k v) ≤ H + k :=
            (extPost_inv hn execH preH1 hPreBase p₀ M k v).2.1
          split_ifs with hCond
          · right
            refine ⟨hLen', ?_⟩
            rw [hCandTip]
          · have hNotGt : ¬ (extPost execH preH1 p₀ M k p₀ ++ [b']).length >
                (extPost execH preH1 p₀ M k v).length :=
              fun h => hCond (Or.inl h)
            have hNotEq : (extPost execH preH1 p₀ M k p₀ ++ [b']).length ≠
                (extPost execH preH1 p₀ M k v).length := by
              intro hEq
              exact hCond (Or.inr ⟨hEq, by rw [hCandTip]; omega⟩)
            left
            omega
      honest_height_invariant := by
        intro s hGood B hBrec v hv
        by_cases hsH : s ≤ H
        · simp only [rec', extRecord, hsH, ↓reduceIte] at hBrec
          have hv' : 1 ≤ s → execH.inNet v s := fun hs1 => by
            have := hv hs1
            simpa [inNet', hsH] using this
          simpa [post', extPostChain, hsH] using
            execH.honest_height_invariant s hsH (fun h => hGood ⟨hsH, h⟩) B hBrec v hv'
        · obtain ⟨hBslot, _, hProd, _⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hBrec
          obtain ⟨k, rfl⟩ : ∃ k, s = H + k + 1 := ⟨s - H - 1, by omega⟩
          rw [extPreChain_succ_gt] at hProd
          rw [show post' v (H + k + 1) = extPostStep execH p₀ M (H + k + 1) (extPost execH preH1 p₀ M k) v from
            extPostChain_gt execH preH1 p₀ M v (Nat.succ_pos k)]
          obtain ⟨tip, _, hTip, hBeq, hCandV⟩ := ext_produceBlock_unfold_some hProd
          have hSem := validChain_sound hCandV
          have hAt : blockAt? (extPost execH preH1 p₀ M k p₀ ++ [B])
              ((extPost execH preH1 p₀ M k p₀ ++ [B]).length - 1) = some B :=
            blockAt_getLast List.getLast?_concat
          have hHt : B.height + 1 = (extPost execH preH1 p₀ M k p₀ ++ [B]).length := by
            have := hSem.1 hAt
            simp only [List.length_append, List.length_singleton] at this ⊢
            omega
          unfold extPostStep
          rw [hProd]
          dsimp only
          split_ifs with hCond
          · omega
          · have hNotGt : ¬ (extPost execH preH1 p₀ M k p₀ ++ [B]).length >
                (extPost execH preH1 p₀ M k v).length :=
              fun h => hCond (Or.inl h)
            omega
      honestSlotsUnique := by
        intro s hGood B B' hB hB'
        by_cases hsH : s ≤ H
        · simp only [rec', extRecord, hsH, ↓reduceIte] at hB hB'
          exact execH.honestSlotsUnique hsH (fun h => hGood ⟨hsH, h⟩) hB hB'
        · dsimp only [rec'] at hB hB'
          obtain ⟨_, _, _, hSet⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB
          rw [hSet] at hB'
          exact (Finset.mem_singleton.mp hB').symm
      idInjective := by
        intro s t B B' hB hB' hId
        by_cases hsH : s ≤ H <;> by_cases htH : t ≤ H
        · simp only [rec', extRecord, hsH, htH, ↓reduceIte] at hB hB'
          exact execH.idInjective s t hsH htH hB hB' hId
        · simp only [rec', extRecord, hsH, ↓reduceIte] at hB
          have hLt := id_lt_extIdBound execH hsH hB
          obtain ⟨_, hIdEq, _, _⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB'
          omega
        · simp only [rec', extRecord, htH, ↓reduceIte] at hB'
          have hLt := id_lt_extIdBound execH htH hB'
          obtain ⟨_, hIdEq, _, _⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB
          omega
        · dsimp only [rec'] at hB hB'
          obtain ⟨_, hId1, _, hSet1⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB
          obtain ⟨_, hId2, _, _⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB'
          have hst : s = t := by omega
          subst hst
          rw [hSet1] at hB'
          exact (Finset.mem_singleton.mp hB').symm
      pre_honest_strict := by
        intro v t hGood
        by_cases ht1H : t + 1 ≤ H
        · simpa [pre', extPreChain, ht1H] using
            execH.pre_honest_strict v t ht1H (fun h => hGood ⟨ht1H, h⟩)
        · obtain ⟨k, rfl⟩ : ∃ k, t = H + k := ⟨t - H, by omega⟩
          dsimp only [pre']
          rw [extPreChain_succ_gt]
          exact (extPost_inv hn execH preH1 hPreBase p₀ M k v).2.1
      honest_record_from_pre := by
        intro s p B hs hGood hHon hB
        by_cases hsH : s ≤ H
        · simp only [honestOf', rec', extRecord, hsH, ↓reduceIte] at hHon hB
          simpa [pre', extPreChain, hsH] using
            execH.honest_record_from_pre s p B hs hsH (fun h => hGood ⟨hsH, h⟩) hHon hB
        · simp only [honestOf', hsH, ↓reduceIte, Option.some.injEq] at hHon
          subst hHon
          obtain ⟨_, _, hProd, _⟩ := extRecord_gt_spec execH preH1 p₀ M (by omega) hB
          exact ⟨M + s, 0, 0, hProd⟩ }

/-- Extend any `DynSyncExecutionH n bad H` to a full `DynSyncExecution n (badUpTo bad H)`. -/
noncomputable def DynSyncExecutionH.toDynSyncExecution
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H) :
    DynSyncExecution n (badUpTo bad H) :=
  execH.toDynSyncExecutionWithPre hn
    (fun v => execH.postChain v H)
    (fun v =>
      let hV := execH.post_valid v H le_rfl
      ⟨hV.1, hV.2.1, (execH.head_genesis v H le_rfl).1, hV.2.2, Or.inr ⟨rfl, le_rfl⟩⟩)
    (extAnchor execH) (extAnchor_inNet execH)

private lemma toDynSyncExecutionWithPre_postChain_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) ∧
      ((execH.postChain v H).length < (preH1 v).length ∨
       ((preH1 v).length = (execH.postChain v H).length ∧
        tipSlotD (execH.postChain v H) ≤ tipSlotD (preH1 v))))
    (p₀ : execH.Node)
    (hp₀ : 1 ≤ lastHonest bad H → execH.inNet p₀ (lastHonest bad H))
    (v : execH.Node) {t : Nat} (ht : t ≤ H) :
    (execH.toDynSyncExecutionWithPre hn preH1 hPreH1 p₀ hp₀).postChain v t = execH.postChain v t := by
  simp [DynSyncExecutionH.toDynSyncExecutionWithPre, extPostChain, ht]

private lemma toDynSyncExecutionWithPre_preChain_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) ∧
      ((execH.postChain v H).length < (preH1 v).length ∨
       ((preH1 v).length = (execH.postChain v H).length ∧
        tipSlotD (execH.postChain v H) ≤ tipSlotD (preH1 v))))
    (p₀ : execH.Node)
    (hp₀ : 1 ≤ lastHonest bad H → execH.inNet p₀ (lastHonest bad H))
    (v : execH.Node) {t : Nat} (ht : t ≤ H) :
    (execH.toDynSyncExecutionWithPre hn preH1 hPreH1 p₀ hp₀).preChain v t = execH.preChain v t := by
  simp [DynSyncExecutionH.toDynSyncExecutionWithPre, extPreChain, ht]

private lemma toDynSyncExecutionWithPre_honestOf_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) ∧
      ((execH.postChain v H).length < (preH1 v).length ∨
       ((preH1 v).length = (execH.postChain v H).length ∧
        tipSlotD (execH.postChain v H) ≤ tipSlotD (preH1 v))))
    (p₀ : execH.Node)
    (hp₀ : 1 ≤ lastHonest bad H → execH.inNet p₀ (lastHonest bad H))
    {s : Nat} (hs : s ≤ H) (i : Nat) :
    (execH.toDynSyncExecutionWithPre hn preH1 hPreH1 p₀ hp₀).honestOf s i = execH.honestOf s i := by
  simp [DynSyncExecutionH.toDynSyncExecutionWithPre, hs]

private lemma toDynSyncExecution_postChain_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (v : execH.Node) {t : Nat} (ht : t ≤ H) :
    (execH.toDynSyncExecution hn).postChain v t = execH.postChain v t :=
  toDynSyncExecutionWithPre_postChain_eq hn execH _ _ _ _ v ht

private lemma toDynSyncExecution_preChain_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (v : execH.Node) {t : Nat} (ht : t ≤ H) :
    (execH.toDynSyncExecution hn).preChain v t = execH.preChain v t :=
  toDynSyncExecutionWithPre_preChain_eq hn execH _ _ _ _ v ht

private lemma toDynSyncExecution_honestOf_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    {s : Nat} (hs : s ≤ H) (i : Nat) :
    (execH.toDynSyncExecution hn).honestOf s i = execH.honestOf s i :=
  toDynSyncExecutionWithPre_honestOf_eq hn execH _ _ _ _ hs i

private lemma toDynSyncExecution_inNet_eq {n : Nat} (hn : 4 ≤ n)
    {bad : ByzantineSlots} {H : Nat} (execH : DynSyncExecutionH n bad H)
    (v : execH.Node) {s : Nat} (hs : s ≤ H) :
    (execH.toDynSyncExecution hn).inNet v s ↔ execH.inNet v s := by
  simp [DynSyncExecutionH.toDynSyncExecution, DynSyncExecutionH.toDynSyncExecutionWithPre, hs]

end ExtDyn

theorem liveness_global_dynH
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo bad H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ bad t →
        ∃ (p : execH.Node) (b : Block) (newId ch ki : Nat),
          execH.honestOf t (producerForSlot n t) = some p ∧
          produceBlock? n (producerForSlot n t) t newId ch ki (execH.preChain p t) = some b) ∧
      ∀ v : execH.Node,
        validChain n (execH.postChain v t) = true ∧
        ((1 ≤ lastHonest bad t → execH.inNet v (lastHonest bad t)) →
          (execH.postChain v t).length ≥ 1 + honestSlotsIn bad 1 t) := by
  have hSync := dyn_liveness_global_sync hn (execH.toDynSyncExecution hn) hBudget
  intro t ht
  obtain ⟨hProd, hPost⟩ := hSync t
  refine ⟨?_, ?_⟩
  · intro ht1 hGood
    obtain ⟨p, b, newId, ch, ki, hHon, hPB⟩ := hProd ht1 (fun h => hGood h.2)
    rw [toDynSyncExecution_honestOf_eq hn execH ht] at hHon
    rw [toDynSyncExecution_preChain_eq hn execH p ht] at hPB
    exact ⟨p, b, newId, ch, ki, hHon, hPB⟩
  · intro v
    obtain ⟨hVal, hLen⟩ := hPost v
    rw [toDynSyncExecution_postChain_eq hn execH v ht] at hVal hLen
    refine ⟨hVal, fun hv => ?_⟩
    have hv' : 1 ≤ lastHonest (badUpTo bad H) t →
        (execH.toDynSyncExecution hn).inNet v (lastHonest (badUpTo bad H) t) := by
      intro hl
      rw [lastHonest_badUpTo_eq t ht] at hl ⊢
      rw [toDynSyncExecution_inNet_eq hn execH v (le_trans (lastHonest_le bad t) ht)]
      exact hv hl
    have hGe := hLen hv'
    rwa [honestSlotsIn_badUpTo_eq 1 t (by omega)] at hGe

private lemma dyn_liveness_produce_block_stepH
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo bad H))
    (preH1 : execH.Node → Chain)
    (hPreH1 : ∀ v : execH.Node,
      validChain n (preH1 v) = true ∧ tipSlotD (preH1 v) ≤ H ∧
      (preH1 v).head? = some (genesisBlock execH.genesisId) ∧
      ChainInRecord execH.record (preH1 v) ∧
      ((execH.postChain v H).length < (preH1 v).length ∨
       ((preH1 v).length = (execH.postChain v H).length ∧
        tipSlotD (execH.postChain v H) ≤ tipSlotD (preH1 v))))
    (p : execH.Node)
    (hp : 1 ≤ lastHonest bad H → execH.inNet p (lastHonest bad H))
    (newId ch ki : Nat) :
    ∃ b : Block,
      produceBlock? n (producerForSlot n (H + 1)) (H + 1) newId ch ki (preH1 p) = some b ∧
      validChain n (preH1 p ++ [b]) = true ∧
      tipSlotD (preH1 p ++ [b]) ≤ H + 1 := by
  let execDyn := execH.toDynSyncExecutionWithPre hn preH1 hPreH1 p hp
  have hPrev : ∀ s, 1 ≤ s → s < H + 1 → ¬ badUpTo bad H s → DynProdSucceeds execDyn s := by
    intro s hs1 hslt hsGood
    obtain ⟨p', b', newId', ch', ki', hHon', hPB'⟩ :=
      (liveness_global_dynH hn execH hBudget s (by omega)).1 hs1 (fun h => hsGood ⟨by omega, h⟩)
    refine ⟨p', b', newId', ch', ki', ?_, ?_⟩
    · rw [toDynSyncExecutionWithPre_honestOf_eq hn execH preH1 hPreH1 p hp (by omega)]; exact hHon'
    · rw [toDynSyncExecutionWithPre_preChain_eq hn execH preH1 hPreH1 p hp p' (by omega)]; exact hPB'
  have hHon : execDyn.honestOf (H + 1) (producerForSlot n (H + 1)) = some p := by
    have hGt : ¬ (H + 1 ≤ H) := by omega
    simp [execDyn, DynSyncExecutionH.toDynSyncExecutionWithPre, hGt]
  have hNotBad : ¬ badUpTo bad H (H + 1) := fun h => by have := h.1; omega
  have hPreEq : execDyn.preChain p (H + 1) = preH1 p := by
    have hGt : ¬ (H + 1 ≤ H) := by omega
    simp [execDyn, DynSyncExecutionH.toDynSyncExecutionWithPre, extPreChain, hGt]
  obtain ⟨b, hProd, hVal, hTip⟩ :=
    dyn_liveness_produce_block_sync hn execDyn hBudget (Nat.succ_pos H) hNotBad hHon hPrev newId ch ki
  rw [hPreEq] at hProd hVal hTip
  exact ⟨b, hProd, hVal, hTip⟩

theorem dyn_sync_finalityH
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} {H : Nat}
    (execH : DynSyncExecutionH n bad H)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo bad H))
    (v : execH.Node) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n < (execH.postChain v t).length) :
    blockAt? (execH.postChain v t) k = blockAt? (execH.postChain v t') k := by
  have htH : t ≤ H := le_trans ht ht'
  have hFin := dyn_sync_finality hn (execH.toDynSyncExecution hn) hBudget v ht
    (by rwa [toDynSyncExecution_postChain_eq hn execH v htH])
  rwa [toDynSyncExecution_postChain_eq hn execH v htH,
       toDynSyncExecution_postChain_eq hn execH v ht'] at hFin

/-! ## Section 3: `TimedRunCoreH`, `TimedSyncRunH`, and Core Helpers -/

/-- Horizon-`H` underlying timed execution data. -/
structure TimedRunCoreH (n : Nat) (spec : ModeSpec n) (Δ H : Nat) where
  Owner          : Type
  ownerOf        : Nat → Option Owner
  inNet          : Owner → Nat → Prop
  honestNonempty : Nonempty Owner
  gid            : Nat
  Adm            : Block → Prop
  exposed        : Exposure
  rented         : ByzantineSlots
  advBad         : ByzantineSlots
  offline        : ByzantineSlots
  outOfT         : ByzantineSlots
  honest_mapped  : ∀ s, 1 ≤ s → s ≤ H →
                     ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                     ∃ p : Owner, ownerOf (producerForSlot n s) = some p ∧ inNet p s ∧
                       (let g := lastHonest (fun u => rented u ∨ advBad u ∨ (offline u ∨ outOfT u)) (s - 1)
                        1 ≤ g → inNet p g)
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

def TimedRunCoreH.G {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) : Block :=
  genesisBlock r.gid

def TimedRunCoreH.extra {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) : ByzantineSlots :=
  fun s => r.offline s ∨ r.outOfT s

def TimedRunCoreH.bad {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ r.extra s

open Classical in
noncomputable def TimedRunCoreH.honestOf {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (s i : Nat) : Option r.Owner :=
  match r.ownerOf i with
  | some p => if r.inNet p s then some p else none
  | none => none

noncomputable def TimedRunCoreH.postChain {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 =>
      let preC := (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (postChain r p s)
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) preC

noncomputable def TimedRunCoreH.preChain {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 => (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s)

open Classical in
noncomputable def TimedRunCoreH.produced {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) (s : Nat) : Option Block :=
  if 1 ≤ s ∧ ¬ r.offline s ∧ r.ownerOf (producerForSlot n s) = some p then
    let c := r.preChain p s
    produceBlock? n (producerForSlot n s) s (r.newId p s) (r.ch p s)
      (spec.chooseKi (r.kiOwn p) s c) c
  else none

def TimedRunCoreH.HonestPart {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s τ : Nat), 1 ≤ s ∧ s ≤ H ∧
    r.produced p s = some B ∧ r.pre p s ≤ τ ∧ τ ≤ r.pre p s + r.d_net ∧ τ / r.K = r_sig

def TimedRunCoreH.Accepted {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  now ≤ tipSlotD c + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD c) ∧
  (∀ B ∈ c, AvailableAt r.log r.G B (now + 1))

/-- Horizon-`H` timed synchronous run (slots `s ≤ H`, real slots `r_sig ≤ H + 1`). -/
structure TimedSyncRunH (n : Nat) (spec : ModeSpec n) (Δ H : Nat)
    extends TimedRunCoreH n spec Δ H where
  hMode          : ModeSpecOk spec
  hIdInj         : ∀ ⦃B B' : Block⦄,
                     AvailableAt log (genesisBlock gid) B (H + 1) →
                     AvailableAt log (genesisBlock gid) B' (H + 1) →
                     (B = genesisBlock gid ∨ Adm B) → (B' = genesisBlock gid ∨ Adm B') →
                     B.id = B'.id → B = B'
  hChainOrder    : ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, r ≤ H + 1 →
                     B ∈ log r → Adm B →
                     AvailableAt log (genesisBlock gid) C (H + 1) →
                     (C = genesisBlock gid ∨ Adm C) →
                     B.prev = some C.id → AvailableAt log (genesisBlock gid) C r
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → s * K ≤ pre p s + σ_t
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → pre p s ≤ s * K + δ_t
  hPostLo        : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → (s + 1) * K ≤ post p s + σ_t + 1
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreAvail  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H → c ∈ recvPre p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (pre p s / K)
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H → c ∈ recvPost p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (post p s / K)
  hHonAdm        : ∀ (p : Owner) (s : Nat) (b : Block), 1 ≤ s → s ≤ H →
                     toTimedRunCoreH.produced p s = some b → Adm b
  hUnforge       : ∀ (r_sig : Nat) (B : Block), r_sig ≤ H + 1 → B.slot ≤ H →
                     B ∈ log r_sig → Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     ¬ exposed B.slot r_sig → toTimedRunCoreH.HonestPart r_sig B
  hExpDecomp     : ∀ (r_sig : Nat) (B : Block), r_sig ≤ H + 1 → B.slot ≤ H →
                     Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     exposed B.slot r_sig →
                     (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  hNet           : ∀ (p : Owner) (s : Nat) (b : Block), 1 ≤ s → s ≤ H → ¬ outOfT s →
                     toTimedRunCoreH.produced p s = some b →
                     ∀ (v : Owner) (s' : Nat), s' ≤ H → inNet v s' →
                       pre p s + d_net ≤ post v s' →
                       toTimedRunCoreH.preChain p s ++ [b] ∈ recvPost v s'

def TimedRunCoreH.recordSetUpTo {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (M s : Nat) : Set Block :=
  { B | B.slot = s ∧ ∃ now ≤ M, ∃ c, r.Accepted now c ∧ B ∈ c } ∪ (if s = 0 then {r.G} else ∅)

def RunChainInvH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (record : SlotRecord) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  ChainInRecord record c

section HelpersH

private lemma pre_div_leH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) (hsH : s ≤ H) :
    r.pre p s / r.K ≤ s := by
  have hT := r.hT
  have hHi := r.hPreHi p s hs hsH
  have hMod := Nat.div_add_mod (r.pre p s) r.K
  by_contra hGt
  have hGe : s + 1 ≤ r.pre p s / r.K := by omega
  have hMul : r.K * (s + 1) ≤ r.K * (r.pre p s / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 1) = s * r.K + r.K := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  omega

private lemma tau_div_le_of_le_pre_add_dnetH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (p : r.Owner) (s τ : Nat)
    (hs : 1 ≤ s) (hsH : s ≤ H) (hτ : τ ≤ r.pre p s + r.d_net) :
    τ / r.K ≤ s := by
  have hT := r.hT
  have hHi := r.hPreHi p s hs hsH
  have hMod := Nat.div_add_mod τ r.K
  by_contra hGt
  have hGe : s + 1 ≤ τ / r.K := by omega
  have hMul : r.K * (s + 1) ≤ r.K * (τ / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 1) = s * r.K + r.K := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  omega

private lemma post_div_leH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) (hsH : s ≤ H) :
    r.post p s / r.K ≤ s + 1 := by
  have hT := r.hT
  have hHi := r.hPostHi p s hs hsH
  have hMod := Nat.div_add_mod (r.post p s) r.K
  by_contra hGt
  have hGe : s + 2 ≤ r.post p s / r.K := by omega
  have hMul : r.K * (s + 2) ≤ r.K * (r.post p s / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 2) = (s + 1) * r.K + r.K := by
    rw [Nat.mul_comm, show s + 2 = (s + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

private lemma slot_le_pre_div_add_oneH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) (hsH : s ≤ H) :
    s ≤ r.pre p s / r.K + 1 := by
  have hT := r.hT
  have hK : 0 < r.K := by omega
  have hLo := r.hPreLo p s hs hsH
  have hModPre := Nat.div_add_mod (r.pre p s) r.K
  have hRemPre := Nat.mod_lt (r.pre p s) hK
  have hModCeil := Nat.div_add_mod (r.σ_t + r.K - 1) r.K
  have hRemCeil := Nat.mod_lt (r.σ_t + r.K - 1) hK
  have hCeil : s ≤ r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K := by
    by_contra hGt
    have hGe : r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1 ≤ s := by omega
    have hMul : r.K * (r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1) ≤ r.K * s :=
      Nat.mul_le_mul_left r.K hGe
    have hComm : r.K * s = s * r.K := Nat.mul_comm r.K s
    have hDist :
        r.K * (r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1) =
        r.K * (r.pre p s / r.K) + r.K * ((r.σ_t + r.K - 1) / r.K) + r.K := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have hMod := Nat.div_add_mod (r.σ_t + r.K - 1) r.K
  have hLe1 : (r.σ_t + r.K - 1) / r.K ≤ 1 := by
    by_contra hGt
    have hGe : 2 ≤ (r.σ_t + r.K - 1) / r.K := by omega
    have hMul : r.K * 2 ≤ r.K * ((r.σ_t + r.K - 1) / r.K) := Nat.mul_le_mul_left r.K hGe
    omega
  omega

private lemma produced_slot_eqH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {p : r.Owner} {s : Nat} {B : Block}
    (hProd : r.produced p s = some B) :
    B.slot = s ∧ 1 ≤ s ∧ B ≠ r.G ∧ r.ownerOf (producerForSlot n s) = some p := by
  unfold TimedRunCoreH.produced at hProd
  split_ifs at hProd with hCond
  rcases hCond with ⟨hs, _, hOwn⟩
  unfold produceBlock? at hProd
  simp only [↓reduceIte] at hProd
  cases hLast : (r.preChain p s).getLast? with
  | none => simp [hLast] at hProd
  | some tip =>
    simp only [hLast] at hProd
    split_ifs at hProd
    injection hProd with hEq
    subst hEq
    refine ⟨rfl, hs, ?_, hOwn⟩
    intro hG
    have hSlot : (nextBlock s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s (r.preChain p s)) tip).slot = r.G.slot :=
      congrArg Block.slot hG
    simp [nextBlock, TimedRunCoreH.G, genesisBlock] at hSlot
    omega

private lemma timing_implies_deliveryH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) {p : r.Owner} {s : Nat} {b : Block}
    (hs : 1 ≤ s) (hsH : s ≤ H) (hOut : ¬ r.outOfT s) (hProd : r.produced p s = some b) :
    ∀ (v : r.Owner), r.inNet v s → r.preChain p s ++ [b] ∈ r.recvPost v s := by
  intro v hv
  refine r.hNet p s b hs hsH hOut hProd v s hsH hv ?_
  have hT := r.hT
  have hPre := r.hPreHi p s hs hsH
  have hPost := r.hPostLo v s hs hsH
  have hSucc : (s + 1) * r.K = s * r.K + r.K := by rw [Nat.add_mul, Nat.one_mul]
  omega

private lemma RunChainInvH.mono_now {n Δ H : Nat} {spec : ModeSpec n}
    {r : TimedRunCoreH n spec Δ H} {record : SlotRecord} {now now' : Nat} {c : Chain}
    (hInv : RunChainInvH r record now c) (hLe : now ≤ now') :
    RunChainInvH r record now' c :=
  ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, le_trans hInv.2.2.2.2.1 hLe, hInv.2.2.2.2.2⟩

private lemma TimedRunCoreH.postChain_succ {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) (s : Nat) :
    r.postChain p (s + 1) =
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) (r.preChain p (s + 1)) :=
  rfl

private lemma sel_preserves_runInvH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (record : SlotRecord) {M now : Nat} (hnow : now ≤ M)
    (cur cand : Chain)
    (hCur : RunChainInvH r record now cur)
    (hAvail : ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1))
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s) :
    RunChainInvH r record now (sel n Δ now spec r.G r.Adm cur cand) := by
  unfold sel
  split_ifs with h
  · rcases h with ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, _⟩
    have hAcc : r.Accepted now cand := ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hAvail⟩
    refine ⟨hV, hChk, hHead, hAdm, hTipLe, ?_⟩
    intro k B hAt
    exact hRecSub B.slot B (Or.inl ⟨rfl, now, hnow, cand, hAcc, mem_of_blockAt hAt⟩)
  · exact hCur

private lemma foldl_sel_runInvH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (record : SlotRecord) {M now : Nat} (hnow : now ≤ M)
    (cs : List Chain) (cur : Chain)
    (hCur : RunChainInvH r record now cur)
    (hAvail : ∀ cand ∈ cs, ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1))
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s) :
    RunChainInvH r record now (cs.foldl (sel n Δ now spec r.G r.Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    dsimp only [List.foldl]
    refine ih (sel n Δ now spec r.G r.Adm cur cand) ?_ ?_
    · exact sel_preserves_runInvH r record hnow cur cand hCur
        (hAvail cand (List.mem_cons_self ..)) hRecSub
    · intro c hc; exact hAvail c (List.mem_cons_of_mem _ hc)

private lemma postChain_runInvH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n)
    {M : Nat} (hMH : M ≤ H) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s)
    (p : r.Owner) :
    ∀ t ≤ M, RunChainInvH r.toTimedRunCoreH record t (r.postChain p t)
  | 0, _ => by
    refine ⟨validChain_genesis (by omega), (r.hMode.genesis_ok r.gid).1, rfl, ?_, ?_, ?_⟩
    · intro B hB; left; simpa [TimedRunCoreH.postChain] using hB
    · simp [TimedRunCoreH.postChain, tipSlotD, TimedRunCoreH.G, genesisBlock]
    · intro k B hAt
      have hMem : B ∈ [r.G] := mem_of_blockAt hAt
      simp only [List.mem_singleton] at hMem
      subst hMem
      exact hRecSub 0 r.G (Or.inr (by simp))
  | t + 1, ht => by
    have ih := postChain_runInvH r hn hMH hRecSub p t (by omega)
    have ht1H : t + 1 ≤ H := le_trans ht hMH
    have hPre : RunChainInvH r.toTimedRunCoreH record t (r.preChain p (t + 1)) :=
      foldl_sel_runInvH r.toTimedRunCoreH record (by omega) (r.recvPre p (t + 1))
        (r.postChain p t) ih
        (fun cand hCand B hB =>
          availableAt_mono (pre_div_leH r p (t + 1) (by omega) ht1H)
            (r.hRecvPreAvail p (t + 1) cand (by omega) ht1H hCand B hB))
        hRecSub
    exact foldl_sel_runInvH r.toTimedRunCoreH record ht (r.recvPost p (t + 1))
      (r.preChain p (t + 1)) (hPre.mono_now (Nat.le_succ t))
      (fun cand hCand B hB =>
        availableAt_mono (post_div_leH r p (t + 1) (by omega) ht1H)
          (r.hRecvPostAvail p (t + 1) cand (by omega) ht1H hCand B hB))
      hRecSub

private lemma preChain_runInvH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n)
    {M : Nat} (hMH : M ≤ H) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s)
    (p : r.Owner) {t : Nat} (ht1 : t + 1 ≤ H) (htM : t ≤ M) :
    RunChainInvH r.toTimedRunCoreH record t (r.preChain p (t + 1)) :=
  foldl_sel_runInvH r.toTimedRunCoreH record htM (r.recvPre p (t + 1)) (r.postChain p t)
    (postChain_runInvH r hn hMH hRecSub p t htM)
    (fun cand hCand B hB =>
      availableAt_mono (pre_div_leH r p (t + 1) (by omega) ht1)
        (r.hRecvPreAvail p (t + 1) cand (by omega) ht1 hCand B hB))
    hRecSub

private lemma sel_preserves_genesis_or_acceptedH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (cur cand : Chain)
    (hCur : cur = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ cur)
    (hAvail : ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1)) :
    let res := sel n Δ now spec r.G r.Adm cur cand
    res = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ res := by
  dsimp only
  unfold sel
  split_ifs with h
  · rcases h with ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, _⟩
    exact Or.inr ⟨now, le_rfl, ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hAvail⟩⟩
  · exact hCur

private lemma foldl_sel_genesis_or_acceptedH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (cs : List Chain) (cur : Chain)
    (hCur : cur = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ cur)
    (hAvail : ∀ cand ∈ cs, ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1)) :
    let res := cs.foldl (sel n Δ now spec r.G r.Adm) cur
    res = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ res := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    dsimp only [List.foldl]
    refine ih (sel n Δ now spec r.G r.Adm cur cand) ?_ ?_
    · exact sel_preserves_genesis_or_acceptedH r now cur cand hCur
        (hAvail cand (List.mem_cons_self ..))
    · intro c hc; exact hAvail c (List.mem_cons_of_mem _ hc)

private lemma postChain_eq_genesis_or_acceptedH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (p : r.Owner) :
    ∀ t ≤ H, r.postChain p t = [r.G] ∨ ∃ now ≤ t, r.Accepted now (r.postChain p t)
  | 0, _ => Or.inl rfl
  | t + 1, ht => by
    have ih := postChain_eq_genesis_or_acceptedH r p t (by omega)
    let preC := (r.recvPre p (t + 1)).foldl (sel n Δ t spec r.G r.Adm) (r.postChain p t)
    have hPre : preC = [r.G] ∨ ∃ now ≤ t, r.Accepted now preC :=
      foldl_sel_genesis_or_acceptedH r.toTimedRunCoreH t (r.recvPre p (t + 1)) (r.postChain p t) ih
        (fun cand hCand B hB =>
          availableAt_mono (pre_div_leH r p (t + 1) (by omega) ht)
            (r.hRecvPreAvail p (t + 1) cand (by omega) ht hCand B hB))
    have hPre' : preC = [r.G] ∨ ∃ now ≤ t + 1, r.Accepted now preC := by
      rcases hPre with hG | ⟨now, hnow, hAcc⟩
      · exact Or.inl hG
      · exact Or.inr ⟨now, le_trans hnow (Nat.le_succ t), hAcc⟩
    exact foldl_sel_genesis_or_acceptedH r.toTimedRunCoreH (t + 1) (r.recvPost p (t + 1)) preC hPre'
      (fun cand hCand B hB =>
        availableAt_mono (post_div_leH r p (t + 1) (by omega) ht)
          (r.hRecvPostAvail p (t + 1) cand (by omega) ht hCand B hB))

private lemma foldl_sel_length_leH (n Δ now : Nat) (spec : ModeSpec n) (G : Block)
    (Adm : Block → Prop) (cs : List Chain) (cur : Chain) :
    cur.length ≤ (cs.foldl (sel n Δ now spec G Adm) cur).length := by
  rcases foldl_sel_mono n Δ now spec G Adm cs cur with hLt | ⟨hEq, _⟩
  · exact Nat.le_of_lt hLt
  · exact Nat.le_of_eq hEq.symm

private lemma postChain_length_monoH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (v : r.Owner) {t t' : Nat} (ht : t ≤ t') :
    (r.postChain v t).length ≤ (r.postChain v t').length := by
  obtain ⟨d, rfl⟩ : ∃ d, t' = t + d := ⟨t' - t, by omega⟩
  clear ht
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    let preC := (r.recvPre v (t + d + 1)).foldl (sel n Δ (t + d) spec r.G r.Adm)
      (r.postChain v (t + d))
    have h1 : (r.postChain v (t + d)).length ≤ preC.length :=
      foldl_sel_length_leH n Δ (t + d) spec r.G r.Adm (r.recvPre v (t + d + 1))
        (r.postChain v (t + d))
    have h2 : preC.length ≤ (r.postChain v (t + d + 1)).length :=
      foldl_sel_length_leH n Δ (t + d + 1) spec r.G r.Adm (r.recvPost v (t + d + 1)) preC
    exact le_trans ih (le_trans h1 h2)

/-! ## Section 4: Accepted-Chain Order, Classification, and `RentedStamp` Bridge -/

private lemma blockAt_zero_of_headH {c : Chain} {G : Block} (h : c.head? = some G) :
    blockAt? c 0 = some G := by
  cases c with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [blockAt?, h]

private lemma slot_pos_of_ne_headH {c : Chain} (hS : StrictSlots c)
    {G : Block} (hHead : c.head? = some G) (hGSlot : G.slot = 0)
    {X : Block} (hX : X ∈ c) (hNeG : X ≠ G) :
    1 ≤ X.slot := by
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  have h0 := blockAt_zero_of_headH hHead
  by_cases hk0 : k = 0
  · rw [hk0, h0] at hk; injection hk with hEq; exact False.elim (hNeG hEq.symm)
  · have hLt := strictSlots_lt hS h0 hk (by omega); omega

private lemma slot_le_of_getLastH {c : Chain} (hS : StrictSlots c)
    {tip : Block} (hTip : c.getLast? = some tip) {X : Block} (hX : X ∈ c) :
    X.slot ≤ tip.slot := by
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  have hTipAt := blockAt_getLast hTip
  have hkLen : k < c.length := (List.getElem?_eq_some_iff.mp hk).1
  by_cases hEq : k = c.length - 1
  · rw [hEq, hTipAt] at hk; injection hk with hEq'; rw [hEq']
  · exact Nat.le_of_lt (strictSlots_lt hS hk hTipAt (by omega))

private lemma accepted_sigSlot_memH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) {X : Block} (hX : X ∈ c) (hNeG : X ≠ r.G) :
    X ∈ r.log (sigSlot r.log r.G X) := by
  rcases hAcc.2.2.2.2.2.2.2 X hX with hEq | ⟨k, _, hk⟩
  · exact False.elim (hNeG hEq)
  · simp only [sigSlot, hNeG, ↓reduceIte]
    exact Nat.sInf_mem (⟨k, hk⟩ : { j : Nat | X ∈ r.log j }.Nonempty)

private lemma accepted_hAvailH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) :
    ∀ X ∈ c, sigSlot r.log r.G X ≤ now + 1 := by
  intro X hX
  by_cases hG : X = r.G
  · simp [sigSlot, hG]
  · rcases hAcc.2.2.2.2.2.2.2 X hX with hEq | ⟨k, hk, hMem⟩
    · exact False.elim (hG hEq)
    · simp only [sigSlot, hG, ↓reduceIte]; exact le_trans (Nat.sInf_le hMem) hk

private lemma availableAt_of_slot_leH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) {c : Chain} {now : Nat}
    (hAcc : r.Accepted now c) (hnow : now ≤ H) :
    ∀ ⦃m : Nat⦄ ⦃B : Block⦄, blockAt? c m = some B →
      ∀ {rB : Nat}, rB ≤ H + 1 → B ∈ r.log rB →
      ∀ ⦃A : Block⦄, A ∈ c → A.slot ≤ B.slot →
      AvailableAt r.log r.G A rB := by
  have hValid : ValidChain n c := validChain_sound hAcc.1
  have hHead : blockAt? c 0 = some r.G := blockAt_zero_of_headH hAcc.2.2.1
  have hAdm : ∀ X ∈ c, X ≠ r.G → r.Adm X := fun X hX hNe =>
    (hAcc.2.2.2.1 X hX).resolve_left hNe |>.1
  have hAvail : ∀ X ∈ c, AvailableAt r.log r.G X (H + 1) := fun X hX =>
    availableAt_mono (by omega) (hAcc.2.2.2.2.2.2.2 X hX)
  intro m
  induction m with
  | zero =>
    intro B hBm rB _ _ A hA hSlot
    rw [hHead] at hBm
    injection hBm with hEq
    subst hEq
    have hA_le_G : A.slot ≤ r.G.slot := hSlot
    have hGSlot : r.G.slot = 0 := rfl
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hA
    cases k with
    | zero =>
      rw [hHead] at hk
      injection hk with hAG
      rw [← hAG]
      exact Or.inl rfl
    | succ k' =>
      have hLt := strictSlots_lt hValid.2.1 hHead hk (Nat.succ_pos k')
      omega
  | succ m' ih =>
    intro B hBm rB hrB hBLog A hA hSlot
    have hBmem : B ∈ c := mem_of_blockAt hBm
    have hBneG : B ≠ r.G := by
      intro hEq
      have hLt := strictSlots_lt hValid.2.1 hHead hBm (Nat.succ_pos m')
      rw [hEq] at hLt
      exact Nat.lt_irrefl _ hLt
    have hAdmB : r.Adm B := hAdm B hBmem hBneG
    obtain ⟨P, hPm', hPrev⟩ := hValid.2.2.1 hBm
    have hPmem : P ∈ c := mem_of_blockAt hPm'
    have hPAvailH : AvailableAt r.log r.G P (H + 1) := hAvail P hPmem
    have hPAdmOrG : P = r.G ∨ r.Adm P := by
      by_cases hPG : P = r.G
      · exact Or.inl hPG
      · exact Or.inr (hAdm P hPmem hPG)
    have hPAvail : AvailableAt r.log r.G P rB :=
      r.hChainOrder hrB hBLog hAdmB hPAvailH hPAdmOrG hPrev
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hA
    by_cases hkB : k = m' + 1
    · rw [hkB, hBm] at hk
      injection hk with hAB
      rw [← hAB]
      exact Or.inr ⟨rB, le_rfl, hBLog⟩
    · have hk_lt : k < m' + 1 := by
        by_contra hNotLt
        have hGt : m' + 1 < k := by omega
        have hLtSlot := strictSlots_lt hValid.2.1 hBm hk hGt
        omega
      rcases hPAvail with hPG | ⟨rP, hrP_le, hPLog⟩
      · have hk0 : k = 0 := by
          by_contra hNe0
          have hLt0 := strictSlots_lt hValid.2.1 hHead hk (Nat.pos_of_ne_zero hNe0)
          have hLeP : A.slot ≤ P.slot := by
            by_cases hkEq : k = m'
            · rw [hkEq, hPm'] at hk; injection hk with hEq; rw [hEq]
            · exact Nat.le_of_lt (strictSlots_lt hValid.2.1 hk hPm' (by omega))
          rw [hPG] at hLeP
          omega
        rw [hk0, hHead] at hk
        injection hk with hAG
        rw [← hAG]
        exact Or.inl rfl
      · have hASlotLeP : A.slot ≤ P.slot := by
          by_cases hkEq : k = m'
          · rw [hkEq, hPm'] at hk; injection hk with hEq; rw [hEq]
          · exact Nat.le_of_lt (strictSlots_lt hValid.2.1 hk hPm' (by omega))
        exact availableAt_mono hrP_le (ih hPm' (le_trans hrP_le hrB) hPLog hA hASlotLeP)

private lemma accepted_hOrdH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) (hnow : now ≤ H) :
    ∀ ⦃A B : Block⦄, A ∈ c → B ∈ c → A.slot ≤ B.slot →
      sigSlot r.log r.G A ≤ sigSlot r.log r.G B := by
  intro A B hA hB hSlot
  by_cases hAG : A = r.G
  · simp [sigSlot, hAG]
  · have hValid : ValidChain n c := validChain_sound hAcc.1
    have hAPos : 1 ≤ A.slot := slot_pos_of_ne_headH hValid.2.1 hAcc.2.2.1 rfl hA hAG
    have hBNeG : B ≠ r.G := by
      intro hBG; have hB0 : B.slot = 0 := by rw [hBG]; rfl
      omega
    have hBLog : B ∈ r.log (sigSlot r.log r.G B) :=
      accepted_sigSlot_memH r.toTimedRunCoreH hAcc hB hBNeG
    have hSigBLe : sigSlot r.log r.G B ≤ H + 1 :=
      le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc B hB) (by omega)
    obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
    have hAAvail := availableAt_of_slot_leH r hAcc hnow hm hSigBLe hBLog hA hSlot
    rcases hAAvail with hEq | ⟨rA, hrA_le, hALog⟩
    · exact False.elim (hAG hEq)
    · simp only [sigSlot, hAG, ↓reduceIte]; exact le_trans (Nat.sInf_le hALog) hrA_le

private lemma accepted_slot_le_H {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) (hnow : now ≤ H) {B : Block} (hB : B ∈ c) :
    B.slot ≤ H := by
  cases hTip : c.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp hTip] at hB
  | some tip =>
    have hV : ValidChain n c := validChain_sound hAcc.1
    have hLeTip := slot_le_of_getLastH hV.2.1 hTip hB
    have hTipLe := hAcc.2.2.2.2.1
    simp [tipSlotD, hTip] at hTipLe
    omega

private lemma accepted_hClassH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) (hnow : now ≤ H) :
    ∀ X ∈ c, X ≠ r.G →
      (sigSlot r.log r.G X ≤ X.slot ∧ X.slot ≤ sigSlot r.log r.G X + 1) ∨
      (r.rented (sigSlot r.log r.G X) ∧ sigSlot r.log r.G X % n = X.slot % n) ∨
      r.advBad X.slot := by
  intro X hX hNeG
  have hAdmFilt : r.Adm X ∧ spec.blockFilter X :=
    (hAcc.2.2.2.1 X hX).resolve_left hNeG
  have hSigLe : sigSlot r.log r.G X ≤ H + 1 :=
    le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc X hX) (by omega)
  have hSlotLe : X.slot ≤ H := accepted_slot_le_H r.toTimedRunCoreH hAcc hnow hX
  have hLog : X ∈ r.log (sigSlot r.log r.G X) :=
    accepted_sigSlot_memH r.toTimedRunCoreH hAcc hX hNeG
  by_cases hExp : r.exposed X.slot (sigSlot r.log r.G X)
  · exact Or.inr (r.hExpDecomp (sigSlot r.log r.G X) X hSigLe hSlotLe hAdmFilt.1 hAdmFilt.2 hNeG hExp)
  · obtain ⟨p, s, τ, hs1, hsH, hProd, hPreLe, hτLe, hDiv⟩ :=
      r.hUnforge (sigSlot r.log r.G X) X hSigLe hSlotLe hLog hAdmFilt.1 hAdmFilt.2 hNeG hExp
    obtain ⟨hSlot, _, _, _⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
    left
    refine ⟨?_, ?_⟩
    · rw [← hDiv, hSlot]
      exact tau_div_le_of_le_pre_add_dnetH r p s τ hs1 hsH hτLe
    · rw [← hDiv, hSlot]
      have hPreDiv : r.pre p s / r.K ≤ τ / r.K := Nat.div_le_div_right hPreLe
      have hSlotLe := slot_le_pre_div_add_oneH r p s hs1 hsH
      omega

private lemma accepted_hRecH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {now : Nat} {c : Chain} {tip : Block}
    (hAcc : r.Accepted now c) (hTip : c.getLast? = some tip) :
    now + 1 ≤ tip.slot + (Δ + 1) := by
  have hRec := hAcc.2.2.2.2.2.1
  have hTipEq : tipSlotD c = tip.slot := by simp [tipSlotD, hTip]
  omega

private lemma accepted_small_now_exactH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {now : Nat} {c : Chain} {tip : Block}
    (hAcc : r.Accepted now c) (hTip : c.getLast? = some tip)
    (hNow : now < n) (hTipLt : tip.slot < n - 1) :
    ∀ X ∈ c, X ≠ r.G →
      r.rented (sigSlot r.log r.G X) →
      sigSlot r.log r.G X % n = X.slot % n →
      X.slot = sigSlot r.log r.G X := by
  intro X hX hNeG _ hMod
  have hValid : ValidChain n c := validChain_sound hAcc.1
  have hXPos : 1 ≤ X.slot := slot_pos_of_ne_headH hValid.2.1 hAcc.2.2.1 rfl hX hNeG
  have hXLeTip : X.slot ≤ tip.slot := slot_le_of_getLastH hValid.2.1 hTip hX
  have hSigLe : sigSlot r.log r.G X ≤ now + 1 := accepted_hAvailH r hAcc X hX
  have hX_lt : X.slot < n := by omega
  have hX_mod : X.slot % n = X.slot := Nat.mod_eq_of_lt hX_lt
  by_cases hEq : sigSlot r.log r.G X = n
  · rw [hEq, Nat.mod_self, hX_mod] at hMod; omega
  · have hSig_lt : sigSlot r.log r.G X < n := by omega
    rw [Nat.mod_eq_of_lt hSig_lt, hX_mod] at hMod
    exact hMod.symm

/-- For `now < H`, every non-genesis block on an accepted chain with `¬ r.bad X.slot`
was honestly produced (`sigSlot ≤ now + 1 ≤ H`, so `badUpTo r.bad H` covers `r.rented`). -/
theorem TimedSyncRunH.accepted_block_honest_of_not_badH
    {n Δ H : Nat} {spec : ModeSpec n} (r : TimedSyncRunH n spec Δ H)
    (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H))
    {now : Nat} (hnow : now < H) {c : Chain} (hAcc : r.Accepted now c)
    {X : Block} (hX : X ∈ c) (hNeG : X ≠ r.G) (hGood : ¬ r.bad X.slot) :
    r.HonestPart (sigSlot r.log r.G X) X := by
  have ⟨hValid, _hChk, hHead, hAdmAll, _hTipLe, _hRec, hL1Guard, _hAvailAll⟩ := hAcc
  set r0 := sigSlot r.log r.G X with hr0Def
  have hAdmFilt : r.Adm X ∧ spec.blockFilter X := (hAdmAll X hX).resolve_left hNeG
  have hSigLeH : r0 ≤ H := by
    have := accepted_hAvailH r.toTimedRunCoreH hAcc X hX
    omega
  have hSlotLeH : X.slot ≤ H := accepted_slot_le_H r.toTimedRunCoreH hAcc (by omega) hX
  have hLogX : X ∈ r.log r0 := accepted_sigSlot_memH r.toTimedRunCoreH hAcc hX hNeG
  by_cases hExp : r.exposed X.slot r0
  · exfalso
    rcases r.hExpDecomp r0 X (by omega) hSlotLeH hAdmFilt.1 hAdmFilt.2 hNeG hExp with ⟨hRent, hMod⟩ | hAdv
    · have hNeNil : c ≠ [] := fun hNil => by simp [hNil] at hHead
      cases hTip : c.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hTip) hNeNil
      | some tip =>
        have hEqSlot : X.slot = r0 := by
          by_cases hSmall : now < n ∧ tip.slot < n - 1
          · exact accepted_small_now_exactH r.toTimedRunCoreH hAcc hTip hSmall.1 hSmall.2
              X hX hNeG hRent hMod
          · have hL1 : 3 ≤ Δ + 1 → n - 1 ≤ tip.slot := by
              intro h3
              by_cases hNow : n ≤ now
              · have hG := hL1Guard h3 hNow
                simp [tipSlotD, hTip] at hG; omega
              · omega
            have hValidSem : ValidChain n c := validChain_sound hValid
            have hOrdIdx : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
                blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
                sigSlot r.log r.G P ≤ sigSlot r.log r.G C := by
              intro i j P C hP hC hij
              have hPmem := mem_of_blockAt hP
              have hCmem := mem_of_blockAt hC
              have hSlotLe : P.slot ≤ C.slot := by
                rcases Nat.eq_or_lt_of_le hij with rfl | hlt
                · rw [hP] at hC; cases hC; exact le_rfl
                · exact Nat.le_of_lt (strictSlots_lt hValidSem.2.1 hP hC hlt)
              exact accepted_hOrdH r hAcc (by omega) hPmem hCmem hSlotLe
            have hBudget' : ByzantineBoundedG (livenessBudget n) n
                (fun s => badUpTo r.rented H s ∨ badUpTo r.advBad H s ∨ badUpTo r.extra H s) := by
              intro u
              have hEq : badSlotsIn (fun s => badUpTo r.rented H s ∨ badUpTo r.advBad H s ∨ badUpTo r.extra H s) u n =
                  badSlotsIn (badUpTo r.bad H) u n := by
                ext s
                simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, badUpTo,
                  TimedRunCoreH.bad, TimedRunCoreH.extra]
                constructor
                · rintro ⟨hI, hR | hA | hE⟩
                  · exact ⟨hI, (hR.1), Or.inl hR.2⟩
                  · exact ⟨hI, hA.1, Or.inr (Or.inl hA.2)⟩
                  · exact ⟨hI, hE.1, Or.inr (Or.inr hE.2)⟩
                · rintro ⟨hI, hsH, hR | hA | hE⟩
                  · exact ⟨hI, Or.inl ⟨hsH, hR⟩⟩
                  · exact ⟨hI, Or.inr (Or.inl ⟨hsH, hA⟩)⟩
                  · exact ⟨hI, Or.inr (Or.inr ⟨hsH, hE⟩)⟩
              rw [hEq]
              exact hBudget u
            have hClass' : ∀ ⦃Y : Block⦄, Y ∈ c → Y ≠ r.G →
                (sigSlot r.log r.G Y ≤ Y.slot ∧ Y.slot ≤ sigSlot r.log r.G Y + 1) ∨
                (badUpTo r.rented H (sigSlot r.log r.G Y) ∧ sigSlot r.log r.G Y % n = Y.slot % n) ∨
                badUpTo r.advBad H Y.slot := by
              intro Y hY hYneG
              rcases accepted_hClassH r hAcc (by omega) Y hY hYneG with h1 | ⟨hR, hM⟩ | hA
              · exact Or.inl h1
              · have hSigY : sigSlot r.log r.G Y ≤ H := by
                  have := accepted_hAvailH r.toTimedRunCoreH hAcc Y hY; omega
                exact Or.inr (Or.inl ⟨⟨hSigY, hR⟩, hM⟩)
              · have hYLeH : Y.slot ≤ H := by
                  have hYL := slot_le_of_getLastH hValidSem.2.1 hTip hY
                  have hTL := hAcc.2.2.2.2.1
                  simp [tipSlotD, hTip] at hTL
                  omega
                exact Or.inr (Or.inr ⟨hYLeH, hA⟩)
            have hRA : RentedStamp.RentedAt n r.G (sigSlot r.log r.G) (badUpTo r.rented H) r0 X :=
              ⟨hNeG, hr0Def.symm, ⟨hSigLeH, hRent⟩, hMod.symm⟩
            exact RentedStamp.rented_exact hn hHead (by rfl) hTip hValidSem hBudget'
              hOrdIdx hClass' (fun Y hY => accepted_hAvailH r.toTimedRunCoreH hAcc Y hY)
              (accepted_hRecH r.toTimedRunCoreH hAcc hTip) hΔ hL1 hX hRA
        rw [← hEqSlot] at hRent
        exact hGood (Or.inl hRent)
    · exact hGood (Or.inr (Or.inl hAdv))
  · exact r.hUnforge r0 X (by omega) hSlotLeH hLogX hAdmFilt.1 hAdmFilt.2 hNeG hExp

/-! ## Section 5: `TimedSyncRunH` → `DynSyncExecutionH` (`H - 1`) & Headline Liveness/Finality -/

private lemma recordSetUpTo_finite {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (M s : Nat) : (r.recordSetUpTo M s).Finite := by
  let bound : Finset Block := insert r.G ((Finset.range (M + 2)).biUnion r.log)
  refine bound.finite_toSet.subset ?_
  intro B hB
  simp only [Finset.mem_coe, bound, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
  rcases hB with ⟨_, now, hnow, c, hAcc, hBmem⟩ | hZero
  · rcases hAcc.2.2.2.2.2.2.2 B hBmem with hG | ⟨r0, hr0, hLog⟩
    · exact Or.inl hG
    · exact Or.inr ⟨r0, by omega, hLog⟩
  · split_ifs at hZero with hs0
    · left; simpa using hZero
    · exact absurd hZero (Set.notMem_empty B)

private lemma honestOf_some_ownerOfH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {s i : Nat} {v : r.Owner}
    (h : r.honestOf s i = some v) :
    r.ownerOf i = some v ∧ r.inNet v s := by
  unfold TimedRunCoreH.honestOf at h
  cases hO : r.ownerOf i with
  | none => simp [hO] at h
  | some p =>
    simp only [hO] at h
    split_ifs at h with hIn
    cases h
    exact ⟨rfl, hIn⟩

private lemma recordSetUpTo_zero_eq_G {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (M : Nat) {B : Block}
    (hB : B ∈ r.recordSetUpTo M 0) : B = r.G := by
  rcases hB with ⟨hSlot0, _now, _, c, hAcc, hBmem⟩ | hIn
  · have hValidSem : ValidChain n c := validChain_sound hAcc.1
    have hHead0 : blockAt? c 0 = some r.G := blockAt_zero_of_headH hAcc.2.2.1
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hBmem
    cases k with
    | zero => rw [hHead0] at hk; cases hk; rfl
    | succ k' =>
      have hlt := strictSlots_lt hValidSem.2.1 hHead0 hk (Nat.succ_pos k')
      simp [TimedRunCoreH.G, genesisBlock, hSlot0] at hlt
  · simpa using hIn

private lemma recordSetUpTo_honest_produced {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H))
    {M : Nat} (hMH : M < H) {s : Nat} {B : Block} (hs : 1 ≤ s) (hGood : ¬ r.bad s)
    (hB : B ∈ r.recordSetUpTo M s) :
    ∃ p : r.Owner, r.produced p s = some B := by
  have hsNe : s ≠ 0 := by omega
  rcases hB with ⟨hSlot, now, hnow, c, hAcc, hBmem⟩ | hZero
  · have hNeG : B ≠ r.G := by
      intro hEq; rw [hEq] at hSlot; simp [TimedRunCoreH.G, genesisBlock] at hSlot; omega
    have hGoodB : ¬ r.bad B.slot := by rwa [hSlot]
    have hHon := r.accepted_block_honest_of_not_badH hn hΔ hBudget (by omega) hAcc hBmem hNeG hGoodB
    obtain ⟨p, s', _τ, _, _, hProd, _⟩ := hHon
    obtain ⟨hSlot', _, _, _⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
    have hEqS : s' = s := by omega
    subst hEqS
    exact ⟨p, hProd⟩
  · simp [hsNe] at hZero

private lemma recordSetUpTo_signed_adm {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) {M : Nat} (hMH : M ≤ H) {s : Nat} {B : Block}
    (hB : B ∈ r.recordSetUpTo M s) :
    AvailableAt r.log r.G B (H + 1) ∧ (B = r.G ∨ r.Adm B) := by
  rcases hB with ⟨_, now, hnow, c, hAcc, hBmem⟩ | hZero
  · refine ⟨availableAt_mono (by omega) (hAcc.2.2.2.2.2.2.2 B hBmem), ?_⟩
    rcases hAcc.2.2.2.1 B hBmem with hG | hAF
    · exact Or.inl hG
    · exact Or.inr hAF.1
  · split_ifs at hZero with hs0
    · have hEq : B = r.G := by simpa using hZero
      exact ⟨Or.inl hEq, Or.inl hEq⟩
    · exact absurd hZero (Set.notMem_empty B)

private lemma produceBlock_unfold_someH
    {n me s newId ch ki : Nat} {c : Chain} {b : Block}
    (h : produceBlock? n me s newId ch ki c = some b) :
    ∃ tip : Block,
      producerForSlot n s = me ∧
      c.getLast? = some tip ∧
      b = nextBlock s newId ch ki tip ∧
      validChain n (c ++ [b]) = true := by
  unfold produceBlock? at h
  by_cases hMe : producerForSlot n s = me
  · rw [if_pos hMe] at h
    cases hTip : c.getLast? with
    | none => simp [hTip] at h
    | some tip =>
      simp only [hTip] at h
      by_cases hV : validChain n (c ++ [nextBlock s newId ch ki tip]) = true
      · rw [if_pos hV] at h; cases h; exact ⟨tip, hMe, by simp [hTip], rfl, hV⟩
      · simp [hV] at h
  · simp [hMe] at h

private lemma produced_valid_check_filterH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n)
    {M : Nat} (hMH : M ≤ H) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s)
    {p : r.Owner} {k : Nat} (hk1 : k + 1 ≤ H) (hkM : k ≤ M) {b : Block}
    (hProd : r.produced p (k + 1) = some b) :
    validChain n (r.preChain p (k + 1) ++ [b]) = true ∧
    spec.chainCheck (r.preChain p (k + 1) ++ [b]) = true ∧
    spec.blockFilter b ∧
    b.slot = k + 1 := by
  have hInv := preChain_runInvH r hn hMH hRecSub p hk1 hkM
  unfold TimedRunCoreH.produced at hProd
  split_ifs at hProd with hCond
  obtain ⟨tip, _hMe, hTip, hBeq, hV⟩ := produceBlock_unfold_someH hProd
  have hTipLt : tip.slot < k + 1 := by
    have hLe := hInv.2.2.2.2.1; simp [tipSlotD, hTip] at hLe; omega
  have hPreFilt : ∀ B ∈ r.preChain p (k + 1), spec.blockFilter B := by
    intro B hB
    rcases hInv.2.2.2.1 B hB with hG | hAF
    · rw [hG]; exact (r.hMode.genesis_ok r.gid).2
    · exact hAF.2
  have hExt := r.hMode.extend_ok (r.preChain p (k + 1)) tip (k + 1)
    (r.newId p (k + 1)) (r.ch p (k + 1)) (r.kiOwn p)
    hInv.1 hInv.2.1 hPreFilt hTip hTipLt
  rw [← hBeq] at hExt
  refine ⟨hV, hExt.1, hExt.2, ?_⟩
  rw [hBeq]; rfl

private lemma timedRunH_honest_delivery {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n)
    {M : Nat} (hMH : M ≤ H) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ record s)
    {s : Nat} {p : r.Owner} {b : Block} {newId ch ki : Nat}
    (hs : 1 ≤ s) (hsH : s ≤ H) (hsM : s - 1 ≤ M) (hGood : ¬ r.bad s)
    (hHonOf : r.honestOf s (producerForSlot n s) = some p)
    (hProdB : produceBlock? n (producerForSlot n s) s newId ch ki (r.preChain p s) = some b)
    (v : r.Owner) (hv : r.inNet v s) :
    (r.postChain v s).length > (r.preChain p s ++ [b]).length ∨
    ((r.postChain v s).length = (r.preChain p s ++ [b]).length ∧
     s ≤ tipSlotD (r.postChain v s)) := by
  cases s with
  | zero => omega
  | succ k =>
    have hk1H : k + 1 ≤ H := hsH
    have hkM : k ≤ M := by simpa using hsM
    have hOwner := (honestOf_some_ownerOfH r.toTimedRunCoreH hHonOf).1
    have hNotOff : ¬ r.offline (k + 1) := fun h => hGood (Or.inr (Or.inr (Or.inl h)))
    have hNotOut : ¬ r.outOfT (k + 1) := fun h => hGood (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨b', hProdB', _hSlotEq, hLenEq⟩ :=
      produceBlock_indep
        (newId2 := r.newId p (k + 1))
        (ch2 := r.ch p (k + 1))
        (ki2 := spec.chooseKi (r.kiOwn p) (k + 1) (r.preChain p (k + 1)))
        hProdB
    have hProduced : r.produced p (k + 1) = some b' := by
      simp [TimedRunCoreH.produced, hNotOff, hOwner, hProdB']
    have hMemPost : r.preChain p (k + 1) ++ [b'] ∈ r.recvPost v (k + 1) :=
      timing_implies_deliveryH r hs hk1H hNotOut hProduced v hv
    have hPreInv := preChain_runInvH r hn hMH hRecSub p hk1H (by omega)
    obtain ⟨hCandV, hCandChk, hB'Filt, hB'Slot⟩ :=
      produced_valid_check_filterH r hn hMH hRecSub hk1H (by omega) hProduced
    have hCandHead : (r.preChain p (k + 1) ++ [b']).head? = some r.G := by
      have hNeNil : r.preChain p (k + 1) ≠ [] := by
        intro hNil; have hH := hPreInv.2.2.1; simp [hNil] at hH
      rw [List.head?_append_of_ne_nil _ hNeNil]
      exact hPreInv.2.2.1
    have hCandAdm : ∀ B ∈ r.preChain p (k + 1) ++ [b'],
        B = r.G ∨ (r.Adm B ∧ spec.blockFilter B) := by
      intro B hB
      rcases List.mem_append.mp hB with hInPre | hInSing
      · exact hPreInv.2.2.2.1 B hInPre
      · simp only [List.mem_singleton] at hInSing
        rw [hInSing]
        exact Or.inr ⟨r.hHonAdm p (k + 1) b' hs hk1H hProduced, hB'Filt⟩
    have hCandTip : tipSlotD (r.preChain p (k + 1) ++ [b']) = k + 1 := by
      simp [tipSlotD, hB'Slot]
    have hFold := foldl_sel_ge_mem n Δ (k + 1) spec r.G r.Adm
      (r.recvPost v (k + 1)) (r.preChain v (k + 1)) (r.preChain p (k + 1) ++ [b'])
      hMemPost hCandV hCandChk hCandHead hCandAdm
      (by omega) (by omega) (fun _ hN => by omega)
    rw [← r.toTimedRunCoreH.postChain_succ v k, hLenEq, hCandTip] at hFold
    exact hFold

end HelpersH

/-- Bridge `TimedSyncRunH n spec Δ H` into `DynSyncExecutionH n r.bad (H - 1)` when `1 ≤ H`. -/
noncomputable def TimedSyncRunH.toDynSyncExecutionH_pred
    {n Δ H : Nat} {spec : ModeSpec n} (r : TimedSyncRunH n spec Δ H)
    (hH : 1 ≤ H) (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H)) :
    DynSyncExecutionH n r.bad (H - 1) := by
  let M := H - 1
  have hMLt : M < H := by omega
  have hMH : M ≤ H := by omega
  let recFn : SlotRecord := fun s => (recordSetUpTo_finite r.toTimedRunCoreH M s).toFinset
  have hRecSub : ∀ s B, B ∈ r.recordSetUpTo M s → B ∈ recFn s :=
    fun s B h => (Set.Finite.mem_toFinset _).mpr h
  have hRecToSet : ∀ s B, B ∈ recFn s → B ∈ r.recordSetUpTo M s :=
    fun s B h => (Set.Finite.mem_toFinset _).mp h
  refine
    { Node := r.Owner
      nodeNonempty := r.honestNonempty
      inNet := r.inNet
      honestOf := r.honestOf
      honest_mapped := by
        intro s hs hsM hGood
        obtain ⟨p, hp, hIn, hLast⟩ := r.honest_mapped s hs (le_trans hsM hMH) hGood
        refine ⟨p, ?_, hIn, hLast⟩
        simp [TimedRunCoreH.honestOf, hp, hIn]
      honestOf_inNet_last := by
        intro s p hs hsM hGood hHonOf
        obtain ⟨hOwn, hIn⟩ := honestOf_some_ownerOfH r.toTimedRunCoreH hHonOf
        obtain ⟨p0, hp0, _, hLast⟩ := r.honest_mapped s hs (le_trans hsM hMH) hGood
        rw [hOwn] at hp0
        cases hp0
        exact ⟨hIn, hLast⟩
      genesisId := r.gid
      preChain := r.preChain
      postChain := r.postChain
      record := recFn
      init_post := by
        intro v
        have hInv := postChain_runInvH r hn hMH hRecSub v 0 (Nat.zero_le M)
        refine ⟨hInv.1, hInv.2.2.2.2.1, ?_, hInv.2.2.2.2.2⟩
        simp [TimedRunCoreH.postChain]
      genesis_rec := hRecSub 0 r.G (Or.inr (by simp))
      head_genesis := fun v t ht =>
        ⟨(postChain_runInvH r hn hMH hRecSub v t ht).2.2.1,
         fun ht1 => (preChain_runInvH r hn hMH hRecSub v (le_trans ht1 hMH) ht).2.2.1⟩
      post_valid := fun v t ht =>
        let h := postChain_runInvH r hn hMH hRecSub v t ht
        ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      pre_step := by
        intro v t ht1
        have h := preChain_runInvH r hn hMH hRecSub v (le_trans ht1 hMH) (by omega)
        have hMono := foldl_sel_mono n Δ t spec r.G r.Adm (r.recvPre v (t + 1)) (r.postChain v t)
        exact ⟨h.1, Nat.le_succ_of_le h.2.2.2.2.1, h.2.2.2.2.2, hMono⟩
      pre_to_post := by
        intro v s hs hsM
        cases s with
        | zero => omega
        | succ k =>
          rw [r.toTimedRunCoreH.postChain_succ v k]
          exact foldl_sel_mono n Δ (k + 1) spec r.G r.Adm (r.recvPost v (k + 1)) (r.preChain v (k + 1))
      honest_delivery := fun s p b newId ch ki hs hsM hGood hHonOf hProdB v hv =>
        timedRunH_honest_delivery r hn hMH hRecSub hs (le_trans hsM hMH) (by omega) hGood hHonOf hProdB v hv
      honest_height_invariant := by
        intro s hsM hGood B hBrec v hv
        have hB := hRecToSet s B hBrec
        cases s with
        | zero =>
          rw [recordSetUpTo_zero_eq_G r.toTimedRunCoreH M hB]
          simp [TimedRunCoreH.G, genesisBlock, TimedRunCoreH.postChain]
        | succ k =>
          have hv' : r.inNet v (k + 1) := hv (Nat.succ_pos k)
          obtain ⟨p, hProd⟩ := recordSetUpTo_honest_produced r hn hΔ hBudget hMLt (Nat.succ_pos k) hGood hB
          obtain ⟨p', hp', hIn', _⟩ := r.honest_mapped (k + 1) (Nat.succ_pos k) (le_trans hsM hMH) hGood
          obtain ⟨_, _, _, hOwnerP⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
          rw [hOwnerP] at hp'; cases hp'
          have hHonOf : r.honestOf (k + 1) (producerForSlot n (k + 1)) = some p := by
            simp [TimedRunCoreH.honestOf, hOwnerP, hIn']
          have hProdUnf := hProd
          unfold TimedRunCoreH.produced at hProdUnf
          split_ifs at hProdUnf with hCond
          obtain ⟨_tip, _hMe, _hTip, _hBeq, hExtV⟩ := produceBlock_unfold_someH hProdUnf
          have hExtSem : ValidChain n (r.preChain p (k + 1) ++ [B]) := validChain_sound hExtV
          have hBAt : blockAt? (r.preChain p (k + 1) ++ [B])
              ((r.preChain p (k + 1) ++ [B]).length - 1) = some B :=
            blockAt_getLast List.getLast?_concat
          have hBHt : B.height + 1 = (r.preChain p (k + 1) ++ [B]).length := by
            have hSeq := hExtSem.1 hBAt
            simp only [List.length_append, List.length_singleton] at hSeq ⊢
            omega
          have hDel := timedRunH_honest_delivery r hn hMH hRecSub (Nat.succ_pos k) (le_trans hsM hMH)
            (by omega) hGood hHonOf hProdUnf v hv'
          rw [hBHt]
          rcases hDel with hGt | ⟨hEq, _⟩
          · exact Nat.le_of_lt hGt
          · exact Nat.le_of_eq hEq.symm
      honestSlotsUnique := by
        intro s hsM hGood B B' hBrec hB'rec
        have hB := hRecToSet s B hBrec
        have hB' := hRecToSet s B' hB'rec
        cases s with
        | zero =>
          rw [recordSetUpTo_zero_eq_G r.toTimedRunCoreH M hB,
              recordSetUpTo_zero_eq_G r.toTimedRunCoreH M hB']
        | succ k =>
          obtain ⟨p, hP⟩ := recordSetUpTo_honest_produced r hn hΔ hBudget hMLt (Nat.succ_pos k) hGood hB
          obtain ⟨p', hP'⟩ := recordSetUpTo_honest_produced r hn hΔ hBudget hMLt (Nat.succ_pos k) hGood hB'
          obtain ⟨_, _, _, hOp⟩ := produced_slot_eqH r.toTimedRunCoreH hP
          obtain ⟨_, _, _, hOp'⟩ := produced_slot_eqH r.toTimedRunCoreH hP'
          rw [hOp] at hOp'; cases hOp'
          rw [hP] at hP'; cases hP'; rfl
      idInjective := by
        intro s t _ _ B B' hBrec hB'rec hId
        have ⟨hS, hA⟩ := recordSetUpTo_signed_adm r.toTimedRunCoreH hMH (hRecToSet s B hBrec)
        have ⟨hS', hA'⟩ := recordSetUpTo_signed_adm r.toTimedRunCoreH hMH (hRecToSet t B' hB'rec)
        exact r.hIdInj hS hS' hA hA' hId
      pre_honest_strict := fun v t ht1 _ =>
        (preChain_runInvH r hn hMH hRecSub v (le_trans ht1 hMH) (by omega)).2.2.2.2.1
      honest_record_from_pre := by
        intro s p B hs hsM hGood hHonOf hBrec
        have hB := hRecToSet s B hBrec
        obtain ⟨p', hProd⟩ := recordSetUpTo_honest_produced r hn hΔ hBudget hMLt hs hGood hB
        have hOwnerV := (honestOf_some_ownerOfH r.toTimedRunCoreH hHonOf).1
        obtain ⟨_, _, _, hOwnerP'⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
        rw [hOwnerV] at hOwnerP'; cases hOwnerP'
        unfold TimedRunCoreH.produced at hProd
        split_ifs at hProd with hCond
        exact ⟨r.newId p s, r.ch p s, spec.chooseKi (r.kiOwn p) s (r.preChain p s), hProd⟩ }

/-- Global synchronous liveness over a finite-horizon `TimedSyncRunH` (`t ≤ H`). -/
theorem liveness_global_timedH
    {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H)) :
    ∀ t ≤ H,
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
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  intro t ht
  cases H with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    refine ⟨fun h1 _ => by omega, fun v => ?_⟩
    refine ⟨validChain_genesis (by omega), (r.hMode.genesis_ok r.gid).1, fun _ => ?_⟩
    simp [TimedRunCoreH.postChain, honestSlotsIn]
  | succ H' =>
    let execPred := r.toDynSyncExecutionH_pred (Nat.succ_pos H') hn hΔ hBudget
    let recFnH : SlotRecord := fun s => (recordSetUpTo_finite r.toTimedRunCoreH (H' + 1) s).toFinset
    have hRecSubH : ∀ s B, B ∈ r.recordSetUpTo (H' + 1) s → B ∈ recFnH s :=
      fun s B h => (Set.Finite.mem_toFinset _).mpr h
    have hBudgetPred : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H') := by
      intro u
      have hSub : badSlotsIn (badUpTo r.bad H') u n ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) u n := by
        intro s hs
        simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
        exact ⟨hs.1, le_trans hs.2.1 (Nat.le_succ H'), hs.2.2⟩
      exact le_trans (Finset.card_le_card hSub) (hBudget u)
    by_cases htPred : t ≤ H'
    · have hSync := liveness_global_dynH hn execPred hBudgetPred t htPred
      refine ⟨?_, ?_⟩
      · intro ht1 hGood
        obtain ⟨p, b0, newId0, ch0, ki0, hHonOf, hProd0⟩ := hSync.1 ht1 hGood
        obtain ⟨hOwner, hInT⟩ := honestOf_some_ownerOfH r.toTimedRunCoreH hHonOf
        have hNotOff : ¬ r.offline t := fun h => hGood (Or.inr (Or.inr (Or.inl h)))
        obtain ⟨b, hProdB, _, _⟩ :=
          produceBlock_indep
            (newId2 := r.newId p t)
            (ch2 := r.ch p t)
            (ki2 := spec.chooseKi (r.kiOwn p) t (r.preChain p t))
            hProd0
        have hProduced : r.produced p t = some b := by
          unfold TimedRunCoreH.produced
          rw [if_pos ⟨ht1, hNotOff, hOwner⟩]
          exact hProdB
        cases t with
        | zero => omega
        | succ k =>
          obtain ⟨hV, hChk, _, _⟩ := produced_valid_check_filterH r hn le_rfl hRecSubH ht (by omega) hProduced
          exact ⟨p, b, hOwner, hInT, hProduced, hV, hChk⟩
      · intro v
        obtain ⟨hV, hLen⟩ := hSync.2 v
        have hChk := (postChain_runInvH r hn le_rfl hRecSubH v t ht).2.1
        exact ⟨hV, hChk, hLen⟩
    · have htEq : t = H' + 1 := by omega
      subst htEq
      have hPrevSync := liveness_global_dynH hn execPred hBudgetPred H' le_rfl
      have hProdH : 1 ≤ H' + 1 → ¬ r.bad (H' + 1) →
          ∃ (p : r.Owner) (b : Block),
            r.ownerOf (producerForSlot n (H' + 1)) = some p ∧ r.inNet p (H' + 1) ∧
            r.produced p (H' + 1) = some b ∧
            validChain n (r.preChain p (H' + 1) ++ [b]) = true ∧
            spec.chainCheck (r.preChain p (H' + 1) ++ [b]) = true := by
        intro _ hGood
        obtain ⟨p, hOwn, hIn, hLast⟩ := r.honest_mapped (H' + 1) (Nat.succ_pos H') le_rfl hGood
        have hPreAll : ∀ w : execPred.Node,
            validChain n (r.preChain w (H' + 1)) = true ∧
            tipSlotD (r.preChain w (H' + 1)) ≤ H' ∧
            (r.preChain w (H' + 1)).head? = some (genesisBlock execPred.genesisId) ∧
            ChainInRecord execPred.record (r.preChain w (H' + 1)) ∧
            ((execPred.postChain w H').length < (r.preChain w (H' + 1)).length ∨
             ((r.preChain w (H' + 1)).length = (execPred.postChain w H').length ∧
              tipSlotD (execPred.postChain w H') ≤ tipSlotD (r.preChain w (H' + 1)))) := by
          intro w
          have hSubPred : ∀ s B, B ∈ r.recordSetUpTo H' s → B ∈ execPred.record s := by
            intro s B hB
            simpa [execPred, TimedSyncRunH.toDynSyncExecutionH_pred] using hB
          have hInv := preChain_runInvH r hn (Nat.le_succ H') hSubPred w le_rfl le_rfl
          have hMono := foldl_sel_mono n Δ H' spec r.G r.Adm (r.recvPre w (H' + 1)) (r.postChain w H')
          exact ⟨hInv.1, hInv.2.2.2.2.1, hInv.2.2.1, hInv.2.2.2.2.2, hMono⟩
        have hpLast : 1 ≤ lastHonest r.bad H' → execPred.inNet p (lastHonest r.bad H') := hLast
        obtain ⟨b0, hProd0, _, _⟩ := dyn_liveness_produce_block_stepH hn execPred hBudgetPred
          (fun w => r.preChain w (H' + 1)) hPreAll p hpLast
          (r.newId p (H' + 1)) (r.ch p (H' + 1)) (spec.chooseKi (r.kiOwn p) (H' + 1) (r.preChain p (H' + 1)))
        have hNotOff : ¬ r.offline (H' + 1) := fun h => hGood (Or.inr (Or.inr (Or.inl h)))
        have hProduced : r.produced p (H' + 1) = some b0 := by
          unfold TimedRunCoreH.produced
          rw [if_pos ⟨Nat.succ_pos H', hNotOff, hOwn⟩]
          exact hProd0
        obtain ⟨hV, hChk, _, _⟩ :=
          produced_valid_check_filterH r hn le_rfl hRecSubH le_rfl (by omega) hProduced
        exact ⟨p, b0, hOwn, hIn, hProduced, hV, hChk⟩
      refine ⟨hProdH, fun v => ?_⟩
      classical
      have hPostInv := postChain_runInvH r hn le_rfl hRecSubH v (H' + 1) le_rfl
      refine ⟨hPostInv.1, hPostInv.2.1, fun hv => ?_⟩
      by_cases hBadH : r.bad (H' + 1)
      · have hLH : lastHonest r.bad (H' + 1) = lastHonest r.bad H' := by
          simp [lastHonest, hBadH]
        have hHS : honestSlotsIn r.bad 1 (H' + 1) = honestSlotsIn r.bad 1 H' := by
          unfold honestSlotsIn
          congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hs1, hs2⟩, hNs⟩
            have hNe : s ≠ H' + 1 := fun h => hNs (h ▸ hBadH)
            exact ⟨⟨hs1, by omega⟩, hNs⟩
          · rintro ⟨⟨hs1, hs2⟩, hNs⟩
            exact ⟨⟨hs1, by omega⟩, hNs⟩
        rw [hLH] at hv
        rw [hHS]
        have hLenH : (r.postChain v H').length ≥ 1 + honestSlotsIn r.bad 1 H' := (hPrevSync.2 v).2 hv
        have hPreGe : (r.postChain v H').length ≤ (r.preChain v (H' + 1)).length := by
          change (r.postChain v H').length ≤
            ((r.recvPre v (H' + 1)).foldl (sel n Δ H' spec r.G r.Adm) (r.postChain v H')).length
          exact foldl_sel_length_leH n Δ H' spec r.G r.Adm (r.recvPre v (H' + 1)) (r.postChain v H')
        have hPostGe := foldl_sel_length_leH n Δ (H' + 1) spec r.G r.Adm (r.recvPost v (H' + 1)) (r.preChain v (H' + 1))
        rw [← r.toTimedRunCoreH.postChain_succ v H'] at hPostGe
        omega
      · have hLH : lastHonest r.bad (H' + 1) = H' + 1 := by
          simp [lastHonest, hBadH]
        have hvIn : r.inNet v (H' + 1) := by
          rw [hLH] at hv
          exact hv (Nat.succ_pos H')
        have hHS : honestSlotsIn r.bad 1 (H' + 1) = honestSlotsIn r.bad 1 H' + 1 := by
          unfold honestSlotsIn
          have hSub : (Finset.Ico 1 (1 + (H' + 1))).filter (fun s => ¬ r.bad s) =
              insert (H' + 1) ((Finset.Ico 1 (1 + H')).filter (fun s => ¬ r.bad s)) := by
            ext s
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨hs1, hs2⟩, hNs⟩
              rcases Nat.eq_or_lt_of_le (show s ≤ H' + 1 by omega) with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨hs1, by omega⟩, hNs⟩
            · rintro (rfl | ⟨⟨hs1, hs2⟩, hNs⟩)
              · exact ⟨⟨Nat.succ_pos H', by omega⟩, hBadH⟩
              · exact ⟨⟨hs1, by omega⟩, hNs⟩
          have hNotMem : H' + 1 ∉ (Finset.Ico 1 (1 + H')).filter (fun s => ¬ r.bad s) := by
            simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hSub, Finset.card_insert_of_notMem hNotMem]
        obtain ⟨p, b, hOwn, hIn, hProduced, _, _⟩ := hProdH (Nat.succ_pos H') hBadH
        obtain ⟨p', hOwn', _, hLastP'⟩ := r.honest_mapped (H' + 1) (Nat.succ_pos H') le_rfl hBadH
        rw [hOwn] at hOwn'; cases hOwn'
        have hLenP : (r.postChain p H').length ≥ 1 + honestSlotsIn r.bad 1 H' := (hPrevSync.2 p).2 hLastP'
        have hPreGe : (r.postChain p H').length ≤ (r.preChain p (H' + 1)).length := by
          change (r.postChain p H').length ≤
            ((r.recvPre p (H' + 1)).foldl (sel n Δ H' spec r.G r.Adm) (r.postChain p H')).length
          exact foldl_sel_length_leH n Δ H' spec r.G r.Adm (r.recvPre p (H' + 1)) (r.postChain p H')
        have hHonOf : r.honestOf (H' + 1) (producerForSlot n (H' + 1)) = some p := by
          simp [TimedRunCoreH.honestOf, hOwn, hIn]
        have hProdUnf := hProduced
        unfold TimedRunCoreH.produced at hProdUnf
        have hNotOff : ¬ r.offline (H' + 1) := fun h => hBadH (Or.inr (Or.inr (Or.inl h)))
        rw [if_pos ⟨Nat.succ_pos H', hNotOff, hOwn⟩] at hProdUnf
        have hDel := timedRunH_honest_delivery r hn le_rfl hRecSubH (Nat.succ_pos H') le_rfl
          (by simp) hBadH hHonOf hProdUnf v hvIn
        rw [hHS]
        simp only [Nat.succ_eq_add_one, List.length_append, List.length_singleton] at hDel
        rcases hDel with hGt | ⟨hEq, _⟩ <;> omega

section FinalityHelpersH

private lemma strictSlots_slot_inj {c : Chain} (hS : StrictSlots c)
    {A B : Block} (hA : A ∈ c) (hB : B ∈ c) (hEq : A.slot = B.slot) : A = B := by
  obtain ⟨i, hi⟩ := exists_blockAt_of_mem hA
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hB
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := strictSlots_lt hS hi hj hlt; omega
  · rw [hi] at hj; cases hj; rfl
  · have := strictSlots_lt hS hj hi hgt; omega

private lemma strictSlots_nodup : ∀ {c : Chain}, StrictSlots c → c.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hS => by
    have hPair := List.pairwise_cons.mp hS
    have haNot : a ∉ xs := fun hMem => by
      have := hPair.1 a hMem; omega
    exact List.nodup_cons.mpr ⟨haNot, strictSlots_nodup hPair.2⟩

private lemma mod_add_le {n a b : Nat} (hlt : a < b) (hmod : a % n = b % n) : a + n ≤ b := by
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.div_add_mod b n
  have hq : a / n < b / n := by
    by_contra hqle
    have hle : b / n ≤ a / n := Nat.le_of_not_lt hqle
    have := Nat.mul_le_mul_left n hle
    omega
  have hmul : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hq
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private lemma slot_gap_of_pos_gap {c : Chain} (hS : StrictSlots c) :
    ∀ (d p : Nat) {A B : Block},
      blockAt? c p = some A → blockAt? c (p + d) = some B →
      A.slot + d ≤ B.slot
  | 0, _, _, _, hA, hB => by
    simp only [Nat.add_zero] at hB
    rw [hA] at hB; cases hB; exact le_rfl
  | d + 1, p, A, B, hA, hB => by
    have hBlt : p + d + 1 < c.length := by
      unfold blockAt? at hB
      exact (List.getElem?_eq_some_iff.mp hB).1
    obtain ⟨Z, hZ⟩ : ∃ Z, blockAt? c (p + d) = some Z := by
      cases hopt : blockAt? c (p + d) with
      | none =>
        unfold blockAt? at hopt
        have := List.getElem?_eq_none_iff.mp hopt
        omega
      | some Z => exact ⟨Z, rfl⟩
    have h1 := slot_gap_of_pos_gap hS d p hA hZ
    have h2 := strictSlots_lt hS hZ hB (by omega)
    omega

private lemma chainSlotsIn_card_filter_eq {c : Chain} (hS : StrictSlots c)
    (u len : Nat) :
    (chainSlotsIn c u len).card =
      (c.toFinset.filter (fun B => u ≤ B.slot ∧ B.slot < u + len)).card := by
  classical
  have hImg : chainSlotsIn c u len =
      (c.toFinset.filter (fun B => u ≤ B.slot ∧ B.slot < u + len)).image Block.slot := by
    ext s
    rw [mem_chainSlotsIn, Finset.mem_image]
    constructor
    · rintro ⟨B, hBc, ⟨hLo, hHi⟩, hBs⟩
      exact ⟨B, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hBc, hLo, hHi⟩, hBs⟩
    · rintro ⟨B, hBf, hBs⟩
      rcases Finset.mem_filter.mp hBf with ⟨hBc, hLo, hHi⟩
      exact ⟨B, List.mem_toFinset.mp hBc, ⟨hLo, hHi⟩, hBs⟩
  rw [hImg, Finset.card_image_of_injOn]
  intro A hA B hB hEq
  exact strictSlots_slot_inj hS
    (List.mem_toFinset.mp (Finset.mem_filter.mp hA).1)
    (List.mem_toFinset.mp (Finset.mem_filter.mp hB).1) hEq

private lemma cmax_le_predH {n : Nat} : cmax n ≤ n - 1 := by
  unfold cmax livenessBudget maxByzantine quorum
  split <;> omega

private lemma liveness_arith_bounds {n : Nat} (hn : 4 ≤ n) :
    livenessBudget n < 2 * quorum n - n ∧
    livenessBudget n < quorum n - 1 ∧
    2 * livenessBudget n < quorum n ∧
    3 * livenessBudget n < quorum n + 1 := by
  unfold livenessBudget maxByzantine quorum
  omega

private lemma no_forward_dated_H {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) (hn : 4 ≤ n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H))
    {now : Nat} (hnow : now ≤ H) {c : Chain} (hAcc : r.Accepted now c) :
    ∀ X ∈ c, X ≠ r.G → sigSlot r.log r.G X ≤ H → X.slot < sigSlot r.log r.G X + n := by
  classical
  let badS := c.filter (fun X => decide (X ≠ r.G ∧ sigSlot r.log r.G X ≤ H ∧ sigSlot r.log r.G X + n ≤ X.slot))
  intro X hX hNeG hSigLe
  by_contra hGe
  have hFwd : sigSlot r.log r.G X + n ≤ X.slot := by omega
  have hNeEmpty : badS ≠ [] := by
    intro hNil
    have hMem : X ∈ badS := by
      simp [badS, hX, hNeG, hSigLe, hFwd]
    simp [hNil] at hMem
  let S : Finset Block := badS.toFinset
  have hSne : S.Nonempty := by
    cases h : badS with
    | nil => exact absurd h hNeEmpty
    | cons a _ => exact ⟨a, List.mem_toFinset.mpr (by rw [h]; exact List.mem_cons_self ..)⟩
  obtain ⟨Z, hZS, hZmin⟩ := S.exists_min_image Block.slot hSne
  have hZmemList : Z ∈ badS := List.mem_toFinset.mp hZS
  simp only [badS, List.mem_filter, decide_eq_true_eq] at hZmemList
  rcases hZmemList with ⟨hZc, hZneG, hZsigLe, hZfwd⟩
  set r0 := sigSlot r.log r.G Z with hr0Def
  have hValidSem : ValidChain n c := validChain_sound hAcc.1
  have hHead0 : blockAt? c 0 = some r.G := blockAt_zero_of_headH hAcc.2.2.1
  have hNeNil : c ≠ [] := fun h => by have hh := hAcc.2.2.1; simp [h] at hh
  cases hTip : c.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hTip) hNeNil
  | some tip =>
    have hZleTip : Z.slot ≤ tip.slot := slot_le_of_getLastH hValidSem.2.1 hTip hZc
    have hTipLeH : tip.slot ≤ H := by
      have := le_trans hAcc.2.2.2.2.1 hnow; simp [tipSlotD, hTip] at this; exact this
    have hZleH : Z.slot ≤ H := le_trans hZleTip hTipLeH
    have hTipAt := blockAt_getLast hTip
    have hMat := hValidSem.2.2.2 hTipAt (Z.slot + 1 - n) (by omega)
    rw [← chainSlotsIn_card hValidSem.2.1] at hMat
    rw [chainSlotsIn_card_filter_eq hValidSem.2.1] at hMat
    have hW_class : ∀ W ∈ c, Z.slot + 1 - n ≤ W.slot → W.slot < Z.slot →
        r.advBad W.slot ∨ (Z.slot = r0 + n ∧ W.slot = r0 + 1) := by
      intro W hWc hWlo hWhi
      have hWneG : W ≠ r.G := by
        intro hEq; rw [hEq] at hWlo; simp [TimedRunCoreH.G, genesisBlock] at hWlo; omega
      have hWord : sigSlot r.log r.G W ≤ r0 := accepted_hOrdH r hAcc hnow hWc hZc (by omega)
      rcases accepted_hClassH r hAcc hnow W hWc hWneG with hHon | ⟨hRent, hMod⟩ | hAdv
      · have : W.slot ≤ r0 + 1 := by omega
        have : Z.slot ≤ r0 + n := by omega
        exact Or.inr ⟨by omega, by omega⟩
      · have hSigWLeH : sigSlot r.log r.G W ≤ H := le_trans hWord hZsigLe
        have hWnotFwd : W.slot < sigSlot r.log r.G W + n := by
          by_contra hLe
          have hWmemS : W ∈ S := List.mem_toFinset.mpr (by
            simp [badS, hWc, hWneG, hSigWLeH, show sigSlot r.log r.G W + n ≤ W.slot by omega])
          have := hZmin W hWmemS
          omega
        have hWltSig : sigSlot r.log r.G W < W.slot := by omega
        have hGap : sigSlot r.log r.G W + n ≤ W.slot := mod_add_le hWltSig hMod
        omega
      · exact Or.inl hAdv
    rcases liveness_arith_bounds hn with ⟨hAr1, hAr2, hAr3, hAr4⟩
    have hZclass := accepted_hClassH r hAcc hnow Z hZc hZneG
    have hStrict := hValidSem.2.1
    have hInj : Set.InjOn Block.slot (c.toFinset : Set Block) := fun A hA B hB hEq =>
      strictSlots_slot_inj hStrict (List.mem_toFinset.mp hA) (List.mem_toFinset.mp hB) hEq
    by_cases hZgt : r0 + n < Z.slot
    · let A := c.toFinset.filter (fun W => Z.slot + 1 - n ≤ W.slot ∧ W.slot < Z.slot)
      have hSubMat : c.toFinset.filter (fun B => Z.slot + 1 - n ≤ B.slot ∧ B.slot < Z.slot + 1 - n + n) ⊆
          insert Z A := by
        intro W hW
        simp only [Finset.mem_filter, Finset.mem_insert, A] at hW ⊢
        rcases Nat.eq_or_lt_of_le (show W.slot ≤ Z.slot by omega) with hEq | hLt
        · left; exact strictSlots_slot_inj hStrict (List.mem_toFinset.mp hW.1) hZc hEq
        · right; exact ⟨hW.1, hW.2.1, hLt⟩
      have hAcard : quorum n - 1 ≤ A.card := by
        have := Finset.card_le_card hSubMat
        have := Finset.card_insert_le Z A
        omega
      have hAimg : A.image Block.slot ⊆ badSlotsIn (badUpTo r.bad H) (Z.slot + 1 - n) n := by
        intro s hs
        rw [Finset.mem_image] at hs
        rcases hs with ⟨W, hW, rfl⟩
        simp only [A, Finset.mem_filter] at hW
        rcases hW_class W (List.mem_toFinset.mp hW.1) hW.2.1 hW.2.2 with hAdv | ⟨hEq, _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hW.2.1, by omega⟩,
            ⟨by omega, Or.inr (Or.inl hAdv)⟩⟩
        · omega
      have hImgCard : (A.image Block.slot).card = A.card :=
        Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
      have := Finset.card_le_card hAimg
      have := hBudget (Z.slot + 1 - n)
      omega
    · have hZeq : Z.slot = r0 + n := by omega
      have hMat' : quorum n ≤ (c.toFinset.filter (fun W => r0 + 1 ≤ W.slot ∧ W.slot ≤ r0 + n)).card := by
        convert hMat using 2
        ext W
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ => by omega
      rcases hZclass with hHon | ⟨hRent, _⟩ | hAdv
      · omega
      · let A := c.toFinset.filter (fun W => r0 + 1 < W.slot ∧ W.slot < r0 + n)
        have hSubMat : c.toFinset.filter (fun W => r0 + 1 ≤ W.slot ∧ W.slot ≤ r0 + n) ⊆
            insert Z (A ∪ (c.toFinset.filter (fun W => W.slot = r0 + 1))) := by
          intro W hW
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, A] at hW ⊢
          rcases Nat.eq_or_lt_of_le hW.2.2 with hEqZ | hLtZ
          · left; exact strictSlots_slot_inj hStrict (List.mem_toFinset.mp hW.1) hZc (by omega)
          · rcases Nat.eq_or_lt_of_le hW.2.1 with hEq1 | hLt1
            · right; right; exact ⟨hW.1, hEq1.symm⟩
            · right; left; exact ⟨hW.1, hLt1, hLtZ⟩
        have hSing : (c.toFinset.filter (fun W => W.slot = r0 + 1)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro A' hA' B' hB'
          simp only [Finset.mem_filter] at hA' hB'
          exact hInj hA'.1 hB'.1 (hA'.2.trans hB'.2.symm)
        have hAcard : quorum n - 2 ≤ A.card := by
          have := Finset.card_le_card hSubMat
          have := Finset.card_insert_le Z (A ∪ (c.toFinset.filter (fun W => W.slot = r0 + 1)))
          have := Finset.card_union_le A (c.toFinset.filter (fun W => W.slot = r0 + 1))
          omega
        have hAimg : A.image Block.slot ⊆ (badSlotsIn (badUpTo r.bad H) r0 n).erase r0 := by
          intro s hs
          rw [Finset.mem_image] at hs
          rcases hs with ⟨W, hW, rfl⟩
          simp only [A, Finset.mem_filter] at hW
          rcases hW_class W (List.mem_toFinset.mp hW.1) (by omega) (by omega) with hAdvW | ⟨_, hEqW⟩
          · exact Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                ⟨by omega, Or.inr (Or.inl hAdvW)⟩⟩⟩
          · omega
        have hr0Mem : r0 ∈ badSlotsIn (badUpTo r.bad H) r0 n :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ⟨hZsigLe, Or.inl hRent⟩⟩
        have hCardErase : ((badSlotsIn (badUpTo r.bad H) r0 n).erase r0).card + 1 =
            (badSlotsIn (badUpTo r.bad H) r0 n).card :=
          Finset.card_erase_add_one hr0Mem
        have hImgCard : (A.image Block.slot).card = A.card :=
          Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
        have := Finset.card_le_card hAimg
        have := hBudget r0
        omega
      · let A := c.toFinset.filter (fun W => r0 + 1 < W.slot ∧ W.slot ≤ r0 + n)
        have hSubMat : c.toFinset.filter (fun W => r0 + 1 ≤ W.slot ∧ W.slot ≤ r0 + n) ⊆
            A ∪ (c.toFinset.filter (fun W => W.slot = r0 + 1)) := by
          intro W hW
          simp only [Finset.mem_filter, Finset.mem_union, A] at hW ⊢
          rcases Nat.eq_or_lt_of_le hW.2.1 with hEq1 | hLt1
          · right; exact ⟨hW.1, hEq1.symm⟩
          · left; exact ⟨hW.1, hLt1, hW.2.2⟩
        have hSing : (c.toFinset.filter (fun W => W.slot = r0 + 1)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro A' hA' B' hB'
          simp only [Finset.mem_filter] at hA' hB'
          exact hInj hA'.1 hB'.1 (hA'.2.trans hB'.2.symm)
        have hAcard : quorum n - 1 ≤ A.card := by
          have := Finset.card_le_card hSubMat
          have := Finset.card_union_le A (c.toFinset.filter (fun W => W.slot = r0 + 1))
          omega
        have hAimg : A.image Block.slot ⊆ badSlotsIn (badUpTo r.bad H) (r0 + 1) n := by
          intro s hs
          rw [Finset.mem_image] at hs
          rcases hs with ⟨W, hW, rfl⟩
          simp only [A, Finset.mem_filter] at hW
          rcases Nat.eq_or_lt_of_le hW.2.2 with hEqZ | hLtZ
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              ⟨by omega, Or.inr (Or.inl (by rw [hEqZ, ← hZeq]; exact hAdv))⟩⟩
          · rcases hW_class W (List.mem_toFinset.mp hW.1) (by omega) (by omega) with hAdvW | ⟨_, hEqW⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                ⟨by omega, Or.inr (Or.inl hAdvW)⟩⟩
            · omega
        have hImgCard : (A.image Block.slot).card = A.card :=
          Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
        have := Finset.card_le_card hAimg
        have := hBudget (r0 + 1)
        omega

end FinalityHelpersH

/-- Global synchronous finality over a finite-horizon `TimedSyncRunH` (`t ≤ t' ≤ H`). -/
theorem liveness_finalityH
    {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H))
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k := by
  classical
  cases H with
  | zero =>
    have ht'0 : t' = 0 := Nat.eq_zero_of_le_zero ht'
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero (le_trans ht ht')
    subst ht0; subst ht'0; rfl
  | succ H' =>
    let execPred := r.toDynSyncExecutionH_pred (Nat.succ_pos H') hn hΔ hBudget
    have hBudgetPred : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H') := by
      intro u
      have hSub : badSlotsIn (badUpTo r.bad H') u n ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) u n := by
        intro s hs
        simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
        exact ⟨hs.1, le_trans hs.2.1 (Nat.le_succ H'), hs.2.2⟩
      exact le_trans (Finset.card_le_card hSub) (hBudget u)
    by_cases ht'Pred : t' ≤ H'
    · exact dyn_sync_finalityH hn execPred hBudgetPred v ht ht'Pred hDeep
    · have ht'Eq : t' = H' + 1 := by omega
      subst ht'Eq
      by_cases htEq : t = H' + 1
      · subst htEq; rfl
      · have htPred : t ≤ H' := by omega
        by_contra hNe
        set c₁ := r.postChain v t
        set c₂ := r.postChain v (H' + 1)
        have hc₁len : k + n < c₁.length := hDeep
        have hc₂len : k + n < c₂.length :=
          lt_of_lt_of_le hDeep (postChain_length_monoH r.toTimedRunCoreH v ht)
        let recFnH : SlotRecord := fun s => (recordSetUpTo_finite r.toTimedRunCoreH (H' + 1) s).toFinset
        have hRecSubH : ∀ s B, B ∈ r.recordSetUpTo (H' + 1) s → B ∈ recFnH s :=
          fun s B h => (Set.Finite.mem_toFinset _).mpr h
        have hRecToSetH : ∀ s B, B ∈ recFnH s → B ∈ r.recordSetUpTo (H' + 1) s :=
          fun s B h => (Set.Finite.mem_toFinset _).mp h
        have hInv₁ := postChain_runInvH r hn le_rfl hRecSubH v t (by omega)
        have hInv₂ := postChain_runInvH r hn le_rfl hRecSubH v (H' + 1) le_rfl
        have hV₁ : ValidChain n c₁ := validChain_sound hInv₁.1
        have hV₂ : ValidChain n c₂ := validChain_sound hInv₂.1
        have hIdH : IdInjective recFnH := by
          intro s u B B' hB hB' hId
          have hSA := recordSetUpTo_signed_adm r.toTimedRunCoreH le_rfl (hRecToSetH s B hB)
          have hSB := recordSetUpTo_signed_adm r.toTimedRunCoreH le_rfl (hRecToSetH u B' hB')
          exact r.hIdInj hSA.1 hSB.1 hSA.2 hSB.2 hId
        -- `k = 0` is impossible because both chains start with `r.G`
        have hkPos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          exact hNe (by rw [blockAt_zero_of_headH hInv₁.2.2.1, blockAt_zero_of_headH hInv₂.2.2.1])
        -- Find last common height `h < k`
        let agreeSet := (Finset.range k).filter (fun j => ∃ B, blockAt? c₁ j = some B ∧ blockAt? c₂ j = some B)
        have h0Mem : 0 ∈ agreeSet := by
          simp only [agreeSet, Finset.mem_filter, Finset.mem_range]
          exact ⟨hkPos, r.G, blockAt_zero_of_headH hInv₁.2.2.1, blockAt_zero_of_headH hInv₂.2.2.1⟩
        have hAgreeNe : agreeSet.Nonempty := ⟨0, h0Mem⟩
        obtain ⟨h, hhMem, hhMax⟩ := agreeSet.exists_max_image id (⟨0, h0Mem⟩)
        have hhMem' := hhMem
        simp only [agreeSet, Finset.mem_filter, Finset.mem_range] at hhMem'
        rcases hhMem' with ⟨hhLtK, F, hF₁, hF₂⟩
        -- No block at slot > F.slot can appear in both c₁ and c₂
        have hDisjGt : ∀ ⦃B : Block⦄, B ∈ c₁ → B ∈ c₂ → F.slot < B.slot → False := by
          intro B hB₁ hB₂ hBgt
          obtain ⟨i, hi⟩ := exists_blockAt_of_mem hB₁
          obtain ⟨j, hj⟩ := exists_blockAt_of_mem hB₂
          have hij : i = j := by
            have := hV₁.1 hi
            have := hV₂.1 hj
            omega
          subst hij
          have hhLti : h < i := height_gt_of_slot_gt hV₁.2.1 hF₁ hi hBgt
          by_cases hik : i ≤ k
          · rcases Nat.eq_or_lt_of_le hik with rfl | hltK
            · exact hNe (by rw [hi, hj])
            · have hiMem : i ∈ agreeSet := by
                simp only [agreeSet, Finset.mem_filter, Finset.mem_range]
                exact ⟨hltK, B, hi, hj⟩
              have := hhMax i hiMem
              dsimp only [id] at this
              omega
          · have hkLti : k < i := by omega
            obtain ⟨P, hP₁, hP₂⟩ := same_block_same_prefix hIdH hInv₁.2.2.2.2.2 hInv₂.2.2.2.2.2
              hV₁.2.2.1 hV₂.2.2.1 hi hj (Nat.le_of_lt hkLti)
            exact hNe (by rw [hP₁, hP₂])
        -- `c₂` is accepted at some `now ≤ H' + 1`
        have hC₂Acc : ∃ now ≤ H' + 1, r.Accepted now c₂ := by
          rcases postChain_eq_genesis_or_acceptedH r v (H' + 1) le_rfl with hG | hAcc
          · change c₂ = [r.G] at hG
            rw [hG] at hc₂len; simp at hc₂len; omega
          · exact hAcc
        obtain ⟨now, hnowLe, hAcc⟩ := hC₂Acc
        have hF₂ : blockAt? c₂ h = some F := hF₂
        -- Both chains have ≥ n + 1 blocks after F (`h + n + 1 ≤ k + n < length`)
        have hNeNil₁ : c₁ ≠ [] := fun hN => by simp [hN] at hc₁len
        have hNeNil₂ : c₂ ≠ [] := fun hN => by simp [hN] at hc₂len
        cases hTip₁ : c₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hTip₁) hNeNil₁
        | some tip₁ =>
          cases hTip₂ : c₂.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hTip₂) hNeNil₂
          | some tip₂ =>
            have hTipAt₁ := blockAt_getLast hTip₁
            have hTipAt₂ := blockAt_getLast hTip₂
            have hGap₁ : F.slot + n + 1 ≤ tip₁.slot := by
              have := slot_gap_of_pos_gap hV₁.2.1 (c₁.length - 1 - h) h hF₁
                (by rw [show h + (c₁.length - 1 - h) = c₁.length - 1 by omega]; exact hTipAt₁)
              omega
            have hGap₂ : F.slot + n + 1 ≤ tip₂.slot := by
              have := slot_gap_of_pos_gap hV₂.2.1 (c₂.length - 1 - h) h hF₂
                (by rw [show h + (c₂.length - 1 - h) = c₂.length - 1 by omega]; exact hTipAt₂)
              omega
            have hQ₁ : quorum n ≤ (chainSlotsIn c₁ (F.slot + 1) n).card := by
              rw [chainSlotsIn_card hV₁.2.1]
              exact hV₁.2.2.2 hTipAt₁ (F.slot + 1) (by omega)
            have hQ₂ : quorum n ≤ (chainSlotsIn c₂ (F.slot + 1) n).card := by
              rw [chainSlotsIn_card hV₂.2.1]
              exact hV₂.2.2.2 hTipAt₂ (F.slot + 1) (by omega)
            have hFwd₂ := no_forward_dated_H r hn hBudget hnowLe hAcc
            rcases liveness_arith_bounds hn with ⟨hAr1, hAr2, hAr3, hAr4⟩
            have hΔ' : Δ + 1 ≤ cmax n := hΔ
            have hCmax := cmax_le_predH (n := n)
            have hInj₂ : Set.InjOn Block.slot (c₂.toFinset : Set Block) := fun A hA B hB hEq =>
              strictSlots_slot_inj hV₂.2.1 (List.mem_toFinset.mp hA) (List.mem_toFinset.mp hB) hEq
            have hInj₁ : Set.InjOn Block.slot (c₁.toFinset : Set Block) := fun A hA B hB hEq =>
              strictSlots_slot_inj hV₁.2.1 (List.mem_toFinset.mp hA) (List.mem_toFinset.mp hB) hEq
            -- Blocks in `c₂` that are non-genesis, not `badUpTo r.bad (H'+1)`, and backdated
            let S_back := c₂.toFinset.filter (fun X =>
              X ≠ r.G ∧ ¬ badUpTo r.bad (H' + 1) X.slot ∧ X.slot + n ≤ sigSlot r.log r.G X)
            -- Any shared slot in `chainSlotsIn c₁ ∩ chainSlotsIn c₂` that is not bad puts `c₂`'s block in `S_back`
            have hSharedNonBad : ∀ s ∈ chainSlotsIn c₁ (F.slot + 1) n ∩ chainSlotsIn c₂ (F.slot + 1) n,
                ¬ badUpTo r.bad (H' + 1) s → ∃ X ∈ S_back, X.slot = s := by
              intro s hs hNotBad
              rcases Finset.mem_inter.mp hs with ⟨hs₁, hs₂⟩
              obtain ⟨B₁, hB₁c, ⟨hB₁lo, _⟩, rfl⟩ := mem_chainSlotsIn.mp hs₁
              obtain ⟨B₂, hB₂c, _, hB₂slot⟩ := mem_chainSlotsIn.mp hs₂
              have hsLeH' : B₁.slot ≤ H' := by
                have hBleTip := slot_le_of_getLastH hV₁.2.1 hTip₁ hB₁c
                have hTipLeT := hInv₁.2.2.2.2.1
                unfold tipSlotD at hTipLeT
                rw [hTip₁] at hTipLeT
                simp only [Option.map_some, Option.getD_some] at hTipLeT
                omega
              have hNotBadSlot : ¬ r.bad B₁.slot := fun hb => hNotBad ⟨by omega, hb⟩
              have hB₁rec : B₁ ∈ r.recordSetUpTo H' B₁.slot := by
                have hB₁acc := postChain_eq_genesis_or_acceptedH r v t (by omega)
                rcases hB₁acc with hG | ⟨now₁, hnow₁, hAcc₁⟩
                · change c₁ = [r.G] at hG
                  rw [hG] at hB₁c
                  simp only [List.mem_singleton] at hB₁c
                  rw [hB₁c] at hB₁lo
                  simp [TimedRunCoreH.G, genesisBlock] at hB₁lo
                · exact Or.inl ⟨rfl, now₁, by omega, c₁, hAcc₁, hB₁c⟩
              have hB₁pos : 1 ≤ B₁.slot := by omega
              obtain ⟨p₁, hProd₁⟩ :=
                recordSetUpTo_honest_produced r hn hΔ hBudget (Nat.lt_succ_self H') hB₁pos hNotBadSlot hB₁rec
              have hB₂neG : B₂ ≠ r.G := by
                intro hEq; rw [hEq] at hB₂slot; simp [TimedRunCoreH.G, genesisBlock] at hB₂slot; omega
              have hB₂adm : r.Adm B₂ ∧ spec.blockFilter B₂ := (hAcc.2.2.2.1 B₂ hB₂c).resolve_left hB₂neG
              have hB₂sigLe : sigSlot r.log r.G B₂ ≤ H' + 2 :=
                le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc B₂ hB₂c) (by omega)
              have hB₂slotLe : B₂.slot ≤ H' + 1 :=
                accepted_slot_le_H r.toTimedRunCoreH hAcc hnowLe hB₂c
              have hB₂log : B₂ ∈ r.log (sigSlot r.log r.G B₂) :=
                accepted_sigSlot_memH r.toTimedRunCoreH hAcc hB₂c hB₂neG
              have hExp₂ : r.exposed B₂.slot (sigSlot r.log r.G B₂) := by
                by_contra hNotExp
                obtain ⟨p', s', _, _, _, hProd', _, _, _⟩ :=
                  r.hUnforge (sigSlot r.log r.G B₂) B₂ hB₂sigLe hB₂slotLe hB₂log hB₂adm.1 hB₂adm.2 hB₂neG hNotExp
                obtain ⟨hSlot', _, _, hOwnP'⟩ := produced_slot_eqH r.toTimedRunCoreH hProd'
                obtain ⟨_, _, _, hOwnP₁⟩ := produced_slot_eqH r.toTimedRunCoreH hProd₁
                have hsEq : s' = B₁.slot := by rw [← hSlot', hB₂slot]
                subst hsEq
                rw [hOwnP₁] at hOwnP'; cases hOwnP'
                rw [hProd₁] at hProd'; cases hProd'
                exact hDisjGt hB₁c hB₂c (by omega)
              rcases r.hExpDecomp (sigSlot r.log r.G B₂) B₂ hB₂sigLe hB₂slotLe hB₂adm.1 hB₂adm.2 hB₂neG hExp₂ with
                ⟨hRent, hMod⟩ | hAdv
              · have hNeSlot : sigSlot r.log r.G B₂ ≠ B₂.slot := by
                  intro hEq; rw [hEq, hB₂slot] at hRent; exact hNotBadSlot (Or.inl hRent)
                have hLtSig : B₂.slot < sigSlot r.log r.G B₂ := by
                  rcases lt_or_gt_of_ne hNeSlot with hlt | hgt
                  · exfalso
                    have hSigLeH1 : sigSlot r.log r.G B₂ ≤ H' + 1 := by omega
                    have hFwdB := hFwd₂ B₂ hB₂c hB₂neG hSigLeH1
                    have hGapB := mod_add_le hlt hMod
                    omega
                  · exact hgt
                have hBack : B₂.slot + n ≤ sigSlot r.log r.G B₂ := mod_add_le hLtSig hMod.symm
                refine ⟨B₂, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hB₂c, hB₂neG, ?_, hBack⟩, hB₂slot⟩
                rw [hB₂slot]; exact hNotBad
              · exact False.elim (hNotBadSlot (Or.inr (Or.inl (by rw [← hB₂slot]; exact hAdv))))
            have hInterCard : 2 * quorum n - n ≤
                (chainSlotsIn c₁ (F.slot + 1) n ∩ chainSlotsIn c₂ (F.slot + 1) n).card := by
              have hIco : (Finset.Ico (F.slot + 1) (F.slot + 1 + n)).card = n := by
                rw [Nat.card_Ico]; omega
              have hUnion : (chainSlotsIn c₁ (F.slot + 1) n ∪ chainSlotsIn c₂ (F.slot + 1) n).card ≤ n :=
                le_trans (Finset.card_le_card (Finset.union_subset
                  chainSlotsIn_subset_Ico chainSlotsIn_subset_Ico)) (by rw [hIco])
              have hSum := Finset.card_union_add_card_inter
                (chainSlotsIn c₁ (F.slot + 1) n) (chainSlotsIn c₂ (F.slot + 1) n)
              omega
            have hSbackNe : S_back.Nonempty := by
              by_contra hEmp
              rw [Finset.not_nonempty_iff_eq_empty] at hEmp
              have hSubBad : chainSlotsIn c₁ (F.slot + 1) n ∩ chainSlotsIn c₂ (F.slot + 1) n ⊆
                  badSlotsIn (badUpTo r.bad (H' + 1)) (F.slot + 1) n := by
                intro s hs
                by_cases hBad : badUpTo r.bad (H' + 1) s
                · exact Finset.mem_filter.mpr
                    ⟨chainSlotsIn_subset_Ico (c := c₁) (Finset.mem_inter.mp hs).1, hBad⟩
                · obtain ⟨X, hX, _⟩ := hSharedNonBad s hs hBad
                  rw [hEmp] at hX; simp at hX
              have := Finset.card_le_card hSubBad
              have := hBudget (F.slot + 1)
              omega
            obtain ⟨Y₀, hY₀mem, hY₀min⟩ := S_back.exists_min_image Block.slot hSbackNe
            obtain ⟨Z, hZmem, hZmax⟩ := S_back.exists_max_image Block.slot hSbackNe
            have hZmem' := Finset.mem_filter.mp hZmem
            have hZc : Z ∈ c₂ := List.mem_toFinset.mp hZmem'.1
            have hZneG : Z ≠ r.G := hZmem'.2.1
            have hZnotBad : ¬ badUpTo r.bad (H' + 1) Z.slot := hZmem'.2.2.1
            have hZback : Z.slot + n ≤ sigSlot r.log r.G Z := hZmem'.2.2.2
            have hY₀mem' := Finset.mem_filter.mp hY₀mem
            have hY₀c : Y₀ ∈ c₂ := List.mem_toFinset.mp hY₀mem'.1
            have hZleTip : Z.slot ≤ tip₂.slot := slot_le_of_getLastH hV₂.2.1 hTip₂ hZc
            have hTipLeH : tip₂.slot ≤ H' + 1 := by
              have := le_trans hAcc.2.2.2.2.1 hnowLe
              simp [tipSlotD, hTip₂] at this
              exact this
            have hZsigLe : sigSlot r.log r.G Z ≤ H' + 2 :=
              le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc Z hZc) (by omega)
            have hZslotLe : Z.slot ≤ H' + 1 := by omega
            have hZexp : r.exposed Z.slot (sigSlot r.log r.G Z) := by
              by_contra hNotExp
              have hZadm := (hAcc.2.2.2.1 Z hZc).resolve_left hZneG
              have hZlog := accepted_sigSlot_memH r.toTimedRunCoreH hAcc hZc hZneG
              obtain ⟨p, s, τ, hs1, hsH, hProd, hPreLe, hτLe, hDiv⟩ :=
                r.hUnforge (sigSlot r.log r.G Z) Z hZsigLe hZslotLe hZlog hZadm.1 hZadm.2 hZneG hNotExp
              obtain ⟨hSlot, _, _, _⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
              have := slot_le_pre_div_add_oneH r p s hs1 hsH
              have := tau_div_le_of_le_pre_add_dnetH r p s τ hs1 hsH hτLe
              have hPreDiv : r.pre p s / r.K ≤ τ / r.K := Nat.div_le_div_right hPreLe
              omega
            have hZadm := (hAcc.2.2.2.1 Z hZc).resolve_left hZneG
            have hZrent : r.rented (sigSlot r.log r.G Z) ∧ sigSlot r.log r.G Z % n = Z.slot % n := by
              rcases r.hExpDecomp (sigSlot r.log r.G Z) Z hZsigLe hZslotLe hZadm.1 hZadm.2 hZneG hZexp with
                hR | hAdv
              · exact hR
              · exact False.elim (hZnotBad ⟨le_trans hZleTip hTipLeH, Or.inr (Or.inl hAdv)⟩)
            -- Every block in `c₂` with `Z.slot < W.slot < Z.slot + n` is `badUpTo r.bad (H'+1)`
            have hGtZ_bad : ∀ W ∈ c₂, Z.slot < W.slot → W.slot < Z.slot + n →
                badUpTo r.bad (H' + 1) W.slot := by
              intro W hWc hWgt hWlt
              by_cases hBad : badUpTo r.bad (H' + 1) W.slot
              · exact hBad
              · exfalso
                have hWneG : W ≠ r.G := by
                  intro hEq; rw [hEq] at hWgt; simp [TimedRunCoreH.G, genesisBlock] at hWgt
                have hWord : sigSlot r.log r.G Z ≤ sigSlot r.log r.G W :=
                  accepted_hOrdH r hAcc hnowLe hZc hWc (by omega)
                have hWltSig : W.slot < sigSlot r.log r.G W := by omega
                rcases accepted_hClassH r hAcc hnowLe W hWc hWneG with hHon | ⟨_, hModW⟩ | hAdvW
                · omega
                · have hWback : W.slot + n ≤ sigSlot r.log r.G W := mod_add_le hWltSig hModW.symm
                  have hWmem : W ∈ S_back :=
                    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hWc, hWneG, hBad, hWback⟩
                  have := hZmax W hWmem
                  omega
                · have hWleTip := slot_le_of_getLastH hV₂.2.1 hTip₂ hWc
                  exact hBad ⟨le_trans hWleTip hTipLeH, Or.inr (Or.inl hAdvW)⟩
            -- `tip₂.slot < Z.slot + n - 1`
            have hTipLtZ : tip₂.slot < Z.slot + n - 1 := by
              by_contra hGe
              have hMatZ := hV₂.2.2.2 hTipAt₂ Z.slot (by omega)
              rw [← chainSlotsIn_card hV₂.2.1, chainSlotsIn_card_filter_eq hV₂.2.1] at hMatZ
              let A := c₂.toFinset.filter (fun W => Z.slot < W.slot ∧ W.slot < Z.slot + n)
              have hSub : c₂.toFinset.filter (fun W => Z.slot ≤ W.slot ∧ W.slot < Z.slot + n) ⊆ insert Z A := by
                intro W hW
                simp only [Finset.mem_filter, Finset.mem_insert, A] at hW ⊢
                rcases Nat.eq_or_lt_of_le hW.2.1 with hEq | hLt
                · left; exact strictSlots_slot_inj hV₂.2.1 (List.mem_toFinset.mp hW.1) hZc hEq.symm
                · right; exact ⟨hW.1, hLt, hW.2.2⟩
              have hAcard : quorum n - 1 ≤ A.card := by
                have := Finset.card_le_card hSub
                have := Finset.card_insert_le Z A
                omega
              have hAimg : A.image Block.slot ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) Z.slot n := by
                intro s hs
                rw [Finset.mem_image] at hs
                rcases hs with ⟨W, hW, rfl⟩
                simp only [A, Finset.mem_filter] at hW
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hW.2.2⟩,
                  hGtZ_bad W (List.mem_toFinset.mp hW.1) hW.2.1 hW.2.2⟩
              have hImgCard : (A.image Block.slot).card = A.card :=
                Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
              have := Finset.card_le_card hAimg
              have := hBudget Z.slot
              omega
            -- `Z.slot < tip₂.slot` from `accepted_hRecH` and `Δ + 1 ≤ cmax n ≤ n - 1`
            have hZltTip : Z.slot < tip₂.slot := by
              have hRec2 := accepted_hRecH r.toTimedRunCoreH hAcc hTip₂
              have hSigZ := accepted_hAvailH r.toTimedRunCoreH hAcc Z hZc
              omega
            -- Define key subsets of `c₂.toFinset`
            let M₂ := c₂.toFinset.filter (fun W => Z.slot < W.slot)
            have hM₂_sub : ∀ W ∈ M₂, Z.slot < W.slot ∧ W.slot ≤ tip₂.slot ∧
                W.slot < Z.slot + n ∧ badUpTo r.bad (H' + 1) W.slot := by
              intro W hW
              simp only [M₂, Finset.mem_filter] at hW
              have hWleTip := slot_le_of_getLastH hV₂.2.1 hTip₂ (List.mem_toFinset.mp hW.1)
              have hWlt : W.slot < Z.slot + n := by omega
              exact ⟨hW.2, hWleTip, hWlt, hGtZ_bad W (List.mem_toFinset.mp hW.1) hW.2 hWlt⟩
            have hM₂pos : 1 ≤ M₂.card := by
              have hTipMem : tip₂ ∈ M₂ :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_of_blockAt hTipAt₂), hZltTip⟩
              exact Finset.card_pos.mpr ⟨tip₂, hTipMem⟩
            have hM₂_bd : M₂.card ≤ livenessBudget n := by
              have hSub : M₂.image Block.slot ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) (Z.slot + 1) n := by
                intro s hs
                rw [Finset.mem_image] at hs
                rcases hs with ⟨W, hW, rfl⟩
                have := hM₂_sub W hW
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, this.2.2.2⟩
              have hIc : (M₂.image Block.slot).card = M₂.card :=
                Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
              have := Finset.card_le_card hSub
              have := hBudget (Z.slot + 1)
              omega
            -- `U₁ := tip₂.slot + 1 - n` satisfies `U₁ < Y₀.slot`
            set U₁ := tip₂.slot + 1 - n with hU₁Def
            have hU₁add : U₁ + n = tip₂.slot + 1 := by omega
            -- No `(Hon)` block of `c₂` can appear at `≥ Y₀.slot`
            have hNoHonAfterY₀ : ∀ W ∈ c₂, Y₀.slot ≤ W.slot → W ≠ r.G →
                ¬ badUpTo r.bad (H' + 1) W.slot → W ∈ S_back := by
              intro W hWc hWge hWneG hWnotBad
              have hWsigLe : sigSlot r.log r.G W ≤ H' + 2 :=
                le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc W hWc) (by omega)
              have hSigGeY₀ : Y₀.slot + n ≤ sigSlot r.log r.G W := by
                have := accepted_hOrdH r hAcc hnowLe hY₀c hWc hWge
                have := hY₀mem'.2.2.2
                omega
              have hWltSig : W.slot < sigSlot r.log r.G W := by
                by_contra hSigLeW
                push Not at hSigLeW
                let S_pre := S_back.filter (fun Y => Y.slot < W.slot)
                have hY₀ltW : Y₀ ∈ S_pre :=
                  Finset.mem_filter.mpr ⟨hY₀mem, by omega⟩
                obtain ⟨Y, hYmem, hYmax⟩ := S_pre.exists_max_image Block.slot ⟨Y₀, hY₀ltW⟩
                have hYmem' := Finset.mem_filter.mp hYmem
                have hYback := (Finset.mem_filter.mp hYmem'.1).2.2.2
                have hYc := List.mem_toFinset.mp (Finset.mem_filter.mp hYmem'.1).1
                have hYordW := accepted_hOrdH r hAcc hnowLe hYc hWc (by omega)
                have hWleTip := slot_le_of_getLastH hV₂.2.1 hTip₂ hWc
                have hMatY := hV₂.2.2.2 hTipAt₂ Y.slot (by omega)
                rw [← chainSlotsIn_card hV₂.2.1, chainSlotsIn_card_filter_eq hV₂.2.1] at hMatY
                let A := c₂.toFinset.filter (fun X => Y.slot < X.slot ∧ X.slot < Y.slot + n)
                have hSubY : c₂.toFinset.filter (fun X => Y.slot ≤ X.slot ∧ X.slot < Y.slot + n) ⊆ insert Y A := by
                  intro X hX
                  simp only [Finset.mem_filter, Finset.mem_insert, A] at hX ⊢
                  rcases Nat.eq_or_lt_of_le hX.2.1 with hEq | hLt
                  · left; exact strictSlots_slot_inj hV₂.2.1 (List.mem_toFinset.mp hX.1) hYc hEq.symm
                  · right; exact ⟨hX.1, hLt, hX.2.2⟩
                have hAcard : quorum n - 1 ≤ A.card := by
                  have := Finset.card_le_card hSubY
                  have := Finset.card_insert_le Y A
                  omega
                have hAimg : A.image Block.slot ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) Y.slot n := by
                  intro s hs
                  rw [Finset.mem_image] at hs
                  rcases hs with ⟨X, hX, rfl⟩
                  have hXf := Finset.mem_filter.mp hX
                  have hXc := List.mem_toFinset.mp hXf.1
                  have hXltW : X.slot < W.slot := by omega
                  by_cases hBadX : badUpTo r.bad (H' + 1) X.slot
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hXf.2.2⟩, hBadX⟩
                  · exfalso
                    have hXneG : X ≠ r.G := by
                      intro hEq; rw [hEq] at hXf; simp [TimedRunCoreH.G, genesisBlock] at hXf
                    have hYordX := accepted_hOrdH r hAcc hnowLe hYc hXc (by omega)
                    have hXltSig : X.slot < sigSlot r.log r.G X := by omega
                    rcases accepted_hClassH r hAcc hnowLe X hXc hXneG with hHonX | ⟨_, hModX⟩ | hAdvX
                    · omega
                    · have hXback : X.slot + n ≤ sigSlot r.log r.G X := mod_add_le hXltSig hModX.symm
                      have hXmem : X ∈ S_pre :=
                        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hXf.1, hXneG, hBadX, hXback⟩, hXltW⟩
                      have := hYmax X hXmem
                      omega
                    · exact hBadX ⟨le_trans (by omega) hTipLeH, Or.inr (Or.inl hAdvX)⟩
                have hIc : (A.image Block.slot).card = A.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have := Finset.card_le_card hAimg
                have := hBudget Y.slot
                omega
              rcases accepted_hClassH r hAcc hnowLe W hWc hWneG with hHon | ⟨_, hModW⟩ | hAdv
              · omega
              · exact Finset.mem_filter.mpr
                  ⟨List.mem_toFinset.mpr hWc, hWneG, hWnotBad, mod_add_le hWltSig hModW.symm⟩
              · have hWleTip := slot_le_of_getLastH hV₂.2.1 hTip₂ hWc
                exact False.elim (hWnotBad ⟨le_trans hWleTip hTipLeH, Or.inr (Or.inl hAdv)⟩)
            -- For any `W ∈ S_back` with `U₁ ≤ W.slot < Z.slot`, `sigSlot W = W.slot + n ≤ H'+1`
            have hBackBetween_sig : ∀ W ∈ S_back, U₁ ≤ W.slot → W.slot < Z.slot →
                sigSlot r.log r.G W = W.slot + n ∧
                tip₂.slot + 1 ≤ W.slot + n ∧ W.slot + n < Z.slot + n ∧
                badUpTo r.bad (H' + 1) (W.slot + n) := by
              intro W hW hU hltZ
              have hWmem := Finset.mem_filter.mp hW
              have hWc := List.mem_toFinset.mp hWmem.1
              have hWneG := hWmem.2.1
              have hWnotBad := hWmem.2.2.1
              have hWback := hWmem.2.2.2
              have hWadm := (hAcc.2.2.2.1 W hWc).resolve_left hWneG
              have hWsigLe : sigSlot r.log r.G W ≤ H' + 2 :=
                le_trans (accepted_hAvailH r.toTimedRunCoreH hAcc W hWc) (by omega)
              have hWslotLe : W.slot ≤ H' + 1 :=
                accepted_slot_le_H r.toTimedRunCoreH hAcc hnowLe hWc
              have hWexp : r.exposed W.slot (sigSlot r.log r.G W) := by
                by_contra hNotExp
                have hWlog := accepted_sigSlot_memH r.toTimedRunCoreH hAcc hWc hWneG
                obtain ⟨p, s, τ, hs1, hsH, hProd, hPreLe, hτLe, hDiv⟩ :=
                  r.hUnforge (sigSlot r.log r.G W) W hWsigLe hWslotLe hWlog hWadm.1 hWadm.2 hWneG hNotExp
                obtain ⟨hSlot, _, _, _⟩ := produced_slot_eqH r.toTimedRunCoreH hProd
                have := slot_le_pre_div_add_oneH r p s hs1 hsH
                have := tau_div_le_of_le_pre_add_dnetH r p s τ hs1 hsH hτLe
                have hPreDiv : r.pre p s / r.K ≤ τ / r.K := Nat.div_le_div_right hPreLe
                omega
              have hWrent : r.rented (sigSlot r.log r.G W) ∧ sigSlot r.log r.G W % n = W.slot % n := by
                rcases r.hExpDecomp (sigSlot r.log r.G W) W hWsigLe hWslotLe hWadm.1 hWadm.2 hWneG hWexp with hR | hAdv
                · exact hR
                · exact False.elim (hWnotBad ⟨le_trans (by omega) hTipLeH, Or.inr (Or.inl hAdv)⟩)
              have hOrdWZ : sigSlot r.log r.G W ≤ sigSlot r.log r.G Z :=
                accepted_hOrdH r hAcc hnowLe hWc hZc (by omega)
              have hSigZ_lt : sigSlot r.log r.G Z < Z.slot + 2 * n := by
                have hRec2 := accepted_hRecH r.toTimedRunCoreH hAcc hTip₂
                have := accepted_hAvailH r.toTimedRunCoreH hAcc Z hZc
                omega
              have hGapW : sigSlot r.log r.G W < W.slot + 2 * n := by
                by_contra hGe
                have hSigZ_gt : Z.slot + n < sigSlot r.log r.G Z := by omega
                have hZ2n : Z.slot + 2 * n ≤ sigSlot r.log r.G Z := by
                  have hModZ : (Z.slot + n) % n = sigSlot r.log r.G Z % n := by
                    rw [Nat.add_mod_right]; exact hZrent.2.symm
                  have := mod_add_le hSigZ_gt hModZ
                  omega
                omega
              have hSigWeq : sigSlot r.log r.G W = W.slot + n := by
                by_contra hNeEq
                have hGtWn : W.slot + n < sigSlot r.log r.G W := lt_of_le_of_ne hWback (Ne.symm hNeEq)
                have hMod' : (W.slot + n) % n = sigSlot r.log r.G W % n := by
                  rw [Nat.add_mod_right]; exact hWrent.2.symm
                have := mod_add_le hGtWn hMod'
                omega
              refine ⟨hSigWeq, by omega, by omega, ?_⟩
              exact ⟨by omega, Or.inl (by rw [← hSigWeq]; exact hWrent.1)⟩
            have hU₁_lt_Y₀ : U₁ < Y₀.slot := by
              by_contra hY₀leU₁
              push Not at hY₀leU₁
              have hMatU := hV₂.2.2.2 hTipAt₂ U₁ (by omega)
              rw [← chainSlotsIn_card hV₂.2.1, chainSlotsIn_card_filter_eq hV₂.2.1] at hMatU
              let U_adv := c₂.toFinset.filter (fun W => U₁ ≤ W.slot ∧ W.slot < Z.slot ∧ badUpTo r.bad (H' + 1) W.slot)
              let U_back := c₂.toFinset.filter (fun W => U₁ ≤ W.slot ∧ W.slot < Z.slot ∧ W ∈ S_back)
              have hSubU : c₂.toFinset.filter (fun W => U₁ ≤ W.slot ∧ W.slot < U₁ + n) ⊆
                  insert Z (U_adv ∪ U_back ∪ M₂) := by
                intro W hW
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, U_adv, U_back, M₂] at hW ⊢
                rcases lt_trichotomy W.slot Z.slot with hLt | hEq | hGt
                · by_cases hBad : badUpTo r.bad (H' + 1) W.slot
                  · right; left; left; exact ⟨hW.1, hW.2.1, hLt, hBad⟩
                  · right; left; right
                    have hWneG : W ≠ r.G := by
                      intro hEqG; rw [hEqG] at hW; simp [TimedRunCoreH.G, genesisBlock] at hW; omega
                    exact ⟨hW.1, hW.2.1, hLt, hNoHonAfterY₀ W (List.mem_toFinset.mp hW.1) (by omega) hWneG hBad⟩
                · left; exact strictSlots_slot_inj hV₂.2.1 (List.mem_toFinset.mp hW.1) hZc hEq
                · right; right; exact ⟨hW.1, hGt⟩
              have hUadvM₂ : U_adv.card + M₂.card ≤ livenessBudget n := by
                have hDisj : Disjoint (U_adv.image Block.slot) (M₂.image Block.slot) := by
                  rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  rw [Finset.mem_image] at hs1 hs2
                  rcases hs1 with ⟨W₁, hW₁, rfl⟩
                  rcases hs2 with ⟨W₂, hW₂, hEq⟩
                  simp only [U_adv, M₂, Finset.mem_filter] at hW₁ hW₂
                  omega
                have hSub : U_adv.image Block.slot ∪ M₂.image Block.slot ⊆
                    badSlotsIn (badUpTo r.bad (H' + 1)) U₁ n := by
                  intro s hs
                  rcases Finset.mem_union.mp hs with hs1 | hs2
                  · rw [Finset.mem_image] at hs1
                    rcases hs1 with ⟨W, hW, rfl⟩
                    simp only [U_adv, Finset.mem_filter] at hW
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hW.2.1, by omega⟩, hW.2.2.2⟩
                  · rw [Finset.mem_image] at hs2
                    rcases hs2 with ⟨W, hW, rfl⟩
                    have := hM₂_sub W hW
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, this.2.2.2⟩
                have hI1 : (U_adv.image Block.slot).card = U_adv.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have hI2 : (M₂.image Block.slot).card = M₂.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have := Finset.card_le_card hSub
                rw [Finset.card_union_of_disjoint hDisj, hI1, hI2] at this
                have := hBudget U₁
                omega
              have hUbackM₂ : U_back.card + M₂.card ≤ livenessBudget n := by
                let imgBack := U_back.image (fun W => W.slot + n)
                have hDisj : Disjoint imgBack (M₂.image Block.slot) := by
                  rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  rw [Finset.mem_image] at hs1 hs2
                  rcases hs1 with ⟨W₁, hW₁, rfl⟩
                  rcases hs2 with ⟨W₂, hW₂, hEq⟩
                  simp only [U_back, Finset.mem_filter] at hW₁
                  have := hM₂_sub W₂ hW₂
                  omega
                have hSub : imgBack ∪ M₂.image Block.slot ⊆
                    badSlotsIn (badUpTo r.bad (H' + 1)) (Z.slot + 1) n := by
                  intro s hs
                  rcases Finset.mem_union.mp hs with hs1 | hs2
                  · rw [Finset.mem_image] at hs1
                    rcases hs1 with ⟨W, hW, rfl⟩
                    simp only [U_back, Finset.mem_filter] at hW
                    have hb := hBackBetween_sig W hW.2.2.2 hW.2.1 hW.2.2.1
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hb.2.2.2⟩
                  · rw [Finset.mem_image] at hs2
                    rcases hs2 with ⟨W, hW, rfl⟩
                    have := hM₂_sub W hW
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, this.2.2.2⟩
                have hI1 : imgBack.card = U_back.card := by
                  refine Finset.card_image_of_injOn ?_
                  intro A' hA' B' hB' hEq
                  rcases Finset.mem_filter.mp hA' with ⟨hA'1, _⟩
                  rcases Finset.mem_filter.mp hB' with ⟨hB'1, _⟩
                  dsimp only at hEq
                  exact hInj₂ hA'1 hB'1 (by omega)
                have hI2 : (M₂.image Block.slot).card = M₂.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have := Finset.card_le_card hSub
                rw [Finset.card_union_of_disjoint hDisj, hI1, hI2] at this
                have := hBudget (Z.slot + 1)
                omega
              have hCardU := Finset.card_le_card hSubU
              have hInsU := Finset.card_insert_le Z (U_adv ∪ U_back ∪ M₂)
              have hUn1 := Finset.card_union_le (U_adv ∪ U_back) M₂
              have hUn2 := Finset.card_union_le U_adv U_back
              omega
            -- `Y₀.slot ≤ F.slot + n` since `S₁ ∩ S₂` has a non-bad slot
            have hY₀_le_Fn : Y₀.slot ≤ F.slot + n := by
              by_contra hGt
              have hSubBad : chainSlotsIn c₁ (F.slot + 1) n ∩ chainSlotsIn c₂ (F.slot + 1) n ⊆
                  badSlotsIn (badUpTo r.bad (H' + 1)) (F.slot + 1) n := by
                intro s hs
                by_cases hBad : badUpTo r.bad (H' + 1) s
                · exact Finset.mem_filter.mpr ⟨chainSlotsIn_subset_Ico (Finset.mem_inter.mp hs).1, hBad⟩
                · obtain ⟨X, hX, rfl⟩ := hSharedNonBad s hs hBad
                  have hS₁ := chainSlotsIn_subset_Ico (Finset.mem_inter.mp hs).1
                  have hIco := Finset.mem_Ico.mp hS₁
                  have := hY₀min X hX
                  omega
              have := Finset.card_le_card hSubBad
              have := hBudget (F.slot + 1)
              omega
            -- Total blocks of `c₂` strictly after `F` is at least `n + 1`
            let C₂_after := c₂.toFinset.filter (fun W => F.slot < W.slot)
            have hC₂_after_card : n + 1 ≤ C₂_after.card := by
              have hSubDrop : (c₂.drop (h + 1)).toFinset ⊆ C₂_after := by
                intro W hW
                have hWdrop := List.mem_toFinset.mp hW
                rw [List.mem_iff_getElem] at hWdrop
                rcases hWdrop with ⟨i, hi, rfl⟩
                rw [List.getElem_drop]
                have hi' : h + 1 + i < c₂.length := by simp at hi; omega
                have hWmem := List.getElem_mem hi'
                have hAtW : blockAt? c₂ (h + 1 + i) = some c₂[h + 1 + i] := by
                  unfold blockAt?; rw [List.getElem?_eq_getElem hi']
                have hFltW := strictSlots_lt hV₂.2.1 hF₂ hAtW (by omega)
                exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hWmem, hFltW⟩
              have hNodupDrop : (c₂.drop (h + 1)).Nodup :=
                (strictSlots_nodup hV₂.2.1).sublist (List.drop_sublist ..)
              have hCardDrop : (c₂.drop (h + 1)).toFinset.card = (c₂.drop (h + 1)).length :=
                List.toFinset_card_of_nodup hNodupDrop
              have := Finset.card_le_card hSubDrop
              simp only [List.length_drop] at hCardDrop
              omega
            let Hon_all := c₂.toFinset.filter (fun W => F.slot < W.slot ∧ W.slot < Y₀.slot ∧ ¬ badUpTo r.bad (H' + 1) W.slot)
            let Adv_F := c₂.toFinset.filter (fun W => F.slot < W.slot ∧ W.slot < F.slot + 1 + n ∧ badUpTo r.bad (H' + 1) W.slot)
            let A_gt := c₂.toFinset.filter (fun W => F.slot + 1 + n ≤ W.slot ∧ W.slot < Z.slot ∧ badUpTo r.bad (H' + 1) W.slot)
            let Back_noZ := c₂.toFinset.filter (fun W => Y₀.slot ≤ W.slot ∧ W.slot < Z.slot ∧ W ∈ S_back)
            have hC₂_cover : C₂_after ⊆ insert Z (Hon_all ∪ Adv_F ∪ A_gt ∪ Back_noZ ∪ M₂) := by
              intro W hW
              simp only [C₂_after, Finset.mem_filter] at hW
              simp only [Finset.mem_insert, Finset.mem_union, Hon_all, Adv_F, A_gt, Back_noZ, M₂, Finset.mem_filter]
              rcases lt_trichotomy W.slot Z.slot with hLtZ | hEqZ | hGtZ
              · by_cases hLtY₀ : W.slot < Y₀.slot
                · by_cases hBad : badUpTo r.bad (H' + 1) W.slot
                  · right; left; left; left; right; exact ⟨hW.1, hW.2, by omega, hBad⟩
                  · right; left; left; left; left; exact ⟨hW.1, hW.2, hLtY₀, hBad⟩
                · have hY₀leW : Y₀.slot ≤ W.slot := by omega
                  by_cases hBad : badUpTo r.bad (H' + 1) W.slot
                  · by_cases hLtFn : W.slot < F.slot + 1 + n
                    · right; left; left; left; right; exact ⟨hW.1, hW.2, hLtFn, hBad⟩
                    · right; left; left; right; exact ⟨hW.1, by omega, hLtZ, hBad⟩
                  · have hWneG : W ≠ r.G := by
                      intro hEqG; rw [hEqG] at hW; simp [TimedRunCoreH.G, genesisBlock] at hW
                    right; left; right
                    exact ⟨hW.1, hY₀leW, hLtZ, hNoHonAfterY₀ W (List.mem_toFinset.mp hW.1) hY₀leW hWneG hBad⟩
              · left; exact strictSlots_slot_inj hV₂.2.1 (List.mem_toFinset.mp hW.1) hZc hEqZ
              · right; right; exact ⟨hW.1, hGtZ⟩
            have hHon_card : Hon_all.card ≤ n - quorum n := by
              have hSub : Hon_all.image Block.slot ⊆ Finset.Ico (F.slot + 1) (F.slot + 1 + n) := by
                intro s hs
                rw [Finset.mem_image] at hs
                rcases hs with ⟨W, hW, rfl⟩
                simp only [Hon_all, Finset.mem_filter] at hW
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hDisj : Disjoint (Hon_all.image Block.slot) (chainSlotsIn c₁ (F.slot + 1) n) := by
                rw [Finset.disjoint_left]
                intro s hs1 hs2
                rw [Finset.mem_image] at hs1
                rcases hs1 with ⟨W, hW, rfl⟩
                simp only [Hon_all, Finset.mem_filter] at hW
                have hWc := List.mem_toFinset.mp hW.1
                have hs2' : W.slot ∈ chainSlotsIn c₂ (F.slot + 1) n :=
                  mem_chainSlotsIn.mpr ⟨W, hWc, ⟨by omega, by omega⟩, rfl⟩
                obtain ⟨X, hX, hXslot⟩ := hSharedNonBad W.slot (Finset.mem_inter.mpr ⟨hs2, hs2'⟩) hW.2.2.2
                have := hY₀min X hX
                omega
              have hIco : (Finset.Ico (F.slot + 1) (F.slot + 1 + n)).card = n := by
                rw [Nat.card_Ico]; omega
              have hUnion := Finset.card_le_card (Finset.union_subset hSub (chainSlotsIn_subset_Ico (c := c₁)))
              rw [Finset.card_union_of_disjoint hDisj, hIco] at hUnion
              have hI1 : (Hon_all.image Block.slot).card = Hon_all.card :=
                Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
              omega
            have hAdvF_card : Adv_F.card ≤ livenessBudget n := by
              have hSub : Adv_F.image Block.slot ⊆ badSlotsIn (badUpTo r.bad (H' + 1)) (F.slot + 1) n := by
                intro s hs
                rw [Finset.mem_image] at hs
                rcases hs with ⟨W, hW, rfl⟩
                simp only [Adv_F, Finset.mem_filter] at hW
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hW.2.2.1⟩, hW.2.2.2⟩
              have hI1 : (Adv_F.image Block.slot).card = Adv_F.card :=
                Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
              have := Finset.card_le_card hSub
              have := hBudget (F.slot + 1)
              omega
            have hBackM₂_card : Back_noZ.card + M₂.card ≤ livenessBudget n := by
              let imgBack := Back_noZ.image (fun W => W.slot + n)
              have hDisj : Disjoint imgBack (M₂.image Block.slot) := by
                rw [Finset.disjoint_left]
                intro s hs1 hs2
                rw [Finset.mem_image] at hs1 hs2
                rcases hs1 with ⟨W₁, hW₁, rfl⟩
                rcases hs2 with ⟨W₂, hW₂, hEq⟩
                simp only [Back_noZ, Finset.mem_filter] at hW₁
                have hb := hBackBetween_sig W₁ hW₁.2.2.2 (by omega) hW₁.2.2.1
                have := hM₂_sub W₂ hW₂
                omega
              have hSub : imgBack ∪ M₂.image Block.slot ⊆
                  badSlotsIn (badUpTo r.bad (H' + 1)) (Z.slot + 1) n := by
                intro s hs
                rcases Finset.mem_union.mp hs with hs1 | hs2
                · rw [Finset.mem_image] at hs1
                  rcases hs1 with ⟨W, hW, rfl⟩
                  simp only [Back_noZ, Finset.mem_filter] at hW
                  have hb := hBackBetween_sig W hW.2.2.2 (by omega) hW.2.2.1
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hb.2.2.2⟩
                · rw [Finset.mem_image] at hs2
                  rcases hs2 with ⟨W, hW, rfl⟩
                  have := hM₂_sub W hW
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, this.2.2.2⟩
              have hI1 : imgBack.card = Back_noZ.card := by
                refine Finset.card_image_of_injOn ?_
                intro A' hA' B' hB' hEq
                rcases Finset.mem_filter.mp hA' with ⟨hA'1, _⟩
                rcases Finset.mem_filter.mp hB' with ⟨hB'1, _⟩
                exact hInj₂ hA'1 hB'1 (Nat.add_right_cancel hEq)
              have hI2 : (M₂.image Block.slot).card = M₂.card :=
                Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
              have := Finset.card_le_card hSub
              rw [Finset.card_union_of_disjoint hDisj, hI1, hI2] at this
              have := hBudget (Z.slot + 1)
              omega
            have hQleN : quorum n ≤ n := by unfold quorum; omega
            have hCovLe : C₂_after.card ≤ 1 + Hon_all.card + Adv_F.card + A_gt.card + Back_noZ.card + M₂.card := by
              have h0 := Finset.card_le_card hC₂_cover
              have h1 := Finset.card_insert_le Z (Hon_all ∪ Adv_F ∪ A_gt ∪ Back_noZ ∪ M₂)
              have h2 := Finset.card_union_le (Hon_all ∪ Adv_F ∪ A_gt ∪ Back_noZ) M₂
              have h3 := Finset.card_union_le (Hon_all ∪ Adv_F ∪ A_gt) Back_noZ
              have h4 := Finset.card_union_le (Hon_all ∪ Adv_F) A_gt
              have h5 := Finset.card_union_le Hon_all Adv_F
              omega
            by_cases hZleFn : Z.slot ≤ F.slot + n
            · have hAgtEmpty : A_gt = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro W hW
                simp only [A_gt, Finset.mem_filter] at hW
                omega
              rw [hAgtEmpty, Finset.card_empty] at hCovLe
              omega
            · have hY₀ltZ : Y₀.slot < Z.slot := by omega
              have hY₀sig := hBackBetween_sig Y₀ hY₀mem (by omega) hY₀ltZ
              have hAgtM₂_bd : A_gt.card + M₂.card + 1 ≤ livenessBudget n := by
                let unionAM := A_gt.image Block.slot ∪ M₂.image Block.slot
                have hDisjAM : Disjoint (A_gt.image Block.slot) (M₂.image Block.slot) := by
                  rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  rw [Finset.mem_image] at hs1 hs2
                  rcases hs1 with ⟨W₁, hW₁, rfl⟩
                  rcases hs2 with ⟨W₂, hW₂, hEq⟩
                  simp only [A_gt, M₂, Finset.mem_filter] at hW₁ hW₂
                  omega
                have hNotMemY : Y₀.slot + n ∉ unionAM := by
                  intro hMem
                  rcases Finset.mem_union.mp hMem with h1 | h2
                  · rw [Finset.mem_image] at h1
                    rcases h1 with ⟨W, hW, hEq⟩
                    simp only [A_gt, Finset.mem_filter] at hW
                    omega
                  · rw [Finset.mem_image] at h2
                    rcases h2 with ⟨W, hW, hEq⟩
                    have := hM₂_sub W hW
                    omega
                have hSub : insert (Y₀.slot + n) unionAM ⊆
                    badSlotsIn (badUpTo r.bad (H' + 1)) (F.slot + 1 + n) n := by
                  intro s hs
                  rcases Finset.mem_insert.mp hs with rfl | hIn
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hY₀sig.2.2.2⟩
                  · rcases Finset.mem_union.mp hIn with h1 | h2
                    · rw [Finset.mem_image] at h1
                      rcases h1 with ⟨W, hW, rfl⟩
                      simp only [A_gt, Finset.mem_filter] at hW
                      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hW.2.1, by omega⟩, hW.2.2.2⟩
                    · rw [Finset.mem_image] at h2
                      rcases h2 with ⟨W, hW, rfl⟩
                      have := hM₂_sub W hW
                      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, this.2.2.2⟩
                have hI1 : (A_gt.image Block.slot).card = A_gt.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have hI2 : (M₂.image Block.slot).card = M₂.card :=
                  Finset.card_image_of_injOn (fun A' hA' B' hB' => hInj₂ (Finset.mem_filter.mp hA').1 (Finset.mem_filter.mp hB').1)
                have hC := Finset.card_le_card hSub
                rw [Finset.card_insert_of_notMem hNotMemY, Finset.card_union_of_disjoint hDisjAM, hI1, hI2] at hC
                have := hBudget (F.slot + 1 + n)
                omega
              omega

end MoltPetit.Model
