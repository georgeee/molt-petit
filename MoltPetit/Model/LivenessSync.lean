import MoltPetit.Model.Soundness
import Spec.Model

/-!
# MoltPetit — synchronous liveness model and foundational lemmas

Definitions, synchronous execution model (`SyncExecution`), and foundational
lemmas for tight-budget (`g(n) = min (maxByzantine n) ((n + 3) / 6)`)
synchronous liveness.
-/

namespace MoltPetit.Model

/-- Per-slot-connectivity synchronous execution model. -/
structure DynSyncExecution (n : Nat) (bad : ByzantineSlots) where
  Node           : Type
  nodeNonempty   : Nonempty Node
  inNet          : Node → Nat → Prop
  honestOf       : Nat → Nat → Option Node
  honest_mapped  : ∀ s, 1 ≤ s → ¬ bad s → ∃ p : Node,
                     honestOf s (producerForSlot n s) = some p ∧ inNet p s ∧
                     (1 ≤ lastHonest bad (s - 1) → inNet p (lastHonest bad (s - 1)))
  honestOf_inNet_last : ∀ s p, 1 ≤ s → ¬ bad s →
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
  head_genesis   : ∀ (v : Node) (t : Nat),
    (postChain v t).head? = some (genesisBlock genesisId) ∧
    (preChain v (t + 1)).head? = some (genesisBlock genesisId)
  post_valid     : ∀ (v : Node) (t : Nat),
    validChain n (postChain v t) = true ∧ tipSlotD (postChain v t) ≤ t ∧
    ChainInRecord record (postChain v t)
  pre_step       : ∀ (v : Node) (t : Nat),
    validChain n (preChain v (t + 1)) = true ∧ tipSlotD (preChain v (t + 1)) ≤ t + 1 ∧
    ChainInRecord record (preChain v (t + 1)) ∧
    ((postChain v t).length < (preChain v (t + 1)).length ∨
     ((preChain v (t + 1)).length = (postChain v t).length ∧
      tipSlotD (postChain v t) ≤ tipSlotD (preChain v (t + 1))))
  pre_to_post    : ∀ (v : Node) (s : Nat), 1 ≤ s →
    (preChain v s).length < (postChain v s).length ∨
    ((postChain v s).length = (preChain v s).length ∧
     tipSlotD (preChain v s) ≤ tipSlotD (postChain v s))
  honest_delivery : ∀ (s : Nat) (p : Node) (b : Block) (newId ch ki : Nat),
    1 ≤ s → ¬ bad s → honestOf s (producerForSlot n s) = some p →
    produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some b →
    ∀ v : Node, inNet v s →
      (postChain v s).length > (preChain p s ++ [b]).length ∨
      ((postChain v s).length = (preChain p s ++ [b]).length ∧
       s ≤ tipSlotD (postChain v s))
  honest_height_invariant : ∀ s, ¬ bad s → ∀ B ∈ record s,
    ∀ v : Node, (1 ≤ s → inNet v s) → B.height + 1 ≤ (postChain v s).length
  honestSlotsUnique : HonestSlotsUnique bad record
  idInjective       : IdInjective record
  pre_honest_strict : ∀ (v : Node) (t : Nat), ¬ bad (t + 1) →
    tipSlotD (preChain v (t + 1)) ≤ t
  honest_record_from_pre : ∀ (s : Nat) (p : Node) (B : Block), 1 ≤ s → ¬ bad s →
    honestOf s (producerForSlot n s) = some p → B ∈ record s →
    ∃ newId ch ki, produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some B

def DynSyncExecution.genesis {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad) : Block :=
  genesisBlock exec.genesisId

attribute [instance] DynSyncExecution.nodeNonempty

def DynProdSucceeds {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad) (s : Nat) : Prop :=
  ∃ (p : exec.Node) (b : Block) (newId ch ki : Nat),
    exec.honestOf s (producerForSlot n s) = some p ∧
    produceBlock? n (producerForSlot n s) s newId ch ki (exec.preChain p s) = some b

open Classical in
noncomputable def minConnectedHeight {n : Nat} {bad : ByzantineSlots}
    (exec : DynSyncExecution n bad) : Nat → Nat
  | 0 => sInf { h : Nat | ∃ v : exec.Node, (exec.postChain v 0).length = h }
  | s + 1 =>
      if ¬ bad (s + 1) then
        sInf { h : Nat | ∃ v : exec.Node, exec.inNet v (s + 1) ∧ (exec.postChain v (s + 1)).length = h }
      else
        minConnectedHeight exec s

lemma lastHonest_le (bad : ByzantineSlots) : ∀ t : Nat, lastHonest bad t ≤ t
  | 0 => le_rfl
  | t + 1 => by
    unfold lastHonest
    by_cases hGood : ¬ bad (t + 1)
    · rw [if_pos hGood]
    · rw [if_neg hGood]
      exact Nat.le_succ_of_le (lastHonest_le bad t)

lemma lastHonest_not_bad (bad : ByzantineSlots) :
    ∀ t : Nat, 1 ≤ lastHonest bad t → ¬ bad (lastHonest bad t)
  | 0, h => by simp [lastHonest] at h
  | t + 1, h => by
    unfold lastHonest at h ⊢
    by_cases hGood : ¬ bad (t + 1)
    · rw [if_pos hGood]
      exact hGood
    · rw [if_neg hGood] at h ⊢
      exact lastHonest_not_bad bad t h

lemma minConnectedHeight_eq_lastHonest {n : Nat} {bad : ByzantineSlots}
    (exec : DynSyncExecution n bad) :
    ∀ t : Nat, minConnectedHeight exec t = minConnectedHeight exec (lastHonest bad t)
  | 0 => rfl
  | t + 1 => by
    by_cases hGood : ¬ bad (t + 1)
    · simp only [minConnectedHeight, lastHonest, if_pos hGood]
    · simp only [minConnectedHeight, lastHonest, if_neg hGood]
      exact minConnectedHeight_eq_lastHonest exec t

/-- Embed a time-independent `SyncExecution` into `DynSyncExecution`. -/
def SyncExecution.toDyn {n : Nat} {bad : ByzantineSlots} (exec : SyncExecution n bad) :
    DynSyncExecution n bad where
  Node := exec.Honest
  nodeNonempty := exec.honestNonempty
  inNet := fun _ _ => True
  honestOf := fun _ i => exec.honestOf i
  honest_mapped := fun s hs hGood => by
    obtain ⟨p, hp⟩ := exec.honest_mapped s hs hGood
    exact ⟨p, hp, trivial, fun _ => trivial⟩
  honestOf_inNet_last := fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩
  genesisId := exec.genesisId
  preChain := exec.preChain
  postChain := exec.postChain
  record := exec.record
  init_post := exec.init_post
  genesis_rec := exec.genesis_rec
  head_genesis := exec.head_genesis
  post_valid := exec.post_valid
  pre_step := exec.pre_step
  pre_to_post := exec.pre_to_post
  honest_delivery := fun s p b newId ch ki hs hGood hp hProd v _ =>
    exec.honest_delivery s p b newId ch ki hs hGood hp hProd v
  honest_height_invariant := fun s hGood B hB v _ =>
    le_trans (exec.honest_height_invariant s hGood B hB) (Nat.sInf_le ⟨v, rfl⟩)
  honestSlotsUnique := exec.honestSlotsUnique
  idInjective := exec.idInjective
  pre_honest_strict := exec.pre_honest_strict
  honest_record_from_pre := exec.honest_record_from_pre

lemma SyncExecution.minConnectedHeight_toDyn_eq {n : Nat} {bad : ByzantineSlots}
    (exec : SyncExecution n bad) :
    ∀ t, ¬ bad t → minConnectedHeight exec.toDyn t = minHonestHeight exec.Honest exec.postChain t
  | 0, _ => rfl
  | t + 1, hGood => by
    simp [minConnectedHeight, SyncExecution.toDyn, hGood, minHonestHeight]

def signedTipSlotD {σ : Type} (sc : SignedChain σ) : Nat :=
  tipSlotD (stripSigs sc)

abbrev selectChainT (n now : Nat) (cur candidate : Chain) : Chain :=
  selectChain n now cur candidate

/-- Tight budget arithmetic: `quorum n ≤ n - (2 * g(n) - 1)` for `n ≥ 4`. -/
lemma arith_budget_tight {n : Nat} (hn : 4 ≤ n) :
    quorum n ≤ n - (2 * livenessBudget n - 1) := by
  unfold quorum livenessBudget maxByzantine
  rcases le_total ((n - 1) / 3) ((n + 3) / 6) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- Height-only budget arithmetic (without `adoption_time_jump`): `n / 6`. -/
lemma arith_budget_simple {n : Nat} (hn : 1 ≤ n) :
    quorum n ≤ n - 2 * (n / 6) ∧ n / 6 ≤ maxByzantine n := by
  unfold quorum maxByzantine
  omega

/-- Timeliness: `selectChainT` ignores any future tip (`tipSlotD > now`). -/
lemma selectChainT_ignores_future (n now : Nat) (cur candidate : Chain)
    (hFut : now < tipSlotD candidate) :
    selectChainT n now cur candidate = cur := by
  unfold selectChainT selectChain
  have hNot : ¬ (tipSlotD candidate ≤ now) := Nat.not_le_of_gt hFut
  simp [hNot]

/-- Monotonicity of `(length, tipSlotD)` under `selectChainT`, preserving `validChain`
    and `tipSlotD ≤ now`. -/
lemma selectChainT_mono (n now : Nat) (cur candidate : Chain)
    (hV : validChain n cur = true) (hT : tipSlotD cur ≤ now) :
    let res := selectChainT n now cur candidate
    validChain n res = true ∧ tipSlotD res ≤ now ∧
    (cur.length < res.length ∨ (cur.length = res.length ∧ tipSlotD cur ≤ tipSlotD res)) := by
  dsimp only
  unfold selectChainT selectChain
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨hVc, hTc⟩, hLex⟩
    refine ⟨hVc, hTc, ?_⟩
    rcases hLex with hLen | ⟨hEq, hTip⟩
    · exact Or.inl hLen
    · exact Or.inr ⟨hEq.symm, Nat.le_of_lt hTip⟩
  · exact ⟨hV, hT, Or.inr ⟨rfl, Nat.le_refl _⟩⟩

private lemma lsync_aux_dyn_post_le_pre {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (v : exec.Node) {s s' : Nat} (hss : s < s') :
    (exec.postChain v s).length < (exec.preChain v s').length ∨
    ((exec.preChain v s').length = (exec.postChain v s).length ∧
     tipSlotD (exec.postChain v s) ≤ tipSlotD (exec.preChain v s')) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hss
  have hd' : s' = s + 1 + d := by omega
  rw [hd']
  clear hss hd hd'
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact (exec.pre_step v s).2.2.2
  | succ d ih =>
    have h1 := ih
    have h2 := exec.pre_to_post v (s + 1 + d) (by omega)
    have h3 := (exec.pre_step v (s + 1 + d)).2.2.2
    rw [← Nat.add_assoc]
    try simp only [Nat.succ_eq_add_one]
    rcases h1 with hlt1 | ⟨heq1, htip1⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
    · rcases h2 with hlt2 | ⟨heq2, htip2⟩
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases h3 with hlt3 | ⟨heq3, htip3⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩

/-- An honest node's post-slot chain length is non-decreasing across slots. -/
lemma dyn_postChain_length_mono {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (v : exec.Node) {t t' : Nat} (ht : t ≤ t') :
    (exec.postChain v t).length ≤ (exec.postChain v t').length := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have h1 := lsync_aux_dyn_post_le_pre exec v hlt
    have h2 := exec.pre_to_post v t' (by omega)
    have hLen1 : (exec.postChain v t).length ≤ (exec.preChain v t').length := by
      rcases h1 with hlt1 | ⟨heq1, _⟩
      · exact Nat.le_of_lt hlt1
      · exact le_of_eq heq1.symm
    have hLen2 : (exec.preChain v t').length ≤ (exec.postChain v t').length := by
      rcases h2 with hlt2 | ⟨heq2, _⟩
      · exact Nat.le_of_lt hlt2
      · exact le_of_eq heq2.symm
    omega
  · exact le_rfl

lemma minConnectedHeight_le_of_inNet_lastHonest {n : Nat} {bad : ByzantineSlots}
    (exec : DynSyncExecution n bad) (v : exec.Node) (t : Nat)
    (hv : 1 ≤ lastHonest bad t → exec.inNet v (lastHonest bad t)) :
    minConnectedHeight exec t ≤ (exec.postChain v t).length := by
  rw [minConnectedHeight_eq_lastHonest]
  set g := lastHonest bad t
  have hgLe : g ≤ t := lastHonest_le bad t
  have hMono := dyn_postChain_length_mono exec v hgLe
  have hAtG : minConnectedHeight exec g ≤ (exec.postChain v g).length := by
    cases hg : g with
    | zero =>
      unfold minConnectedHeight
      exact Nat.sInf_le ⟨v, rfl⟩
    | succ g' =>
      have hPos : 1 ≤ g := by omega
      have hGood : ¬ bad (g' + 1) := by
        have hNB := lastHonest_not_bad bad t hPos
        change ¬ bad g at hNB
        rwa [hg] at hNB
      have hvG : exec.inNet v (g' + 1) := by
        simpa [hg] using hv hPos
      unfold minConnectedHeight
      rw [if_pos hGood]
      exact Nat.sInf_le ⟨v, hvG, rfl⟩
  omega

/-- Step lemma (`1 ≤ s`): if honest production succeeds at honest slot `s`, every node
    connected at `s` ends slot `s` with `(length, tipSlotD) ≥_lex (H exec (s - 1) + 1, s)`. -/
lemma dyn_honest_height_step {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    {s : Nat} (hsPos : 1 ≤ s) (hsHon : ¬ bad s)
    {p : exec.Node} (hp : exec.honestOf s (producerForSlot n s) = some p)
    {newId ch ki : Nat} {b : Block}
    (hProd : produceBlock? n (producerForSlot n s) s newId ch ki (exec.preChain p s) = some b) :
    ∀ v : exec.Node, exec.inNet v s →
      (exec.postChain v s).length > minConnectedHeight exec (s - 1) + 1 ∨
      ((exec.postChain v s).length = minConnectedHeight exec (s - 1) + 1 ∧
       s ≤ tipSlotD (exec.postChain v s)) := by
  have hPreLen : (exec.postChain p (s - 1)).length ≤ (exec.preChain p s).length := by
    have h := (exec.pre_step p (s - 1)).2.2.2
    rw [Nat.sub_add_cancel hsPos] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact le_of_eq heq.symm
  have hLast : 1 ≤ lastHonest bad (s - 1) → exec.inNet p (lastHonest bad (s - 1)) :=
    (exec.honestOf_inNet_last s p hsPos hsHon hp).2
  have hMinLe : minConnectedHeight exec (s - 1) ≤ (exec.postChain p (s - 1)).length :=
    minConnectedHeight_le_of_inNet_lastHonest exec p (s - 1) hLast
  have hLen : minConnectedHeight exec (s - 1) + 1 ≤
      (exec.preChain p s ++ [b]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  intro v hv
  rcases exec.honest_delivery s p b newId ch ki hsPos hsHon hp hProd v hv with hGt | ⟨hEq, hTip⟩
  · exact Or.inl (by omega)
  · rcases lt_or_eq_of_le hLen with hLt | hEqLen
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hTip⟩

/-- Telescoping lower bound: if all honest slots in `(e, w]` succeed, `H` gains ≥ 1
    per honest slot. -/
lemma dyn_honest_height_lower_bound {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    {e w : Nat} (hew : e ≤ w)
    (hAll : ∀ s, 1 ≤ s → e < s → s ≤ w → ¬ bad s → DynProdSucceeds exec s) :
    minConnectedHeight exec w ≥
      minConnectedHeight exec e + honestSlotsIn bad (e + 1) (w - e) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hew
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero =>
    simp [honestSlotsIn]
  | succ k ih =>
    have ihk := ih (by omega) (fun s hs1 hs2 hs3 hnb => hAll s hs1 hs2 (by omega) hnb)
    rw [← Nat.add_assoc]
    by_cases hBad : bad (e + k + 1)
    · have hEqCard : honestSlotsIn bad (e + 1) (k + 1) = honestSlotsIn bad (e + 1) k := by
        unfold honestSlotsIn
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hnb⟩
          refine ⟨⟨hx1, ?_⟩, hnb⟩
          by_cases hEq : x = e + 1 + k
          · subst hEq
            exact absurd (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hBad) hnb
          · omega
        · rintro ⟨⟨hx1, hx2⟩, hnb⟩
          exact ⟨⟨hx1, by omega⟩, hnb⟩
      have hStep : minConnectedHeight exec (e + k) ≤
          minConnectedHeight exec (e + k + 1) := by
        conv_rhs => unfold minConnectedHeight
        rw [if_neg (not_not.mpr hBad)]
      omega
    · have hSub :
          (Finset.Ico (e + 1) (e + 1 + (k + 1))).filter (fun s => ¬ bad s) ⊆
            insert (e + k + 1) ((Finset.Ico (e + 1) (e + 1 + k)).filter (fun s => ¬ bad s)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
        by_cases hEq : x = e + k + 1
        · exact Or.inl hEq
        · exact Or.inr ⟨⟨hx.1.1, by omega⟩, hx.2⟩
      have hCard : honestSlotsIn bad (e + 1) (k + 1) ≤ honestSlotsIn bad (e + 1) k + 1 := by
        unfold honestSlotsIn
        exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)
      obtain ⟨p, b, newId, ch, ki, hp, hProd⟩ :=
        hAll (e + k + 1) (by omega) (by omega) (by omega) hBad
      have hStepAll := dyn_honest_height_step exec (s := e + k + 1) (by omega) hBad hp hProd
      have hStep : minConnectedHeight exec (e + k) + 1 ≤
          minConnectedHeight exec (e + k + 1) := by
        obtain ⟨q, _, hqIn, _⟩ := exec.honest_mapped (e + k + 1) (by omega) hBad
        have hS_ne : { h : Nat | ∃ v : exec.Node,
            exec.inNet v (e + k + 1) ∧ (exec.postChain v (e + k + 1)).length = h }.Nonempty :=
          ⟨_, q, hqIn, rfl⟩
        obtain ⟨v, hvIn, hv⟩ := Nat.sInf_mem hS_ne
        have hvStep := hStepAll v hvIn
        simp only [Nat.add_sub_cancel] at hvStep
        have hMinEq : minConnectedHeight exec (e + k + 1) =
            (exec.postChain v (e + k + 1)).length := by
          unfold minConnectedHeight
          rw [if_pos hBad]
          exact hv.symm
        rcases hvStep with hgt | ⟨heq, _⟩
        · omega
        · omega
      omega

/-- Adversarial prefix height bound: requires `ChainInRecord exec.record c` and `ValidChain n c`. -/
lemma dyn_bad_prefix_height_upper_bound {n : Nat} {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    {c : Chain} (hV : ValidChain n c) (hRec : ChainInRecord exec.record c)
    {k_E k_F : Nat} {E F : Block}
    (hE : blockAt? c k_E = some E) (hF : blockAt? c k_F = some F)
    (hEF : k_E ≤ k_F)
    (hLastHon : ∀ k B, k_E < k → k ≤ k_F → blockAt? c k = some B → bad B.slot)
    (hE_hon : E = exec.genesis ∨ ¬ bad E.slot) :
    F.height + 1 ≤
      minConnectedHeight exec E.slot +
        (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card := by
  rcases hV with ⟨hSeq, hStrict, _, _⟩
  have hE_ht : E.height = k_E := hSeq hE
  have hF_ht : F.height = k_F := hSeq hF
  have hBase : E.height + 1 ≤ minConnectedHeight exec E.slot := by
    rcases hE_hon with hGen | hHon
    · rw [hGen]
      have hS_ne : { h : Nat | ∃ v : exec.Node, (exec.postChain v 0).length = h }.Nonempty :=
        ⟨_, Classical.arbitrary exec.Node, rfl⟩
      obtain ⟨v, hv⟩ := Nat.sInf_mem hS_ne
      have hInit := (exec.init_post v).2.2.1
      change (DynSyncExecution.genesis exec).height + 1 ≤
        minConnectedHeight exec (DynSyncExecution.genesis exec).slot
      have hEq : minConnectedHeight exec 0 =
          (exec.postChain v 0).length := hv.symm
      have hGh : (DynSyncExecution.genesis exec).height = 0 := rfl
      have hGs : (DynSyncExecution.genesis exec).slot = 0 := rfl
      rw [hGs]
      omega
    · cases hEs : E.slot with
      | zero =>
        have hS_ne : { h : Nat | ∃ v : exec.Node, (exec.postChain v 0).length = h }.Nonempty :=
          ⟨_, Classical.arbitrary exec.Node, rfl⟩
        obtain ⟨v, hv⟩ := Nat.sInf_mem hS_ne
        have hHon0 : ¬ bad 0 := by simpa [hEs] using hHon
        have hRec0 : E ∈ exec.record 0 := by simpa [hEs] using hRec hE
        have hInv := exec.honest_height_invariant 0 hHon0 E hRec0 v (fun h => by omega)
        have hEq : minConnectedHeight exec 0 = (exec.postChain v 0).length := hv.symm
        omega
      | succ s' =>
        have hGood : ¬ bad (s' + 1) := by simpa [hEs] using hHon
        obtain ⟨p, _, hpIn, _⟩ := exec.honest_mapped (s' + 1) (Nat.succ_pos s') hGood
        have hS_ne : { h : Nat | ∃ v : exec.Node,
            exec.inNet v (s' + 1) ∧ (exec.postChain v (s' + 1)).length = h }.Nonempty :=
          ⟨_, p, hpIn, rfl⟩
        obtain ⟨v, hvIn, hv⟩ := Nat.sInf_mem hS_ne
        have hRecS : E ∈ exec.record (s' + 1) := by simpa [hEs] using hRec hE
        have hInv := exec.honest_height_invariant (s' + 1) hGood E hRecS v (fun _ => hvIn)
        have hEq : minConnectedHeight exec (s' + 1) = (exec.postChain v (s' + 1)).length := by
          unfold minConnectedHeight
          rw [if_pos hGood]
          exact hv.symm
        omega
  have hDiff : ∀ (d : Nat) (F : Block),
      blockAt? c (k_E + d) = some F →
      (∀ k B, k_E < k → k ≤ k_E + d → blockAt? c k = some B → bad B.slot) →
      E.slot ≤ F.slot ∧ d ≤ (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card := by
    intro d
    induction d with
    | zero =>
      intro F hF _
      rw [Nat.add_zero] at hF
      rw [hE] at hF
      injection hF with hEF_eq
      subst hEF_eq
      exact ⟨le_refl _, Nat.zero_le _⟩
    | succ d ih =>
      intro F hF hLH
      have hkF_len : k_E + (d + 1) < c.length := by
        unfold blockAt? at hF
        exact (List.getElem?_eq_some_iff.mp hF).1
      cases hP : blockAt? c (k_E + d) with
      | none =>
        exfalso
        unfold blockAt? at hP
        have := List.getElem?_eq_none_iff.mp hP
        omega
      | some P =>
        have ihP := ih P hP (fun k B hk1 hk2 hB => hLH k B hk1 (by omega) hB)
        have hPF : P.slot < F.slot := strictSlots_lt hStrict hP hF (by omega)
        have hBadF : bad F.slot := hLH (k_E + (d + 1)) F (by omega) (le_refl _) hF
        have hSub :
            badSlotsIn bad (E.slot + 1) (P.slot - E.slot) ⊆
              badSlotsIn bad (E.slot + 1) (F.slot - E.slot) := by
          intro s hs
          unfold badSlotsIn at hs ⊢
          simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
          exact ⟨⟨hs.1.1, by omega⟩, hs.2⟩
        have hF_mem : F.slot ∈ badSlotsIn bad (E.slot + 1) (F.slot - E.slot) := by
          unfold badSlotsIn
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hBadF⟩
        have hF_notMem : F.slot ∉ badSlotsIn bad (E.slot + 1) (P.slot - E.slot) := by
          unfold badSlotsIn
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
        have hCardLt :
            (badSlotsIn bad (E.slot + 1) (P.slot - E.slot)).card <
              (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card :=
          Finset.card_lt_card ⟨hSub, fun hSup => hF_notMem (hSup hF_mem)⟩
        exact ⟨by omega, by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hEF
  have hd := (hDiff d F hF hLastHon).2
  omega

private lemma lsync_aux_budget_bounds {n : Nat} (hn : 4 ≤ n) :
    1 ≤ livenessBudget n ∧ 3 * livenessBudget n ≤ n - 1 := by
  unfold livenessBudget maxByzantine
  omega

private lemma lsync_aux_honest_add_bad (bad : ByzantineSlots) (a len : Nat) :
    honestSlotsIn bad a len + (badSlotsIn bad a len).card = len := by
  classical
  unfold honestSlotsIn badSlotsIn
  have hDisj : Disjoint
      ((Finset.Ico a (a + len)).filter fun s => ¬ bad s)
      ((Finset.Ico a (a + len)).filter fun s => bad s) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx1.2 hx2.2
  have hUnion :
      ((Finset.Ico a (a + len)).filter fun s => ¬ bad s) ∪
      ((Finset.Ico a (a + len)).filter fun s => bad s) =
      Finset.Ico a (a + len) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hDisj, hUnion, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma lsync_aux_honest_split (bad : ByzantineSlots) {a m b : Nat}
    (ham : a ≤ m) (hmb : m ≤ b) :
    honestSlotsIn bad a (b - a) =
      honestSlotsIn bad a (m - a) + honestSlotsIn bad m (b - m) := by
  classical
  unfold honestSlotsIn
  have hDisj : Disjoint
      ((Finset.Ico a (a + (m - a))).filter fun s => ¬ bad s)
      ((Finset.Ico m (m + (b - m))).filter fun s => ¬ bad s) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega
  have hUnion :
      ((Finset.Ico a (a + (m - a))).filter fun s => ¬ bad s) ∪
      ((Finset.Ico m (m + (b - m))).filter fun s => ¬ bad s) =
      (Finset.Ico a (a + (b - a))).filter fun s => ¬ bad s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro (⟨⟨h1, h2⟩, hn⟩ | ⟨⟨h1, h2⟩, hn⟩)
      · exact ⟨⟨h1, by omega⟩, hn⟩
      · exact ⟨⟨by omega, by omega⟩, hn⟩
    · rintro ⟨⟨h1, h2⟩, hn⟩
      by_cases hxm : x < m
      · exact Or.inl ⟨⟨h1, by omega⟩, hn⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hn⟩
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

private lemma lsync_aux_bad_split (bad : ByzantineSlots) {a m b : Nat}
    (ham : a ≤ m) (hmb : m ≤ b) :
    (badSlotsIn bad a (b - a)).card =
      (badSlotsIn bad a (m - a)).card + (badSlotsIn bad m (b - m)).card := by
  have h1 := lsync_aux_honest_add_bad bad a (b - a)
  have h2 := lsync_aux_honest_add_bad bad a (m - a)
  have h3 := lsync_aux_honest_add_bad bad m (b - m)
  have hs := lsync_aux_honest_split bad ham hmb
  omega

private lemma lsync_aux_bad_subset (bad : ByzantineSlots) {a1 l1 a2 l2 : Nat}
    (ha : a2 ≤ a1) (hl : a1 + l1 ≤ a2 + l2) :
    badSlotsIn bad a1 l1 ⊆ badSlotsIn bad a2 l2 := by
  intro s hs
  unfold badSlotsIn at hs ⊢
  simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
  exact ⟨⟨by omega, by omega⟩, hs.2⟩

private lemma lsync_aux_honest_mono (bad : ByzantineSlots) {a1 l1 a2 l2 : Nat}
    (ha : a2 ≤ a1) (hl : a1 + l1 ≤ a2 + l2) :
    honestSlotsIn bad a1 l1 ≤ honestSlotsIn bad a2 l2 := by
  unfold honestSlotsIn
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
  exact ⟨⟨by omega, by omega⟩, hs.2⟩

private lemma lsync_aux_post_le_pre {n : Nat} {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (v : exec.Honest) {s s' : Nat} (hss : s < s') :
    (exec.postChain v s).length < (exec.preChain v s').length ∨
    ((exec.preChain v s').length = (exec.postChain v s).length ∧
     tipSlotD (exec.postChain v s) ≤ tipSlotD (exec.preChain v s')) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hss
  have hd' : s' = s + 1 + d := by omega
  rw [hd']
  clear hss hd hd'
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact (exec.pre_step v s).2.2.2
  | succ d ih =>
    have h1 := ih
    have h2 := exec.pre_to_post v (s + 1 + d) (by omega)
    have h3 := (exec.pre_step v (s + 1 + d)).2.2.2
    rw [← Nat.add_assoc]
    try simp only [Nat.succ_eq_add_one]
    rcases h1 with hlt1 | ⟨heq1, htip1⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
    · rcases h2 with hlt2 | ⟨heq2, htip2⟩
      · rcases h3 with hlt3 | ⟨heq3, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases h3 with hlt3 | ⟨heq3, htip3⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩

private lemma lsync_aux_slot_le_tipSlotD {c : Chain} (hS : StrictSlots c)
    {k : Nat} {B : Block} (hk : blockAt? c k = some B) :
    B.slot ≤ tipSlotD c := by
  cases hLast : c.getLast? with
  | none =>
    exfalso
    have hNil := List.getLast?_eq_none_iff.mp hLast
    unfold blockAt? at hk
    simp [hNil] at hk
  | some tip =>
    have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hLast
    have hkLen : k < c.length := by
      unfold blockAt? at hk
      exact (List.getElem?_eq_some_iff.mp hk).1
    have hTipSlot : tipSlotD c = tip.slot := by simp [tipSlotD, hLast]
    rw [hTipSlot]
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hkLen) with hlt | heq
    · exact Nat.le_of_lt (strictSlots_lt hS hk hTipAt hlt)
    · rw [heq, Nat.pred_eq_sub_one, hTipAt] at hk
      injection hk with hEq
      rw [hEq]

private lemma lsync_aux_strict_range_card {c : Chain} (hS : StrictSlots c)
    {k0 lo hi : Nat} (hk0 : k0 ≤ c.length)
    (hBound : ∀ k B, k0 ≤ k → blockAt? c k = some B → lo ≤ B.slot ∧ B.slot < hi) :
    c.length - k0 ≤ hi - lo := by
  have hStep : ∀ d, k0 + d < c.length → ∀ B, blockAt? c (k0 + d) = some B →
      lo + d ≤ B.slot := by
    intro d
    induction d with
    | zero =>
      intro _ B hB
      rw [Nat.add_zero] at hB
      have := (hBound k0 B (le_refl _) hB).1
      omega
    | succ d ih =>
      intro hLen B hB
      have hPrevLen : k0 + d < c.length := by omega
      cases hP : blockAt? c (k0 + d) with
      | none =>
        exfalso
        unfold blockAt? at hP
        have := List.getElem?_eq_none_iff.mp hP
        omega
      | some P =>
        have h1 := ih hPrevLen P hP
        have h2 := strictSlots_lt hS hP hB (by omega)
        omega
  by_cases hEmpty : k0 = c.length
  · rw [hEmpty, Nat.sub_self]
    exact Nat.zero_le _
  · have hk0Lt : k0 < c.length := lt_of_le_of_ne hk0 hEmpty
    have hIdx : k0 + (c.length - k0 - 1) = c.length - 1 := by omega
    have hLastLt : k0 + (c.length - k0 - 1) < c.length := by omega
    cases hTip : blockAt? c (k0 + (c.length - k0 - 1)) with
    | none =>
      exfalso
      unfold blockAt? at hTip
      have := List.getElem?_eq_none_iff.mp hTip
      omega
    | some tip =>
      have hLo := hStep (c.length - k0 - 1) hLastLt tip hTip
      have hHi := (hBound (k0 + (c.length - k0 - 1)) tip (by omega) hTip).2
      omega

/-- Adoption-time `+1` jump lemma (boundary case for `2 * g(n) - 1`): if `[E.slot + 1, u - 1]`
    has 0 honest slots and `b = livenessBudget n` bad blocks ending at `F`, and `[u, u + n)` has `b`
    bad slots, then `cur` has an honest block `X` after `F` at `s_X ∈ [u, u + b - 1]`,
    boosting `H`. -/
lemma dyn_adoption_time_jump {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    {t u : Nat} (htPos : 1 ≤ t) (htHon : ¬ bad t) (huPos : 1 ≤ u)
    {p : exec.Node} (hp : exec.honestOf t (producerForSlot n t) = some p)
    (hPrev : ∀ s, 1 ≤ s → s < t → ¬ bad s → DynProdSucceeds exec s)
    (hNew : tipSlotD (exec.preChain p t) + 1 < u + n)
    (hMat : u + n ≤ t + 1)
    {k_E k_F : Nat} {E F : Block}
    (hE : blockAt? (exec.preChain p t) k_E = some E)
    (hF : blockAt? (exec.preChain p t) k_F = some F)
    (hFLast : F.slot < u ∧ ∀ k B, k_F < k → blockAt? (exec.preChain p t) k = some B → u ≤ B.slot)
    (hLastHon : ∀ k B, k_E < k → k ≤ k_F → blockAt? (exec.preChain p t) k = some B → bad B.slot)
    (hE_hon : E = exec.genesis ∨ ¬ bad E.slot)
    (hNoHon : honestSlotsIn bad (E.slot + 1) (u - 1 - E.slot) = 0)
    (hBadEF : k_F - k_E = livenessBudget n)
    (hBadU : (badSlotsIn bad u n).card = livenessBudget n)
    (hTightE : E.height + 1 = minConnectedHeight exec E.slot) :
    ∃ (k_X s_X : Nat) (X : Block),
      k_F < k_X ∧ blockAt? (exec.preChain p t) k_X = some X ∧
      X.slot = s_X ∧ u ≤ s_X ∧ s_X ≤ u + livenessBudget n - 1 ∧ ¬ bad s_X ∧
      minConnectedHeight exec E.slot +
        honestSlotsIn bad (E.slot + 1) (s_X - E.slot) + 1 ≤
        minConnectedHeight exec s_X := by
  classical
  set b := livenessBudget n
  have ⟨hbPos, hb3⟩ := lsync_aux_budget_bounds hn
  set cur := exec.preChain p t
  have hPreStep := exec.pre_step p (t - 1)
  rw [Nat.sub_add_cancel htPos] at hPreStep
  rcases hPreStep with ⟨hV_bool, _, hRec, hMonoStep⟩
  have hV : ValidChain n cur := validChain_sound hV_bool
  have ⟨hSeq, hStrict, hPar, _⟩ := hV
  have hEF_lt : k_E < k_F := by omega
  have hSlotEF : E.slot < F.slot := strictSlots_lt hStrict hE hF hEF_lt
  have hFu : F.slot ≤ u - 1 := by omega
  have hBadPrefix := dyn_bad_prefix_height_upper_bound exec hV hRec hE hF (by omega) hLastHon hE_hon
  have hE_ht : E.height = k_E := hSeq hE
  have hF_ht : F.height = k_F := hSeq hF
  have hBadF_ge : b ≤ (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card := by omega
  have hBadU1_ge : b ≤ (badSlotsIn bad (E.slot + 1) (u - 1 - E.slot)).card := by
    have hSub := lsync_aux_bad_subset bad (a1 := E.slot + 1) (l1 := F.slot - E.slot)
      (a2 := E.slot + 1) (l2 := u - 1 - E.slot) (le_refl _) (by omega)
    exact le_trans hBadF_ge (Finset.card_le_card hSub)
  have hAddU1 := lsync_aux_honest_add_bad bad (E.slot + 1) (u - 1 - E.slot)
  have hLenU1_ge : b ≤ u - 1 - E.slot := by omega
  have hLenU1_le : u - 1 - E.slot ≤ b := by
    by_contra hGt
    have hGt' : b + 1 ≤ u - 1 - E.slot := by omega
    set m := min (u - 1 - E.slot) n
    have hm_ge : b + 1 ≤ m := by omega
    have hm_le_n : m ≤ n := min_le_right _ _
    have hm_le_u : m ≤ u - 1 - E.slot := min_le_left _ _
    have hNoHonM : honestSlotsIn bad (E.slot + 1) m = 0 := by
      have hMono := lsync_aux_honest_mono bad (a1 := E.slot + 1) (l1 := m)
        (a2 := E.slot + 1) (l2 := u - 1 - E.slot) (le_refl _) (by omega)
      omega
    have hAddM := lsync_aux_honest_add_bad bad (E.slot + 1) m
    have hBadM : (badSlotsIn bad (E.slot + 1) m).card = m := by omega
    have hSubN := lsync_aux_bad_subset bad (a1 := E.slot + 1) (l1 := m)
      (a2 := E.slot + 1) (l2 := n) (le_refl _) (by omega)
    have hBud := hBudget (E.slot + 1)
    have hCard := Finset.card_le_card hSubN
    omega
  have hLenU1 : u - 1 - E.slot = b := by omega
  have hBadU1_eq : (badSlotsIn bad (E.slot + 1) b).card = b := by
    rw [← hLenU1]
    omega
  have hBadPrefixN : ∀ s, u ≤ s → s < u + n - b → ¬ bad s := by
    intro s hs1 hs2 hsBad
    have hSub1 : badSlotsIn bad (E.slot + 1) b ⊆ badSlotsIn bad (E.slot + 1) n :=
      lsync_aux_bad_subset bad (le_refl _) (by omega)
    have hsMem : s ∈ badSlotsIn bad (E.slot + 1) n := by
      unfold badSlotsIn
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hsBad⟩
    have hsNot : s ∉ badSlotsIn bad (E.slot + 1) b := by
      unfold badSlotsIn
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    have hLt := Finset.card_lt_card ⟨hSub1, fun h => hsNot (h hsMem)⟩
    have hBud := hBudget (E.slot + 1)
    omega
  have hBadTail : ∀ s, u + n - b ≤ s → s < u + n → bad s := by
    have hSubTail : badSlotsIn bad u n ⊆ Finset.Ico (u + n - b) (u + n) := by
      intro s hs
      unfold badSlotsIn at hs
      simp only [Finset.mem_filter, Finset.mem_Ico] at hs
      simp only [Finset.mem_Ico]
      by_contra hNot
      have hLt : s < u + n - b := by omega
      exact hBadPrefixN s hs.1.1 hLt hs.2
    have hCardTail : (Finset.Ico (u + n - b) (u + n)).card ≤ (badSlotsIn bad u n).card := by
      rw [Nat.card_Ico, hBadU]
      omega
    have hEq := Finset.eq_of_subset_of_card_le hSubTail hCardTail
    intro s hs1 hs2
    have hsMem : s ∈ badSlotsIn bad u n := by
      rw [hEq]
      exact Finset.mem_Ico.mpr ⟨hs1, hs2⟩
    unfold badSlotsIn at hsMem
    exact (Finset.mem_filter.mp hsMem).2
  have hu_n_le_t : u + n ≤ t := by
    by_contra hNot
    have htEq : t = u + n - 1 := by omega
    have hBadT : bad t := hBadTail t (by omega) (by omega)
    exact htHon hBadT
  have hHonT1 : honestSlotsIn bad (E.slot + 1) (t - 1 - E.slot) ≥ n - b := by
    have hSub : Finset.Ico u (u + n - b) ⊆
        (Finset.Ico (E.slot + 1) (E.slot + 1 + (t - 1 - E.slot))).filter fun s => ¬ bad s := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hBadPrefixN s hs.1 hs.2⟩
    have hCard := Finset.card_le_card hSub
    rw [Nat.card_Ico] at hCard
    unfold honestSlotsIn
    omega
  have hLowT1 : minConnectedHeight exec (t - 1) ≥
      minConnectedHeight exec E.slot + (n - b) := by
    have hLB := dyn_honest_height_lower_bound exec (e := E.slot) (w := t - 1) (by omega)
      (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
    omega
  have hCurLen : cur.length ≥ minConnectedHeight exec E.slot + (n - b) := by
    have hLastP : 1 ≤ lastHonest bad (t - 1) → exec.inNet p (lastHonest bad (t - 1)) :=
      (exec.honestOf_inNet_last t p htPos htHon hp).2
    have h1 : minConnectedHeight exec (t - 1) ≤ (exec.postChain p (t - 1)).length :=
      minConnectedHeight_le_of_inNet_lastHonest exec p (t - 1) hLastP
    have h2 : (exec.postChain p (t - 1)).length ≤ cur.length := by
      rcases hMonoStep with hlt | ⟨heq, _⟩
      · exact Nat.le_of_lt hlt
      · exact le_of_eq heq.symm
    omega
  have hkX_lt : k_F + 1 < cur.length := by omega
  cases hX : blockAt? cur (k_F + 1) with
  | none =>
    exfalso
    unfold blockAt? at hX
    have := List.getElem?_eq_none_iff.mp hX
    omega
  | some X =>
    set k_X := k_F + 1
    set s_X := X.slot with hs_X_def
    have hsX_ge_u : u ≤ s_X := hFLast.2 k_X X (by omega) hX
    have hsX_lt_un1 : s_X < u + n - 1 := by
      have hTipLe := lsync_aux_slot_le_tipSlotD hStrict hX
      omega
    have hNotTail : ¬ (u + n - b ≤ s_X) := by
      intro hGe
      have hBound : ∀ k B, k_X ≤ k → blockAt? cur k = some B →
          u + n - b ≤ B.slot ∧ B.slot < u + n - 1 := by
        intro k B hk hB
        have hSlotGe : s_X ≤ B.slot := by
          rcases lt_or_eq_of_le hk with hlt | heq
          · exact Nat.le_of_lt (strictSlots_lt hStrict hX hB hlt)
          · rw [← heq, hX] at hB
            injection hB with hEq
            rw [hs_X_def, hEq]
        have hSlotLt : B.slot < u + n - 1 := by
          have hTipLe := lsync_aux_slot_le_tipSlotD hStrict hB
          omega
        exact ⟨by omega, hSlotLt⟩
      have hCard := lsync_aux_strict_range_card hStrict (le_of_lt hkX_lt) hBound
      omega
    have hNotMid : ¬ (u + b ≤ s_X) := by
      intro hGe
      have hsX_lt : s_X < u + n - b := by omega
      have hsX_hon : ¬ bad s_X := hBadPrefixN s_X hsX_ge_u hsX_lt
      have hX_rec : X ∈ exec.record s_X := hRec hX
      obtain ⟨q, hq, _, _⟩ := exec.honest_mapped s_X (by omega) hsX_hon
      obtain ⟨newId, ch, ki, hProd⟩ :=
        exec.honest_record_from_pre s_X q X (by omega) hsX_hon hq hX_rec
      unfold produceBlock? at hProd
      rw [if_pos rfl] at hProd
      cases hPreLast : (exec.preChain q s_X).getLast? with
      | none => simp [hPreLast] at hProd
      | some P =>
        simp only [hPreLast] at hProd
        split at hProd
        · injection hProd with hXeq
          have hXprev_P : X.prev = some P.id := by
            rw [← hXeq]
            rfl
          have hParX := hPar hX
          rcases hParX with ⟨P', hP', hXprev_P'⟩
          rw [hF] at hP'
          injection hP' with hPF'
          rw [← hPF'] at hXprev_P'
          rw [hXprev_P] at hXprev_P'
          injection hXprev_P' with hIdEq
          have hPreStepQ := exec.pre_step q (s_X - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ s_X)] at hPreStepQ
          rcases hPreStepQ with ⟨hVq_bool, _, hRecQ, _⟩
          have hP_at : blockAt? (exec.preChain q s_X) ((exec.preChain q s_X).length - 1) = some P :=
            blockAt_getLast hPreLast
          have hP_rec : P ∈ exec.record P.slot := hRecQ hP_at
          have hF_rec : F ∈ exec.record F.slot := hRec hF
          have hPF : P = F := exec.idInjective P.slot F.slot hP_rec hF_rec hIdEq
          have hVq : ValidChain n (exec.preChain q s_X) := validChain_sound hVq_bool
          have hP_ht : P.height = (exec.preChain q s_X).length - 1 := hVq.1 hP_at
          have hPreQ_ne : 1 ≤ (exec.preChain q s_X).length := by
            unfold blockAt? at hP_at
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hP_at).1
          have hPreQ_len : (exec.preChain q s_X).length =
              minConnectedHeight exec E.slot + b := by
            rw [hPF] at hP_ht
            omega
          have hPreQ_tip : tipSlotD (exec.preChain q s_X) = F.slot := by
            simp [tipSlotD, hPreLast, hPF]
          have hF_slot_le : F.slot ≤ u - 1 := hFu
          set s' := s_X - 1
          have hs'_hon : ¬ bad s' := hBadPrefixN s' (by omega) (by omega)
          have hLastEq : lastHonest bad (s_X - 1) = s' := by
            obtain ⟨k, hk⟩ : ∃ k, s' = k + 1 := ⟨s' - 1, by omega⟩
            have hSub : s_X - 1 = k + 1 := by omega
            have hGoodK : ¬ bad (k + 1) := by rwa [← hk]
            rw [hSub, lastHonest, if_pos hGoodK, ← hk]
          have hq_s' : exec.inNet q s' := by
            have hLastQ := (exec.honestOf_inNet_last s_X q (by omega) hsX_hon hq).2
            rw [hLastEq] at hLastQ
            exact hLastQ (by omega)
          obtain ⟨p', b', nId', ch', ki', hp', hProd'⟩ :=
            hPrev s' (by omega) (by omega) hs'_hon
          have hStep' := dyn_honest_height_step exec (s := s') (by omega) hs'_hon hp' hProd' q hq_s'
          have hLB' := dyn_honest_height_lower_bound exec (e := E.slot) (w := s' - 1) (by omega)
            (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
          have hHon_s' : honestSlotsIn bad (E.slot + 1) (s' - 1 - E.slot) ≥ b - 1 := by
            have hSub : Finset.Ico u (u + b - 1) ⊆
                (Finset.Ico (E.slot + 1) (E.slot + 1 + (s' - 1 - E.slot))).filter
                  fun s => ¬ bad s := by
              intro s hs
              rw [Finset.mem_Ico] at hs
              rw [Finset.mem_filter, Finset.mem_Ico]
              exact ⟨⟨by omega, by omega⟩, hBadPrefixN s hs.1 (by omega)⟩
            have hCard := Finset.card_le_card hSub
            rw [Nat.card_Ico] at hCard
            unfold honestSlotsIn
            omega
          have hPostToPre := lsync_aux_dyn_post_le_pre exec q (s := s') (s' := s_X) (by omega)
          rcases hStep' with hGt' | ⟨hEq', hTip'⟩
          · rcases hPostToPre with hlt | ⟨heq, _⟩
            · omega
            · omega
          · rcases hPostToPre with hlt | ⟨heq, htip⟩
            · omega
            · omega
        · simp at hProd
    have hsX_le : s_X ≤ u + b - 1 := by omega
    have hsX_hon : ¬ bad s_X := hBadPrefixN s_X hsX_ge_u (by omega)
    have hX_ht : X.height = k_X := hSeq hX
    have hX_inv : X.height + 1 ≤ minConnectedHeight exec s_X := by
      obtain ⟨q, _, hqIn, _⟩ := exec.honest_mapped s_X (by omega) hsX_hon
      have hS_ne : { h : Nat | ∃ v : exec.Node,
          exec.inNet v s_X ∧ (exec.postChain v s_X).length = h }.Nonempty :=
        ⟨_, q, hqIn, rfl⟩
      obtain ⟨v, hvIn, hv⟩ := Nat.sInf_mem hS_ne
      have hInv := exec.honest_height_invariant s_X hsX_hon X (hRec hX) v (fun _ => hvIn)
      cases hsX_eq : s_X with
      | zero => omega
      | succ k =>
        have hMinEq : minConnectedHeight exec (k + 1) = (exec.postChain v (k + 1)).length := by
          unfold minConnectedHeight
          rw [if_pos (by simpa [hsX_eq] using hsX_hon)]
          simpa [hsX_eq] using hv.symm
        rw [hsX_eq] at hInv
        omega
    have hHon_sX : honestSlotsIn bad (E.slot + 1) (s_X - E.slot) ≤ b := by
      have hSplit := lsync_aux_honest_split bad (a := E.slot + 1) (m := u) (b := s_X + 1)
        (by omega) (by omega)
      have hAdd := lsync_aux_honest_add_bad bad u (s_X + 1 - u)
      have h1 : s_X + 1 - (E.slot + 1) = s_X - E.slot := by omega
      have h2 : u - (E.slot + 1) = u - 1 - E.slot := by omega
      rw [h1, h2] at hSplit
      omega
    refine ⟨k_X, s_X, X, by omega, hX, rfl, hsX_ge_u, hsX_le, hsX_hon, ?_⟩
    omega

private lemma lsync_aux_bad_le_honest {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots}
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad) (a len : Nat) :
    (badSlotsIn bad a len).card ≤ honestSlotsIn bad a len + livenessBudget n ∧
    (n ≤ len → (badSlotsIn bad a len).card ≤ honestSlotsIn bad a len) := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
    by_cases hLt : len < n
    · constructor
      · have hSub := lsync_aux_bad_subset bad (a1 := a) (l1 := len) (a2 := a) (l2 := n)
          (le_refl _) (by omega)
        have hCard := Finset.card_le_card hSub
        have hBud := hBudget a
        omega
      · intro hGe
        omega
    · have hGe : n ≤ len := by omega
      have hBadS := lsync_aux_bad_split bad (a := a) (m := a + n) (b := a + len)
        (by omega) (by omega)
      have hHonS := lsync_aux_honest_split bad (a := a) (m := a + n) (b := a + len)
        (by omega) (by omega)
      have hAddN := lsync_aux_honest_add_bad bad a n
      have hBudN := hBudget a
      have ⟨_, hb3⟩ := lsync_aux_budget_bounds hn
      have ihTail := (ih (len - n) (by omega) (a + n)).1
      have h1 : a + len - a = len := by omega
      have h2 : a + n - a = n := by omega
      have h3 : a + len - (a + n) = len - n := by omega
      rw [h1, h2, h3] at hBadS hHonS
      constructor
      · omega
      · intro _
        omega

private lemma lsync_aux_exists_last_le (c : Chain) (P : Block → Prop)
    (m : Nat) (hm : m < c.length)
    (h0 : ∃ B0, blockAt? c 0 = some B0 ∧ P B0) :
    ∃ k B, k ≤ m ∧ blockAt? c k = some B ∧ P B ∧
      ∀ k' B', k < k' → k' ≤ m → blockAt? c k' = some B' → ¬ P B' := by
  induction m with
  | zero =>
    rcases h0 with ⟨B0, hB0, hPB0⟩
    exact ⟨0, B0, le_refl _, hB0, hPB0, fun k' _ hk1 hk2 _ => by omega⟩
  | succ m ih =>
    by_cases hM : ∃ Bm, blockAt? c (m + 1) = some Bm ∧ P Bm
    · rcases hM with ⟨Bm, hBm, hPBm⟩
      exact ⟨m + 1, Bm, le_refl _, hBm, hPBm, fun k' _ hk1 hk2 _ => by omega⟩
    · rcases ih (Nat.lt_of_succ_lt hm) with ⟨k, B, hkm, hkB, hPB, hLast⟩
      refine ⟨k, B, by omega, hkB, hPB, ?_⟩
      intro k' B' hk1 hk2 hkB' hPB'
      by_cases hEq : k' = m + 1
      · subst hEq
        exact hM ⟨B', hkB', hPB'⟩
      · exact hLast k' B' hk1 (by omega) hkB' hPB'

private lemma lsync_aux_windowCount_ge_tail {c : Chain} (hS : StrictSlots c)
    {tip F : Block} (hTip : c.getLast? = some tip)
    {u n k_F : Nat} (hNew : tip.slot + 1 < u + n)
    (hF : blockAt? c k_F = some F)
    (hFLast : F.slot < u ∧ ∀ k B, k_F < k → blockAt? c k = some B → u ≤ B.slot) :
    c.length - (k_F + 1) ≤ windowCount c u n := by
  have hTake := List.take_append_drop (k_F + 1) c
  have hFilter : (c.drop (k_F + 1)).filter (blockInWindow u n) = c.drop (k_F + 1) := by
    rw [List.filter_eq_self]
    intro B hB
    rw [List.mem_iff_getElem] at hB
    rcases hB with ⟨i, hi, rfl⟩
    have hkLen : k_F + 1 + i < c.length := by
      rw [List.length_drop] at hi
      omega
    have hAt : blockAt? c (k_F + 1 + i) = some (c.drop (k_F + 1))[i] := by
      unfold blockAt?
      rw [List.getElem?_eq_getElem hkLen, List.getElem_drop]
    have hGe := hFLast.2 (k_F + 1 + i) _ (by omega) hAt
    have hLe := lsync_aux_slot_le_tipSlotD hS hAt
    have hTipSlot : tipSlotD c = tip.slot := by simp [tipSlotD, hTip]
    simp only [blockInWindow, decide_eq_true_eq, List.getElem_drop]
    simp only [List.getElem_drop] at hGe hLe
    exact ⟨hGe, by omega⟩
  unfold windowCount
  rw [← hTake, List.filter_append, List.length_append, hFilter, List.length_drop]
  simp only [List.length_append, List.length_drop, List.length_take]
  omega

private lemma lsync_aux_windowCount_ge_all {c : Chain} (hS : StrictSlots c)
    {tip : Block} (hTip : c.getLast? = some tip)
    {n : Nat} (hNew : tip.slot + 1 < n) :
    c.length ≤ windowCount c 0 n := by
  have hFilter : c.filter (blockInWindow 0 n) = c := by
    rw [List.filter_eq_self]
    intro B hB
    rw [List.mem_iff_getElem] at hB
    rcases hB with ⟨i, hi, rfl⟩
    have hAt : blockAt? c i = some ((c)[i]'hi) := by
      unfold blockAt?
      exact List.getElem?_eq_getElem hi
    have hLe := lsync_aux_slot_le_tipSlotD hS hAt
    have hTipSlot : tipSlotD c = tip.slot := by simp [tipSlotD, hTip]
    simp [blockInWindow]
    omega
  unfold windowCount
  rw [hFilter]

private lemma lsync_aux_windowCount_append_one (c : Chain) (b : Block) (u n : Nat) :
    windowCount c u n + (if u ≤ b.slot ∧ b.slot < u + n then 1 else 0) =
      windowCount (c ++ [b]) u n := by
  unfold windowCount
  rw [List.filter_append, List.length_append]
  by_cases h : u ≤ b.slot ∧ b.slot < u + n <;> simp [blockInWindow, h]

/-- Replaces `hCover` + `window_dense_of_honest_cover`: under synchrony, `selectChainT`, and
    `g(n) = livenessBudget n`, every newly matured window at honest `t ≥ 1` is quorum-dense. -/
theorem dyn_window_dense_of_synchrony
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    {t : Nat} (htPos : 1 ≤ t) (htHon : ¬ bad t)
    {p : exec.Node} (hp : exec.honestOf t (producerForSlot n t) = some p)
    (hPrev : ∀ s, 1 ≤ s → s < t → ¬ bad s → DynProdSucceeds exec s) :
    let cur := exec.preChain p t
    ∃ tip : Block, cur.getLast? = some tip ∧ tip.slot < t ∧
      ∀ (newId ch ki u : Nat), tip.slot + 1 < u + n → u + n ≤ t + 1 →
        quorum n ≤ windowCount (cur ++ [nextBlock t newId ch ki tip]) u n := by
  classical
  dsimp only
  have hHead := (exec.head_genesis p (t - 1)).2
  rw [Nat.sub_add_cancel htPos] at hHead
  have hPreStrict := exec.pre_honest_strict p (t - 1)
  rw [Nat.sub_add_cancel htPos] at hPreStrict
  have hPreStrict' := hPreStrict htHon
  set cur := exec.preChain p t
  cases hLast : cur.getLast? with
  | none =>
    exfalso
    have hNil := List.getLast?_eq_none_iff.mp hLast
    simp [hNil] at hHead
  | some tip =>
    have hTipSlot : tipSlotD cur = tip.slot := by simp [tipSlotD, hLast]
    have hTipLt : tip.slot < t := by omega
    refine ⟨tip, rfl, hTipLt, ?_⟩
    intro newId ch ki u hNew hMat
    have hPreStep := exec.pre_step p (t - 1)
    rw [Nat.sub_add_cancel htPos] at hPreStep
    rcases hPreStep with ⟨hV_bool, _, hRec, hMonoStep⟩
    have hV : ValidChain n cur := validChain_sound hV_bool
    have ⟨hSeq, hStrict, hPar, _⟩ := hV
    have hTightArith := arith_budget_tight hn
    have ⟨hbPos, hb3⟩ := lsync_aux_budget_bounds hn
    have hCurGeH : minConnectedHeight exec (t - 1) ≤ cur.length := by
      have hLastP : 1 ≤ lastHonest bad (t - 1) → exec.inNet p (lastHonest bad (t - 1)) :=
        (exec.honestOf_inNet_last t p htPos htHon hp).2
      have h1 : minConnectedHeight exec (t - 1) ≤
          (exec.postChain p (t - 1)).length :=
        minConnectedHeight_le_of_inNet_lastHonest exec p (t - 1) hLastP
      have h2 : (exec.postChain p (t - 1)).length ≤ cur.length := by
        rcases hMonoStep with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt
        · exact le_of_eq heq.symm
      omega
    have hH0 : 1 ≤ minConnectedHeight exec 0 := by
      have hS_ne : { h : Nat | ∃ v : exec.Node, (exec.postChain v 0).length = h }.Nonempty :=
        ⟨_, Classical.arbitrary exec.Node, rfl⟩
      obtain ⟨v, hv⟩ := Nat.sInf_mem hS_ne
      have hInit := (exec.init_post v).2.2.1
      change 1 ≤ minConnectedHeight exec 0
      have hEq : minConnectedHeight exec 0 =
          (exec.postChain v 0).length := hv.symm
      omega
    by_cases hu0 : u = 0
    · subst hu0
      have hNew0 : tip.slot + 1 < n := by omega
      have hWcAll := lsync_aux_windowCount_ge_all hStrict hLast hNew0
      have hWcApp := lsync_aux_windowCount_append_one cur (nextBlock t newId ch ki tip) 0 n
      have hNextSlot : (nextBlock t newId ch ki tip).slot = t := rfl
      have hBud0 := hBudget 0
      have hAdd0 := lsync_aux_honest_add_bad bad 0 n
      by_cases hEq : n = t + 1
      · have hLB := dyn_honest_height_lower_bound exec (e := 0) (w := t - 1) (by omega)
          (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
        have hSplit : honestSlotsIn bad 0 n ≤ 1 + honestSlotsIn bad 1 (t - 1) + 1 := by
          have hs1 := lsync_aux_honest_split bad (a := 0) (m := 1) (b := n) (by omega) (by omega)
          have hs2 :=
              lsync_aux_honest_split bad (a := 1) (m := t) (b := t + 1) (by omega) (by omega)
          have hAdd01 := lsync_aux_honest_add_bad bad 0 1
          have hAddT := lsync_aux_honest_add_bad bad t 1
          simp only [Nat.sub_zero] at hs1
          have hn1 : n - 1 = t := by omega
          rw [hn1] at hs1
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hs2
          omega
        rw [hNextSlot] at hWcApp
        have hIn : 0 ≤ t ∧ t < 0 + n := ⟨Nat.zero_le _, by omega⟩
        simp only [hIn, and_self, ↓reduceIte] at hWcApp
        simp only [Nat.zero_add, Nat.sub_zero] at hLB
        omega
      · have hLB := dyn_honest_height_lower_bound exec (e := 0) (w := n - 1) (by omega)
          (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
        have hLB2 := dyn_honest_height_lower_bound exec (e := n - 1) (w := t - 1) (by omega)
          (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
        have hSplit : honestSlotsIn bad 0 n ≤ 1 + honestSlotsIn bad 1 (n - 1) := by
          have hs1 := lsync_aux_honest_split bad (a := 0) (m := 1) (b := n) (by omega) (by omega)
          have hAdd01 := lsync_aux_honest_add_bad bad 0 1
          simp only [Nat.sub_zero] at hs1
          omega
        simp only [Nat.zero_add, Nat.sub_zero] at hLB
        omega
    · have huPos : 1 ≤ u := Nat.pos_of_ne_zero hu0
      have hHead' := (show cur.head? = some (genesisBlock exec.genesisId) from hHead)
      have hCurNeNil : cur ≠ [] := by
        intro hNil
        simp [hNil] at hHead'
      obtain ⟨g0, rest0, hCurEq0⟩ := List.exists_cons_of_ne_nil hCurNeNil
      rw [hCurEq0] at hHead'
      simp only [List.head?_cons, Option.some.injEq] at hHead'
      have hCurEq : cur = genesisBlock exec.genesisId :: rest0 := by
        rw [hCurEq0, hHead']
      have hCurNe : 0 < cur.length := by
        rw [hCurEq]; simp
      have hAt0 : blockAt? cur 0 = some exec.genesis := by
        rw [hCurEq]
        unfold blockAt?
        rfl
      obtain ⟨k_F, F, hkF_le, hF, hFlt, hFLast_aux⟩ :=
        lsync_aux_exists_last_le cur (fun B => B.slot < u) (cur.length - 1) (by omega)
          ⟨exec.genesis, hAt0,
              by change (DynSyncExecution.genesis exec).slot <
                  u; have hGs : (DynSyncExecution.genesis exec).slot = 0 := rfl; omega⟩
      have hFLast : F.slot < u ∧ ∀ k B, k_F < k → blockAt? cur k = some B → u ≤ B.slot := by
        refine ⟨hFlt, fun k B hk hB => ?_⟩
        have hkLen : k < cur.length := by
          unfold blockAt? at hB
          exact (List.getElem?_eq_some_iff.mp hB).1
        by_contra hNot
        exact hFLast_aux k B hk (by omega) hB (by omega)
      obtain ⟨k_E, E, hEF, hE, hE_hon, hLastHon_aux⟩ :=
        lsync_aux_exists_last_le cur (fun B => B = exec.genesis ∨ ¬ bad B.slot) k_F (by omega)
          ⟨exec.genesis, hAt0, Or.inl rfl⟩
      have hLastHon : ∀ k B, k_E < k → k ≤ k_F → blockAt? cur k = some B → bad B.slot := by
        intro k B hk1 hk2 hB
        by_contra hNot
        exact hLastHon_aux k B hk1 hk2 hB (Or.inr hNot)
      have hBadPrefix := dyn_bad_prefix_height_upper_bound exec hV hRec hE hF hEF hLastHon hE_hon
      have hE_ht : E.height = k_E := hSeq hE
      have hF_ht : F.height = k_F := hSeq hF
      have hStrictEF : E.slot ≤ F.slot := by
        rcases lt_or_eq_of_le hEF with hlt | heq
        · exact Nat.le_of_lt (strictSlots_lt hStrict hE hF hlt)
        · rw [heq, hF] at hE
          injection hE with hEq
          rw [hEq]
      have hBadSub : (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card ≤
          (badSlotsIn bad (E.slot + 1) (u - 1 - E.slot)).card := by
        apply Finset.card_le_card
        exact lsync_aux_bad_subset bad (le_refl _) (by omega)
      have hWcTail := lsync_aux_windowCount_ge_tail hStrict hLast hNew hF hFLast
      have hWcApp := lsync_aux_windowCount_append_one cur (nextBlock t newId ch ki tip) u n
      have hNextSlot : (nextBlock t newId ch ki tip).slot = t := rfl
      rw [hNextSlot] at hWcApp
      set delta := if u ≤ t ∧ t < u + n then 1 else 0
      have hHonBase : minConnectedHeight exec E.slot +
          honestSlotsIn bad (E.slot + 1) (u - 1 - E.slot) +
          honestSlotsIn bad u n ≤ cur.length + delta := by
        have hLB := dyn_honest_height_lower_bound exec (e := E.slot) (w := t - 1) (by omega)
          (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
        by_cases hEq : u + n = t + 1
        · have hIn : u ≤ t ∧ t < u + n := ⟨by omega, by omega⟩
          have hDelta : delta = 1 := if_pos hIn
          have hSplit1 := lsync_aux_honest_split bad (a := E.slot + 1) (m := u) (b := t)
            (by omega) (by omega)
          have hSplit2 := lsync_aux_honest_split bad (a := u) (m := t) (b := u + n)
            (by omega) (by omega)
          have hHonT : honestSlotsIn bad t 1 = 1 := by
            unfold honestSlotsIn
            have : (Finset.Ico t (t + 1)).filter (fun s => ¬ bad s) = {t} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨h1, h2⟩, _⟩; omega
              · intro hx; subst hx; exact ⟨⟨le_refl _, by omega⟩, htHon⟩
            rw [this, Finset.card_singleton]
          have ha1 : t - (E.slot + 1) = t - 1 - E.slot := by omega
          have ha2 : u - (E.slot + 1) = u - 1 - E.slot := by omega
          have ha3 : u + n - u = n := by omega
          have ha4 : u + n - t = 1 := by omega
          rw [ha1, ha2] at hSplit1
          rw [ha3, ha4] at hSplit2
          omega
        · have hSplit1 := lsync_aux_honest_split bad (a := E.slot + 1) (m := u) (b := u + n)
            (by omega) (by omega)
          have hMono := lsync_aux_honest_mono bad (a1 := E.slot + 1) (l1 := u + n - (E.slot + 1))
            (a2 := E.slot + 1) (l2 := t - 1 - E.slot) (le_refl _) (by omega)
          have ha2 : u - (E.slot + 1) = u - 1 - E.slot := by omega
          have ha3 : u + n - u = n := by omega
          rw [ha2, ha3] at hSplit1
          omega
      have hAddU := lsync_aux_honest_add_bad bad u n
      have hBudU := hBudget u
      by_cases hLong : n ≤ u - 1 - E.slot
      · have hBLH := (lsync_aux_bad_le_honest hn hBudget (E.slot + 1) (u - 1 - E.slot)).2 hLong
        omega
      · have hShort : u - 1 - E.slot < n := by omega
        have hSubN := lsync_aux_bad_subset bad (a1 := E.slot + 1) (l1 := u - 1 - E.slot)
          (a2 := E.slot + 1) (l2 := n) (le_refl _) (by omega)
        have hBudE := hBudget (E.slot + 1)
        have hB1 : (badSlotsIn bad (E.slot + 1) (u - 1 - E.slot)).card ≤ livenessBudget n :=
          le_trans (Finset.card_le_card hSubN) hBudE
        by_cases hBoundary :
            honestSlotsIn bad (E.slot + 1) (u - 1 - E.slot) = 0 ∧
            k_F - k_E = livenessBudget n ∧
            (badSlotsIn bad u n).card = livenessBudget n ∧
            E.height + 1 = minConnectedHeight exec E.slot
        · rcases hBoundary with ⟨hNoHon, hBadEF, hBadU, hTightE⟩
          have hNewTipD : tipSlotD cur + 1 < u + n := by
            rw [tipSlotD, hLast]
            exact hNew
          obtain ⟨k_X, s_X, X, _, hX, _, hsX_ge, hsX_le, hsX_hon, hJump⟩ :=
            dyn_adoption_time_jump hn exec hBudget htPos htHon huPos hp hPrev hNewTipD hMat
              hE hF hFLast hLastHon hE_hon hNoHon hBadEF hBadU hTightE
          have hsX_lt_t : s_X ≤ t - 1 := by omega
          have hLB_sX := dyn_honest_height_lower_bound exec (e := s_X) (w := t - 1) hsX_lt_t
            (fun s hs1 _ hs3 hsHon => hPrev s hs1 (by omega) hsHon)
          have hSplit_sX := lsync_aux_honest_split bad (a := E.slot + 1) (m := s_X + 1)
            (b := u + n) (by omega) (by omega)
          have ha1 : s_X + 1 - (E.slot + 1) = s_X - E.slot := by omega
          rw [ha1] at hSplit_sX
          by_cases hEq : u + n = t + 1
          · have hIn : u ≤ t ∧ t < u + n := ⟨by omega, by omega⟩
            have hDelta : delta = 1 := if_pos hIn
            have hSplit2 := lsync_aux_honest_split bad (a := s_X + 1) (m := t) (b := u + n)
              (by omega) (by omega)
            have hHonT : honestSlotsIn bad t 1 = 1 := by
              unfold honestSlotsIn
              have : (Finset.Ico t (t + 1)).filter (fun s => ¬ bad s) = {t} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨h1, h2⟩, _⟩; omega
                · intro hx; subst hx; exact ⟨⟨le_refl _, by omega⟩, htHon⟩
              rw [this, Finset.card_singleton]
            have ha2 : t - (s_X + 1) = t - 1 - s_X := by omega
            have ha3 : u + n - t = 1 := by omega
            rw [ha2, ha3] at hSplit2
            have hSplitU := lsync_aux_honest_split bad (a := E.slot + 1) (m := u) (b := u + n)
              (by omega) (by omega)
            have ha4 : u - (E.slot + 1) = u - 1 - E.slot := by omega
            have ha5 : u + n - u = n := by omega
            rw [ha4, ha5] at hSplitU
            omega
          · have hMono_sX := lsync_aux_honest_mono bad (a1 := s_X + 1) (l1 := u + n - (s_X + 1))
              (a2 := s_X + 1) (l2 := t - 1 - s_X) (le_refl _) (by omega)
            have hSplitU := lsync_aux_honest_split bad (a := E.slot + 1) (m := u) (b := u + n)
              (by omega) (by omega)
            have ha4 : u - (E.slot + 1) = u - 1 - E.slot := by omega
            have ha5 : u + n - u = n := by omega
            rw [ha4, ha5] at hSplitU
            omega
        · have hBaseE : E.height + 1 ≤ minConnectedHeight exec E.slot := by
            rcases hE_hon with hGen | hHon
            · rw [hGen]
              have hGh : (DynSyncExecution.genesis exec).height = 0 := rfl
              have hGs : (DynSyncExecution.genesis exec).slot = 0 := rfl
              rw [hGh, hGs]
              exact hH0
            · cases hEs : E.slot with
              | zero =>
                have hS_ne : { h : Nat | ∃ v : exec.Node, (exec.postChain v 0).length = h }.Nonempty :=
                  ⟨_, Classical.arbitrary exec.Node, rfl⟩
                obtain ⟨v, hv⟩ := Nat.sInf_mem hS_ne
                have hHon0 : ¬ bad 0 := by simpa [hEs] using hHon
                have hRec0 : E ∈ exec.record 0 := by simpa [hEs] using hRec hE
                have hInv := exec.honest_height_invariant 0 hHon0 E hRec0 v (fun h => by omega)
                have hEq : minConnectedHeight exec 0 = (exec.postChain v 0).length := hv.symm
                omega
              | succ s' =>
                have hGood : ¬ bad (s' + 1) := by simpa [hEs] using hHon
                obtain ⟨q, _, hqIn, _⟩ := exec.honest_mapped (s' + 1) (Nat.succ_pos s') hGood
                have hS_ne : { h : Nat | ∃ v : exec.Node,
                    exec.inNet v (s' + 1) ∧ (exec.postChain v (s' + 1)).length = h }.Nonempty :=
                  ⟨_, q, hqIn, rfl⟩
                obtain ⟨v, hvIn, hv⟩ := Nat.sInf_mem hS_ne
                have hRecS : E ∈ exec.record (s' + 1) := by simpa [hEs] using hRec hE
                have hInv := exec.honest_height_invariant (s' + 1) hGood E hRecS v (fun _ => hvIn)
                have hEq : minConnectedHeight exec (s' + 1) = (exec.postChain v (s' + 1)).length := by
                  unfold minConnectedHeight
                  rw [if_pos hGood]
                  exact hv.symm
                omega
          have hkEF_le : k_F - k_E ≤ (badSlotsIn bad (E.slot + 1) (F.slot - E.slot)).card := by
            have hDiff : ∀ (d : Nat) (F' : Block),
                blockAt? cur (k_E + d) = some F' →
                (∀ k B, k_E < k → k ≤ k_E + d → blockAt? cur k = some B → bad B.slot) →
                E.slot ≤ F'.slot ∧ d ≤ (badSlotsIn bad (E.slot + 1) (F'.slot - E.slot)).card := by
              intro d
              induction d with
              | zero =>
                intro F' hF' _
                rw [Nat.add_zero] at hF'
                rw [hE] at hF'
                injection hF' with hEqF
                rw [← hEqF]
                exact ⟨le_refl _, Nat.zero_le _⟩
              | succ d ih =>
                intro F' hF' hLH
                have hkF'_len : k_E + (d + 1) < cur.length := by
                  unfold blockAt? at hF'
                  exact (List.getElem?_eq_some_iff.mp hF').1
                cases hP : blockAt? cur (k_E + d) with
                | none =>
                  exfalso
                  unfold blockAt? at hP
                  have := List.getElem?_eq_none_iff.mp hP
                  omega
                | some P =>
                  have ihP := ih P hP (fun k B hk1 hk2 hB => hLH k B hk1 (by omega) hB)
                  have hPF' : P.slot < F'.slot := strictSlots_lt hStrict hP hF' (by omega)
                  have hBadF' : bad F'.slot := hLH (k_E + (d + 1)) F' (by omega) (le_refl _) hF'
                  have hSub :
                      badSlotsIn bad (E.slot + 1) (P.slot - E.slot) ⊆
                        badSlotsIn bad (E.slot + 1) (F'.slot - E.slot) :=
                    lsync_aux_bad_subset bad (le_refl _) (by omega)
                  have hF'_mem : F'.slot ∈ badSlotsIn bad (E.slot + 1) (F'.slot - E.slot) := by
                    unfold badSlotsIn
                    simp only [Finset.mem_filter, Finset.mem_Ico]
                    exact ⟨⟨by omega, by omega⟩, hBadF'⟩
                  have hF'_notMem : F'.slot ∉ badSlotsIn bad (E.slot + 1) (P.slot - E.slot) := by
                    unfold badSlotsIn
                    simp only [Finset.mem_filter, Finset.mem_Ico]
                    omega
                  have hCardLt :
                      (badSlotsIn bad (E.slot + 1) (P.slot - E.slot)).card <
                        (badSlotsIn bad (E.slot + 1) (F'.slot - E.slot)).card :=
                    Finset.card_lt_card ⟨hSub, fun hSup => hF'_notMem (hSup hF'_mem)⟩
                  exact ⟨by omega, by omega⟩
            have hkEq : k_E + (k_F - k_E) = k_F := by omega
            have hF' : blockAt? cur (k_E + (k_F - k_E)) = some F := by rw [hkEq]; exact hF
            exact (hDiff (k_F - k_E) F hF' (fun k B hk1 hk2 hB => hLastHon k B hk1 (by omega) hB)).2
          omega

private lemma lsync_aux_linksOk_append_one : ∀ (c : Chain) (b : Block),
    linksOk c = true →
    (∃ tip : Block, c.getLast? = some tip ∧ childOk tip b = true) →
    linksOk (c ++ [b]) = true := by
  intro c
  induction c with
  | nil =>
    intro b _ ⟨_, hTip, _⟩
    simp at hTip
  | cons x rest ih =>
    intro b hLinks ⟨tip, hTip, hChild⟩
    match rest, hTip with
    | [], hTip =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hTip
      subst hTip
      simp [linksOk, hChild]
    | y :: rest2, hTip =>
      simp only [linksOk, Bool.and_eq_true] at hLinks
      have hTip2 : (y :: rest2).getLast? = some tip := by
        rw [← List.getLast?_cons_cons (a := x)]
        exact hTip
      have ih2 := ih b hLinks.2 ⟨tip, hTip2, hChild⟩
      simp only [List.cons_append, linksOk, Bool.and_eq_true]
      exact ⟨hLinks.1, ih2⟩

private lemma lsync_aux_validChain_append_one {n : Nat} {c : Chain} {b tip : Block}
    (hValid : validChain n c = true)
    (hTipEq : c.getLast? = some tip)
    (hChild : childOk tip b = true)
    (hAllDense : ∀ u : Nat, u + n ≤ b.slot + 1 →
        windowDense n (c ++ [b]) u = true) :
    validChain n (c ++ [b]) = true := by
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, c = g :: rest := by
    cases c with
    | nil => simp at hTipEq
    | cons g rest => exact ⟨g, rest, rfl⟩
  rw [validChain, hTipEq, Bool.and_eq_true, Bool.and_eq_true] at hValid
  obtain ⟨⟨hGen, hLinks⟩, -⟩ := hValid
  have hLast : (g :: (rest ++ [b])).getLast? = some b := by
    change ((g :: rest) ++ [b]).getLast? = some b
    exact List.getLast?_concat
  change validChain n (g :: (rest ++ [b])) = true
  rw [validChain, hLast]
  change (genesisOk g && linksOk (g :: (rest ++ [b])) &&
        maturedWindowsDense n (g :: (rest ++ [b])) b.slot) = true
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hGen, ?_⟩, ?_⟩
  · exact lsync_aux_linksOk_append_one (g :: rest) b hLinks ⟨tip, hTipEq, hChild⟩
  · rw [maturedWindowsDense, List.all_eq_true]
    intro u hu
    have := List.mem_range.mp hu
    exact hAllDense u (by omega)

/-- Local liveness without `hCover`: at honest slot `t ≥ 1`, production succeeds
    for any `(newId ch ki)`. -/
theorem dyn_liveness_produce_block_sync
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    {t : Nat} (htPos : 1 ≤ t) (htHon : ¬ bad t)
    {p : exec.Node} (hp : exec.honestOf t (producerForSlot n t) = some p)
    (hPrev : ∀ s, 1 ≤ s → s < t → ¬ bad s → DynProdSucceeds exec s)
    (newId ch ki : Nat) :
    ∃ b : Block,
      produceBlock? n (producerForSlot n t) t newId ch ki (exec.preChain p t) = some b ∧
      validChain n (exec.preChain p t ++ [b]) = true ∧
      tipSlotD (exec.preChain p t ++ [b]) ≤ t := by
  set cur := exec.preChain p t
  obtain ⟨tip, hTipEq, hTipLt, hDense⟩ :=
    dyn_window_dense_of_synchrony hn exec hBudget htPos htHon hp hPrev
  set b := nextBlock t newId ch ki tip
  have hbSlot : b.slot = t := rfl
  have hChild : childOk tip b = true := by
    simp [childOk, b, nextBlock, hTipLt]
  have hPreStep := exec.pre_step p (t - 1)
  rw [Nat.sub_add_cancel htPos] at hPreStep
  have hValid : validChain n cur = true := hPreStep.1
  obtain ⟨-, -, -, hMat⟩ := validChain_sound hValid
  have hExtValid : validChain n (cur ++ [b]) = true := by
    refine lsync_aux_validChain_append_one hValid hTipEq hChild ?_
    intro u hu
    rw [windowDense, decide_eq_true_eq]
    by_cases hOld : u + n ≤ tip.slot + 1
    · have hTipAt : blockAt? cur (cur.length - 1) = some tip := blockAt_getLast hTipEq
      have hOldDense : quorum n ≤ windowCount cur u n := hMat hTipAt u hOld
      have hMono := lsync_aux_windowCount_append_one cur b u n
      omega
    · exact hDense newId ch ki u (by omega) (by omega)
  have hProd : produceBlock? n (producerForSlot n t) t newId ch ki cur = some b := by
    unfold produceBlock?
    rw [if_pos rfl, hTipEq]
    simp [b, hExtValid]
  have hTipExt : tipSlotD (cur ++ [b]) ≤ t := by
    have hLast : (cur ++ [b]).getLast? = some b := List.getLast?_concat
    simp [tipSlotD, hLast, hbSlot]
  exact ⟨b, hProd, hExtValid, hTipExt⟩

/-- Global liveness for `DynSyncExecution`: every honest slot `t ≥ 1` succeeds,
    all nodes' selected chains validate, and chain length grows by at least
    `1 + honestSlotsIn bad 1 t` for any node connected at `lastHonest bad t` (when `≥ 1`). -/
theorem dyn_liveness_global_sync
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ bad t → DynProdSucceeds exec t) ∧
      ∀ v : exec.Node,
        validChain n (exec.postChain v t) = true ∧
        ((1 ≤ lastHonest bad t → exec.inNet v (lastHonest bad t)) →
          (exec.postChain v t).length ≥ 1 + honestSlotsIn bad 1 t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hProdT : 1 ≤ t → ¬ bad t → DynProdSucceeds exec t := by
      intro htPos htHon
      obtain ⟨p, hp, _, _⟩ := exec.honest_mapped t htPos htHon
      have hPrev : ∀ s, 1 ≤ s → s < t → ¬ bad s → DynProdSucceeds exec s :=
        fun s hsPos hst hsHon => (ih s hst).1 hsPos hsHon
      obtain ⟨b, hProd, _, _⟩ :=
        dyn_liveness_produce_block_sync hn exec hBudget htPos htHon hp hPrev 0 0 0
      exact ⟨p, b, 0, 0, 0, hp, hProd⟩
    refine ⟨hProdT, ?_⟩
    intro v
    refine ⟨(exec.post_valid v t).1, ?_⟩
    intro hvLast
    have hMinLe : minConnectedHeight exec t ≤ (exec.postChain v t).length :=
      minConnectedHeight_le_of_inNet_lastHonest exec v t hvLast
    have hLB := dyn_honest_height_lower_bound exec (e := 0) (w := t) (Nat.zero_le t)
      (fun s hsPos _ hst hsHon => by
        rcases lt_or_eq_of_le hst with hlt | rfl
        · exact (ih s hlt).1 hsPos hsHon
        · exact hProdT hsPos hsHon)
    have hH0 : 1 ≤ minConnectedHeight exec 0 := by
      have hS_ne : { h : Nat | ∃ w : exec.Node, (exec.postChain w 0).length = h }.Nonempty :=
        ⟨_, Classical.arbitrary exec.Node, rfl⟩
      obtain ⟨w, hw⟩ := Nat.sInf_mem hS_ne
      have hInit := (exec.init_post w).2.2.1
      change 1 ≤ minConnectedHeight exec 0
      have hEq : minConnectedHeight exec 0 =
          (exec.postChain w 0).length := hw.symm
      omega
    rw [Nat.sub_zero, Nat.zero_add] at hLB
    omega

private lemma lsync_aux_blockAt_zero_of_head {c : Chain} {g : Block}
    (hHead : c.head? = some g) : blockAt? c 0 = some g := by
  cases c with
  | nil => simp at hHead
  | cons x xs =>
    simp at hHead
    subst hHead
    simp [blockAt?]

/-- A block at least `n` below both nodes' post-slot chain tips agrees across nodes and slots. -/
theorem dyn_sync_finality_cross
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    (v v' : exec.Node) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (exec.postChain v t).length)
    (hDeep' : k + n < (exec.postChain v' t').length) :
    blockAt? (exec.postChain v t) k = blockAt? (exec.postChain v' t') k := by
  have hn1 : 1 ≤ n := by omega
  have hBud : ByzantineBounded n bad := by
    intro u
    have hU := hBudget u
    unfold livenessBudget at hU
    omega
  have hValid : ValidChain n (exec.postChain v t) := validChain_sound (exec.post_valid v t).1
  have hValid' : ValidChain n (exec.postChain v' t') := validChain_sound (exec.post_valid v' t').1
  have hRec : ChainInRecord exec.record (exec.postChain v t) := (exec.post_valid v t).2.2
  have hRec' : ChainInRecord exec.record (exec.postChain v' t') := (exec.post_valid v' t').2.2
  have hGenesis : CommonPrefixUpTo (exec.postChain v t) (exec.postChain v' t') 0 := by
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    exact ⟨genesisBlock exec.genesisId,
      lsync_aux_blockAt_zero_of_head (exec.head_genesis v t).1,
      lsync_aux_blockAt_zero_of_head (exec.head_genesis v' t').1⟩
  cases hB : blockAt? (exec.postChain v t) k with
  | none =>
    exfalso
    unfold blockAt? at hB
    have := List.getElem?_eq_none_iff.mp hB
    omega
  | some B =>
    cases hB' : blockAt? (exec.postChain v' t') k with
    | none =>
      exfalso
      unfold blockAt? at hB'
      have := List.getElem?_eq_none_iff.mp hB'
      omega
    | some B' =>
      cases hD : blockAt? (exec.postChain v t) ((exec.postChain v t).length - 1) with
      | none =>
        exfalso
        unfold blockAt? at hD
        have := List.getElem?_eq_none_iff.mp hD
        omega
      | some D =>
        cases hD' : blockAt? (exec.postChain v' t') ((exec.postChain v' t').length - 1) with
        | none =>
          exfalso
          unfold blockAt? at hD'
          have := List.getElem?_eq_none_iff.mp hD'
          omega
        | some D' =>
          have hEq := deep_block_agreement_of_height_depth hn1 hBud
            exec.honestSlotsUnique exec.idInjective
            hValid hValid' hRec hRec' hGenesis hB hB' hD hD' (by omega) (by omega)
          rw [hEq]

/-- A block at least `n` below a node's chain tip at slot `t` stays at the same height at every later slot. -/
theorem dyn_sync_finality
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : DynSyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    (v : exec.Node) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (exec.postChain v t).length) :
    blockAt? (exec.postChain v t) k = blockAt? (exec.postChain v t') k :=
  have hLen := dyn_postChain_length_mono exec v ht
  dyn_sync_finality_cross hn exec hBudget v v t t' hDeep (by omega)

/-! ### Wrappers preserving the time-independent `SyncExecution` API -/

theorem liveness_produce_block_sync
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    {t : Nat} (htPos : 1 ≤ t) (htHon : ¬ bad t)
    {p : exec.Honest} (hp : exec.honestOf (producerForSlot n t) = some p)
    (hPrev : ∀ s, 1 ≤ s → s < t → ¬ bad s → ProdSucceeds exec s)
    (newId ch ki : Nat) :
    ∃ b : Block,
      produceBlock? n (producerForSlot n t) t newId ch ki (exec.preChain p t) = some b ∧
      validChain n (exec.preChain p t ++ [b]) = true ∧
      tipSlotD (exec.preChain p t ++ [b]) ≤ t :=
  dyn_liveness_produce_block_sync hn exec.toDyn hBudget htPos htHon hp
    (fun s hs1 hs2 hs3 => hPrev s hs1 hs2 hs3) newId ch ki

theorem liveness_global_sync
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ bad t → ProdSucceeds exec t) ∧
      ∀ v : exec.Honest,
        validChain n (exec.postChain v t) = true ∧
        (exec.postChain v t).length ≥ 1 + honestSlotsIn bad 1 t := by
  have hDyn := dyn_liveness_global_sync hn exec.toDyn hBudget
  intro t
  obtain ⟨hP, hV⟩ := hDyn t
  exact ⟨hP, fun v => let ⟨hv1, hv2⟩ := hV v; ⟨hv1, hv2 (fun _ => trivial)⟩⟩

lemma postChain_length_mono {n : Nat} {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (v : exec.Honest) {t t' : Nat} (ht : t ≤ t') :
    (exec.postChain v t).length ≤ (exec.postChain v t').length :=
  dyn_postChain_length_mono exec.toDyn v ht

theorem sync_finality_cross
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    (v v' : exec.Honest) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (exec.postChain v t).length)
    (hDeep' : k + n < (exec.postChain v' t').length) :
    blockAt? (exec.postChain v t) k = blockAt? (exec.postChain v' t') k :=
  dyn_sync_finality_cross hn exec.toDyn hBudget v v' t t' hDeep hDeep'

theorem sync_finality
    {n : Nat} (hn : 4 ≤ n) {bad : ByzantineSlots} (exec : SyncExecution n bad)
    (hBudget : ByzantineBoundedG (livenessBudget n) n bad)
    (v : exec.Honest) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (exec.postChain v t).length) :
    blockAt? (exec.postChain v t) k = blockAt? (exec.postChain v t') k :=
  dyn_sync_finality hn exec.toDyn hBudget v ht hDeep

end MoltPetit.Model
