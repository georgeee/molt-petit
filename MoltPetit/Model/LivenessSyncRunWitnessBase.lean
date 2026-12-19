import Spec.Model

/-!
# Witness chain base for timed synchronous liveness (`n = 4`, `bad s := s % 4 = 3`)

Concrete non-vacuity witness chain `wChain` with `n = 4` producers, slot `s % 4 = 3`
skipped as Byzantine (`wBad`), and `keyIndex := s / 4` (exercising key rotation,
scheduled pinning, lockstep rotation, and non-empty Byzantine slots at the exact
tight budget `livenessBudget 4 = 1`).
-/

namespace MoltPetit.Model.RunWitness

/-- Witness block for slot `s` (used for honest slots `s % 4 ≠ 3`). -/
def wBlk (s : Nat) : Block :=
  { slot := s
  , height := s - s / 4
  , prev := if s = 0 then none else some (if s % 4 = 0 then s - 2 else s - 1)
  , id := s
  , contentsHash := 0
  , keyIndex := s / 4 }

/-- Witness chain at the end of slot `t`: all `wBlk j` with `j ≤ t` and `j % 4 ≠ 3`. -/
def wChain : Nat → Chain
  | 0 => [wBlk 0]
  | t + 1 => if (t + 1) % 4 = 3 then wChain t else wChain t ++ [wBlk (t + 1)]

/-- Faulty slot predicate in the witness run: every slot `≡ 3 (mod 4)` is marked bad (nothing is produced or signed in these slots). -/
def wBad : ByzantineSlots := fun s => s % 4 = 3

/-! ### 1–4. Genesis, head, last, and tip slot -/

theorem wBlk_zero : wBlk 0 = genesisBlock 0 := rfl

theorem wChain_head (t : Nat) : (wChain t).head? = some (genesisBlock 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · exact ih
    · cases hc : wChain t with
      | nil => simp [hc] at ih
      | cons hd tl =>
        simp only [List.cons_append, List.head?_cons]
        simpa [hc] using ih

theorem wChain_getLast (t : Nat) :
    (wChain t).getLast? = some (wBlk (if t % 4 = 3 then t - 1 else t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · rename_i h3
      have ht : t % 4 ≠ 3 := by omega
      simp only [if_neg ht] at ih
      simpa [h3] using ih
    · rename_i hne
      simp [hne]

theorem wChain_tipSlot (t : Nat) :
    tipSlotD (wChain t) = if t % 4 = 3 then t - 1 else t := by
  simp [tipSlotD, wChain_getLast, wBlk]

/-! ### 5–6. Membership and length -/

theorem wChain_mem_iff {t : Nat} {B : Block} :
    B ∈ wChain t ↔ ∃ j ≤ t, j % 4 ≠ 3 ∧ B = wBlk j := by
  induction t with
  | zero =>
    constructor
    · intro h
      simp only [wChain, List.mem_singleton] at h
      exact ⟨0, le_rfl, by omega, h⟩
    · rintro ⟨j, hj, _, rfl⟩
      have : j = 0 := by omega
      subst this
      simp [wChain]
  | succ t ih =>
    unfold wChain
    split
    · rename_i h3
      rw [ih]
      constructor
      · rintro ⟨j, hj, hne, rfl⟩
        exact ⟨j, by omega, hne, rfl⟩
      · rintro ⟨j, hj, hne, rfl⟩
        have hlt : j ≤ t := by omega
        exact ⟨j, hlt, hne, rfl⟩
    · rename_i hne
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨j, hj, hjne, rfl⟩ | rfl)
        · exact ⟨j, by omega, hjne, rfl⟩
        · exact ⟨t + 1, le_rfl, hne, rfl⟩
      · rintro ⟨j, hj, hjne, rfl⟩
        by_cases hlt : j ≤ t
        · exact Or.inl ⟨j, hlt, hjne, rfl⟩
        · have heq : j = t + 1 := by omega
          subst heq
          exact Or.inr rfl

theorem wChain_length (t : Nat) : (wChain t).length = t + 1 - (t + 1) / 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · rename_i h3
      rw [ih]
      omega
    · rename_i hne
      rw [List.length_append, List.length_singleton, ih]
      omega

theorem wChain_length_mono {k t : Nat} (h : k ≤ t) :
    (wChain k).length ≤ (wChain t).length := by
  rw [wChain_length, wChain_length]
  omega

theorem wChain_length_lt {k t : Nat} (h : k < t) (hGood : t % 4 ≠ 3) :
    (wChain k).length < (wChain t).length := by
  rw [wChain_length, wChain_length]
  omega

/-! ### 7. Link validity -/

private theorem linksOk_append_singleton {c : Chain} {tip b : Block}
    (hl : linksOk c = true) (hlast : c.getLast? = some tip) (hch : childOk tip b = true) :
    linksOk (c ++ [b]) = true := by
  induction c with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [linksOk, hch]
    | cons d tl =>
      simp only [linksOk, Bool.and_eq_true] at hl
      simp only [List.getLast?_cons_cons] at hlast
      have hrec := ih hl.2 hlast
      simp only [List.cons_append, linksOk, Bool.and_eq_true]
      exact ⟨hl.1, hrec⟩

theorem wChain_linksOk (t : Nat) : linksOk (wChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · exact ih
    · rename_i hne
      refine linksOk_append_singleton ih (wChain_getLast t) ?_
      simp only [childOk, wBlk, decide_eq_true_eq, Nat.add_one_ne_zero, ↓reduceIte,
        Option.some.injEq]
      split <;> split <;> omega

/-! ### 8–9. Window density and chain validity -/

private theorem wChain_windowCount_eq (t u : Nat) :
    windowCount (wChain t) u 4 =
      ((Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4)).card := by
  induction t with
  | zero =>
    by_cases hu : u = 0
    · subst hu
      simp [windowCount, wChain, blockInWindow, wBlk, Finset.filter_singleton]
    · have h0 : ¬ u ≤ 0 := by omega
      simp [windowCount, wChain, blockInWindow, wBlk, Finset.filter_singleton, h0]
  | succ t ih =>
    have hnotmem : t + 1 ∉ (Finset.range (t + 1)).filter
        (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4) := by
      simp [Finset.mem_filter, Finset.mem_range]
    rw [Finset.range_add_one, Finset.filter_insert]
    unfold wChain
    split
    · rename_i h3
      have hpred : ¬ ((t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4) := by omega
      rw [if_neg hpred]
      exact ih
    · rename_i hne
      unfold windowCount at ih ⊢
      rw [List.filter_append, List.length_append, ih]
      by_cases hw : u ≤ t + 1 ∧ t + 1 < u + 4
      · have hpred : (t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4 := ⟨hne, hw⟩
        have hb : blockInWindow u 4 (wBlk (t + 1)) = true := by
          simp [blockInWindow, wBlk, hw]
        rw [if_pos hpred, Finset.card_insert_of_notMem hnotmem]
        simp [hb]
      · have hpred : ¬ ((t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4) := by tauto
        have hb : blockInWindow u 4 (wBlk (t + 1)) = false := by
          simp only [blockInWindow, wBlk, decide_eq_false_iff_not]
          exact hw
        rw [if_neg hpred]
        simp [hb]

theorem wChain_windowCount (t u : Nat) (hu : u + 4 ≤ tipSlotD (wChain t) + 1) :
    3 ≤ windowCount (wChain t) u 4 := by
  rw [wChain_tipSlot] at hu
  have hut : u + 4 ≤ t + 1 := by
    split at hu <;> omega
  rw [wChain_windowCount_eq]
  have hmem : u + (3 - u % 4) ∈ Finset.Ico u (u + 4) := by
    rw [Finset.mem_Ico]
    omega
  have hsub : (Finset.Ico u (u + 4)).erase (u + (3 - u % 4)) ⊆
      (Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4) := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  have hcard : ((Finset.Ico u (u + 4)).erase (u + (3 - u % 4))).card = 3 := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Ico]
    omega
  calc 3 = ((Finset.Ico u (u + 4)).erase (u + (3 - u % 4))).card := hcard.symm
    _ ≤ ((Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4)).card :=
        Finset.card_le_card hsub

theorem wChain_valid (t : Nat) : validChain 4 (wChain t) = true := by
  have hhead := wChain_head t
  cases hc : wChain t with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlinks : linksOk (genesisBlock 0 :: rest) = true := by
      simpa [hc] using wChain_linksOk t
    have hlast : (genesisBlock 0 :: rest).getLast? =
        some (wBlk (if t % 4 = 3 then t - 1 else t)) := by
      simpa [hc] using wChain_getLast t
    have hgen : genesisOk (genesisBlock 0) = true := rfl
    have hdense : maturedWindowsDense 4 (genesisBlock 0 :: rest)
        (wBlk (if t % 4 = 3 then t - 1 else t)).slot = true := by
      unfold maturedWindowsDense
      rw [List.all_eq_true]
      intro u hu
      rw [List.mem_range] at hu
      unfold windowDense
      rw [decide_eq_true_eq]
      have hwc : 3 ≤ windowCount (wChain t) u 4 := by
        apply wChain_windowCount t u
        rw [wChain_tipSlot]
        simp only [wBlk] at hu
        omega
      simpa [hc, quorum] using hwc
    simp only [validChain, hgen, hlinks, hlast, hdense, Bool.and_self]

/-! ### 10–14. Key-rotation, schedule-pinning, lockstep, rosterGen, and keyFloor -/

theorem wChain_rosterGen (t : Nat) : ∀ B ∈ wChain t, B.keyIndex = B.slot / 4 := by
  intro B hB
  rcases (wChain_mem_iff.mp hB) with ⟨j, _, _, rfl⟩
  rfl

private theorem keyMonoOk_append_singleton {n : Nat} {c : Chain} {b : Block}
    (hm : keyMonoOk n c = true)
    (hstep : ∀ a ∈ c, producerForSlot n a.slot = producerForSlot n b.slot →
      a.keyIndex ≤ b.keyIndex) :
    keyMonoOk n (c ++ [b]) = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    simp only [keyMonoOk, Bool.and_eq_true] at hm
    simp only [List.cons_append, keyMonoOk, Bool.and_eq_true, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨hm.1, ?_⟩, ih hm.2 (fun x hx => hstep x (List.mem_cons_of_mem a hx))⟩
    rw [decide_eq_true_eq]
    exact hstep a List.mem_cons_self

theorem wChain_keyMonoOk (t : Nat) : keyMonoOk 4 (wChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · exact ih
    · refine keyMonoOk_append_singleton ih ?_
      intro a ha _
      rcases (wChain_mem_iff.mp ha) with ⟨j, hj, _, rfl⟩
      simp only [wBlk]
      omega

theorem wChain_schedPinned (t : Nat) : schedPinned (fun s => s / 4) (wChain t) = true := by
  unfold schedPinned
  rw [List.all_eq_true]
  intro b hb
  rw [decide_eq_true_eq, wChain_rosterGen t b hb]

private theorem lockstepOk_append_singleton {n : Nat} {c : Chain} {b : Block}
    (hl : lockstepOk n c = true)
    (hstep : ∀ a ∈ c, (a.slot / n = b.slot / n → a.keyIndex = b.keyIndex) ∧
      a.keyIndex ≤ b.keyIndex) :
    lockstepOk n (c ++ [b]) = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    simp only [lockstepOk, Bool.and_eq_true] at hl
    simp only [List.cons_append, lockstepOk, Bool.and_eq_true, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨hl.1, ?_⟩, ih hl.2 (fun x hx => hstep x (List.mem_cons_of_mem a hx))⟩
    rw [decide_eq_true_eq]
    exact hstep a List.mem_cons_self

theorem wChain_lockstepOk (t : Nat) : lockstepOk 4 (wChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold wChain
    split
    · exact ih
    · refine lockstepOk_append_singleton ih ?_
      intro a ha
      rcases (wChain_mem_iff.mp ha) with ⟨j, hj, _, rfl⟩
      simp only [wBlk]
      constructor
      · intro hdiv; exact hdiv
      · omega

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, x ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    apply ih
    · exact max_le hinit (hl a List.mem_cons_self)
    · intro x hx
      exact hl x (List.mem_cons_of_mem a hx)

theorem wChain_keyFloor_le (t s : Nat) (h : t < s) :
    keyFloor 4 (wChain t) (s % 4) ≤ s / 4 := by
  unfold keyFloor
  apply foldl_max_le _ 0 (s / 4) (Nat.zero_le _)
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨B, hB, rfl⟩
  rw [List.mem_filter] at hB
  rcases (wChain_mem_iff.mp hB.1) with ⟨j, hj, _, rfl⟩
  simp only [wBlk]
  omega

/-! ### 15–16. Byzantine budget and honest block production -/

theorem wBad_budget : ByzantineBoundedG (livenessBudget 4) 4 wBad := by
  intro u
  have hsub : badSlotsIn wBad u 4 ⊆ {u + (3 - u % 4)} := by
    intro s hs
    simp only [badSlotsIn, wBad, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hs ⊢
    omega
  calc (badSlotsIn wBad u 4).card
      ≤ ({u + (3 - u % 4)} : Finset Nat).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _
    _ = livenessBudget 4 := rfl

theorem wChain_produce (s : Nat) (hs : 1 ≤ s) (hGood : s % 4 ≠ 3) :
    produceBlock? 4 (s % 4) s s 0 (s / 4) (wChain (s - 1)) = some (wBlk s) := by
  unfold produceBlock?
  have hprod : producerForSlot 4 s = s % 4 := rfl
  rw [if_pos hprod, wChain_getLast (s - 1)]
  dsimp only
  have hnext : nextBlock s s 0 (s / 4)
      (wBlk (if (s - 1) % 4 = 3 then s - 1 - 1 else s - 1)) = wBlk s := by
    unfold nextBlock wBlk
    dsimp only
    congr 1
    · split <;> omega
    · rw [if_neg (by omega : s ≠ 0)]
      congr 1
      split <;> split <;> omega
  rw [hnext]
  have hchain : wChain (s - 1) ++ [wBlk s] = wChain s := by
    cases s with
    | zero => omega
    | succ k =>
      change wChain k ++ [wBlk (k + 1)] =
        if (k + 1) % 4 = 3 then wChain k else wChain k ++ [wBlk (k + 1)]
      rw [if_neg hGood]
  rw [hchain, wChain_valid s]
  rfl

end MoltPetit.Model.RunWitness
