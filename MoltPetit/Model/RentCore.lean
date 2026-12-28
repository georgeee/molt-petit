import Mathlib

/-!
# MoltPetit — liveness with rentals: the counting core

Pure counting over sets of slots. No blocks, clocks, keys or signatures here.

For a good slot `x` (`1 ≤ x`, `¬ bad x`), `S x` is the set of slots filled on the chain that the
producer of `x` holds when it starts slot `x`, and `Hn x ⊆ S x` are the slots of that chain that
are good and carry the block their honest producer made. `RentFacts` lists what the argument
uses; `rent_core` concludes that extending the chain by slot `t` keeps every complete window dense.

`MoltPetit/Model/RentRun.lean` proves `RentFacts` for a timed run.
-/

namespace MoltPetit.Model.Rent

open Finset Classical

/-- Number of good slots in `[a, b)`. -/
noncomputable def gd (bad : ℕ → Prop) (a b : ℕ) : ℕ := ((Ico a b).filter fun s => ¬ bad s).card

/-- Number of bad slots in `[a, b)`. -/
noncomputable def bd (bad : ℕ → Prop) (a b : ℕ) : ℕ := ((Ico a b).filter fun s => bad s).card

lemma gd_add_bd (bad : ℕ → Prop) (a b : ℕ) : gd bad a b + bd bad a b = b - a := by
  have h := card_filter_add_card_filter_not (s := Ico a b) (fun s => bad s)
  rw [Nat.card_Ico] at h
  unfold gd bd
  omega

lemma gd_split (bad : ℕ → Prop) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    gd bad a c = gd bad a b + gd bad b c := by
  unfold gd
  rw [← Ico_union_Ico_eq_Ico hab hbc, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b c)

lemma gd_one (bad : ℕ → Prop) {b : ℕ} (hb : ¬ bad b) : gd bad b (b + 1) = 1 := by
  unfold gd
  rw [Nat.Ico_succ_singleton, filter_singleton, if_pos hb, card_singleton]

lemma gd_zero (bad : ℕ → Prop) {a b : ℕ} (h : ∀ z, a ≤ z → z < b → bad z) : gd bad a b = 0 := by
  unfold gd
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z hz hn
  exact hn (h z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2)

/-- If `[a, x)` has a good slot, it has a last one. -/
lemma exists_last_good (bad : ℕ → Prop) {a x : ℕ} (h : 1 ≤ gd bad a x) :
    ∃ g, a ≤ g ∧ g < x ∧ ¬ bad g ∧ ∀ z, g < z → z < x → bad z := by
  have hne : ((Ico a x).filter fun s => ¬ bad s).Nonempty := card_pos.mp h
  refine ⟨((Ico a x).filter fun s => ¬ bad s).max' hne, ?_, ?_, ?_, ?_⟩
  · exact (mem_Ico.mp (mem_filter.mp (max'_mem _ hne)).1).1
  · exact (mem_Ico.mp (mem_filter.mp (max'_mem _ hne)).1).2
  · exact (mem_filter.mp (max'_mem _ hne)).2
  · intro z hz hzx
    by_contra hb
    have hge : a ≤ z :=
      le_trans (mem_Ico.mp (mem_filter.mp (max'_mem _ hne)).1).1 (Nat.le_of_lt hz)
    have := le_max' ((Ico a x).filter fun s => ¬ bad s) z
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨hge, hzx⟩, hb⟩)
    omega

/-- Extending the chain of slot `t` by a block at `t` keeps all complete windows dense. -/
def Ok (n q : ℕ) (S : ℕ → Finset ℕ) (t : ℕ) : Prop :=
  ∀ u, u + n ≤ t + 1 → q ≤ ((insert t (S t)).filter fun z => u ≤ z ∧ z < u + n).card

/-- What the counting argument uses about the chains held by producers of good slots `x ≤ H`. -/
structure RentFacts (n q f H : ℕ) (bad : ℕ → Prop) (S Hn : ℕ → Finset ℕ) : Prop where
  /-- Genesis is on every chain. -/
  zero_mem : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → 0 ∈ S x
  /-- The held chain ends before `x`. -/
  lt_self : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ s ∈ S x, s < x
  /-- The held chain is valid: windows complete at one of its blocks are dense. -/
  dense : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ s ∈ S x, ∀ u, u + n ≤ s + 1 →
    q ≤ ((S x).filter fun z => u ≤ z ∧ z < u + n).card
  hon_mem : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ z ∈ Hn x, z ∈ S x ∧ 1 ≤ z ∧ ¬ bad z
  /-- Below an honest block, a chain is the chain its producer held. -/
  hon_slots : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ z ∈ Hn x, (S x).filter (· < z) = S z
  hon_hon : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ z ∈ Hn x, (Hn x).filter (· < z) = Hn z
  /-- Delivery and `Select`: the producer of `x` holds a chain at least as good as the one made in
      the last good slot `g` before `x`. -/
  grow : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ g, 1 ≤ g → g < x → ¬ bad g →
    (∀ z, g < z → z < x → bad z) → Ok n q S g →
    (S g).card + 1 < (S x).card ∨ ((S x).card = (S g).card + 1 ∧ ∃ s ∈ S x, g ≤ s)
  /-- Safety's exposure budget, for the window that ends at the tip of the held chain. -/
  budget : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ s ∈ S x, (∀ z ∈ S x, z ≤ s) → n ≤ s →
    ∃ E : Finset ℕ, E.card ≤ f ∧ ∀ z ∈ S x, s < z + n → z ∈ E ∨ bad z ∨ z ∈ Hn x
  /-- No replaced tip: if the held chain only ties with the chain made in the last good slot `g`,
      and ends at `g`, then its block at `g` is the honest one. -/
  tie : ∀ x, 1 ≤ x → x ≤ H → ¬ bad x → ∀ g, 1 ≤ g → g < x → ¬ bad g →
    (∀ z, g < z → z < x → bad z) → Ok n q S g →
    (S x).card = (S g).card + 1 → g ∈ S x → (∀ z ∈ S x, z ≤ g) → g ∈ Hn x

/-- Blocks up to and including `y`, for `y = 0` (genesis) or `y` an honest block. -/
noncomputable def base (S : ℕ → Finset ℕ) (y : ℕ) : ℕ := if y = 0 then 1 else (S y).card + 1

variable {n q f H : ℕ} {bad : ℕ → Prop} {S Hn : ℕ → Finset ℕ}

/-- Growth: every good slot adds at least one block. -/
lemma growth (F : RentFacts n q f H bad S Hn) {t : ℕ} (htH : t ≤ H)
    (hok : ∀ g, 1 ≤ g → g < t → ¬ bad g → Ok n q S g) :
    ∀ x, 1 ≤ x → x ≤ t → ¬ bad x → ∀ y, y < x → (y = 0 ∨ ¬ bad y) →
      base S y + gd bad (y + 1) x ≤ (S x).card := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx1 hxt hxb y hyx hy
    have hxH : x ≤ H := le_trans hxt htH
    by_cases hg : 1 ≤ gd bad (y + 1) x
    · obtain ⟨g, hg1, hgx, hgb, hglast⟩ := exists_last_good bad hg
      have hokg := hok g (by omega) (by omega) hgb
      have hgr := F.grow x hx1 hxH hxb g (by omega) hgx hgb hglast hokg
      have hIH := ih g hgx (by omega) (by omega) hgb y (by omega) hy
      have hs1 := gd_split bad (a := y + 1) (b := g) (c := x) (by omega) (by omega)
      have hs2 := gd_split bad (a := g) (b := g + 1) (c := x) (by omega) (by omega)
      have h1 := gd_one bad hgb
      have h0 : gd bad (g + 1) x = 0 := gd_zero bad (fun z hz hzx => hglast z (by omega) hzx)
      omega
    · have hz : gd bad (y + 1) x = 0 := by omega
      rcases hy with rfl | hyb
      · have : 0 < (S x).card := card_pos.mpr ⟨0, F.zero_mem x hx1 hxH hxb⟩
        simp only [base, if_true]
        omega
      · by_cases hy0 : y = 0
        · subst hy0
          have : 0 < (S x).card := card_pos.mpr ⟨0, F.zero_mem x hx1 hxH hxb⟩
          simp only [base, if_true]
          omega
        · have hlast : ∀ z, y < z → z < x → bad z := by
            intro z hz1 hz2
            by_contra hb
            have : 0 < gd bad (y + 1) x :=
              card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hz2⟩, hb⟩⟩
            omega
          have hgr := F.grow x hx1 hxH hxb y (by omega) hyx hyb hlast
            (hok y (by omega) (by omega) hyb)
          simp only [base, hy0, if_false]
          omega

/-- **Counting core.** With at most `β` bad slots and (through `RentFacts.budget`) at most `f`
exposed slots per window, every good slot's block keeps all complete windows dense. -/
theorem rent_core {β : ℕ} (F : RentFacts n q f H bad S Hn)
    (hβ : 1 ≤ β) (hq : q + 2 * β ≤ n + 1) (hfb : f + β < q)
    (hbad : ∀ u, u ≤ H → bd bad u (u + n) ≤ β) :
    ∀ t, 1 ≤ t → t ≤ H → ¬ bad t → Ok n q S t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
  intro ht1 htH htb u hu
  have hok : ∀ g, 1 ≤ g → g < t → ¬ bad g → Ok n q S g :=
    fun g h1 h2 h3 => ih g h2 h1 (by omega) h3
  have hgrow := growth F htH hok
  have hlt := F.lt_self t ht1 htH htb
  have h0t := F.zero_mem t ht1 htH htb
  -- windows already complete on the held chain
  by_cases hold : ∃ s ∈ S t, u + n ≤ s + 1
  · obtain ⟨s, hs, hsu⟩ := hold
    refine le_trans (F.dense t ht1 htH htb s hs u hsu) (card_le_card ?_)
    exact filter_subset_filter _ (subset_insert _ _)
  have hnew : ∀ s ∈ S t, s + 1 < u + n := by
    intro s hs
    by_contra hc
    exact hold ⟨s, hs, by omega⟩
  by_contra hlow
  have hlow : ((insert t (S t)).filter fun z => u ≤ z ∧ z < u + n).card < q := by omega
  have htS : t ∉ S t := fun h => lt_irrefl _ (hlt t h)
  -- the window's blocks: those of the held chain from `u` on, plus `t` if the window ends at `t`
  have hN : ((S t).filter fun z => u ≤ z).card + (if t < u + n then 1 else 0) =
      ((insert t (S t)).filter fun z => u ≤ z ∧ z < u + n).card := by
    have he : (S t).filter (fun z => u ≤ z ∧ z < u + n) = (S t).filter fun z => u ≤ z := by
      apply filter_congr
      intro z hz
      have := hnew z hz
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by omega⟩
    rw [filter_insert]
    split_ifs with h1 h2 h2
    · rw [card_insert_of_notMem (fun h => htS (mem_filter.mp h).1), he]
    · exact absurd ⟨by omega, h1⟩ h2
    · exact absurd h2.2 h1
    · rw [he, Nat.add_zero]
  have hsplit : ((S t).filter fun z => z < u).card + ((S t).filter fun z => u ≤ z).card =
      (S t).card := by
    have h := card_filter_add_card_filter_not (s := S t) (fun z => z < u)
    simpa only [not_lt] using h
  -- good slots of the window
  have hW : n - β ≤ gd bad u (u + n) := by
    have h1 := gd_add_bd bad u (u + n)
    have h2 := hbad u (by omega)
    omega
  have hWt : gd bad u (u + n) ≤ gd bad u t + (if t < u + n then 1 else 0) := by
    by_cases h : t < u + n
    · have he : u + n = t + 1 := by omega
      rw [if_pos h, he, gd_split bad (a := u) (b := t) (c := t + 1) (by omega) (by omega),
        gd_one bad htb]
    · rw [if_neg h, gd_split bad (a := u) (b := u + n) (c := t) (by omega) (by omega)]
      omega
  rcases Nat.eq_zero_or_pos u with hu0 | hu1
  · -- the first window
    subst hu0
    have hg := hgrow t ht1 le_rfl htb 0 (by omega) (Or.inl rfl)
    have hs := gd_split bad (a := 0) (b := 1) (c := t) (by omega) ht1
    have h01 : gd bad 0 1 ≤ 1 := by
      have := gd_add_bd bad 0 1
      omega
    have hz : ((S t).filter fun z => z < 0).card = 0 := by simp
    simp only [base, if_true, Nat.zero_add] at hg
    omega
  -- `y`: the last honest block below the window, or genesis
  obtain ⟨y, hyu, hyH, hylast⟩ : ∃ y, y < u ∧ (y = 0 ∨ y ∈ Hn t) ∧
      ∀ z ∈ Hn t, z < u → z ≤ y := by
    by_cases hne : ((Hn t).filter fun z => z < u).Nonempty
    · refine ⟨((Hn t).filter fun z => z < u).max' hne, ?_, Or.inr ?_, ?_⟩
      · exact (mem_filter.mp (max'_mem _ hne)).2
      · exact (mem_filter.mp (max'_mem _ hne)).1
      · exact fun z hz hzu => le_max' _ z (mem_filter.mpr ⟨hz, hzu⟩)
    · refine ⟨0, by omega, Or.inl rfl, fun z hz hzu => ?_⟩
      exact absurd ⟨z, mem_filter.mpr ⟨hz, hzu⟩⟩ hne
  -- `x`: the first honest block from the window's start on, or the new block
  obtain ⟨x, hux, hxt, hxb, hSx, hHx⟩ : ∃ x, u ≤ x ∧ x ≤ t ∧ ¬ bad x ∧
      (S t).filter (· < x) = S x ∧
      (∀ z ∈ Hn x, z ∈ Hn t ∧ z < u) := by
    by_cases hne : ((Hn t).filter fun z => u ≤ z).Nonempty
    · have hm := mem_filter.mp (min'_mem _ hne)
      have hmem := F.hon_mem t ht1 htH htb _ hm.1
      refine ⟨((Hn t).filter fun z => u ≤ z).min' hne, hm.2, Nat.le_of_lt (hlt _ hmem.1), hmem.2.2,
        F.hon_slots t ht1 htH htb _ hm.1, ?_⟩
      intro z hz
      rw [← F.hon_hon t ht1 htH htb _ hm.1] at hz
      have hz' := mem_filter.mp hz
      refine ⟨hz'.1, ?_⟩
      by_contra hzu
      have := min'_le _ z (mem_filter.mpr ⟨hz'.1, not_lt.mp hzu⟩)
      exact absurd hz'.2 (not_lt.mpr this)
    · refine ⟨t, by omega, le_rfl, htb, filter_true_of_mem hlt, ?_⟩
      intro z hz
      refine ⟨hz, ?_⟩
      by_contra hzu
      exact hne ⟨z, mem_filter.mpr ⟨hz, not_lt.mp hzu⟩⟩
  have hx1 : 1 ≤ x := by omega
  have hxH : x ≤ H := le_trans hxt htH
  have hyg : y = 0 ∨ ¬ bad y :=
    hyH.imp id (fun h => (F.hon_mem t ht1 htH htb y h).2.2)
  have hSxt : ∀ z, z ∈ S x ↔ z ∈ S t ∧ z < x := by
    intro z
    rw [← hSx, mem_filter]
  -- no honest block of the chain of `x` lies after `y`
  have hHy : ∀ z ∈ Hn x, z ≤ y := fun z hz => hylast z (hHx z hz).1 (hHx z hz).2
  -- blocks up to `y`
  have hbase : ((S t).filter fun z => z ≤ y).card = base S y := by
    rcases hyH with rfl | hyH
    · simp only [base, if_true]
      rw [card_eq_one]
      refine ⟨0, ?_⟩
      ext z
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => by omega
      · rintro rfl
        exact ⟨h0t, le_rfl⟩
    · have hm := F.hon_mem t ht1 htH htb y hyH
      have hy0 : y ≠ 0 := by omega
      simp only [base, hy0, if_false]
      rw [← F.hon_slots t ht1 htH htb y hyH]
      have : (S t).filter (fun z => z ≤ y) = insert y ((S t).filter (· < y)) := by
        ext z
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le h2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h1, h⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hm.1, le_rfl⟩
          · exact ⟨h1, Nat.le_of_lt h2⟩
      have hny : y ∉ (S t).filter (· < y) := fun h => lt_irrefl y (mem_filter.mp h).2
      rw [this, card_insert_of_notMem hny]
  -- `M`: blocks strictly between `y` and the window
  set M := (S t).filter fun z => y < z ∧ z < u with hM
  have hbelow : ((S t).filter fun z => z < u).card = base S y + M.card := by
    rw [← hbase, hM, ← card_union_of_disjoint]
    · congr 1
      ext z
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : z ≤ y
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, h3⟩
    · rw [disjoint_left]
      intro z h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2.1
      omega
  -- the attacker's stretch is shorter than a window
  have h0x : (S x).Nonempty := ⟨0, F.zero_mem x hx1 hxH hxb⟩
  set T := (S x).max' h0x with hT
  have hTmem : T ∈ S x := max'_mem _ _
  have hTmax : ∀ z ∈ S x, z ≤ T := fun z hz => le_max' _ z hz
  have hTx : T < x := F.lt_self x hx1 hxH hxb T hTmem
  have hstretch : T < y + n := by
    by_contra hc
    obtain ⟨E, hE, hcov⟩ := F.budget x hx1 hxH hxb T hTmem hTmax (by omega)
    have hd := F.dense x hx1 hxH hxb T hTmem (T + 1 - n) (by omega)
    have hsub : ((S x).filter fun z => T + 1 - n ≤ z ∧ z < T + 1 - n + n) ⊆
        E ∪ (Ico (T + 1 - n) (T + 1 - n + n)).filter fun s => bad s := by
      intro z hz
      obtain ⟨hz1, hz2, hz3⟩ := mem_filter.mp hz
      rcases hcov z hz1 (by omega) with h | h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hz2, hz3⟩, h⟩)
      · have := hHy z h
        omega
    have h1 := card_le_card hsub
    have h2 := card_union_le E ((Ico (T + 1 - n) (T + 1 - n + n)).filter fun s => bad s)
    have h3 : ((Ico (T + 1 - n) (T + 1 - n + n)).filter fun s => bad s).card ≤ β :=
      hbad (T + 1 - n) (by omega)
    omega
  have hyn : bd bad (y + 1) (y + 1 + n) ≤ β := hbad (y + 1) (by omega)
  -- filled bad slots between `y` and the window
  have hMx : ∀ z ∈ M, z ∈ S x := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hz
    exact (hSxt z).mpr ⟨h1, by omega⟩
  have hMb : (M.filter fun z => bad z) ⊆ (Ico (y + 1) (y + 1 + n)).filter fun s => bad s := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    have h3 := hTmax z (hMx z h1)
    have h4 := (mem_filter.mp h1).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩
  have hMbc : (M.filter fun z => bad z).card ≤ β := le_trans (card_le_card hMb) hyn
  have hMg : (M.filter fun z => ¬ bad z).card ≤ gd bad (y + 1) u := by
    apply card_le_card
    intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    have h4 := (mem_filter.mp h1).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩
  have hMs := card_filter_add_card_filter_not (s := M) (fun z => bad z)
  have hgt := hgrow t ht1 le_rfl htb y (by omega) hyg
  have hs1 := gd_split bad (a := y + 1) (b := u) (c := t) (by omega) (by omega)
  -- the count is at least `n - 2β`; from here on it is exactly that
  have hE2 : M.card = β + gd bad (y + 1) u := by omega
  have hMbe : (M.filter fun z => bad z).card = β := by omega
  have hE3 : (S t).card = base S y + gd bad (y + 1) t := by omega
  have hgx := hgrow x hx1 hxt hxb y (by omega) hyg
  have hE4 : (S x).card = base S y + gd bad (y + 1) x := by
    rcases Nat.eq_or_lt_of_le hxt with h | h
    · rw [h]
      exact hE3
    · have h1 := hgrow t ht1 le_rfl htb x h (Or.inr hxb)
      have h2 := gd_split bad (a := y + 1) (b := x) (c := t) (by omega) (by omega)
      have h3 := gd_split bad (a := x) (b := x + 1) (c := t) (by omega) (by omega)
      have h4 := gd_one bad hxb
      have hx0 : x ≠ 0 := by omega
      simp only [base, hx0, if_false] at h1
      simp only [base] at hE3 hgx ⊢
      omega
  have hs2 := gd_split bad (a := y + 1) (b := u) (c := x) (by omega) hux
  have hbaseM : base S y + M.card ≤ (S x).card := by
    rw [← hbelow]
    apply card_le_card
    intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    exact (hSxt z).mpr ⟨h1, by omega⟩
  -- the last good slot before `x`
  obtain ⟨g, hgy, hgltx, hgb, hglast⟩ := exists_last_good bad (a := y + 1) (x := x) (by omega)
  have hokg := hok g (by omega) (by omega) hgb
  have hgg := hgrow g (by omega) (by omega) hgb y (by omega) hyg
  have hs3 := gd_split bad (a := y + 1) (b := g) (c := x) (by omega) (by omega)
  have hs4 := gd_split bad (a := g) (b := g + 1) (c := x) (by omega) (by omega)
  have hs5 := gd_one bad hgb
  have hs6 : gd bad (g + 1) x = 0 := gd_zero bad (fun z hz hzx => hglast z (by omega) hzx)
  have hgr := F.grow x hx1 hxH hxb g (by omega) hgltx hgb hglast hokg
  obtain ⟨htie, s, hs, hgs⟩ : (S x).card = (S g).card + 1 ∧ ∃ s ∈ S x, g ≤ s := by
    rcases hgr with h | h
    · omega
    · exact h
  have hgT : g ≤ T := le_trans hgs (hTmax s hs)
  by_cases hTu : T < u
  · -- the held chain ends before the window: no good slot is left in `[u, x)`
    have h0 : gd bad u x = 0 := gd_zero bad (fun z hz hzx => hglast z (by omega) hzx)
    omega
  · -- the tip lies in the window: it is at the good slot `g`, but it is not the honest block
    have hTb : ¬ bad T := by
      intro hb
      have hsub : insert T (M.filter fun z => bad z) ⊆
          (Ico (y + 1) (y + 1 + n)).filter fun s => bad s := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hb⟩
        · exact hMb hz
      have hTn : T ∉ M.filter fun z => bad z := by
        intro h
        exact hTu (mem_filter.mp (mem_filter.mp h).1).2.2
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hTn, hMbe] at h1
      have h2 : ((Ico (y + 1) (y + 1 + n)).filter fun s => bad s).card ≤ β := hyn
      omega
    have hTg : T = g := by
      by_contra hne
      exact hTb (hglast T (by omega) hTx)
    have hgH : g ∈ Hn x :=
      F.tie x hx1 hxH hxb g (by omega) hgltx hgb hglast hokg htie (hTg ▸ hTmem)
        (fun z hz => hTg ▸ hTmax z hz)
    have := hHy g hgH
    omega

end MoltPetit.Model.Rent
