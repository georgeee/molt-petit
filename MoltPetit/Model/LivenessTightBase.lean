import Spec.Model

/-!
# Tightness Counterexample Base for `livenessBudget` (`n ≥ 6`, Attack B: Fresh-Tip Tie-Break)

Arithmetic characterization of `livenessBudget n = min (maxByzantine n) ((n + 3) / 6)`,
the periodic Byzantine seat schedule `attackBad n` with `attackB n = livenessBudget n + 1`
bad slots per `n`-slot window, and the parametric Attack B chain family (`targetChain n spec t`)
that halts permanently at `t_halt = n + attackB n` for every `Δ : Nat` and every sound `ModeSpec n`.
-/

namespace MoltPetit.Model.LivenessTight

/-! ### 1. Arithmetic Characterization (`n ≥ 4`) -/

/-- The over-budget parameter `b = livenessBudget n + 1`. -/
abbrev attackB (n : Nat) : Nat := livenessBudget n + 1

theorem livenessBudget_eq_div6 {n : Nat} (hn : 4 ≤ n) :
    livenessBudget n = (n + 3) / 6 := by
  unfold livenessBudget maxByzantine
  omega

theorem attackB_eq {n : Nat} (hn : 4 ≤ n) :
    attackB n = (n + 3) / 6 + 1 := by
  unfold attackB
  rw [livenessBudget_eq_div6 hn]

theorem two_le_attackB {n : Nat} (hn : 4 ≤ n) : 2 ≤ attackB n := by
  rw [attackB_eq hn]
  omega

theorem attackB_le_fmax {n : Nat} (hn7 : 7 ≤ n) (hne9 : n ≠ 9) :
    attackB n ≤ maxByzantine n := by
  rw [attackB_eq (by omega)]
  unfold maxByzantine
  omega

theorem attackB_deficit_lt_quorum {n : Nat} (hn : 4 ≤ n) :
    n - (2 * attackB n - 1) < quorum n := by
  rw [attackB_eq hn]
  unfold quorum
  omega

theorem attackB_le_cmax {n : Nat} (hn : 4 ≤ n) :
    attackB n ≤ cmax n := by
  rw [attackB_eq hn]
  unfold cmax quorum
  rw [livenessBudget_eq_div6 hn]
  split_ifs <;> omega

theorem two_attackB_add_two_le {n : Nat} (hn : 6 ≤ n) :
    2 * attackB n + 2 ≤ n := by
  rw [attackB_eq (by omega)]
  omega

theorem sub_attackB_ge_quorum {n : Nat} (hn : 6 ≤ n) :
    quorum n ≤ n - attackB n := by
  rw [attackB_eq (by omega)]
  unfold quorum
  omega

/-! ### 2. Periodic Bad-Seat Schedule and Budget Bounds -/

/-- Bad seats in `0 .. n - 1`: `{1, ..., b - 1} ∪ {2b}`. -/
def isBadSeat (n i : Nat) : Bool :=
  (1 ≤ i && i < attackB n) || (i == 2 * attackB n)

/-- Periodic Byzantine slot predicate for Attack B. -/
def attackBad (n : Nat) : ByzantineSlots :=
  fun s => isBadSeat n (s % n) = true

lemma mod_injOn_Ico {u n : Nat} (hn : 0 < n) :
    Set.InjOn (fun s => s % n) (Finset.Ico u (u + n) : Set Nat) := by
  intro a ha b hb hmod
  simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
  have hdiv_eq : ∀ x y : Nat, x ≤ y → x % n = y % n → y < x + n → x = y := by
    intro x y hxy hxy_mod hlt
    have hx_eq : (x / n) * n + x % n = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x n
    have hy_eq : (y / n) * n + y % n = y := by rw [Nat.mul_comm]; exact Nat.div_add_mod y n
    have hdiv : x / n ≤ y / n := Nat.div_le_div_right hxy
    have hmul_le : (x / n) * n ≤ (y / n) * n := Nat.mul_le_mul_right n hdiv
    have hdiff : y - x = (y / n - x / n) * n := by
      rw [Nat.sub_mul]
      omega
    have hq0 : y / n - x / n = 0 := by
      by_contra hne
      have h1 : 1 ≤ y / n - x / n := Nat.pos_of_ne_zero hne
      have hmul : n ≤ (y / n - x / n) * n := Nat.le_mul_of_pos_left n h1
      omega
    rw [hq0, Nat.zero_mul] at hdiff
    omega
  rcases le_total a b with hab | hba
  · exact hdiv_eq a b hab hmod (by omega)
  · exact (hdiv_eq b a hba hmod.symm (by omega)).symm

theorem attackBad_boundedG {n : Nat} (hn : 6 ≤ n) :
    ByzantineBoundedG (attackB n) n (attackBad n) := by
  classical
  intro u
  let S : Finset Nat := badSlotsIn (attackBad n) u n
  have hInj : Set.InjOn (fun s => s % n) (S : Set Nat) := by
    intro a ha b hb hmod
    apply mod_injOn_Ico (by omega : 0 < n)
    · exact Finset.mem_coe.mpr (Finset.filter_subset _ _ ha)
    · exact Finset.mem_coe.mpr (Finset.filter_subset _ _ hb)
    · exact hmod
  let T : Finset Nat := Finset.Ico 1 (attackB n) ∪ {2 * attackB n}
  have hMaps : Set.MapsTo (fun s => s % n) (S : Set Nat) (T : Set Nat) := by
    intro s hs
    simp only [S, badSlotsIn, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico,
      attackBad, isBadSeat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hs
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    exact hs.2
  have hCard : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hMaps hInj
  have hT : T.card ≤ attackB n := by
    calc T.card
        ≤ (Finset.Ico 1 (attackB n)).card + ({2 * attackB n} : Finset Nat).card :=
          Finset.card_union_le _ _
      _ = (attackB n - 1) + 1 := by simp
      _ = attackB n := by
          have hb := two_le_attackB (by omega : 4 ≤ n)
          omega
  exact hCard.trans hT

theorem attackBad_byzantineBounded {n : Nat} (hn7 : 7 ≤ n) (hne9 : n ≠ 9) :
    ByzantineBounded n (attackBad n) := by
  intro u
  exact (attackBad_boundedG (by omega : 6 ≤ n) u).trans (attackB_le_fmax hn7 hne9)

theorem attackBad_exposureBounded {n : Nat} (hn7 : 7 ≤ n) (hne9 : n ≠ 9) (ℓ φ : Nat) :
    ExposureBounded n ℓ φ (fun slot _ => attackBad n slot) := by
  classical
  intro v
  have hsub :
      (Finset.Ico v (v + n)).filter (fun s => ∃ r, v ≤ r + ℓ ∧ r < v + n + φ ∧ attackBad n s) ⊆
      badSlotsIn (attackBad n) v n := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico, badSlotsIn] at hs ⊢
    rcases hs with ⟨hv, _, _, _, hbad⟩
    exact ⟨hv, hbad⟩
  exact (Finset.card_le_card hsub).trans (attackBad_byzantineBounded hn7 hne9 v)

theorem attackBad_halt_honest {n : Nat} (hn : 6 ≤ n) :
    ¬ attackBad n (n + attackB n) := by
  have h2b := two_attackB_add_two_le hn
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have hmod : (n + attackB n) % n = attackB n := by
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [attackBad, hmod, isBadSeat, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  omega

theorem honestSlotsIn_ge_of_ge_halt {n t : Nat} (hn : 6 ≤ n) (ht : n + attackB n ≤ t) :
    n - attackB n + 1 ≤ honestSlotsIn (attackBad n) 1 t := by
  classical
  have h2b := two_attackB_add_two_le hn
  have hb := two_le_attackB (by omega : 4 ≤ n)
  let Hn := (Finset.Ico 1 (1 + n)).filter (fun s => ¬ attackBad n s)
  let Bn := badSlotsIn (attackBad n) 1 n
  have hpart : Hn.card + Bn.card = (Finset.Ico 1 (1 + n)).card := by
    have h0 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 (1 + n))
      (p := fun s => attackBad n s)
    dsimp only [Hn, Bn, badSlotsIn]
    omega
  have hBn : Bn.card ≤ attackB n := attackBad_boundedG hn 1
  have hHn : n - attackB n ≤ Hn.card := by
    have hIco : (Finset.Ico 1 (1 + n)).card = n := by simp
    omega
  have hHaltMem : n + attackB n ∉ Hn := by
    simp only [Hn, Finset.mem_filter, Finset.mem_Ico]
    omega
  have hSub : insert (n + attackB n) Hn ⊆
      (Finset.Ico 1 (1 + t)).filter (fun s => ¬ attackBad n s) := by
    intro s hs
    simp only [Finset.mem_insert, Hn, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
    rcases hs with rfl | ⟨hsIco, hGood⟩
    · exact ⟨⟨by omega, by omega⟩, attackBad_halt_honest hn⟩
    · exact ⟨⟨hsIco.1, by omega⟩, hGood⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hHaltMem] at hCard
  unfold honestSlotsIn
  omega

/-! ### 3. Parametric Attack B Chain Family -/

/-- Extend a non-empty chain `c` at slot `s` using `spec.chooseKi`. -/
def extChain {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain) : Chain :=
  match c.getLast? with
  | some tip => c ++ [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s c) tip]
  | none => c

/-- Adversarial prefix chain `[G, A_1, ..., A_k]` on slots `0, 1, ..., k`. -/
def aPrefChain (n : Nat) (spec : ModeSpec n) : Nat → Chain
  | 0 => [genesisBlock 0]
  | k + 1 => extChain spec (k + 1) (aPrefChain n spec k)

/-- Adversarial fork `[G, A_1, ..., A_{b-1}, A_{2b}]` released at slot `2b`. -/
def aChain (n : Nat) (spec : ModeSpec n) : Chain :=
  extChain spec (2 * attackB n) (aPrefChain n spec (attackB n - 1))

/-- Honest competing chain `[G, H_b, ..., H_{b+k-1}]` for `k ≤ b`. -/
def hChain (n : Nat) (spec : ModeSpec n) : Nat → Chain
  | 0 => [genesisBlock 0]
  | k + 1 => extChain spec (attackB n + k) (hChain n spec k)

/-- Surviving chain extending `aChain` through slots `2b + 1, ..., 2b + k`. -/
def survChain (n : Nat) (spec : ModeSpec n) : Nat → Chain
  | 0 => aChain n spec
  | k + 1 => extChain spec (2 * attackB n + k + 1) (survChain n spec k)

/-- Honest nodes' `postChain` at the end of slot `t`. -/
def targetChain (n : Nat) (spec : ModeSpec n) (t : Nat) : Chain :=
  if t < attackB n then [genesisBlock 0]
  else if t < 2 * attackB n then hChain n spec (t - attackB n + 1)
  else if t ≤ n then survChain n spec (t - 2 * attackB n)
  else survChain n spec (n - 2 * attackB n)

/-- Unique block produced at slot `s` in the Attack B run (for `s ≤ n`). -/
def attackBlk (n : Nat) (spec : ModeSpec n) (s : Nat) : Block :=
  if s < attackB n then (aPrefChain n spec s).getLast?.getD (genesisBlock 0)
  else if s < 2 * attackB n then (hChain n spec (s - attackB n + 1)).getLast?.getD (genesisBlock 0)
  else (survChain n spec (s - 2 * attackB n)).getLast?.getD (genesisBlock 0)

/-! ### 4. Basic Chain Properties (head, last, length, tipSlotD, id, linksOk) -/

private lemma extChain_head? {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    (hc : c.head? = some (genesisBlock 0)) :
    (extChain spec s c).head? = some (genesisBlock 0) := by
  cases c with
  | nil => simp at hc
  | cons hd tl =>
    cases hlast : (hd :: tl).getLast? with
    | none => simp [List.getLast?_eq_none_iff] at hlast
    | some tip =>
      simp only [extChain, hlast, List.cons_append, List.head?_cons] at hc ⊢
      exact hc

lemma extChain_getLast? {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    {tip : Block} (hlast : c.getLast? = some tip) :
    (extChain spec s c).getLast? =
      some (nextBlock s s 0 (spec.chooseKi (fun _ => 0) s c) tip) := by
  simp [extChain, hlast]

private lemma extChain_length {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    {tip : Block} (hlast : c.getLast? = some tip) :
    (extChain spec s c).length = c.length + 1 := by
  simp [extChain, hlast]

private lemma linksOk_append_singleton {c : Chain} {tip b : Block}
    (hlinks : linksOk c = true) (hlast : c.getLast? = some tip)
    (hchild : childOk tip b = true) :
    linksOk (c ++ [b]) = true := by
  induction c with
  | nil => simp at hlast
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [linksOk, hchild]
    | cons hd2 tl2 =>
      simp only [List.cons_append, linksOk, Bool.and_eq_true] at hlinks ⊢
      have hlast' : (hd2 :: tl2).getLast? = some tip := by
        simpa [List.getLast?_cons_cons] using hlast
      exact ⟨hlinks.1, ih hlinks.2 hlast'⟩

private lemma extChain_linksOk {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    {tip : Block} (hlinks : linksOk c = true) (hlast : c.getLast? = some tip)
    (hlt : tip.slot < s) :
    linksOk (extChain spec s c) = true := by
  simp only [extChain, hlast]
  apply linksOk_append_singleton hlinks hlast
  simp [childOk, nextBlock, hlt]

theorem aPrefChain_head? (n : Nat) (spec : ModeSpec n) (k : Nat) :
    (aPrefChain n spec k).head? = some (genesisBlock 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact extChain_head? spec (k + 1) _ ih

theorem aPrefChain_props (n : Nat) (spec : ModeSpec n) (k : Nat) :
    ∃ tip,
      (aPrefChain n spec k).getLast? = some tip ∧
      tip.slot = k ∧
      tip.id = k ∧
      tip.height = k ∧
      (aPrefChain n spec k).length = k + 1 ∧
      linksOk (aPrefChain n spec k) = true := by
  induction k with
  | zero =>
    refine ⟨genesisBlock 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨tip, hlast, hslot, hid, hht, hlen, hlinks⟩
    refine ⟨nextBlock (k + 1) (k + 1) 0 (spec.chooseKi (fun _ => 0) (k + 1) (aPrefChain n spec k)) tip, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · exact extChain_getLast? spec (k + 1) _ hlast
    · simp [nextBlock, hht]
    · rw [aPrefChain, extChain_length spec (k + 1) _ hlast, hlen]
    · exact extChain_linksOk spec (k + 1) _ hlinks hlast (by omega)

theorem aChain_head? (n : Nat) (spec : ModeSpec n) :
    (aChain n spec).head? = some (genesisBlock 0) :=
  extChain_head? spec _ _ (aPrefChain_head? n spec _)

theorem aChain_props {n : Nat} (hn : 4 ≤ n) (spec : ModeSpec n) :
    ∃ tip,
      (aChain n spec).getLast? = some tip ∧
      tip.slot = 2 * attackB n ∧
      tip.id = 2 * attackB n ∧
      tip.height = attackB n ∧
      (aChain n spec).length = attackB n + 1 ∧
      linksOk (aChain n spec) = true := by
  have hb := two_le_attackB hn
  rcases aPrefChain_props n spec (attackB n - 1) with ⟨tip, hlast, hslot, _, hht, hlen, hlinks⟩
  refine ⟨nextBlock (2 * attackB n) (2 * attackB n) 0
    (spec.chooseKi (fun _ => 0) (2 * attackB n) (aPrefChain n spec (attackB n - 1))) tip,
    ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact extChain_getLast? spec (2 * attackB n) _ hlast
  · simp [nextBlock, hht]
  · rw [aChain, extChain_length spec (2 * attackB n) _ hlast, hlen]; omega
  · exact extChain_linksOk spec (2 * attackB n) _ hlinks hlast (by omega)

theorem hChain_head? (n : Nat) (spec : ModeSpec n) (k : Nat) :
    (hChain n spec k).head? = some (genesisBlock 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact extChain_head? spec _ _ ih

theorem hChain_props {n : Nat} (hn : 4 ≤ n) (spec : ModeSpec n) (k : Nat) :
    ∃ tip,
      (hChain n spec k).getLast? = some tip ∧
      tip.slot = (if k = 0 then 0 else attackB n + k - 1) ∧
      tip.id = (if k = 0 then 0 else attackB n + k - 1) ∧
      tip.height = k ∧
      (hChain n spec k).length = k + 1 ∧
      linksOk (hChain n spec k) = true := by
  have hb := two_le_attackB hn
  induction k with
  | zero =>
    refine ⟨genesisBlock 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨tip, hlast, hslot, _, hht, hlen, hlinks⟩
    refine ⟨nextBlock (attackB n + k) (attackB n + k) 0
      (spec.chooseKi (fun _ => 0) (attackB n + k) (hChain n spec k)) tip,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact extChain_getLast? spec (attackB n + k) _ hlast
    · simp [nextBlock]
    · simp [nextBlock]
    · simp [nextBlock, hht]
    · rw [hChain, extChain_length spec (attackB n + k) _ hlast, hlen]
    · apply extChain_linksOk spec (attackB n + k) _ hlinks hlast
      split at hslot <;> omega

theorem survChain_head? (n : Nat) (spec : ModeSpec n) (k : Nat) :
    (survChain n spec k).head? = some (genesisBlock 0) := by
  induction k with
  | zero => exact aChain_head? n spec
  | succ k ih => exact extChain_head? spec _ _ ih

theorem survChain_props {n : Nat} (hn : 4 ≤ n) (spec : ModeSpec n) (k : Nat) :
    ∃ tip,
      (survChain n spec k).getLast? = some tip ∧
      tip.slot = 2 * attackB n + k ∧
      tip.id = 2 * attackB n + k ∧
      tip.height = attackB n + k ∧
      (survChain n spec k).length = attackB n + 1 + k ∧
      linksOk (survChain n spec k) = true := by
  induction k with
  | zero =>
    rcases aChain_props hn spec with ⟨tip, hlast, hslot, hid, hht, hlen, hlinks⟩
    exact ⟨tip, hlast, by simpa using hslot, by simpa using hid, by simpa using hht,
      by simpa using hlen, hlinks⟩
  | succ k ih =>
    rcases ih with ⟨tip, hlast, hslot, _, hht, hlen, hlinks⟩
    refine ⟨nextBlock (2 * attackB n + k + 1) (2 * attackB n + k + 1) 0
      (spec.chooseKi (fun _ => 0) (2 * attackB n + k + 1) (survChain n spec k)) tip,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact extChain_getLast? spec (2 * attackB n + k + 1) _ hlast
    · simp [nextBlock]; omega
    · simp [nextBlock]; omega
    · simp [nextBlock, hht]; omega
    · rw [survChain, extChain_length spec (2 * attackB n + k + 1) _ hlast, hlen]; omega
    · exact extChain_linksOk spec (2 * attackB n + k + 1) _ hlinks hlast (by omega)

theorem targetChain_head? (n : Nat) (spec : ModeSpec n) (t : Nat) :
    (targetChain n spec t).head? = some (genesisBlock 0) := by
  unfold targetChain
  split_ifs
  · rfl
  · exact hChain_head? n spec _
  · exact survChain_head? n spec _
  · exact survChain_head? n spec _

theorem targetChain_length {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (t : Nat) :
    (targetChain n spec t).length =
      if t < attackB n then 1
      else if t < 2 * attackB n then t - attackB n + 2
      else if t ≤ n then t - attackB n + 1
      else n - attackB n + 1 := by
  have h2b := two_attackB_add_two_le hn
  unfold targetChain
  split_ifs with h1 h2 h3
  · rfl
  · rcases hChain_props (by omega : 4 ≤ n) spec (t - attackB n + 1) with ⟨_, _, _, _, _, hlen, _⟩
    omega
  · rcases survChain_props (by omega : 4 ≤ n) spec (t - 2 * attackB n) with ⟨_, _, _, _, _, hlen, _⟩
    omega
  · rcases survChain_props (by omega : 4 ≤ n) spec (n - 2 * attackB n) with ⟨_, _, _, _, _, hlen, _⟩
    omega

theorem targetChain_tipSlotD {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (t : Nat) :
    tipSlotD (targetChain n spec t) =
      if t < attackB n then 0
      else if t ≤ n then t
      else n := by
  have h2b := two_attackB_add_two_le hn
  have hb := two_le_attackB (by omega : 4 ≤ n)
  dsimp only [tipSlotD, targetChain]
  by_cases h1 : t < attackB n
  · rw [if_pos h1, if_pos h1]; rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : t < 2 * attackB n
    · rw [if_pos h2, if_pos (by omega : t ≤ n)]
      rcases hChain_props (by omega : 4 ≤ n) spec (t - attackB n + 1) with ⟨tip, hlast, hslot, _⟩
      rw [hlast]; simp only [Option.map_some, Option.getD_some, hslot]
      rw [if_neg (by omega)]; omega
    · rw [if_neg h2]
      by_cases h3 : t ≤ n
      · rw [if_pos h3, if_pos h3]
        rcases survChain_props (by omega : 4 ≤ n) spec (t - 2 * attackB n) with ⟨tip, hlast, hslot, _⟩
        rw [hlast]; simp only [Option.map_some, Option.getD_some, hslot]
        omega
      · rw [if_neg h3, if_neg h3]
        rcases survChain_props (by omega : 4 ≤ n) spec (n - 2 * attackB n) with ⟨tip, hlast, hslot, _⟩
        rw [hlast]; simp only [Option.map_some, Option.getD_some, hslot]
        omega

theorem targetChain_lex_mono {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) {k t : Nat} (hk : k ≤ t) :
    (targetChain n spec k).length ≤ (targetChain n spec t).length ∧
      ((targetChain n spec k).length = (targetChain n spec t).length →
        tipSlotD (targetChain n spec k) ≤ tipSlotD (targetChain n spec t)) := by
  rw [targetChain_length hn spec k, targetChain_length hn spec t,
    targetChain_tipSlotD hn spec k, targetChain_tipSlotD hn spec t]
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have h2b := two_attackB_add_two_le hn
  split_ifs <;> omega

theorem targetChain_strict_lex {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) {t : Nat}
    (ht1 : attackB n ≤ t) (ht2 : t ≤ n) :
    (targetChain n spec t).length > (targetChain n spec (t - 1)).length ∨
      ((targetChain n spec t).length = (targetChain n spec (t - 1)).length ∧
        tipSlotD (targetChain n spec t) > tipSlotD (targetChain n spec (t - 1))) := by
  rw [targetChain_length hn spec t, targetChain_length hn spec (t - 1),
    targetChain_tipSlotD hn spec t, targetChain_tipSlotD hn spec (t - 1)]
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have h2b := two_attackB_add_two_le hn
  split_ifs <;> omega

/-! ### 5. Block Membership, `attackBlk`, `validChain`, and `produceBlock?` -/

theorem attackBlk_slot {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (s : Nat) :
    (attackBlk n spec s).slot = s := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  unfold attackBlk
  split_ifs with h1 h2
  · rcases aPrefChain_props n spec s with ⟨tip, hlast, hslot, _⟩
    rw [hlast]; simpa using hslot
  · rcases hChain_props (by omega : 4 ≤ n) spec (s - attackB n + 1) with ⟨tip, hlast, hslot, _⟩
    rw [hlast]; simp only [Option.getD_some]; rw [hslot]; split <;> omega
  · rcases survChain_props (by omega : 4 ≤ n) spec (s - 2 * attackB n) with ⟨tip, hlast, hslot, _⟩
    rw [hlast]; simp only [Option.getD_some]; omega

theorem attackBlk_id {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (s : Nat) :
    (attackBlk n spec s).id = s := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  unfold attackBlk
  split_ifs with h1 h2
  · rcases aPrefChain_props n spec s with ⟨tip, hlast, _, hid, _⟩
    rw [hlast]; simpa using hid
  · rcases hChain_props (by omega : 4 ≤ n) spec (s - attackB n + 1) with ⟨tip, hlast, _, hid, _⟩
    rw [hlast]; simp only [Option.getD_some]; rw [hid]; split <;> omega
  · rcases survChain_props (by omega : 4 ≤ n) spec (s - 2 * attackB n) with ⟨tip, hlast, _, hid, _⟩
    rw [hlast]; simp only [Option.getD_some]; omega

theorem attackBlk_zero (n : Nat) (spec : ModeSpec n) :
    attackBlk n spec 0 = genesisBlock 0 := by
  have hb : 0 < attackB n := by unfold attackB; omega
  simp [attackBlk, hb, aPrefChain]

private lemma extChain_mem_iff {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    {tip : Block} (hlast : c.getLast? = some tip) {B : Block} :
    B ∈ extChain spec s c ↔
      B ∈ c ∨ B = nextBlock s s 0 (spec.chooseKi (fun _ => 0) s c) tip := by
  simp [extChain, hlast]

theorem aPrefChain_mem {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat)
    (hk : k < attackB n) {B : Block} :
    B ∈ aPrefChain n spec k →
      (B.slot = 0 ∧ B = genesisBlock 0) ∨
      (1 ≤ B.slot ∧ B.slot ≤ k ∧ B = attackBlk n spec B.slot) := by
  induction k with
  | zero =>
    intro hB
    simp only [aPrefChain, List.mem_singleton] at hB
    subst hB
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    intro hB
    rcases aPrefChain_props n spec k with ⟨tip, hlast, _⟩
    rw [aPrefChain, extChain_mem_iff spec (k + 1) _ hlast] at hB
    rcases hB with hB | rfl
    · rcases ih (by omega) hB with h0 | ⟨h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, by omega, h3⟩
    · refine Or.inr ⟨by simp [nextBlock], by simp [nextBlock], ?_⟩
      simp only [nextBlock]
      unfold attackBlk
      rw [if_pos hk,
        show aPrefChain n spec (k + 1) = extChain spec (k + 1) (aPrefChain n spec k) from rfl,
        extChain_getLast? spec (k + 1) _ hlast]
      rfl

theorem hChain_mem {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat)
    (hk : k ≤ attackB n) {B : Block} :
    B ∈ hChain n spec k →
      (B.slot = 0 ∧ B = genesisBlock 0) ∨
      (attackB n ≤ B.slot ∧ B.slot ≤ attackB n + k - 1 ∧ B = attackBlk n spec B.slot) := by
  induction k with
  | zero =>
    intro hB
    simp only [hChain, List.mem_singleton] at hB
    subst hB
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    intro hB
    rcases hChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, _⟩
    rw [hChain, extChain_mem_iff spec (attackB n + k) _ hlast] at hB
    rcases hB with hB | rfl
    · rcases ih (by omega) hB with h0 | ⟨h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, by omega, h3⟩
    · refine Or.inr ⟨by simp [nextBlock], by simp [nextBlock]; try omega, ?_⟩
      simp only [nextBlock]
      have hnlt : ¬ (attackB n + k < attackB n) := by omega
      have hlt2 : attackB n + k < 2 * attackB n := by omega
      unfold attackBlk
      rw [if_neg hnlt, if_pos hlt2]
      have hidx : attackB n + k - attackB n + 1 = k + 1 := by omega
      rw [hidx]
      rw [show hChain n spec (k + 1) = extChain spec (attackB n + k) (hChain n spec k) from rfl,
        extChain_getLast? spec (attackB n + k) _ hlast]
      rfl

theorem survChain_mem {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat) {B : Block} :
    B ∈ survChain n spec k →
      (B.slot = 0 ∧ B = genesisBlock 0) ∨
      (1 ≤ B.slot ∧ (B.slot < attackB n ∨ 2 * attackB n ≤ B.slot) ∧
        B.slot ≤ 2 * attackB n + k ∧ B = attackBlk n spec B.slot) := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  induction k with
  | zero =>
    intro hB
    rcases aPrefChain_props n spec (attackB n - 1) with ⟨tip, hlast, _⟩
    rw [survChain, aChain, extChain_mem_iff spec (2 * attackB n) _ hlast] at hB
    rcases hB with hB | rfl
    · rcases aPrefChain_mem hn spec (attackB n - 1) (by omega) hB with h0 | ⟨h1, h2, h3⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, Or.inl (by omega), by omega, h3⟩
    · refine Or.inr ⟨by simp [nextBlock]; omega, Or.inr (by simp [nextBlock]),
        by simp [nextBlock], ?_⟩
      simp only [nextBlock]
      have hn1 : ¬ (2 * attackB n < attackB n) := by omega
      have hn2 : ¬ (2 * attackB n < 2 * attackB n) := by omega
      unfold attackBlk
      rw [if_neg hn1, if_neg hn2, Nat.sub_self, survChain, aChain,
        extChain_getLast? spec (2 * attackB n) _ hlast]
      rfl
  | succ k ih =>
    intro hB
    rcases survChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, _⟩
    rw [survChain, extChain_mem_iff spec (2 * attackB n + k + 1) _ hlast] at hB
    rcases hB with hB | rfl
    · rcases ih hB with h0 | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, h2, by omega, h4⟩
    · refine Or.inr ⟨by simp [nextBlock]; try omega, Or.inr (by simp [nextBlock]; try omega),
        by simp [nextBlock], ?_⟩
      simp only [nextBlock]
      have hn1 : ¬ (2 * attackB n + k + 1 < attackB n) := by omega
      have hn2 : ¬ (2 * attackB n + k + 1 < 2 * attackB n) := by omega
      unfold attackBlk
      rw [if_neg hn1, if_neg hn2]
      have hidx : 2 * attackB n + k + 1 - 2 * attackB n = k + 1 := by omega
      rw [hidx]
      rw [show survChain n spec (k + 1) =
        extChain spec (2 * attackB n + k + 1) (survChain n spec k) from rfl,
        extChain_getLast? spec (2 * attackB n + k + 1) _ hlast]
      rfl

theorem targetChain_mem {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (t : Nat) {B : Block} :
    B ∈ targetChain n spec t →
      (B.slot = 0 ∧ B = genesisBlock 0) ∨
      (1 ≤ B.slot ∧ B.slot ≤ min t n ∧ B = attackBlk n spec B.slot) := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have h2b := two_attackB_add_two_le hn
  unfold targetChain
  split_ifs with h1 h2 h3
  · intro hB
    simp only [List.mem_singleton] at hB
    subst hB
    exact Or.inl ⟨rfl, rfl⟩
  · intro hB
    rcases hChain_mem hn spec (t - attackB n + 1) (by omega) hB with h0 | ⟨ha, hbnd, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, by omega, heq⟩
  · intro hB
    rcases survChain_mem hn spec (t - 2 * attackB n) hB with h0 | ⟨ha, _, hbnd, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨ha, by omega, heq⟩
  · intro hB
    rcases survChain_mem hn spec (n - 2 * attackB n) hB with h0 | ⟨ha, _, hbnd, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨ha, by omega, heq⟩

/-! ### 6. Slot Coverage of `survChain`, `validChain`, and `produceBlock?` -/

private lemma aPrefChain_has_slot {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k s : Nat)
    (hs : s ≤ k) : ∃ B ∈ aPrefChain n spec k, B.slot = s := by
  induction k generalizing s with
  | zero =>
    have : s = 0 := by omega
    subst this
    exact ⟨genesisBlock 0, by simp [aPrefChain], rfl⟩
  | succ k ih =>
    rcases aPrefChain_props n spec k with ⟨tip, hlast, _⟩
    rw [aPrefChain]
    simp_rw [extChain_mem_iff spec (k + 1) _ hlast]
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact ⟨_, Or.inr rfl, rfl⟩
    · rcases ih s (by omega) with ⟨B, hB, hslot⟩
      exact ⟨B, Or.inl hB, hslot⟩

private lemma survChain_has_slot {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k s : Nat)
    (hs : s < attackB n ∨ (2 * attackB n ≤ s ∧ s ≤ 2 * attackB n + k)) :
    ∃ B ∈ survChain n spec k, B.slot = s := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  induction k generalizing s with
  | zero =>
    rcases aPrefChain_props n spec (attackB n - 1) with ⟨tip, hlast, _⟩
    rw [survChain, aChain]
    simp_rw [extChain_mem_iff spec (2 * attackB n) _ hlast]
    rcases hs with h1 | ⟨h2, h3⟩
    · rcases aPrefChain_has_slot hn spec (attackB n - 1) s (by omega) with ⟨B, hB, hslot⟩
      exact ⟨B, Or.inl hB, hslot⟩
    · have : s = 2 * attackB n := by omega
      subst this
      exact ⟨_, Or.inr rfl, rfl⟩
  | succ k ih =>
    rcases survChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, _⟩
    rw [survChain]
    simp_rw [extChain_mem_iff spec (2 * attackB n + k + 1) _ hlast]
    rcases hs with h1 | ⟨h2, h3⟩
    · rcases ih s (Or.inl h1) with ⟨B, hB, hslot⟩
      exact ⟨B, Or.inl hB, hslot⟩
    · rcases eq_or_lt_of_le h3 with rfl | hlt
      · exact ⟨_, Or.inr rfl, by simp [nextBlock]; try omega⟩
      · rcases ih s (Or.inr ⟨h2, by omega⟩) with ⟨B, hB, hslot⟩
        exact ⟨B, Or.inl hB, hslot⟩

private lemma map_slot_le_length_filter {c : Chain} {S : Finset Nat}
    (hmap : ∀ s ∈ S, ∃ B ∈ c, B.slot = s)
    (p : Block → Bool)
    (hp : ∀ B ∈ c, B.slot ∈ S → p B = true) :
    S.card ≤ (c.filter p).length := by
  have hsub : S ⊆ ((c.filter p).map Block.slot).toFinset := by
    intro s hs
    rcases hmap s hs with ⟨B, hBc, hBslot⟩
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨B, ⟨hBc, hp B hBc (hBslot ▸ hs)⟩, hBslot⟩
  calc S.card
      ≤ ((c.filter p).map Block.slot).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((c.filter p).map Block.slot).length := List.toFinset_card_le _
    _ = (c.filter p).length := List.length_map _

theorem survChain_valid {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat)
    (hk : 2 * attackB n + k ≤ n) :
    validChain n (survChain n spec k) = true := by
  have h2b := two_attackB_add_two_le hn
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have hhead := survChain_head? n spec k
  rcases survChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, hslot, _, _, _, hlinks⟩
  cases hc : survChain n spec k with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hgen : genesisOk (genesisBlock 0) = true := rfl
    have hlinks' : linksOk (genesisBlock 0 :: rest) = true := by simpa [hc] using hlinks
    have hlast' : (genesisBlock 0 :: rest).getLast? = some tip := by simpa [hc] using hlast
    have hdense : maturedWindowsDense n (genesisBlock 0 :: rest) tip.slot = true := by
      unfold maturedWindowsDense
      rw [List.all_eq_true]
      intro u hu
      rw [List.mem_range] at hu
      unfold windowDense
      rw [decide_eq_true_eq]
      have hu1 : u ≤ 1 := by omega
      have hut : u + n ≤ 2 * attackB n + k + 1 := by omega
      let S : Finset Nat := Finset.Ico u (u + n) \ Finset.Ico (attackB n) (2 * attackB n)
      have hsub : Finset.Ico (attackB n) (2 * attackB n) ⊆ Finset.Ico u (u + n) := by
        intro s hs
        simp only [Finset.mem_Ico] at hs ⊢
        omega
      have hScard : S.card = n - attackB n := by
        rw [Finset.card_sdiff_of_subset hsub]
        simp only [Nat.card_Ico]
        omega
      have hmap : ∀ s ∈ S, ∃ B ∈ (genesisBlock 0 :: rest), B.slot = s := by
        intro s hs
        simp only [S, Finset.mem_sdiff, Finset.mem_Ico] at hs
        rw [← hc]
        apply survChain_has_slot hn spec k s
        omega
      have hle : S.card ≤ windowCount (genesisBlock 0 :: rest) u n := by
        unfold windowCount
        apply map_slot_le_length_filter hmap
        intro B _ hBs
        simp only [S, Finset.mem_sdiff, Finset.mem_Ico] at hBs
        simp [blockInWindow, hBs.1]
      exact (sub_attackB_ge_quorum hn).trans (hScard ▸ hle)
    simp only [validChain, hgen, hlinks', hlast', hdense, Bool.and_self]

theorem aPrefChain_valid {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat)
    (hk : k < attackB n) :
    validChain n (aPrefChain n spec k) = true := by
  have h2b := two_attackB_add_two_le hn
  have hhead := aPrefChain_head? n spec k
  rcases aPrefChain_props n spec k with ⟨tip, hlast, hslot, _, _, _, hlinks⟩
  cases hc : aPrefChain n spec k with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hgen : genesisOk (genesisBlock 0) = true := rfl
    have hlinks' : linksOk (genesisBlock 0 :: rest) = true := by simpa [hc] using hlinks
    have hlast' : (genesisBlock 0 :: rest).getLast? = some tip := by simpa [hc] using hlast
    have hr0 : tip.slot + 2 - n = 0 := by omega
    simp only [validChain, hgen, hlinks', hlast', maturedWindowsDense, hr0, List.range_zero,
      List.all_nil, Bool.and_self]

theorem hChain_valid {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (k : Nat)
    (hk : k ≤ attackB n) :
    validChain n (hChain n spec k) = true := by
  have h2b := two_attackB_add_two_le hn
  have hhead := hChain_head? n spec k
  rcases hChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, hslot, _, _, _, hlinks⟩
  cases hc : hChain n spec k with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hgen : genesisOk (genesisBlock 0) = true := rfl
    have hlinks' : linksOk (genesisBlock 0 :: rest) = true := by simpa [hc] using hlinks
    have hlast' : (genesisBlock 0 :: rest).getLast? = some tip := by simpa [hc] using hlast
    have hr0 : tip.slot + 2 - n = 0 := by split at hslot <;> omega
    simp only [validChain, hgen, hlinks', hlast', maturedWindowsDense, hr0, List.range_zero,
      List.all_nil, Bool.and_self]

theorem targetChain_valid {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) (t : Nat) :
    validChain n (targetChain n spec t) = true := by
  have h2b := two_attackB_add_two_le hn
  unfold targetChain
  split_ifs with h1 h2 h3
  · have hr0 : 2 - n = 0 := by omega
    simp [validChain, genesisOk, genesisBlock, linksOk, maturedWindowsDense, hr0]
  · exact hChain_valid hn spec _ (by omega)
  · exact survChain_valid hn spec _ (by omega)
  · exact survChain_valid hn spec _ (by omega)

/-! ### 7. ModeSpecOk Preservation (`spec.chainCheck` and `spec.blockFilter`) -/

theorem aPrefChain_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec)
    (k : Nat) (hk : k < attackB n) :
    spec.chainCheck (aPrefChain n spec k) = true ∧
      ∀ B ∈ aPrefChain n spec k, spec.blockFilter B := by
  induction k with
  | zero =>
    have hG := hMode.genesis_ok 0
    refine ⟨hG.1, ?_⟩
    intro B hB
    simp only [aPrefChain, List.mem_singleton] at hB
    subst hB
    exact hG.2
  | succ k ih =>
    rcases ih (by omega) with ⟨hChk, hFilt⟩
    rcases aPrefChain_props n spec k with ⟨tip, hlast, hslot, _⟩
    have hExt := hMode.extend_ok (aPrefChain n spec k) tip (k + 1) (k + 1) 0 (fun _ => 0)
      (aPrefChain_valid hn spec k (by omega)) hChk hFilt hlast (by omega)
    rw [aPrefChain, extChain, hlast]
    refine ⟨hExt.1, ?_⟩
    intro B hB
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hFilt B hB
    · exact hExt.2

theorem aChain_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec) :
    spec.chainCheck (aChain n spec) = true ∧
      ∀ B ∈ aChain n spec, spec.blockFilter B := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  rcases aPrefChain_modeOk hn hMode (attackB n - 1) (by omega) with ⟨hChk, hFilt⟩
  rcases aPrefChain_props n spec (attackB n - 1) with ⟨tip, hlast, hslot, _⟩
  have hExt := hMode.extend_ok (aPrefChain n spec (attackB n - 1)) tip (2 * attackB n) (2 * attackB n) 0
    (fun _ => 0) (aPrefChain_valid hn spec (attackB n - 1) (by omega)) hChk hFilt hlast (by omega)
  rw [aChain, extChain, hlast]
  refine ⟨hExt.1, ?_⟩
  intro B hB
  simp only [List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hFilt B hB
  · exact hExt.2

theorem hChain_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec)
    (k : Nat) (hk : k ≤ attackB n) :
    spec.chainCheck (hChain n spec k) = true ∧
      ∀ B ∈ hChain n spec k, spec.blockFilter B := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  induction k with
  | zero =>
    have hG := hMode.genesis_ok 0
    refine ⟨hG.1, ?_⟩
    intro B hB
    simp only [hChain, List.mem_singleton] at hB
    subst hB
    exact hG.2
  | succ k ih =>
    rcases ih (by omega) with ⟨hChk, hFilt⟩
    rcases hChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, hslot, _⟩
    have hlt : tip.slot < attackB n + k := by split at hslot <;> omega
    have hExt := hMode.extend_ok (hChain n spec k) tip (attackB n + k) (attackB n + k) 0
      (fun _ => 0) (hChain_valid hn spec k (by omega)) hChk hFilt hlast hlt
    rw [hChain, extChain, hlast]
    refine ⟨hExt.1, ?_⟩
    intro B hB
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hFilt B hB
    · exact hExt.2

theorem survChain_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec)
    (k : Nat) (hk : 2 * attackB n + k ≤ n) :
    spec.chainCheck (survChain n spec k) = true ∧
      ∀ B ∈ survChain n spec k, spec.blockFilter B := by
  induction k with
  | zero => exact aChain_modeOk hn hMode
  | succ k ih =>
    rcases ih (by omega) with ⟨hChk, hFilt⟩
    rcases survChain_props (by omega : 4 ≤ n) spec k with ⟨tip, hlast, hslot, _⟩
    have hExt := hMode.extend_ok (survChain n spec k) tip (2 * attackB n + k + 1)
      (2 * attackB n + k + 1) 0 (fun _ => 0)
      (survChain_valid hn spec k (by omega)) hChk hFilt hlast (by omega)
    rw [survChain, extChain, hlast]
    refine ⟨hExt.1, ?_⟩
    intro B hB
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hFilt B hB
    · exact hExt.2

theorem targetChain_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec)
    (t : Nat) :
    spec.chainCheck (targetChain n spec t) = true ∧
      ∀ B ∈ targetChain n spec t, spec.blockFilter B := by
  have h2b := two_attackB_add_two_le hn
  unfold targetChain
  split_ifs with h1 h2 h3
  · have hG := hMode.genesis_ok 0
    refine ⟨hG.1, ?_⟩
    intro B hB
    simp only [List.mem_singleton] at hB
    subst hB
    exact hG.2
  · exact hChain_modeOk hn hMode _ (by omega)
  · exact survChain_modeOk hn hMode _ (by omega)
  · exact survChain_modeOk hn hMode _ (by omega)

theorem attackBlk_modeOk {n : Nat} (hn : 6 ≤ n) {spec : ModeSpec n} (hMode : ModeSpecOk spec)
    (s : Nat) (hs : s ≤ n) :
    spec.blockFilter (attackBlk n spec s) := by
  have h2b := two_attackB_add_two_le hn
  unfold attackBlk
  split_ifs with h1 h2
  · have hm := (aPrefChain_modeOk hn hMode s h1).2
    rcases aPrefChain_props n spec s with ⟨tip, hlast, _⟩
    rw [hlast]; simp only [Option.getD_some]
    exact hm tip (List.mem_of_getLast? hlast)
  · have hm := (hChain_modeOk hn hMode (s - attackB n + 1) (by omega)).2
    rcases hChain_props (by omega : 4 ≤ n) spec (s - attackB n + 1) with ⟨tip, hlast, _⟩
    rw [hlast]; simp only [Option.getD_some]
    exact hm tip (List.mem_of_getLast? hlast)
  · have hm := (survChain_modeOk hn hMode (s - 2 * attackB n) (by omega)).2
    rcases survChain_props (by omega : 4 ≤ n) spec (s - 2 * attackB n) with ⟨tip, hlast, _⟩
    rw [hlast]; simp only [Option.getD_some]
    exact hm tip (List.mem_of_getLast? hlast)

/-! ### 8. `produceBlock?` Behavior on `targetChain` -/

theorem produceBlock_honest_active {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) {s : Nat}
    (hs1 : attackB n ≤ s) (hs2 : s ≤ n) (hsNe : s ≠ 2 * attackB n) :
    produceBlock? n (producerForSlot n s) s s 0
      (spec.chooseKi (fun _ => 0) s (targetChain n spec (s - 1)))
      (targetChain n spec (s - 1)) =
      some (attackBlk n spec s) ∧
    targetChain n spec (s - 1) ++ [attackBlk n spec s] = targetChain n spec s := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have h2b := two_attackB_add_two_le hn
  by_cases hlt : s < 2 * attackB n
  · -- Honest phase [b, 2b - 1]: targetChain (s - 1) = hChain (s - b), targetChain s = hChain (s - b + 1)
    have hpre : targetChain n spec (s - 1) = hChain n spec (s - attackB n) := by
      unfold targetChain
      by_cases heq : s = attackB n
      · subst heq
        rw [if_pos (by omega), Nat.sub_self, hChain]
      · split_ifs with ha hb'
        · omega
        · have : s - 1 - attackB n + 1 = s - attackB n := by omega
          rw [this]
        · omega
        · omega
    have hpost : targetChain n spec s = hChain n spec (s - attackB n + 1) := by
      unfold targetChain
      split_ifs <;> try omega
      rfl
    have hvalid : validChain n (hChain n spec (s - attackB n + 1)) = true :=
      hChain_valid hn spec (s - attackB n + 1) (by omega)
    rcases hChain_props (by omega : 4 ≤ n) spec (s - attackB n) with ⟨tip, hlast, _⟩
    have hstep : hChain n spec (s - attackB n + 1) =
        hChain n spec (s - attackB n) ++
          [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s (hChain n spec (s - attackB n))) tip] := by
      have hidx : attackB n + (s - attackB n) = s := by omega
      rw [hChain, extChain, hlast, hidx]
    have hblk : attackBlk n spec s =
        nextBlock s s 0 (spec.chooseKi (fun _ => 0) s (hChain n spec (s - attackB n))) tip := by
      unfold attackBlk
      rw [if_neg (by omega), if_pos hlt]
      rw [hChain, extChain_getLast? spec (attackB n + (s - attackB n)) _ hlast]
      have hidx : attackB n + (s - attackB n) = s := by omega
      rw [hidx]
      rfl
    rw [hstep] at hvalid
    rw [hpre, hpost, hstep]
    refine ⟨?_, ?_⟩
    · simp [produceBlock?, hlast, hvalid, hblk]
    · simp [hblk]
  · -- Surviving phase [2b + 1, n]: targetChain (s - 1) = survChain (s - 1 - 2b), targetChain s = survChain (s - 2b)
    have hgt : 2 * attackB n < s := by omega
    have hpre : targetChain n spec (s - 1) = survChain n spec (s - 1 - 2 * attackB n) := by
      unfold targetChain
      split_ifs <;> try omega
      rfl
    have hpost : targetChain n spec s = survChain n spec (s - 2 * attackB n) := by
      unfold targetChain
      split_ifs <;> try omega
      rfl
    have hvalid : validChain n (survChain n spec (s - 2 * attackB n)) = true :=
      survChain_valid hn spec (s - 2 * attackB n) (by omega)
    rcases survChain_props (by omega : 4 ≤ n) spec (s - 1 - 2 * attackB n) with ⟨tip, hlast, _⟩
    have hsucc : s - 2 * attackB n = (s - 1 - 2 * attackB n) + 1 := by omega
    have hidx : 2 * attackB n + (s - 1 - 2 * attackB n) + 1 = s := by omega
    have hstep : survChain n spec (s - 2 * attackB n) =
        survChain n spec (s - 1 - 2 * attackB n) ++
          [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s (survChain n spec (s - 1 - 2 * attackB n))) tip] := by
      rw [hsucc, survChain, extChain, hlast, hidx]
    have hblk : attackBlk n spec s =
        nextBlock s s 0 (spec.chooseKi (fun _ => 0) s (survChain n spec (s - 1 - 2 * attackB n))) tip := by
      unfold attackBlk
      rw [if_neg (by omega), if_neg (by omega), hsucc, survChain,
        extChain_getLast? spec (2 * attackB n + (s - 1 - 2 * attackB n) + 1) _ hlast, hidx]
      rfl
    rw [hstep] at hvalid
    rw [hpre, hpost, hstep]
    refine ⟨?_, ?_⟩
    · simp [produceBlock?, hlast, hvalid, hblk]
    · simp [hblk]

private lemma linksOk_slot_pairwise {c : Chain} (h : linksOk c = true) :
    (c.map Block.slot).Pairwise (· < ·) := by
  induction c with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      simp only [linksOk, Bool.and_eq_true, childOk, decide_eq_true_eq] at h
      have ih' := ih h.2
      simp only [List.map_cons, List.pairwise_cons] at ih' ⊢
      refine ⟨?_, ih'⟩
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨B, hB, rfl⟩
      · exact h.1.2.1
      · exact h.1.2.1.trans (ih'.1 B.slot (List.mem_map_of_mem hB))

private lemma linksOk_filter_slot_nodup {c : Chain} (h : linksOk c = true) (f : Block → Bool) :
    ((c.filter f).map Block.slot).Nodup := by
  have hpw := linksOk_slot_pairwise h
  have hsub : List.Sublist ((c.filter f).map Block.slot) (c.map Block.slot) :=
    List.Sublist.map Block.slot List.filter_sublist
  exact (hpw.sublist hsub).nodup

lemma validChain_false_of_matured_false {n : Nat} {g : Block} {rest : Chain} {tip : Block}
    (hlast : (g :: rest).getLast? = some tip)
    (hmat : maturedWindowsDense n (g :: rest) tip.slot = false) :
    validChain n (g :: rest) = false := by
  simp [validChain, hlast, hmat]

theorem produceBlock_halt {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n)
    (me s newId ch ki : Nat) (hs : n + attackB n ≤ s) :
    produceBlock? n me s newId ch ki (targetChain n spec (s - 1)) = none := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  have h2b := two_attackB_add_two_le hn
  have htc : targetChain n spec (s - 1) = survChain n spec (n - 2 * attackB n) := by
    unfold targetChain
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [htc]
  unfold produceBlock?
  split_ifs with hme
  · rcases survChain_props (by omega : 4 ≤ n) spec (n - 2 * attackB n) with
      ⟨tip, hlast, htipSlot, _, _, _, hsurvLinks⟩
    rw [hlast]
    have hfalse : validChain n
        (survChain n spec (n - 2 * attackB n) ++ [nextBlock s newId ch ki tip]) = false := by
      let cand := survChain n spec (n - 2 * attackB n) ++ [nextBlock s newId ch ki tip]
      have hhead := survChain_head? n spec (n - 2 * attackB n)
      cases hsc : survChain n spec (n - 2 * attackB n) with
      | nil => simp [hsc] at hhead
      | cons g rest =>
        have hcLast : cand.getLast? = some (nextBlock s newId ch ki tip) := by
          dsimp only [cand]
          rw [List.getLast?_append]
          simp
        have hmat : maturedWindowsDense n cand s = false := by
          unfold maturedWindowsDense
          rw [List.all_eq_false]
          refine ⟨attackB n, ?_, ?_⟩
          · rw [List.mem_range]; omega
          · simp only [windowDense, decide_eq_true_eq, not_le]
            have hwc : windowCount cand (attackB n) n ≤ n - (2 * attackB n - 1) := by
              unfold windowCount
              let f := blockInWindow (attackB n) n
              have hsub : ((cand.filter f).map Block.slot).toFinset ⊆
                  Finset.Ico (2 * attackB n) (n + 1) := by
                intro x hx
                rw [List.mem_toFinset, List.mem_map] at hx
                rcases hx with ⟨B, hBf, rfl⟩
                rw [List.mem_filter] at hBf
                rcases hBf with ⟨hBc, hBw⟩
                simp only [f, blockInWindow, decide_eq_true_eq] at hBw
                simp only [Finset.mem_Ico]
                simp only [cand, List.mem_append, List.mem_singleton] at hBc
                rcases hBc with hBc | rfl
                · rcases survChain_mem hn spec (n - 2 * attackB n) hBc with ⟨hs0, _⟩ | ⟨_, hRng, hUb, _⟩
                  · omega
                  · rcases hRng with hltb | hge2b <;> omega
                · simp only [nextBlock] at hBw
                  omega
              have hlinks : linksOk cand = true := by
                dsimp only [cand]
                apply linksOk_append_singleton hsurvLinks hlast
                simp [childOk, nextBlock]
                omega
              have hnodup : ((cand.filter f).map Block.slot).Nodup :=
                linksOk_filter_slot_nodup hlinks f
              calc (cand.filter f).length
                  = ((cand.filter f).map Block.slot).length := (List.length_map _).symm
                _ = ((cand.filter f).map Block.slot).toFinset.card :=
                    (List.toFinset_card_of_nodup hnodup).symm
                _ ≤ (Finset.Ico (2 * attackB n) (n + 1)).card := Finset.card_le_card hsub
                _ = n - (2 * attackB n - 1) := by simp; omega
            exact hwc.trans_lt (attackB_deficit_lt_quorum (by omega : 4 ≤ n))
        simp only [cand, hsc, List.cons_append] at hcLast hmat
        rw [List.cons_append]
        exact validChain_false_of_matured_false hcLast (by simpa [nextBlock] using hmat)
    simp [hfalse]
  · rfl

end MoltPetit.Model.LivenessTight
