import MoltPetit.Model.Soundness

/-!
# Rented-Stamp Lemma (Abstract Form, Task N2)

Formalizes the owner's rented-stamp lemma (LR5-MEMO §1.3, LR2-MEMO §4.2,
owner decision D1):

For every `n ≥ 4`, given a valid chain `c` rooted at genesis `G` (`G.slot = 0`)
with tip `T`, an abstract signing-slot map `sigSlot : Block → Nat`, predicates
`rented advBad extra : Nat → Prop` with
`bad := fun s => rented s ∨ advBad s ∨ extra s` satisfying
`ByzantineBoundedG (livenessBudget n) n bad`, causal signing-slot monotonicity
along `c`, per-block classification `(Hon) ∨ (Rent) ∨ (Adv)`, causal
availability `sigSlot X ≤ rver`, recency `rver ≤ T.slot + cc` with
`cc ≤ cmax n`, and minimum tip slot `(L1)` `n - 1 ≤ T.slot` whenever `3 ≤ cc`:

1. **Uniqueness (`rented_unique`)**: at most one block on `c` satisfies
   `RentedAt n G sigSlot rented R B` (requires no recency or `(L1)`).
2. **No forward-dated blocks (`no_forward_dated`)**: every `X ∈ c` has
   `X.slot < sigSlot X + n` (requires no recency or `(L1)`).
3. **No backdated blocks (`no_backdated`)**: every non-genesis `X ∈ c` has
   `sigSlot X < X.slot + n`.
4. **Exact stamp (`rented_exact`)**: every `B ∈ c` with
   `RentedAt n G sigSlot rented R B` satisfies `B.slot = R`.
5. **Split corollary (`rented_or_honest_or_adv_split`)**: every non-genesis
   `X ∈ c` satisfies either `(Hon)` without backdated rental, or
   `advBad X.slot`, or `rented (sigSlot X) ∧ X.slot = sigSlot X`.
-/

namespace MoltPetit.Model.RentedStamp

/-- Owner decision D1 recency ceiling `c_max(n)`:
`n - 1` for `n ≤ 8` (where `livenessBudget n = 1`) and
`quorum n - livenessBudget n` for `n ≥ 9`. -/
def cmax (n : Nat) : Nat :=
  if n ≤ 8 then n - 1 else quorum n - livenessBudget n

/-- Block `B` is a non-genesis rented-stamp block attributed to real slot `R`. -/
def RentedAt (n : Nat) (G : Block) (sigSlot : Block → Nat)
    (rented : Nat → Prop) (R : Nat) (B : Block) : Prop :=
  B ≠ G ∧ sigSlot B = R ∧ rented R ∧ B.slot % n = R % n

/-! ### Arithmetic helpers -/

private theorem livenessBudget_pos {n : Nat} (hn : 4 ≤ n) :
    1 ≤ livenessBudget n := by
  unfold livenessBudget maxByzantine
  omega

private theorem livenessBudget_eq_one_of_le_eight {n : Nat}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8) :
    livenessBudget n = 1 := by
  unfold livenessBudget maxByzantine
  omega

private theorem livenessBudget_ge_two_of_ge_nine {n : Nat} (hn9 : 9 ≤ n) :
    2 ≤ livenessBudget n := by
  unfold livenessBudget maxByzantine
  omega

private theorem livenessBudget_add_one_lt_quorum {n : Nat} (hn : 4 ≤ n) :
    livenessBudget n + 1 < quorum n := by
  unfold livenessBudget maxByzantine quorum
  omega

private theorem cmax_le_pred {n : Nat} :
    cmax n ≤ n - 1 := by
  unfold cmax livenessBudget maxByzantine quorum
  split <;> omega

private theorem mem_badSlotsIn {bad : ByzantineSlots} {u n s : Nat} :
    s ∈ badSlotsIn bad u n ↔ (u ≤ s ∧ s < u + n) ∧ bad s := by
  unfold badSlotsIn
  simp only [Finset.mem_filter, Finset.mem_Ico]

private theorem add_le_of_lt_of_mod_eq {n a b : Nat}
    (hlt : a < b) (hmod : a % n = b % n) : a + n ≤ b := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hq : a / n < b / n := by
    by_contra h
    have hge : b / n ≤ a / n := Nat.le_of_not_lt h
    have hmul : n * (b / n) ≤ n * (a / n) := Nat.mul_le_mul_left n hge
    omega
  have hmul : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hq
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem eq_add_of_mod_eq_of_mem_Ioc {n a b : Nat}
    (hmod : a % n = b % n) (hlo : a < b) (hhi : b ≤ a + n) : b = a + n := by
  have := add_le_of_lt_of_mod_eq hlo hmod
  omega

private theorem eq_add_of_mod_eq_of_lt_two_mul {n a b : Nat}
    (hmod : a % n = b % n) (hlo : a + n ≤ b) (hhi : b < a + 2 * n) :
    b = a + n := by
  by_contra hne
  have hlt : a + n < b := lt_of_le_of_ne hlo (Ne.symm hne)
  have hmod' : (a + n) % n = b % n := by
    rw [Nat.add_mod_right]
    exact hmod
  have := add_le_of_lt_of_mod_eq hlt hmod'
  omega

private theorem eq_of_mod_eq_of_bounds {n a b : Nat}
    (hmod : a % n = b % n) (h1 : a < b + n) (h2 : b < a + n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have := add_le_of_lt_of_mod_eq hlt hmod
    omega
  · exact heq
  · have := add_le_of_lt_of_mod_eq hgt hmod.symm
    omega

/-! ### Chain order and slot helpers -/

private theorem eq_of_mem_of_slot_eq {c : Chain} (hS : StrictSlots c)
    {A B : Block} (hA : A ∈ c) (hB : B ∈ c) (hslot : A.slot = B.slot) :
    A = B := by
  obtain ⟨i, hi⟩ := exists_blockAt_of_mem hA
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hB
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := strictSlots_lt hS hi hj hlt
    omega
  · rw [hi] at hj
    exact Option.some.inj hj
  · have := strictSlots_lt hS hj hi hgt
    omega

private theorem sigSlot_le_of_slot_le {c : Chain} {sigSlot : Block → Nat}
    (hS : StrictSlots c)
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    {P C : Block} (hP : P ∈ c) (hC : C ∈ c) (hle : P.slot ≤ C.slot) :
    sigSlot P ≤ sigSlot C := by
  obtain ⟨i, hi⟩ := exists_blockAt_of_mem hP
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hC
  rcases le_or_gt i j with hij | hji
  · exact hOrd hi hj hij
  · have := strictSlots_lt hS hj hi hji
    omega

private theorem slot_pos_of_ne_head {c : Chain} {G X : Block}
    (hS : StrictSlots c) (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hX : X ∈ c) (hXneG : X ≠ G) : 1 ≤ X.slot := by
  have hAt0 : blockAt? c 0 = some G := by
    cases c with
    | nil => simp at hHead
    | cons g rest =>
      simp only [List.head?_cons, Option.some.injEq] at hHead
      subst hHead
      rfl
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [hAt0] at hk
    exact absurd (Option.some.inj hk).symm hXneG
  · have := strictSlots_lt hS hAt0 hk hpos
    omega

private theorem slot_le_tip {c : Chain} {T X : Block}
    (hS : StrictSlots c) (hTip : c.getLast? = some T) (hX : X ∈ c) :
    X.slot ≤ T.slot := by
  have hTipAt := blockAt_getLast hTip
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  have hkLen : k < c.length := (List.getElem?_eq_some_iff.mp hk).1
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hkLen) with hlt | heq
  · exact Nat.le_of_lt (strictSlots_lt hS hk hTipAt hlt)
  · rw [heq] at hk
    rw [hTipAt] at hk
    have hEq := Option.some.inj hk
    rw [hEq]

private theorem quorum_le_chainSlotsIn_card {n : Nat} {c : Chain}
    (hValid : ValidChain n c) {D : Block} (hD : D ∈ c) {u : Nat}
    (hMat : u + n ≤ D.slot + 1) :
    quorum n ≤ (chainSlotsIn c u n).card := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hD
  rw [chainSlotsIn_card hValid.2.1 u n]
  exact hValid.2.2.2 hm u hMat

/-! ### Step 1–4a: Uniqueness of rented-stamp blocks -/

private theorem rented_unique_lt
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G : Block} (hGslot : G.slot = 0)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {R : Nat} {B₁ B₂ : Block}
    (hB₁ : B₁ ∈ c) (hB₂ : B₂ ∈ c)
    (hR₁ : RentedAt n G sigSlot rented R B₁)
    (hR₂ : RentedAt n G sigSlot rented R B₂)
    (hlt : B₁.slot < B₂.slot) : False := by
  classical
  let bad : ByzantineSlots := fun s => rented s ∨ advBad s ∨ extra s
  have hBud : ∀ u, (badSlotsIn bad u n).card ≤ livenessBudget n := hBudget
  have hS : StrictSlots c := hValid.2.1
  have hQlt : livenessBudget n + 1 < quorum n := livenessBudget_add_one_lt_quorum hn
  have hMod12 : B₁.slot % n = B₂.slot % n := hR₁.2.2.2.trans hR₂.2.2.2.symm
  have hGap : B₁.slot + n ≤ B₂.slot := add_le_of_lt_of_mod_eq hlt hMod12
  have hDense : quorum n ≤ (chainSlotsIn c (B₁.slot + 1) n).card :=
    quorum_le_chainSlotsIn_card hValid hB₂ (by omega)
  have hSigEq : ∀ ⦃X : Block⦄, X ∈ c → B₁.slot + 1 ≤ X.slot → X.slot < B₁.slot + 1 + n →
      sigSlot X = R := by
    intro X hXc hlo hhi
    have h1 : R ≤ sigSlot X := by
      rw [← hR₁.2.1]
      exact sigSlot_le_of_slot_le hS hOrd hB₁ hXc (by omega)
    have h2 : sigSlot X ≤ R := by
      rw [← hR₂.2.1]
      exact sigSlot_le_of_slot_le hS hOrd hXc hB₂ (by omega)
    omega
  by_cases hEqR : B₁.slot = R
  · -- Case s₁ = R (Step 1 / Step 3 with s₁ = R)
    have hSub : chainSlotsIn c (B₁.slot + 1) n ⊆
        insert (R + n) (insert (R + 1) ((badSlotsIn bad R n).erase R)) := by
      intro s hs
      rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
      have hXneG : X ≠ G := by
        intro hEq; rw [hEq, hGslot] at hlo; omega
      have hSigX : sigSlot X = R := hSigEq hXc hlo hhi
      rcases hClass hXc hXneG with ⟨hHonLo, hHonHi⟩ | ⟨_, hRentMod⟩ | hAdv
      · -- (Hon): R ≤ X.slot ≤ R + 1, with R + 1 ≤ X.slot ⇒ X.slot = R + 1
        rw [hSigX] at hHonLo hHonHi
        have : X.slot = R + 1 := by omega
        rw [this]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · -- (Rent): R % n = X.slot % n with R < X.slot ≤ R + n ⇒ X.slot = R + n
        rw [hSigX] at hRentMod
        have : X.slot = R + n :=
          eq_add_of_mod_eq_of_mem_Ioc hRentMod (by omega) (by omega)
        rw [this]
        exact Finset.mem_insert_self _ _
      · -- (Adv): either X.slot = R + n or X.slot ∈ (badSlotsIn bad R n).erase R
        by_cases hTop : X.slot = R + n
        · rw [hTop]
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
          exact mem_badSlotsIn.mpr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl hAdv)⟩
    have hRmem : R ∈ badSlotsIn bad R n :=
      mem_badSlotsIn.mpr ⟨⟨le_rfl, by omega⟩, Or.inl hR₁.2.2.1⟩
    have hEraseCard : ((badSlotsIn bad R n).erase R).card ≤ livenessBudget n - 1 := by
      rw [Finset.card_erase_of_mem hRmem]
      have := hBud R
      omega
    have hBpos : 1 ≤ livenessBudget n := livenessBudget_pos hn
    have hCard : (chainSlotsIn c (B₁.slot + 1) n).card ≤ livenessBudget n + 1 := by
      calc (chainSlotsIn c (B₁.slot + 1) n).card
          ≤ (insert (R + n) (insert (R + 1) ((badSlotsIn bad R n).erase R))).card :=
            Finset.card_le_card hSub
        _ ≤ (insert (R + 1) ((badSlotsIn bad R n).erase R)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (((badSlotsIn bad R n).erase R).card + 1) + 1 := by
            have := Finset.card_insert_le (R + 1) ((badSlotsIn bad R n).erase R)
            omega
        _ ≤ livenessBudget n + 1 := by omega
    omega
  · -- Case s₁ ≠ R (Steps 2, 3, 4a)
    have hSub : chainSlotsIn c (B₁.slot + 1) n ⊆
        insert (B₁.slot + n) (badSlotsIn bad (B₁.slot + 1) n) := by
      intro s hs
      rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
      have hXneG : X ≠ G := by
        intro hEq; rw [hEq, hGslot] at hlo; omega
      have hSigX : sigSlot X = R := hSigEq hXc hlo hhi
      rcases hClass hXc hXneG with ⟨hHonLo, hHonHi⟩ | ⟨_, hRentMod⟩ | hAdv
      · -- (Hon): R ≤ X.slot ≤ R + 1, B₁.slot ≠ R, B₁.slot % n = R % n ⇒ X.slot = B₁.slot + n
        rw [hSigX] at hHonLo hHonHi
        have hEqTop : X.slot = B₁.slot + n := by
          rcases lt_trichotomy B₁.slot R with hltR | heqR | hgtR
          · have := add_le_of_lt_of_mod_eq hltR hR₁.2.2.2
            omega
          · exact absurd heqR hEqR
          · have := add_le_of_lt_of_mod_eq hgtR hR₁.2.2.2.symm
            omega
        rw [hEqTop]
        exact Finset.mem_insert_self _ _
      · -- (Rent): R % n = X.slot % n ⇒ B₁.slot % n = X.slot % n ⇒ X.slot = B₁.slot + n
        rw [hSigX] at hRentMod
        have hModX : B₁.slot % n = X.slot % n := hR₁.2.2.2.trans hRentMod
        have hEqTop : X.slot = B₁.slot + n :=
          eq_add_of_mod_eq_of_mem_Ioc hModX (by omega) (by omega)
        rw [hEqTop]
        exact Finset.mem_insert_self _ _
      · -- (Adv): X.slot ∈ badSlotsIn bad (B₁.slot + 1) n
        refine Finset.mem_insert_of_mem ?_
        exact mem_badSlotsIn.mpr ⟨⟨hlo, hhi⟩, Or.inr (Or.inl hAdv)⟩
    have hCard : (chainSlotsIn c (B₁.slot + 1) n).card ≤ livenessBudget n + 1 := by
      calc (chainSlotsIn c (B₁.slot + 1) n).card
          ≤ (insert (B₁.slot + n) (badSlotsIn bad (B₁.slot + 1) n)).card :=
            Finset.card_le_card hSub
        _ ≤ (badSlotsIn bad (B₁.slot + 1) n).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ livenessBudget n + 1 := by
            have := hBud (B₁.slot + 1)
            omega
    omega

/-- **Uniqueness of rented-stamp blocks** (Steps 1, 2, 3, 4a of LR2-MEMO §4.2):
at most one block on `c` satisfies `RentedAt n G sigSlot rented R`.
Requires no recency, no causal availability, and no minimum chain length. -/
theorem rented_unique
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G : Block} (hGslot : G.slot = 0)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot) :
    ∀ ⦃R : Nat⦄ ⦃B₁ B₂ : Block⦄,
      B₁ ∈ c → B₂ ∈ c →
      RentedAt n G sigSlot rented R B₁ →
      RentedAt n G sigSlot rented R B₂ →
      B₁ = B₂ := by
  intro R B₁ B₂ hB₁ hB₂ hR₁ hR₂
  rcases lt_trichotomy B₁.slot B₂.slot with hlt | heq | hgt
  · exact False.elim (rented_unique_lt hn hGslot hValid hBudget hOrd hClass hB₁ hB₂ hR₁ hR₂ hlt)
  · exact eq_of_mem_of_slot_eq hValid.2.1 hB₁ hB₂ heq
  · exact False.elim (rented_unique_lt hn hGslot hValid hBudget hOrd hClass hB₂ hB₁ hR₂ hR₁ hgt)

/-! ### Step 6: No forward-dated blocks -/

/-- **No forward-dated blocks** (Step 6 of LR2-MEMO §4.2):
every block `X ∈ c` satisfies `X.slot < sigSlot X + n`.
Requires no recency, no causal availability, and no minimum chain length. -/
theorem no_forward_dated
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G : Block} (hGslot : G.slot = 0)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot) :
    ∀ ⦃X : Block⦄, X ∈ c → X.slot < sigSlot X + n := by
  classical
  let bad : ByzantineSlots := fun s => rented s ∨ advBad s ∨ extra s
  have hBud : ∀ u, (badSlotsIn bad u n).card ≤ livenessBudget n := hBudget
  have hS : StrictSlots c := hValid.2.1
  have hQlt : livenessBudget n + 1 < quorum n := livenessBudget_add_one_lt_quorum hn
  intro B hBc
  by_contra hNotLt
  have hFwdB : sigSlot B + n ≤ B.slot := Nat.le_of_not_lt hNotLt
  -- Choose minimum-slot forward-dated block D on c
  let S : Finset Block := c.toFinset.filter fun X => sigSlot X + n ≤ X.slot
  have hSNonempty : S.Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hBc, hFwdB⟩⟩
  obtain ⟨D, hDS, hDMin⟩ := S.exists_min_image Block.slot hSNonempty
  have hDc : D ∈ c := List.mem_toFinset.mp (Finset.mem_filter.mp hDS).1
  have hFwdD : sigSlot D + n ≤ D.slot := (Finset.mem_filter.mp hDS).2
  have hMinD : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X + n ≤ X.slot → D.slot ≤ X.slot := by
    intro X hXc hFwdX
    exact hDMin X (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hXc, hFwdX⟩)
  let rD := sigSlot D
  let sD := D.slot
  let u := sD + 1 - n
  have huAdd : u + n = sD + 1 := by omega
  have hDense : quorum n ≤ (chainSlotsIn c u n).card :=
    quorum_le_chainSlotsIn_card hValid hDc (by omega)
  have hDneG : D ≠ G := by
    intro hEq; rw [hEq, hGslot] at hFwdD; omega
  -- Helper: classify every X ≠ D in W_D = [u, sD + 1)
  have hOther : ∀ ⦃X : Block⦄, X ∈ c → u ≤ X.slot → X.slot < u + n → X.slot ≠ sD →
      (X.slot = rD + 1 ∧ sD = rD + n) ∨ advBad X.slot := by
    intro X hXc hlo hhi hneD
    have hXneG : X ≠ G := by
      intro hEq; rw [hEq, hGslot] at hlo; omega
    have hSigLe : sigSlot X ≤ rD := sigSlot_le_of_slot_le hS hOrd hXc hDc (by omega)
    rcases hClass hXc hXneG with ⟨_, hHonHi⟩ | ⟨_, hRentMod⟩ | hAdv
    · left; omega
    · -- Past rental: sigSlot X ≤ rD < u ≤ X.slot, mod-eq ⇒ sigSlot X + n ≤ X.slot (min D)
      have hLt : sigSlot X < X.slot := by omega
      have hFwdX : sigSlot X + n ≤ X.slot := add_le_of_lt_of_mod_eq hLt hRentMod
      have hGeD : sD ≤ X.slot := hMinD hXc hFwdX
      omega
    · exact Or.inr hAdv
  -- Classify D itself
  rcases hClass hDc hDneG with ⟨_, hDHhi⟩ | ⟨hDRent, _⟩ | hDAdv
  · -- (Hon) for D contradicts sigSlot D + n ≤ D.slot
    omega
  · -- (Rent) for D: rented rD
    by_cases hExactGap : sD = rD + n
    · -- k' = 1: W_D = [rD + 1, rD + n + 1), bad rD removes 1 slot from [rD, rD + n)
      have hSub : chainSlotsIn c u n ⊆
          insert sD (insert (rD + 1) ((badSlotsIn bad rD n).erase rD)) := by
        intro s hs
        rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
        by_cases hEqD : X.slot = sD
        · rw [hEqD]; exact Finset.mem_insert_self _ _
        · rcases hOther hXc hlo hhi hEqD with ⟨hEq1, _⟩ | hAdv
          · rw [hEq1]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
            exact mem_badSlotsIn.mpr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl hAdv)⟩
      have hRmem : rD ∈ badSlotsIn bad rD n :=
        mem_badSlotsIn.mpr ⟨⟨le_rfl, by omega⟩, Or.inl hDRent⟩
      have hEraseCard : ((badSlotsIn bad rD n).erase rD).card ≤ livenessBudget n - 1 := by
        rw [Finset.card_erase_of_mem hRmem]
        have := hBud rD
        omega
      have hBpos : 1 ≤ livenessBudget n := livenessBudget_pos hn
      have hCard : (chainSlotsIn c u n).card ≤ livenessBudget n + 1 := by
        calc (chainSlotsIn c u n).card
            ≤ (insert sD (insert (rD + 1) ((badSlotsIn bad rD n).erase rD))).card :=
              Finset.card_le_card hSub
          _ ≤ (insert (rD + 1) ((badSlotsIn bad rD n).erase rD)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (((badSlotsIn bad rD n).erase rD).card + 1) + 1 := by
              have := Finset.card_insert_le (rD + 1) ((badSlotsIn bad rD n).erase rD)
              omega
          _ ≤ livenessBudget n + 1 := by omega
      omega
    · -- k' ≥ 2: sD > rD + n, so no (Hon) block fits in W_D
      have hSub : chainSlotsIn c u n ⊆ insert sD (badSlotsIn bad u n) := by
        intro s hs
        rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
        by_cases hEqD : X.slot = sD
        · rw [hEqD]; exact Finset.mem_insert_self _ _
        · rcases hOther hXc hlo hhi hEqD with ⟨_, hEqGap⟩ | hAdv
          · exact absurd hEqGap hExactGap
          · refine Finset.mem_insert_of_mem ?_
            exact mem_badSlotsIn.mpr ⟨⟨hlo, hhi⟩, Or.inr (Or.inl hAdv)⟩
      have hCard : (chainSlotsIn c u n).card ≤ livenessBudget n + 1 := by
        calc (chainSlotsIn c u n).card
            ≤ (insert sD (badSlotsIn bad u n)).card := Finset.card_le_card hSub
          _ ≤ (badSlotsIn bad u n).card + 1 := Finset.card_insert_le _ _
          _ ≤ livenessBudget n + 1 := by
              have := hBud u
              omega
      omega
  · -- (Adv) for D: bad sD, so sD itself is counted inside badSlotsIn bad u n
    have hSub : chainSlotsIn c u n ⊆ insert (rD + 1) (badSlotsIn bad u n) := by
      intro s hs
      rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
      by_cases hEqD : X.slot = sD
      · refine Finset.mem_insert_of_mem ?_
        refine mem_badSlotsIn.mpr ⟨⟨hlo, hhi⟩, ?_⟩
        rw [hEqD]
        exact Or.inr (Or.inl hDAdv)
      · rcases hOther hXc hlo hhi hEqD with ⟨hEq1, _⟩ | hAdv
        · rw [hEq1]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          exact mem_badSlotsIn.mpr ⟨⟨hlo, hhi⟩, Or.inr (Or.inl hAdv)⟩
    have hCard : (chainSlotsIn c u n).card ≤ livenessBudget n + 1 := by
      calc (chainSlotsIn c u n).card
          ≤ (insert (rD + 1) (badSlotsIn bad u n)).card := Finset.card_le_card hSub
        _ ≤ (badSlotsIn bad u n).card + 1 := Finset.card_insert_le _ _
        _ ≤ livenessBudget n + 1 := by
            have := hBud u
            omega
    omega

/-! ### Step 4b: No backdated blocks (LR5-MEMO §1.3) -/

/-- **No backdated blocks** (Step 4b of LR5-MEMO §1.3):
under causal availability, recency `cc ≤ cmax n`, and `(L1)` (`n - 1 ≤ T.slot`
when `3 ≤ cc`), every non-genesis block `X ∈ c` satisfies `sigSlot X < X.slot + n`. -/
theorem no_backdated
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    ∀ ⦃X : Block⦄, X ∈ c → X ≠ G → sigSlot X < X.slot + n := by
  classical
  let bad : ByzantineSlots := fun s => rented s ∨ advBad s ∨ extra s
  have hBud : ∀ u, (badSlotsIn bad u n).card ≤ livenessBudget n := hBudget
  have hS : StrictSlots c := hValid.2.1
  have hQlt : livenessBudget n + 1 < quorum n := livenessBudget_add_one_lt_quorum hn
  have hTc : T ∈ c := List.mem_of_getLast? hTip
  intro B hBc hBneG
  by_contra hNotLt
  have hBackB : B.slot + n ≤ sigSlot B := Nat.le_of_not_lt hNotLt
  -- Step 4b.1: Choose maximum-slot backdated non-genesis block Z on c
  let S : Finset Block := c.toFinset.filter fun X => X ≠ G ∧ X.slot + n ≤ sigSlot X
  have hSNonempty : S.Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hBc, hBneG, hBackB⟩⟩
  obtain ⟨Z, hZS, hZMax⟩ := S.exists_max_image Block.slot hSNonempty
  have hZc : Z ∈ c := List.mem_toFinset.mp (Finset.mem_filter.mp hZS).1
  have hZneG : Z ≠ G := (Finset.mem_filter.mp hZS).2.1
  have hBackZ : Z.slot + n ≤ sigSlot Z := (Finset.mem_filter.mp hZS).2.2
  have hMaxZ : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G → X.slot + n ≤ sigSlot X → X.slot ≤ Z.slot := by
    intro X hXc hXneG hBackX
    exact hZMax X (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hXc, hXneG, hBackX⟩)
  let sZ := Z.slot
  let rZ := sigSlot Z
  let t := T.slot
  have hsZpos : 1 ≤ sZ := slot_pos_of_ne_head hS hHead hGslot hZc hZneG
  have hsZleT : sZ ≤ t := slot_le_tip hS hTip hZc
  -- Step 4b.2: Backdated-Block Ceiling: t ≤ sZ + n - 1
  have htLe : t ≤ sZ + n - 1 := by
    by_contra hGt
    have hMat : (sZ + 1) + n ≤ T.slot + 1 := by omega
    have hDense : quorum n ≤ (chainSlotsIn c (sZ + 1) n).card :=
      quorum_le_chainSlotsIn_card hValid hTc hMat
    have hSub : chainSlotsIn c (sZ + 1) n ⊆
        insert (sZ + n) (badSlotsIn bad (sZ + 1) n) := by
      intro s hs
      rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
      have hXneG : X ≠ G := by
        intro hEq; rw [hEq, hGslot] at hlo; omega
      have hSigGe : sZ + n ≤ sigSlot X := by
        have := sigSlot_le_of_slot_le hS hOrd hZc hXc (by omega)
        omega
      rcases hClass hXc hXneG with ⟨hHonLo, _⟩ | ⟨_, hRentMod⟩ | hAdv
      · -- (Hon): sigSlot X ≤ X.slot ≤ sZ + n ≤ sigSlot X ⇒ X.slot = sZ + n
        have : X.slot = sZ + n := by omega
        rw [this]; exact Finset.mem_insert_self _ _
      · -- (Rent): sigSlot X = X.slot (= sZ + n), or X.slot + n ≤ sigSlot X (max Z)
        by_cases hEqSig : sigSlot X = X.slot
        · have : X.slot = sZ + n := by omega
          rw [this]; exact Finset.mem_insert_self _ _
        · have hLt : X.slot < sigSlot X := by omega
          have hBackX : X.slot + n ≤ sigSlot X := add_le_of_lt_of_mod_eq hLt hRentMod.symm
          have hLeZ : X.slot ≤ sZ := hMaxZ hXc hXneG hBackX
          omega
      · -- (Adv): bad X.slot
        refine Finset.mem_insert_of_mem ?_
        exact mem_badSlotsIn.mpr ⟨⟨hlo, hhi⟩, Or.inr (Or.inl hAdv)⟩
    have hCard : (chainSlotsIn c (sZ + 1) n).card ≤ livenessBudget n + 1 := by
      calc (chainSlotsIn c (sZ + 1) n).card
          ≤ (insert (sZ + n) (badSlotsIn bad (sZ + 1) n)).card := Finset.card_le_card hSub
        _ ≤ (badSlotsIn bad (sZ + 1) n).card + 1 := Finset.card_insert_le _ _
        _ ≤ livenessBudget n + 1 := by
            have := hBud (sZ + 1)
            omega
    omega
  -- Every block strictly above Z is advBad
  have hAboveAdv : ∀ ⦃X : Block⦄, X ∈ c → sZ < X.slot → advBad X.slot := by
    intro X hXc hGtZ
    have hXneG : X ≠ G := by
      intro hEq; rw [hEq, hGslot] at hGtZ; omega
    have hXleT : X.slot ≤ t := slot_le_tip hS hTip hXc
    have hSigGe : sZ + n ≤ sigSlot X := by
      have := sigSlot_le_of_slot_le hS hOrd hZc hXc (by omega)
      omega
    have hStrictBack : X.slot < sigSlot X := by omega
    rcases hClass hXc hXneG with ⟨hHonLo, _⟩ | ⟨_, hRentMod⟩ | hAdv
    · omega
    · have hBackX : X.slot + n ≤ sigSlot X :=
        add_le_of_lt_of_mod_eq hStrictBack hRentMod.symm
      have hLeZ : X.slot ≤ sZ := hMaxZ hXc hXneG hBackX
      omega
    · exact hAdv
  -- Step 4b.3: Recency bounds on rZ, t, d
  have hrZle : rZ ≤ t + cc := le_trans (hAvail hZc) hRec
  have hccLePred : cc ≤ n - 1 := le_trans hcc cmax_le_pred
  have hrZlt : rZ < sZ + 2 * n := by omega
  -- Step 4b.4: Bound blocks strictly above Z: (chainSlotsIn c (sZ + 1) (n - 1)).card ≤ b - 1
  have hAboveCard : (chainSlotsIn c (sZ + 1) (n - 1)).card ≤ livenessBudget n - 1 := by
    rcases hClass hZc hZneG with ⟨hZHonLo, _⟩ | ⟨hZRent, hZMod⟩ | hZAdv
    · -- (Hon) contradicts sZ + n ≤ rZ
      omega
    · -- (Z-rent): rZ = sZ + n, so bad (sZ + n) sits in [sZ + 1, sZ + 1 + n)
      have hrZeq : rZ = sZ + n :=
        eq_add_of_mod_eq_of_lt_two_mul hZMod.symm hBackZ hrZlt
      have hBadTop : bad (sZ + n) := by
        rw [← hrZeq]
        exact Or.inl hZRent
      have hTopMem : sZ + n ∈ badSlotsIn bad (sZ + 1) n :=
        mem_badSlotsIn.mpr ⟨⟨by omega, by omega⟩, hBadTop⟩
      have hSub : chainSlotsIn c (sZ + 1) (n - 1) ⊆
          (badSlotsIn bad (sZ + 1) n).erase (sZ + n) := by
        intro s hs
        rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
        refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
        exact mem_badSlotsIn.mpr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl (hAboveAdv hXc (by omega)))⟩
      calc (chainSlotsIn c (sZ + 1) (n - 1)).card
          ≤ ((badSlotsIn bad (sZ + 1) n).erase (sZ + n)).card := Finset.card_le_card hSub
        _ = (badSlotsIn bad (sZ + 1) n).card - 1 := Finset.card_erase_of_mem hTopMem
        _ ≤ livenessBudget n - 1 := by
            have := hBud (sZ + 1)
            omega
    · -- (Z-adv): bad sZ sits in [sZ, sZ + n)
      have hsZMem : sZ ∈ badSlotsIn bad sZ n :=
        mem_badSlotsIn.mpr ⟨⟨le_rfl, by omega⟩, Or.inr (Or.inl hZAdv)⟩
      have hSub : chainSlotsIn c (sZ + 1) (n - 1) ⊆
          (badSlotsIn bad sZ n).erase sZ := by
        intro s hs
        rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
        refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
        exact mem_badSlotsIn.mpr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl (hAboveAdv hXc (by omega)))⟩
      calc (chainSlotsIn c (sZ + 1) (n - 1)).card
          ≤ ((badSlotsIn bad sZ n).erase sZ).card := Finset.card_le_card hSub
        _ = (badSlotsIn bad sZ n).card - 1 := Finset.card_erase_of_mem hsZMem
        _ ≤ livenessBudget n - 1 := by
            have := hBud sZ
            omega
  -- Split 4 ≤ n ≤ 8 vs 9 ≤ n
  by_cases hn8 : n ≤ 8
  · -- For 4 ≤ n ≤ 8: b = 1 ⇒ no blocks strictly above Z ⇒ t = sZ ⇒ contradiction with cc ≤ n - 1
    have hb1 : livenessBudget n = 1 := livenessBudget_eq_one_of_le_eight hn hn8
    have hZero : (chainSlotsIn c (sZ + 1) (n - 1)).card = 0 := by omega
    have htEq : t = sZ := by
      by_contra hne
      have hTmem : t ∈ chainSlotsIn c (sZ + 1) (n - 1) :=
        mem_chainSlotsIn.mpr ⟨T, hTc, ⟨by omega, by omega⟩, rfl⟩
      have hPos : 0 < (chainSlotsIn c (sZ + 1) (n - 1)).card :=
        Finset.card_pos.mpr ⟨t, hTmem⟩
      omega
    omega
  · -- Step 4b.5 & 4b.6 for n ≥ 9: cmax n = quorum n - b, and t ≥ n - 1
    have hn9 : 9 ≤ n := by omega
    have hb2 : 2 ≤ livenessBudget n := livenessBudget_ge_two_of_ge_nine hn9
    have hccBound : cc ≤ quorum n - livenessBudget n := by
      have hcmax : cmax n = quorum n - livenessBudget n := by
        unfold cmax
        simp [hn8]
      omega
    have htMat : n - 1 ≤ t := by
      by_cases hcc3 : 3 ≤ cc
      · exact hL1 hcc3
      · omega
    let u := t + 1 - n
    have huAdd : u + n = t + 1 := by omega
    have hDense : quorum n ≤ (chainSlotsIn c u n).card :=
      quorum_le_chainSlotsIn_card hValid hTc (by omega)
    have hSub : chainSlotsIn c u n ⊆
        Finset.Ico u (sZ + 1) ∪ chainSlotsIn c (sZ + 1) (n - 1) := by
      intro s hs
      rcases mem_chainSlotsIn.mp hs with ⟨X, hXc, ⟨hlo, hhi⟩, rfl⟩
      have hXleT : X.slot ≤ t := slot_le_tip hS hTip hXc
      by_cases hleZ : X.slot ≤ sZ
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hlo, by omega⟩)
      · exact Finset.mem_union_right _
          (mem_chainSlotsIn.mpr ⟨X, hXc, ⟨by omega, by omega⟩, rfl⟩)
    have hIcoCard : (Finset.Ico u (sZ + 1)).card ≤ cc := by
      rw [Nat.card_Ico]
      omega
    have hCard : (chainSlotsIn c u n).card ≤ cc + (livenessBudget n - 1) := by
      calc (chainSlotsIn c u n).card
          ≤ (Finset.Ico u (sZ + 1) ∪ chainSlotsIn c (sZ + 1) (n - 1)).card :=
            Finset.card_le_card hSub
        _ ≤ (Finset.Ico u (sZ + 1)).card + (chainSlotsIn c (sZ + 1) (n - 1)).card :=
            Finset.card_union_le _ _
        _ ≤ cc + (livenessBudget n - 1) := Nat.add_le_add hIcoCard hAboveCard
    omega

/-! ### Exact stamp, combined theorem, and split corollary -/

/-- **Exact stamp of rented-stamp blocks**: every block `B ∈ c` satisfying
`RentedAt n G sigSlot rented R B` has `B.slot = R`. -/
theorem rented_exact
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    ∀ ⦃R : Nat⦄ ⦃B : Block⦄,
      B ∈ c → RentedAt n G sigSlot rented R B → B.slot = R := by
  intro R B hBc hR
  have hFwd := no_forward_dated hn hGslot hValid hBudget hOrd hClass hBc
  have hBack := no_backdated hn hHead hGslot hTip hValid hBudget hOrd hClass
    hAvail hRec hcc hL1 hBc hR.1
  rw [hR.2.1] at hFwd hBack
  exact eq_of_mod_eq_of_bounds hR.2.2.2 hFwd hBack

/-- **Owner's Rented-Stamp Lemma (combined, `ValidChain` form)**:
both uniqueness (`uniq`) and exact stamp (`exact`) for all `n ≥ 4`. -/
theorem rented_stamp_lemma
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    (∀ ⦃R : Nat⦄ ⦃B₁ B₂ : Block⦄,
      B₁ ∈ c → B₂ ∈ c →
      RentedAt n G sigSlot rented R B₁ →
      RentedAt n G sigSlot rented R B₂ →
      B₁ = B₂) ∧
    (∀ ⦃R : Nat⦄ ⦃B : Block⦄,
      B ∈ c → RentedAt n G sigSlot rented R B → B.slot = R) :=
  ⟨rented_unique hn hGslot hValid hBudget hOrd hClass,
   rented_exact hn hHead hGslot hTip hValid hBudget hOrd hClass hAvail hRec hcc hL1⟩

/-- **Owner's Rented-Stamp Lemma (`validChain = true` form)** via `validChain_sound`. -/
theorem rented_stamp_lemma_of_validChain
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : validChain n c = true)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    (∀ ⦃R : Nat⦄ ⦃B₁ B₂ : Block⦄,
      B₁ ∈ c → B₂ ∈ c →
      RentedAt n G sigSlot rented R B₁ →
      RentedAt n G sigSlot rented R B₂ →
      B₁ = B₂) ∧
    (∀ ⦃R : Nat⦄ ⦃B : Block⦄,
      B ∈ c → RentedAt n G sigSlot rented R B → B.slot = R) :=
  rented_stamp_lemma hn hHead hGslot hTip (validChain_sound hValid)
    hBudget hOrd hClass hAvail hRec hcc hL1

/-- **Corrected split (b') of LR3 §3(b)**: every non-genesis block `X ∈ c`
either satisfies `(Hon)` and is not a backdated rental, or satisfies
`advBad X.slot`, or satisfies `rented (sigSlot X) ∧ X.slot = sigSlot X`. -/
theorem rented_or_honest_or_adv_split
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : ValidChain n c)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      ((sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∧
        ¬ (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n ∧ X.slot < sigSlot X)) ∨
      advBad X.slot ∨
      (rented (sigSlot X) ∧ X.slot = sigSlot X) := by
  intro X hXc hXneG
  rcases hClass hXc hXneG with ⟨hLo, hHi⟩ | ⟨hRent, hMod⟩ | hAdv
  · refine Or.inl ⟨⟨hLo, hHi⟩, ?_⟩
    rintro ⟨_, _, hLt⟩
    omega
  · have hEq := rented_exact hn hHead hGslot hTip hValid hBudget hOrd hClass
      hAvail hRec hcc hL1 hXc ⟨hXneG, rfl, hRent, hMod.symm⟩
    exact Or.inr (Or.inr ⟨hRent, hEq⟩)
  · exact Or.inr (Or.inl hAdv)

/-- **Corrected split (b') (`validChain = true` form)** via `validChain_sound`. -/
theorem rented_or_honest_or_adv_split_of_validChain
    {n : Nat} (hn : 4 ≤ n)
    {c : Chain} {G T : Block}
    (hHead : c.head? = some G) (hGslot : G.slot = 0)
    (hTip : c.getLast? = some T)
    (hValid : validChain n c = true)
    {sigSlot : Block → Nat}
    {rented advBad extra : Nat → Prop}
    (hBudget : ByzantineBoundedG (livenessBudget n) n
      (fun s => rented s ∨ advBad s ∨ extra s))
    (hOrd : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
      blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
      sigSlot P ≤ sigSlot C)
    (hClass : ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      (sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∨
      (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n) ∨
      advBad X.slot)
    {rver cc : Nat}
    (hAvail : ∀ ⦃X : Block⦄, X ∈ c → sigSlot X ≤ rver)
    (hRec : rver ≤ T.slot + cc)
    (hcc : cc ≤ cmax n)
    (hL1 : 3 ≤ cc → n - 1 ≤ T.slot) :
    ∀ ⦃X : Block⦄, X ∈ c → X ≠ G →
      ((sigSlot X ≤ X.slot ∧ X.slot ≤ sigSlot X + 1) ∧
        ¬ (rented (sigSlot X) ∧ sigSlot X % n = X.slot % n ∧ X.slot < sigSlot X)) ∨
      advBad X.slot ∨
      (rented (sigSlot X) ∧ X.slot = sigSlot X) :=
  rented_or_honest_or_adv_split hn hHead hGslot hTip (validChain_sound hValid)
    hBudget hOrd hClass hAvail hRec hcc hL1

end MoltPetit.Model.RentedStamp
