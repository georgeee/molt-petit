import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.KeyStealingWindowCore
import MoltPetit.Model.KeyStealingLockstepCert
import MoltPetit.Model.KeyRotationLossSchedLock
import Spec.Statements

/-!
# Mode 3 under key theft and timed rentals

Proves `thm_lockstep_theft_finality` (full signed chains) and
`thm_lockstep_theft_certified_finality` (certified chains), plus the chain-level core
`lockstep_theft_chain_finality` consumed by the Rust deployed client theorem, following
Lemmas A, B, C and the main proof of Theorem `thm:lock-time`.
-/

namespace MoltPetit.Model

private noncomputable def firstSigSlot (log : TimedLog) (G B : Block) : Nat :=
  if B = G then 0 else sInf { r : Nat | B ∈ log r }

private theorem firstSigSlot_mem {log : TimedLog} {G B : Block} {R : Nat}
    (hAvail : AvailableAt log G B R) (hNeG : B ≠ G) :
    B ∈ log (firstSigSlot log G B) := by
  classical
  rcases hAvail with rfl | ⟨r, _, hr⟩
  · exact absurd rfl hNeG
  · simp only [firstSigSlot, hNeG, ↓reduceIte]
    exact Nat.sInf_mem (⟨r, hr⟩ : { r : Nat | B ∈ log r }.Nonempty)

private theorem firstSigSlot_le_of_avail {log : TimedLog} {G B : Block} {R : Nat}
    (hAvail : AvailableAt log G B R) :
    firstSigSlot log G B ≤ R := by
  classical
  rcases hAvail with rfl | ⟨r, hr, hrlog⟩
  · simp [firstSigSlot]
  · by_cases hG : B = G
    · simp [firstSigSlot, hG]
    · simp only [firstSigSlot, hG, ↓reduceIte]
      exact le_trans (Nat.sInf_le hrlog) hr

private theorem firstSigSlot_le_of_slot_le {n : Nat} {Adm : Block → Prop}
    {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {A B : Block} (hA : A ∈ c) (hB : B ∈ c) (hBNeG : B ≠ G)
    (hslot : A.slot ≤ B.slot) :
    firstSigSlot log G A ≤ firstSigSlot log G B := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hrB : B ∈ log (firstSigSlot log G B) := firstSigSlot_mem (hAvail B hB) hBNeG
  have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hrB hA hslot
  exact firstSigSlot_le_of_avail hAvailA

private theorem theft_slot_le_tip_of_mem {c : Chain} (hS : StrictSlots c)
    {tip B : Block} (hTip : c.getLast? = some tip) (hB : B ∈ c) :
    B.slot ≤ tip.slot := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hTipAt := blockAt_getLast hTip
  have hm_le : m ≤ c.length - 1 := by
    unfold blockAt? at hm
    exact Nat.le_pred_of_lt (List.getElem?_eq_some_iff.mp hm).1
  have hgap := slot_ge_of_height_gap hS hm hTipAt hm_le
  omega

private theorem lockstepOk_same_keyIndex {n : Nat} {c : Chain}
    (hLock : lockstepOk n c = true) {A B : Block}
    (hA : A ∈ c) (hB : B ∈ c) (hdiv : A.slot / n = B.slot / n) :
    A.keyIndex = B.keyIndex := by
  have hp := List.pairwise_iff_getElem.mp ((lockstepOk_iff_pairwise c).mp hLock)
  obtain ⟨i, hi⟩ := exists_blockAt_of_mem hA
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hB
  have hi' := List.getElem?_eq_some_iff.mp (by unfold blockAt? at hi; exact hi)
  have hj' := List.getElem?_eq_some_iff.mp (by unfold blockAt? at hj; exact hj)
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := hp i j hi'.1 hj'.1 hij
    rw [hi'.2, hj'.2] at h
    exact h.1 hdiv
  · rw [hi] at hj; injection hj with hEq; rw [hEq]
  · have h := hp j i hj'.1 hi'.1 hij
    rw [hj'.2, hi'.2] at h
    exact (h.1 hdiv.symm).symm

private theorem two_maxByzantine_lt_quorum {n : Nat} (hn : 1 ≤ n) :
    2 * maxByzantine n < quorum n := by
  unfold maxByzantine quorum
  omega

private theorem theft_quorum_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ quorum n := by
  unfold quorum
  omega

private theorem lt_succ_div_mul {x n : Nat} (hn : 0 < n) : x < (x / n + 1) * n := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.mod_lt x hn
  have h3 : (x / n + 1) * n = n * (x / n) + n := by ring
  omega

private theorem grid_window_complete_dense {n : Nat} {c : Chain} {tip : Block}
    (hc : ValidChain n c) (hTip : c.getLast? = some tip)
    {W : Nat} (hComp : W * n + n ≤ tip.slot + 1) :
    quorum n ≤ (chainSlotsIn c (W * n) n).card := by
  have hTipAt := blockAt_getLast hTip
  have hDense := hc.2.2.2 hTipAt (W * n) hComp
  rw [chainSlotsIn_card hc.2.1 (W * n) n]
  exact hDense

private theorem mem_Ico_div_eq {n W s : Nat} (hlo : W * n ≤ s) (hhi : s < W * n + n) :
    s / n = W := by
  have hn0 : 0 < n := by omega
  have h1 : W ≤ s / n := (Nat.le_div_iff_mul_le hn0).mpr (by simpa [Nat.mul_comm] using hlo)
  have h2 : s / n < W + 1 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
    have : W * n + n = (W + 1) * n := by ring
    omega)
  omega

private theorem prod_inj_on_grid {n W : Nat} :
    ∀ s₁ ∈ Finset.Ico (W * n) (W * n + n),
      ∀ s₂ ∈ Finset.Ico (W * n) (W * n + n),
      producerForSlot n s₁ = producerForSlot n s₂ → s₁ = s₂ := by
  intro s₁ hs₁ s₂ hs₂ hmod
  rw [Finset.mem_Ico] at hs₁ hs₂
  have hd₁ : s₁ / n = W := mem_Ico_div_eq hs₁.1 hs₁.2
  have hd₂ : s₂ / n = W := mem_Ico_div_eq hs₂.1 hs₂.2
  unfold producerForSlot at hmod
  have h1 := Nat.div_add_mod s₁ n
  have h2 := Nat.div_add_mod s₂ n
  rw [hd₁] at h1
  rw [hd₂] at h2
  omega

private theorem badSlotsIn_prod_mem_card_le {n W : Nat} (V : Finset Nat) :
    (badSlotsIn (fun s => producerForSlot n s ∈ V) (W * n) n).card ≤ V.card := by
  refine Finset.card_le_card_of_injOn (producerForSlot n) ?_ ?_
  · intro s hs
    simp only [badSlotsIn, Finset.mem_coe, Finset.mem_filter] at hs
    exact hs.2
  · intro s₁ hs₁ s₂ hs₂ hmod
    simp only [badSlotsIn, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hs₁ hs₂
    exact prod_inj_on_grid s₁ (Finset.mem_Ico.mpr hs₁.1) s₂ (Finset.mem_Ico.mpr hs₂.1) hmod

open Classical in
/-- **Lemma A (one window, `thm:lock-time`):** on any complete grid window `W ≥ 1` where every
rented block of `c` in `W` has its earliest signature inside `stretch(W)`, there exists an
honest block of `c` in `W`, all blocks of `c` in `W` declare `rosterGen W`, and every bad
block of `c` in `W` has its producer counted in budget `(i)` for `W`. -/
private lemma lemma_A {n σ δ_s ℓ p : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Adm : Block → Prop} {log : TimedLog} {G : Block}
    (hexec : LockstepTheftExecutionOn Adm n rosterGen rentedAt Stolen σ δ_s log G)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hGSlot : G.slot = 0)
    {c : Chain} (hc : ValidChain n c) (hLock : lockstepOk n c = true)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {tip : Block} (hTip : c.getLast? = some tip)
    {W : Nat} (hW : 1 ≤ W) (hComp : W * n + n ≤ tip.slot + 1)
    (hStretchR : ∀ B ∈ c, B.slot / n = W →
      rentedAt (producerForSlot n B.slot) (firstSigSlot log G B) →
      W * n ≤ firstSigSlot log G B + ℓ ∧ firstSigSlot log G B < W * n + n + p) :
    (∃ B ∈ c, B.slot / n = W ∧ B ≠ G ∧
      ¬ badLockTheft n rentedAt Stolen B (firstSigSlot log G B)) ∧
    (∀ B ∈ c, B.slot / n = W → B.keyIndex = rosterGen W) ∧
    (∀ B ∈ c, B.slot / n = W →
      badLockTheft n rentedAt Stolen B (firstSigSlot log G B) →
      producerForSlot n B.slot ∈ (Finset.range n).filter fun v =>
        (∃ r, W * n ≤ r + ℓ ∧ r < W * n + n + p ∧ rentedAt v r) ∨
          Stolen v (rosterGen W)) := by
  let S := chainSlotsIn c (W * n) n
  have hS_card : quorum n ≤ S.card := grid_window_complete_dense hc hTip hComp
  have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (theft_quorum_pos hn) hS_card)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨B₀, hB₀c, ⟨hB₀lo, hB₀hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs₀
  have hB₀div : B₀.slot / n = W := mem_Ico_div_eq hB₀lo hB₀hi
  let g : Nat := B₀.keyIndex
  have hAllG : ∀ B ∈ c, B.slot / n = W → B.keyIndex = g :=
    fun B hBc hBdiv => lockstepOk_same_keyIndex hLock hBc hB₀c (hBdiv.trans hB₀div.symm)
  have hHon : ∃ B ∈ c, B.slot / n = W ∧ B ≠ G ∧
      ¬ badLockTheft n rentedAt Stolen B (firstSigSlot log G B) := by
    by_contra hNoHon
    push Not at hNoHon
    let VW : Finset Nat := (Finset.range n).filter fun v =>
      (∃ r, W * n ≤ r + ℓ ∧ r < W * n + n + p ∧ rentedAt v r) ∨ Stolen v (rosterGen W)
    let VT : Finset Nat := (Finset.range n).filter fun v => Stolen v g
    let SV := S.image (producerForSlot n)
    have hSV_card : SV.card = S.card := by
      refine Finset.card_image_iff.mpr ?_
      intro s₁ hs₁ s₂ hs₂ hmod
      obtain ⟨_, _, ⟨h1lo, h1hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs₁
      obtain ⟨_, _, ⟨h2lo, h2hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs₂
      exact prod_inj_on_grid _ (Finset.mem_Ico.mpr ⟨h1lo, h1hi⟩)
        _ (Finset.mem_Ico.mpr ⟨h2lo, h2hi⟩) hmod
    have hSub : SV ⊆ VW ∪ VT := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
      obtain ⟨B, hBc, ⟨hBlo, hBhi⟩, rfl⟩ := mem_chainSlotsIn.mp hs
      have hBdiv : B.slot / n = W := mem_Ico_div_eq hBlo hBhi
      have hBneG : B ≠ G := by
        intro hEq
        have h1 : B.slot = 0 := hEq ▸ hGSlot
        have h2 : n ≤ B.slot := le_trans (Nat.le_mul_of_pos_left n hW) hBlo
        omega
      have hBad := hNoHon B hBc hBdiv hBneG
      have hVlt : producerForSlot n B.slot ∈ Finset.range n :=
        Finset.mem_range.mpr (Nat.mod_lt B.slot (by omega))
      rcases hBad with hRent | hStol
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hVlt, Or.inl ⟨firstSigSlot log G B,
            (hStretchR B hBc hBdiv hRent).1, (hStretchR B hBc hBdiv hRent).2, hRent⟩⟩)
      · rw [hAllG B hBc hBdiv] at hStol
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hVlt, hStol⟩)
    have hCardLe : quorum n ≤ (VW ∪ VT).card := by
      calc quorum n ≤ S.card := hS_card
        _ = SV.card := hSV_card.symm
        _ ≤ (VW ∪ VT).card := Finset.card_le_card hSub
    have hUnionLe : (VW ∪ VT).card ≤ 2 * maxByzantine n := by
      have h1 := Finset.card_union_le VW VT
      have h2 : VW.card ≤ maxByzantine n := hBudget.windowBound W
      have h3 : VT.card ≤ maxByzantine n := hBudget.genBound g
      omega
    have hContra := two_maxByzantine_lt_quorum hn
    omega
  obtain ⟨B₁, hB₁c, hB₁div, hB₁neG, hB₁hon⟩ := hHon
  have hr₁ : B₁ ∈ log (firstSigSlot log G B₁) := firstSigSlot_mem (hAvail B₁ hB₁c) hB₁neG
  have hB₁ver : B₁.keyIndex = rosterGen W := by
    have := hexec.declared hr₁ (hAdm B₁ hB₁c hB₁neG) hB₁neG hB₁hon
    rwa [hB₁div] at this
  have hAllRg : ∀ B ∈ c, B.slot / n = W → B.keyIndex = rosterGen W := by
    intro B hBc hBdiv
    rw [hAllG B hBc hBdiv, ← hAllG B₁ hB₁c hB₁div, hB₁ver]
  refine ⟨⟨B₁, hB₁c, hB₁div, hB₁neG, hB₁hon⟩, hAllRg, ?_⟩
  intro B hBc hBdiv hBad
  have hVlt : producerForSlot n B.slot ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.mod_lt B.slot (by omega))
  refine Finset.mem_filter.mpr ⟨hVlt, ?_⟩
  rcases hBad with hRent | hStol
  · exact Or.inl ⟨firstSigSlot log G B,
      (hStretchR B hBc hBdiv hRent).1, (hStretchR B hBc hBdiv hRent).2, hRent⟩
  · rw [hAllRg B hBc hBdiv] at hStol
    exact Or.inr hStol

/-- **Lemma B (not too early, `thm:lock-time`):** every non-genesis block `B` of `c` satisfies
`B.slot ≤ firstSigSlot log G B + ℓ`. -/
private lemma lemma_B {n σ δ_s ℓ p : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Adm : Block → Prop} {log : TimedLog} {G : Block}
    (hexec : LockstepTheftExecutionOn Adm n rosterGen rentedAt Stolen σ δ_s log G)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n - 1 + σ ≤ ℓ)
    (hGSlot : G.slot = 0)
    {c : Chain} (hc : ValidChain n c) (hLock : lockstepOk n c = true)
    (hHead : blockAt? c 0 = some G) (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {tip : Block} (hTip : c.getLast? = some tip) :
    ∀ B ∈ c, B ≠ G → B.slot ≤ firstSigSlot log G B + ℓ := by
  classical
  by_contra hContra
  push Not at hContra
  have hEx : ∃ m, ∃ B, blockAt? c m = some B ∧ B ≠ G ∧ firstSigSlot log G B + ℓ < B.slot := by
    obtain ⟨B, hBc, hBneG, hEarly⟩ := hContra
    obtain ⟨m, hm⟩ := exists_blockAt_of_mem hBc
    exact ⟨m, B, hm, hBneG, hEarly⟩
  let m₀ := Nat.find hEx
  obtain ⟨B, hBm, hBneG, hEarly⟩ := Nat.find_spec hEx
  have hMin : ∀ k < m₀, ∀ X, blockAt? c k = some X → X ≠ G →
      X.slot ≤ firstSigSlot log G X + ℓ := by
    intro k hk X hXk hXneG
    by_contra hLt
    push Not at hLt
    exact Nat.find_min hEx hk ⟨X, hXk, hXneG, hLt⟩
  let r := firstSigSlot log G B
  let U := B.slot / n
  have hU_ge : 2 ≤ U := by
    by_contra hU_lt
    have hU_le : U ≤ 1 := by omega
    have h1 := lt_succ_div_mul (x := B.slot) (by omega : 0 < n)
    have h2 : (B.slot / n + 1) * n ≤ 2 * n := Nat.mul_le_mul_right n (by dsimp [U] at hU_le; omega)
    omega
  let V := U - 1
  have hV_ge : 1 ≤ V := by omega
  have hBc : B ∈ c := mem_of_blockAt hBm
  have hB_le_tip : B.slot ≤ tip.slot := theft_slot_le_tip_of_mem hc.2.1 hTip hBc
  have hV_comp : V * n + n ≤ tip.slot + 1 := by
    have hVn : V * n + n = U * n := by
      have : V + 1 = U := by omega
      calc V * n + n = (V + 1) * n := by ring
        _ = U * n := by rw [this]
    have hUn_le : U * n ≤ B.slot := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le B.slot n
    omega
  have hB_lt_next : B.slot < V * n + 2 * n := by
    have h1 := lt_succ_div_mul (x := B.slot) (by omega : 0 < n)
    have h2 : (B.slot / n + 1) * n = V * n + 2 * n := by
      have : B.slot / n + 1 = V + 2 := by dsimp [V, U]; omega
      rw [this]; ring
    omega
  have hStretchR : ∀ X ∈ c, X.slot / n = V →
      rentedAt (producerForSlot n X.slot) (firstSigSlot log G X) →
      V * n ≤ firstSigSlot log G X + ℓ ∧ firstSigSlot log G X < V * n + n + p := by
    intro X hXc hXdiv _
    have hXlo : V * n ≤ X.slot := by
      rw [← hXdiv, Nat.mul_comm]
      exact Nat.mul_div_le X.slot n
    have hXhi : X.slot < V * n + n := by
      have h1 := lt_succ_div_mul (x := X.slot) (by omega : 0 < n)
      have h2 : (X.slot / n + 1) * n = V * n + n := by rw [hXdiv]; ring
      omega
    have hXltB : X.slot < B.slot := by
      have hUn : V * n + n = U * n := by
        have : V + 1 = U := by omega
        calc V * n + n = (V + 1) * n := by ring
          _ = U * n := by rw [this]
      have hUn_le : U * n ≤ B.slot := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le B.slot n
      omega
    obtain ⟨k, hXk⟩ := exists_blockAt_of_mem hXc
    have hk_lt : k < m₀ := by
      by_contra hk_ge
      have hm_le : m₀ ≤ k := by omega
      have := blockAt_index_le_of_slot_le hc.2.1 hXk hBm (le_of_lt hXltB)
      have := strictSlots_lt hc.2.1 hBm hXk (lt_of_le_of_ne hm_le (fun hEq => by
        subst hEq; rw [hBm] at hXk; injection hXk with hB; rw [hB] at hXltB; omega))
      omega
    have hXneG : X ≠ G := by
      intro hEq
      have h1 : X.slot = 0 := hEq ▸ hGSlot
      have h2 : n ≤ X.slot := le_trans (Nat.le_mul_of_pos_left n hV_ge) hXlo
      omega
    have hX_not_early : X.slot ≤ firstSigSlot log G X + ℓ := hMin k hk_lt X hXk hXneG
    have hXr : firstSigSlot log G X ≤ r :=
      firstSigSlot_le_of_slot_le hexec.chain_order hc hHead hAdm hAvail hXc hBc hBneG
        (le_of_lt hXltB)
    have hr_lt_X : r + σ < X.slot := by omega
    omega
  obtain ⟨⟨X₀, hX₀c, hX₀div, hX₀neG, hX₀hon⟩, _, _⟩ :=
    lemma_A hn hexec hBudget hGSlot hc hLock hAdm hAvail hTip hV_ge hV_comp hStretchR
  have hX₀lo : V * n ≤ X₀.slot := by
    rw [← hX₀div, Nat.mul_comm]
    exact Nat.mul_div_le X₀.slot n
  have hX₀ltB : X₀.slot < B.slot := by
    have hX₀hi : X₀.slot < V * n + n := by
      have h1 := lt_succ_div_mul (x := X₀.slot) (by omega : 0 < n)
      have h2 : (X₀.slot / n + 1) * n = V * n + n := by rw [hX₀div]; ring
      omega
    have hUn : V * n + n = U * n := by
      have : V + 1 = U := by omega
      calc V * n + n = (V + 1) * n := by ring
        _ = U * n := by rw [this]
    have hUn_le : U * n ≤ B.slot := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le B.slot n
    omega
  have hX₀r : firstSigSlot log G X₀ ≤ r :=
    firstSigSlot_le_of_slot_le hexec.chain_order hc hHead hAdm hAvail hX₀c hBc hBneG
      (le_of_lt hX₀ltB)
  have hX₀clock :=
    hexec.clock (firstSigSlot_mem (hAvail X₀ hX₀c) hX₀neG) (hAdm X₀ hX₀c hX₀neG) hX₀hon
  omega

/-- **Lemma C (not too late, `thm:lock-time`):** every non-genesis block `B` of `c` satisfies
`firstSigSlot log G B < (B.slot / n) * n + n + p` (i.e. `≤ end(B.slot / n) + p`). -/
private lemma lemma_C {n σ δ_s ℓ p φ : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Adm : Block → Prop} {log : TimedLog} {G : Block}
    (hexec : LockstepTheftExecutionOn Adm n rosterGen rentedAt Stolen σ δ_s log G)
    (hLagLt : δ_s < φ)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hPushback : n + φ ≤ p + 1)
    (hGSlot : G.slot = 0)
    {c : Chain} (hc : ValidChain n c) (hLock : lockstepOk n c = true)
    (hHead : blockAt? c 0 = some G) (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {tip : Block} (hTip : c.getLast? = some tip)
    (hRecent : R ≤ tip.slot + φ) :
    ∀ B ∈ c, B ≠ G → firstSigSlot log G B < (B.slot / n) * n + n + p := by
  classical
  by_contra hContra
  push Not at hContra
  let badIdx : Finset Nat := (Finset.range c.length).filter fun m =>
    ∃ B, blockAt? c m = some B ∧ B ≠ G ∧ (B.slot / n) * n + n + p ≤ firstSigSlot log G B
  have hBadNe : badIdx.Nonempty := by
    obtain ⟨B, hBc, hBneG, hLate⟩ := hContra
    obtain ⟨m, hm⟩ := exists_blockAt_of_mem hBc
    have hmLt : m < c.length :=
      (List.getElem?_eq_some_iff.mp (by unfold blockAt? at hm; exact hm)).1
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmLt, B, hm, hBneG, hLate⟩⟩
  let m₀ := badIdx.max' hBadNe
  have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem badIdx hBadNe)
  obtain ⟨B, hBm, hBneG, hLate⟩ := hm₀_mem.2
  have hMax : ∀ k, m₀ < k → ∀ X, blockAt? c k = some X → X ≠ G →
      firstSigSlot log G X < (X.slot / n) * n + n + p := by
    intro k hk X hXk hXneG
    by_contra hGe
    push Not at hGe
    have hkLt : k < c.length :=
      (List.getElem?_eq_some_iff.mp (by unfold blockAt? at hXk; exact hXk)).1
    have hkMem : k ∈ badIdx :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkLt, X, hXk, hXneG, hGe⟩
    have := Finset.le_max' badIdx k hkMem
    omega
  let r := firstSigSlot log G B
  let U := B.slot / n
  let V := U + 1
  have hV_ge : 1 ≤ V := Nat.succ_le_succ (Nat.zero_le _)
  have hLate' : U * n + n + p ≤ r := hLate
  have hBc : B ∈ c := mem_of_blockAt hBm
  have hr_le_R : r ≤ R := firstSigSlot_le_of_avail (hAvail B hBc)
  have hVn_eq : V * n = U * n + n := by dsimp [V]; ring
  by_cases hComp : V * n + n ≤ tip.slot + 1
  · have hStretchR : ∀ X ∈ c, X.slot / n = V →
        rentedAt (producerForSlot n X.slot) (firstSigSlot log G X) →
        V * n ≤ firstSigSlot log G X + ℓ ∧ firstSigSlot log G X < V * n + n + p := by
      intro X hXc hXdiv _
      have hXlo : V * n ≤ X.slot := by
        rw [← hXdiv, Nat.mul_comm]
        exact Nat.mul_div_le X.slot n
      have hBltX : B.slot < X.slot := by
        have h1 := lt_succ_div_mul (x := B.slot) (by omega : 0 < n)
        have h2 : (B.slot / n + 1) * n = V * n := rfl
        omega
      obtain ⟨k, hXk⟩ := exists_blockAt_of_mem hXc
      have hm_lt_k : m₀ < k := by
        have hle := blockAt_index_le_of_slot_le hc.2.1 hBm hXk (le_of_lt hBltX)
        refine lt_of_le_of_ne hle ?_
        intro hEq
        subst hEq
        rw [hBm] at hXk; injection hXk with hB; rw [hB] at hBltX; omega
      have hXneG : X ≠ G := by
        intro hEq
        have h1 : X.slot = 0 := hEq ▸ hGSlot
        have h2 : n ≤ X.slot := le_trans (Nat.le_mul_of_pos_left n hV_ge) hXlo
        omega
      have hX_not_late : firstSigSlot log G X < V * n + n + p := by
        rw [← hXdiv]
        exact hMax k hm_lt_k X hXk hXneG
      have hrX : r ≤ firstSigSlot log G X :=
        firstSigSlot_le_of_slot_le hexec.chain_order hc hHead hAdm hAvail hBc hXc hXneG
          (le_of_lt hBltX)
      omega
    obtain ⟨⟨X₀, hX₀c, hX₀div, hX₀neG, hX₀hon⟩, _, _⟩ :=
      lemma_A hn hexec hBudget hGSlot hc hLock hAdm hAvail hTip hV_ge hComp hStretchR
    have hX₀hi : X₀.slot < V * n + n := by
      have h1 := lt_succ_div_mul (x := X₀.slot) (by omega : 0 < n)
      have h2 : (X₀.slot / n + 1) * n = V * n + n := by rw [hX₀div]; ring
      omega
    have hBltX₀ : B.slot < X₀.slot := by
      have h1 := lt_succ_div_mul (x := B.slot) (by omega : 0 < n)
      have hX₀lo : V * n ≤ X₀.slot := by
        rw [← hX₀div, Nat.mul_comm]
        exact Nat.mul_div_le X₀.slot n
      have h2 : (B.slot / n + 1) * n = V * n := rfl
      omega
    have hrX₀ : r ≤ firstSigSlot log G X₀ :=
      firstSigSlot_le_of_slot_le hexec.chain_order hc hHead hAdm hAvail hBc hX₀c hX₀neG
        (le_of_lt hBltX₀)
    have hX₀lag :=
      hexec.lag (firstSigSlot_mem (hAvail X₀ hX₀c) hX₀neG) (hAdm X₀ hX₀c hX₀neG) hX₀neG hX₀hon
    omega
  · omega

open Classical in
/-- **Chain-level core theorem for mode 3 under key theft and timed rentals (`thm:lock-time`):**
shared core consumed by `lockstep_theft_finality`, `lockstep_theft_certified_finality`, and
`rust_deployed_lock_theft_finality`. -/
theorem lockstep_theft_chain_finality {n σ δ_s ℓ p φ : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Adm : Block → Prop} {log : TimedLog} {G : Block}
    (hGSlot : G.slot = 0)
    (hexec : LockstepTheftExecutionOn Adm n rosterGen rentedAt Stolen σ δ_s log G)
    (hLagLt : δ_s < φ)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n - 1 + σ ≤ ℓ)
    (hPushback : n + φ ≤ p + 1)
    {c₁ c₂ : Chain}
    (hc₁ : ValidChain n c₁) (hc₂ : ValidChain n c₂)
    (hLock₁ : lockstepOk n c₁ = true) (hLock₂ : lockstepOk n c₂ = true)
    (hHead₁ : blockAt? c₁ 0 = some G) (hHead₂ : blockAt? c₂ 0 = some G)
    (hAdm₁ : ∀ B ∈ c₁, B ≠ G → Adm B) (hAdm₂ : ∀ B ∈ c₂, B ≠ G → Adm B)
    {R₁ R₂ : Nat}
    (hAvail₁ : ∀ B ∈ c₁, AvailableAt log G B R₁)
    (hAvail₂ : ∀ B ∈ c₂, AvailableAt log G B R₂)
    {tip₁ tip₂ : Block}
    (hTip₁ : c₁.getLast? = some tip₁) (hTip₂ : c₂.getLast? = some tip₂)
    (hRecent₁ : R₁ ≤ tip₁.slot + φ) (hRecent₂ : R₂ ≤ tip₂.slot + φ)
    (hHeightLe : tip₁.height ≤ tip₂.height)
    {h : Nat} (hDeep : h + 2 * n ≤ tip₁.height) :
    blockAt? c₁ h = blockAt? c₂ h := by
  have aux : ∀ {c₁ c₂ : Chain} {R₁ R₂ : Nat} {tip₁ tip₂ : Block},
      ValidChain n c₁ → ValidChain n c₂ →
      lockstepOk n c₁ = true → lockstepOk n c₂ = true →
      blockAt? c₁ 0 = some G → blockAt? c₂ 0 = some G →
      (∀ B ∈ c₁, B ≠ G → Adm B) → (∀ B ∈ c₂, B ≠ G → Adm B) →
      (∀ B ∈ c₁, AvailableAt log G B R₁) → (∀ B ∈ c₂, AvailableAt log G B R₂) →
      c₁.getLast? = some tip₁ → c₂.getLast? = some tip₂ →
      R₁ ≤ tip₁.slot + φ → R₂ ≤ tip₂.slot + φ →
      tip₁.slot ≤ tip₂.slot →
      h + 2 * n ≤ tip₁.height →
      blockAt? c₁ h = blockAt? c₂ h := by
    intro c₁ c₂ R₁ R₂ tip₁ tip₂ hc₁ hc₂ hLock₁ hLock₂ hHead₁ hHead₂ hAdm₁ hAdm₂
      hAvail₁ hAvail₂ hTip₁ hTip₂ hRecent₁ hRecent₂ hTipSlotLe hDeep₁
    have hEarly₁ := lemma_B hn hexec hBudget hLookback hGSlot hc₁ hLock₁ hHead₁ hAdm₁ hAvail₁ hTip₁
    have hEarly₂ := lemma_B hn hexec hBudget hLookback hGSlot hc₂ hLock₂ hHead₂ hAdm₂ hAvail₂ hTip₂
    have hLate₁ := lemma_C hn hexec hLagLt hBudget hPushback hGSlot
      hc₁ hLock₁ hHead₁ hAdm₁ hAvail₁ hTip₁ hRecent₁
    have hLate₂ := lemma_C hn hexec hLagLt hBudget hPushback hGSlot
      hc₂ hLock₂ hHead₂ hAdm₂ hAvail₂ hTip₂ hRecent₂
    have hTipAt₁ : blockAt? c₁ (c₁.length - 1) = some tip₁ := blockAt_getLast hTip₁
    have hTipLen₁ : tip₁.height = c₁.length - 1 := hc₁.1 hTipAt₁
    have hSlotGe₁ : 2 * n ≤ tip₁.slot := by
      have hgap := slot_ge_of_height_gap hc₁.2.1 hHead₁ hTipAt₁ (Nat.zero_le _)
      omega
    let W : Nat := (tip₁.slot + 1) / n - 1
    have hDiv_ge : 2 ≤ (tip₁.slot + 1) / n :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hW_ge : 1 ≤ W := by omega
    have hW_comp₁ : W * n + n ≤ tip₁.slot + 1 := by
      have h1 : (W + 1) * n = ((tip₁.slot + 1) / n) * n := by
        have : W + 1 = (tip₁.slot + 1) / n := by omega
        rw [this]
      have h2 : ((tip₁.slot + 1) / n) * n ≤ tip₁.slot + 1 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (tip₁.slot + 1) n
      linarith
    have hW_comp₂ : W * n + n ≤ tip₂.slot + 1 := by omega
    have hTipLt : tip₁.slot + 1 < W * n + 2 * n := by
      have h1 := lt_succ_div_mul (x := tip₁.slot + 1) (by omega : 0 < n)
      have h2 : ((tip₁.slot + 1) / n + 1) * n = W * n + 2 * n := by
        have : (tip₁.slot + 1) / n + 1 = W + 2 := by dsimp [W]; omega
        rw [this]; ring
      omega
    have hStretchOf : ∀ {c : Chain},
        (∀ B ∈ c, B ≠ G → B.slot ≤ firstSigSlot log G B + ℓ) →
        (∀ B ∈ c, B ≠ G → firstSigSlot log G B < (B.slot / n) * n + n + p) →
        ∀ B ∈ c, B.slot / n = W →
          rentedAt (producerForSlot n B.slot) (firstSigSlot log G B) →
          W * n ≤ firstSigSlot log G B + ℓ ∧ firstSigSlot log G B < W * n + n + p := by
      intro c hEarly hLate B hBc hBdiv _
      have hBneG : B ≠ G := by
        intro hEq
        have h1 : B.slot = 0 := hEq ▸ hGSlot
        have h2 : W * n ≤ B.slot := by rw [← hBdiv, Nat.mul_comm]; exact Nat.mul_div_le B.slot n
        have h3 : n ≤ W * n := Nat.le_mul_of_pos_left n hW_ge
        omega
      have h1 : B.slot ≤ firstSigSlot log G B + ℓ := hEarly B hBc hBneG
      have h2 : W * n ≤ B.slot := by rw [← hBdiv, Nat.mul_comm]; exact Nat.mul_div_le B.slot n
      have h3 : firstSigSlot log G B < (B.slot / n) * n + n + p := hLate B hBc hBneG
      rw [hBdiv] at h3
      exact ⟨by omega, h3⟩
    have hLemA₁ := lemma_A hn hexec hBudget hGSlot hc₁ hLock₁ hAdm₁ hAvail₁ hTip₁
      hW_ge hW_comp₁ (hStretchOf hEarly₁ hLate₁)
    have hLemA₂ := lemma_A hn hexec hBudget hGSlot hc₂ hLock₂ hAdm₂ hAvail₂ hTip₂
      hW_ge hW_comp₂ (hStretchOf hEarly₂ hLate₂)
    let VW := (Finset.range n).filter fun v =>
      (∃ r, W * n ≤ r + ℓ ∧ r < W * n + n + p ∧ rentedAt v r) ∨ Stolen v (rosterGen W)
    have hVW_card : (badSlotsIn (fun s => producerForSlot n s ∈ VW) (W * n) n).card ≤
        maxByzantine n :=
      le_trans (badSlotsIn_prod_mem_card_le VW) (hBudget.windowBound W)
    have hS₁ : chainSlotsIn c₁ (W * n) n ⊆ Finset.Ico (W * n) (W * n + n) :=
      fun s hs => by
        obtain ⟨_, _, ⟨hlo, hhi⟩, rfl⟩ := mem_chainSlotsIn.mp hs
        exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
    have hS₂ : chainSlotsIn c₂ (W * n) n ⊆ Finset.Ico (W * n) (W * n + n) :=
      fun s hs => by
        obtain ⟨_, _, ⟨hlo, hhi⟩, rfl⟩ := mem_chainSlotsIn.mp hs
        exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
    obtain ⟨s, hs₁, hs₂, hsNotVW⟩ := exists_honest_shared_slot_at_win hn hVW_card hS₁ hS₂
      (grid_window_complete_dense hc₁ hTip₁ hW_comp₁)
      (grid_window_complete_dense hc₂ hTip₂ hW_comp₂)
    obtain ⟨X₁, hX₁c, ⟨hX₁lo, hX₁hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs₁
    obtain ⟨X₂, hX₂c, ⟨hX₂lo, hX₂hi⟩, hX₂slot⟩ := mem_chainSlotsIn.mp hs₂
    have hX₁div : X₁.slot / n = W := mem_Ico_div_eq hX₁lo hX₁hi
    have hX₂div : X₂.slot / n = W := mem_Ico_div_eq hX₂lo hX₂hi
    have hX₁neG : X₁ ≠ G := by
      intro hEq; have h1 : X₁.slot = 0 := hEq ▸ hGSlot
      have h2 : n ≤ X₁.slot := le_trans (Nat.le_mul_of_pos_left n hW_ge) hX₁lo
      omega
    have hX₂neG : X₂ ≠ G := by
      intro hEq; have h1 : X₂.slot = 0 := hEq ▸ hGSlot
      have h2 : n ≤ X₂.slot := le_trans (Nat.le_mul_of_pos_left n hW_ge) hX₂lo
      omega
    have hX₁hon : ¬ badLockTheft n rentedAt Stolen X₁ (firstSigSlot log G X₁) := by
      intro hBad
      exact hsNotVW (hLemA₁.2.2 X₁ hX₁c hX₁div hBad)
    have hX₂hon : ¬ badLockTheft n rentedAt Stolen X₂ (firstSigSlot log G X₂) := by
      intro hBad
      have hMem := hLemA₂.2.2 X₂ hX₂c hX₂div hBad
      rw [hX₂slot] at hMem
      exact hsNotVW hMem
    have hX_eq : X₁ = X₂ :=
      hexec.honest_once (firstSigSlot_mem (hAvail₁ X₁ hX₁c) hX₁neG)
        (firstSigSlot_mem (hAvail₂ X₂ hX₂c) hX₂neG)
        (hAdm₁ X₁ hX₁c hX₁neG) (hAdm₂ X₂ hX₂c hX₂neG) hX₂slot.symm hX₁hon hX₂hon
    subst hX_eq
    obtain ⟨j₁, hj₁⟩ := exists_blockAt_of_mem hX₁c
    obtain ⟨j₂, hj₂⟩ := exists_blockAt_of_mem hX₂c
    have hCust : SigningCustodyIdOn Adm (fun _ _ => True) log G :=
      ⟨fun _ _ _ _ _ _ _ _ _ hFalse _ => absurd trivial hFalse, hexec.id_inj⟩
    obtain ⟨hj_eq, hPrefix⟩ := common_prefix_of_mem_both hCust hc₁ hc₂ hAdm₁ hAdm₂
      (fun B hB => availableAt_mono (le_max_left R₁ R₂) (hAvail₁ B hB))
      (fun B hB => availableAt_mono (le_max_right R₁ R₂) (hAvail₂ B hB))
      hj₁ hj₂
    have hj₁_le : j₁ ≤ c₁.length - 1 := by
      unfold blockAt? at hj₁
      exact Nat.le_pred_of_lt (List.getElem?_eq_some_iff.mp hj₁).1
    have hGap := slot_ge_of_height_gap hc₁.2.1 hj₁ hTipAt₁ hj₁_le
    have hh_le_j₁ : h ≤ j₁ := by omega
    exact hPrefix h hh_le_j₁
  rcases le_total tip₁.slot tip₂.slot with hLe | hLe
  · exact aux hc₁ hc₂ hLock₁ hLock₂ hHead₁ hHead₂ hAdm₁ hAdm₂
      hAvail₁ hAvail₂ hTip₁ hTip₂ hRecent₁ hRecent₂ hLe hDeep
  · exact (aux hc₂ hc₁ hLock₂ hLock₁ hHead₂ hHead₁ hAdm₂ hAdm₁
      hAvail₂ hAvail₁ hTip₂ hTip₁ hRecent₂ hRecent₁ hLe (le_trans hDeep hHeightLe)).symm

/-- **Model full-chain theorem (`thm_lockstep_theft_finality`, `thm:lock-time`).** -/
theorem lockstep_theft_finality : MoltPaper.thm_lockstep_theft_finality := by
  intro n σ δ_s ℓ p φ hn rosterGen rentedAt Stolen log G hGSlot Sig sk pk ops registry Formed
    hexec hLagLt hBudget hLookback hPushback R R' sc sc' hVal hVal' hHead hHead'
    hFormed hFormed' tip tip' hTip hTip' hRecent hRecent' hAvail hAvail' hHeightLe h hDeep
  have hVal1 := hVal
  rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true] at hVal1
  have hVS1 : ValidChain n (stripSigs sc) := (validChainK_sound hVal1.1.2).1
  have hLock1 : lockstepOk n (stripSigs sc) = true := hVal1.2
  have hAdm1 : ∀ B ∈ stripSigs sc, B ≠ G → SignedDeclared n ops registry B ∧ Formed B :=
    fun B hB hne => ⟨signedDeclared_of_mem_lock hVal hB, hFormed B hB hne⟩
  have hVal2 := hVal'
  rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true] at hVal2
  have hVS2 : ValidChain n (stripSigs sc') := (validChainK_sound hVal2.1.2).1
  have hLock2 : lockstepOk n (stripSigs sc') = true := hVal2.2
  have hAdm2 : ∀ B ∈ stripSigs sc', B ≠ G → SignedDeclared n ops registry B ∧ Formed B :=
    fun B hB hne => ⟨signedDeclared_of_mem_lock hVal' hB, hFormed' B hB hne⟩
  exact lockstep_theft_chain_finality hn hGSlot hexec hLagLt hBudget hLookback hPushback
    hVS1 hVS2 hLock1 hLock2 hHead hHead' hAdm1 hAdm2 hAvail hAvail'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

/-- **Model certified-chain theorem (`thm_lockstep_theft_certified_finality`, `thm:lock-time`).** -/
theorem lockstep_theft_certified_finality : MoltPaper.thm_lockstep_theft_certified_finality := by
  intro n σ δ_s ℓ p φ hn rosterGen rentedAt Stolen Signed log G hGSlot hexec hLagLt hBudget
    hLookback hPushback R R' cl cl' g g' s₁ s₁' srest srest' sTip sTip' hTipS hTipS'
    hLink hLinks hDense hLockS hLink' hLinks' hDense' hLockS' hSigned hSigned'
    hRecent hRecent' c c' hc hc' hAvail hAvail' hHeightLe h hDeep
  obtain ⟨hV1, hLock1, hHead1, _, hSig1, _, _⟩ :=
    groundedHistoryLock_suffix_history hn hc hTipS hLink hLinks hDense hLockS hSigned
  obtain ⟨hV2, hLock2, hHead2, _, hSig2, _, _⟩ :=
    groundedHistoryLock_suffix_history hn hc' hTipS' hLink' hLinks' hDense' hLockS' hSigned'
  have hTip1 : (c ++ s₁ :: srest).getLast? = some sTip := by
    rw [List.getLast?_append]
    simp [hTipS]
  have hTip2 : (c' ++ s₁' :: srest').getLast? = some sTip' := by
    rw [List.getLast?_append]
    simp [hTipS']
  exact lockstep_theft_chain_finality hn hGSlot hexec hLagLt hBudget hLookback hPushback
    (validChain_sound hV1) (validChain_sound hV2) hLock1 hLock2 hHead1 hHead2
    (fun B hB _ => hSig1 B hB) (fun B hB _ => hSig2 B hB)
    hAvail hAvail' hTip1 hTip2 hRecent hRecent' hHeightLe hDeep

/-- **Single-chain complete-window version export (`thm:lock-time`):** exports private
`lemma_A`, `lemma_B`, and `lemma_C` for any complete grid window `W ≥ 1` of a single recent
valid lockstep chain `c`, showing every block of `c` in window `W` declares `rosterGen W`. -/
theorem lockstep_theft_complete_window_keyIndex {n σ δ_s ℓ p φ : Nat} (hn : 1 ≤ n)
    {rosterGen : Nat → Nat} {rentedAt Stolen : Nat → Nat → Prop}
    {Adm : Block → Prop} {log : TimedLog} {G : Block}
    (hGSlot : G.slot = 0)
    (hexec : LockstepTheftExecutionOn Adm n rosterGen rentedAt Stolen σ δ_s log G)
    (hLagLt : δ_s < φ)
    (hBudget : LockstepTheftBudget n rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n - 1 + σ ≤ ℓ)
    (hPushback : n + φ ≤ p + 1)
    {c : Chain} (hc : ValidChain n c) (hLock : lockstepOk n c = true)
    (hHead : blockAt? c 0 = some G) (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {tip : Block} (hTip : c.getLast? = some tip)
    (hRecent : R ≤ tip.slot + φ)
    {W : Nat} (hW : 1 ≤ W) (hComp : W * n + n ≤ tip.slot + 1) :
    ∀ B ∈ c, B.slot / n = W → B.keyIndex = rosterGen W := by
  have hEarly := lemma_B hn hexec hBudget hLookback hGSlot hc hLock hHead hAdm hAvail hTip
  have hLate := lemma_C hn hexec hLagLt hBudget hPushback hGSlot
    hc hLock hHead hAdm hAvail hTip hRecent
  have hStretchR : ∀ B ∈ c, B.slot / n = W →
      rentedAt (producerForSlot n B.slot) (firstSigSlot log G B) →
      W * n ≤ firstSigSlot log G B + ℓ ∧ firstSigSlot log G B < W * n + n + p := by
    intro B hBc hBdiv _
    have hWle : W * n ≤ B.slot := by
      rw [← hBdiv, Nat.mul_comm]
      exact Nat.mul_div_le B.slot n
    have hBneG : B ≠ G := by
      intro hEq
      have h1 : B.slot = 0 := hEq ▸ hGSlot
      have h2 : n ≤ W * n := Nat.le_mul_of_pos_left n hW
      omega
    have h1 : B.slot ≤ firstSigSlot log G B + ℓ := hEarly B hBc hBneG
    have h2 : firstSigSlot log G B < (B.slot / n) * n + n + p := hLate B hBc hBneG
    rw [hBdiv] at h2
    exact ⟨by omega, h2⟩
  exact (lemma_A hn hexec hBudget hGSlot hc hLock hAdm hAvail hTip hW hComp hStretchR).2.1

end MoltPetit.Model
