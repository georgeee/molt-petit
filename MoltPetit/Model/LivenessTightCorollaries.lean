import MoltPetit.Model.LivenessTightRun
import MoltPetit.Model.LivenessSyncRun

/-!
# Tightness Corollaries and Headline Negation of `liveness_global_timed` at `β + 1`

Proves:
- `not_liveness_global_timed_over_budget`: for every `n ≥ 4`, every `Δ` with `Δ + 1 ≤ c_max n`,
  and every sound `ModeSpec n`, it is NOT true that every `TimedSyncRun n spec Δ` with
  `ByzantineBoundedG (livenessBudget n + 1) n r.bad` satisfies the conclusion of
  `liveness_global_timed`.
- `not_thm_liveness_global_timed_at_budget_plus_one`: the direct negation of the
  universally quantified `thm_liveness_global_timed` statement with `livenessBudget n`
  replaced by `livenessBudget n + 1`.
- `liveness_budget_tight_inside_safety` (`n ≥ 7, n ≠ 9`): safety budgets `ByzantineBounded n`
  and `ExposureBounded` hold simultaneously while liveness fails.
- `liveness_budget_tight_n7`: concrete `n = 7, Δ = 0` corollary.
- Per-mode corollaries: `liveness_budget_tight_{plain,k,sched,lock}`.
-/

namespace MoltPetit.Model.LivenessTight

/-- Headline negation theorem (parametric in `n ≥ 4`, `Δ + 1 ≤ c_max n`, and `ModeSpecOk spec`):
    it is NOT true that every `TimedSyncRun n spec Δ` meeting all premises of
    `liveness_global_timed` with budget `livenessBudget n + 1` satisfies its conclusion. -/
theorem not_liveness_global_timed_over_budget
    (n Δ : Nat) (hn : 4 ≤ n) (_hΔ : Δ + 1 ≤ c_max n)
    (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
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
              (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)) := by
  intro hAll
  obtain ⟨r, hBudget, _, hNet, t_halt, ht1, htGood, hNone, hShort⟩ :=
    liveness_budget_tight_all_n n Δ hn spec hMode
  obtain ⟨hProd, hPost⟩ := hAll r hBudget t_halt
  obtain ⟨p, b, _, _, hSome, _, _⟩ := hProd ht1 htGood
  have hN := hNone t_halt (le_refl _) p
  rw [hN] at hSome
  cases hSome

/-- Exact negation of the `liveness_global_timed` / `thm_liveness_global_timed` statement
    with `livenessBudget n` replaced by `livenessBudget n + 1`. -/
theorem not_thm_liveness_global_timed_at_budget_plus_one :
    ¬ (∀ {n Δ : Nat} {spec : ModeSpec n}
        (r : TimedSyncRun n spec Δ)
        (hn : 4 ≤ n)
        (hΔ : Δ + 1 ≤ c_max n)
        (hBudget : ByzantineBoundedG (livenessBudget n + 1) n r.bad),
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
              (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t)) := by
  intro hAll
  exact not_liveness_global_timed_over_budget 4 0 (by omega) (by decide)
    (ModeSpec.plain 4) (ModeSpec.plain_ok 4)
    (fun r hBudget => hAll r (by omega) (by decide) hBudget)

/-- For every `n ≥ 7, n ≠ 9`, arbitrary `Δ`, and arbitrary sound `ModeSpec n`, there exists
    a `TimedSyncRun n spec Δ` that satisfies the full safety budgets (`ByzantineBounded n r.bad`
    and `∀ ℓ φ, ExposureBounded n ℓ φ r.exposed`) while liveness fails permanently from
    `t_halt = n + livenessBudget n + 1`. -/
theorem liveness_budget_tight_inside_safety
    (n Δ : Nat) (hn7 : 7 ≤ n) (hne9 : n ≠ 9)
    (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
    ∃ (r : TimedSyncRun n spec Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      ByzantineBounded n r.bad ∧
      (∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) := by
  obtain ⟨r, hB, hSafe, hNet, h1, h2, h3, h4⟩ :=
    liveness_budget_tight n Δ (by omega) spec hMode
  obtain ⟨hByz, hExp⟩ := hSafe hn7 hne9
  exact ⟨r, hB, hByz, hExp, hNet, h1, h2, h3, h4⟩

/-- Concrete `n = 7, Δ = 0` Plain-mode corollary: safety budgets hold (`b = 2 ≤ fmax = 2`)
    while liveness fails permanently at `t_halt = 9`. -/
theorem liveness_budget_tight_n7 :
    ∃ (r : TimedSyncRun 7 (ModeSpec.plain 7) 0),
      ByzantineBoundedG (livenessBudget 7 + 1) 7 r.bad ∧
      ByzantineBounded 7 r.bad ∧
      (∀ ℓ φ, ExposureBounded 7 ℓ φ r.exposed) ∧
      ¬ r.bad 9 ∧
      (∀ p : r.Owner, r.produced p 9 = none) ∧
      (∀ v : r.Owner, (r.postChain v 9).length < 1 + honestSlotsIn r.bad 1 9) := by
  obtain ⟨r, hB, hByz, hExp, _, _, hGood, hNone, hShort⟩ :=
    liveness_budget_tight_inside_safety 7 0 (by omega) (by omega)
      (ModeSpec.plain 7) (ModeSpec.plain_ok 7)
  have h9 : 7 + livenessBudget 7 + 1 = 9 := by decide
  rw [h9] at hGood hNone hShort
  exact ⟨r, hB, hByz, hExp, hGood, hNone 9 (le_refl _), hShort 9 (le_refl _)⟩

/-- Plain-mode tightness corollary (`n ≥ 6`). -/
theorem liveness_budget_tight_plain (n Δ : Nat) (hn : 6 ≤ n) :
    ∃ (r : TimedSyncRun n (ModeSpec.plain n) Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) :=
  liveness_budget_tight n Δ hn (ModeSpec.plain n) (ModeSpec.plain_ok n)

/-- Mode 1 (`K`) tightness corollary (`n ≥ 6`). -/
theorem liveness_budget_tight_k (n Δ : Nat) (hn : 6 ≤ n) :
    ∃ (r : TimedSyncRun n (ModeSpec.mode1 n) Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) :=
  liveness_budget_tight n Δ hn (ModeSpec.mode1 n) (ModeSpec.mode1_ok n)

/-- Mode 2 (`Sched`) tightness corollary (`n ≥ 6`, `schedule 0 = 0`). -/
theorem liveness_budget_tight_sched (n Δ : Nat) (hn : 6 ≤ n)
    (schedule : Nat → Nat) (hG0 : schedule 0 = 0) :
    ∃ (r : TimedSyncRun n (ModeSpec.mode2 n schedule) Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) :=
  liveness_budget_tight n Δ hn (ModeSpec.mode2 n schedule) (ModeSpec.mode2_ok n schedule hG0)

/-- Mode 3 (`Lock`) tightness corollary (`n ≥ 6`, monotone `rosterGen` with `rosterGen 0 = 0`). -/
theorem liveness_budget_tight_lock (n Δ : Nat) (hn : 6 ≤ n)
    (rosterGen : Nat → Nat) (hMono : Monotone rosterGen) (hG0 : rosterGen 0 = 0) :
    ∃ (r : TimedSyncRun n (ModeSpec.mode3 n rosterGen) Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) :=
  liveness_budget_tight n Δ hn (ModeSpec.mode3 n rosterGen)
    (ModeSpec.mode3_ok n rosterGen hMono hG0)

end MoltPetit.Model.LivenessTight
