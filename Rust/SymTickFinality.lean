import MoltPetit.Model.FinalityHorizon
import Rust.SymRentNodeRunExample

/-!
# Theorem 4 for the symbolic run of Theorem 5

`SymTickRun` is the run of the symbolic form of Theorem 5: signing events per clock tick, and no log
among its fields. Here Theorem 4 is proved for the same run, so both results have one set of
assumptions on signatures, hashes and certificates.

`symbolic_tick_finality_joint_example` has `n = 4` producers. A renter signs a rival block, and that
slot counts against the budget.
-/

open Aeneas Std Result

namespace Rust

open molt_petit
open MoltPetit.Model (SymTerm SymEvent EventSignsBlock256 symKeyOf)

/-- **Theorem 4, same node, symbolic form**, for the run of Theorem 5. -/
def thm_symbolic_tick_finality : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (R : SymTickRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ₇ p₇ φ₇ : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta R.toRun.G rosterGen R.toRun.exposed R.toRun.log R.toRun.K
        R.toRun.σ_t H rentedAt Stolen σ ℓ₇ p₇ φ₇)
    {ℓ φ : Nat}
    (_ : delta.val + 1 ≤ φ)
    (_ : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo R.toRun.exposed H))
    (_ : n.val + MoltPetit.Model.maxByzantine n.val +
        (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    (v : R.toRun.Owner) {t t' : Nat} (_ : t ≤ t') (_ : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (_ : R.toRun.NodeChain v t c) (_ : R.toRun.NodeChain v t' c')
    {k : Nat} (_ : k + n.val < c.length),
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k

/-- **Theorem 4, two nodes, symbolic form**, for the run of Theorem 5. -/
def thm_symbolic_tick_finality_cross : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (R : SymTickRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ₇ p₇ φ₇ : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta R.toRun.G rosterGen R.toRun.exposed R.toRun.log R.toRun.K
        R.toRun.σ_t H rentedAt Stolen σ ℓ₇ p₇ φ₇)
    {ℓ φ : Nat}
    (_ : delta.val + 1 ≤ φ)
    (_ : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo R.toRun.exposed H))
    (_ : n.val + MoltPetit.Model.maxByzantine n.val +
        (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    (v v' : R.toRun.Owner) (t t' : Nat) (_ : t ≤ H) (_ : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (_ : R.toRun.NodeChain v t c) (_ : R.toRun.NodeChain v' t' c')
    {k : Nat} (_ : k + n.val < c.length) (_ : k + n.val < c'.length),
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k

/-- Every node has exactly one chain at every slot up to `H`. -/
def thm_symbolic_tick_chain_exists_unique : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (R : SymTickRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ₇ p₇ φ₇ : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta R.toRun.G rosterGen R.toRun.exposed R.toRun.log R.toRun.K
        R.toRun.σ_t H rentedAt Stolen σ ℓ₇ p₇ φ₇)
    (v : R.toRun.Owner) {t : Nat} (_ : t ≤ H),
    ∃! c : MoltPetit.Model.Chain, R.toRun.NodeChain v t c

theorem symbolic_tick_finality : thm_symbolic_tick_finality := by
  intro C I crypto n q delta mode rosterGen H R rentedAt Stolen σ ℓ₇ p₇ φ₇ hN7 ℓ φ hφ hBudget hL
    v t t' ht ht' c c' hNC hNC' k hDeep
  exact certified_finality_of_N7 R.toRun hN7 hφ hBudget hL v ht ht' hNC hNC' hDeep

theorem symbolic_tick_finality_cross : thm_symbolic_tick_finality_cross := by
  intro C I crypto n q delta mode rosterGen H R rentedAt Stolen σ ℓ₇ p₇ φ₇ hN7 ℓ φ hφ hBudget hL
    v v' t t' ht ht' c c' hNC hNC' k hDeep hDeep'
  exact certified_finality_cross_of_N7 R.toRun hN7 hφ hBudget hL v v' t t' ht ht' hNC hNC' hDeep
    hDeep'

theorem symbolic_tick_chain_exists_unique : thm_symbolic_tick_chain_exists_unique := by
  intro C I crypto n q delta mode rosterGen H R rentedAt Stolen σ ℓ₇ p₇ φ₇ hN7 v t ht
  exact R.toRun.node_chain_exists_unique (R.toRun.mode3_prefix_duty_of_N7 hN7) v ht

/-- If only the genesis certificate verifies (full chains), the certificate assumption `CertKnow`
holds, with the empty history. -/
theorem certKnow_of_only_genCert {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {G : Block} {sG genCert : Hash} {sigOfHash : Hash → Option SymTerm}
    {S pub : Set SymTerm}
    (hAttG : AttestsMode I crypto n q mode G sG genCert [])
    (hOnly : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true → cert = genCert)
    (cert : Hash) : CertKnow I crypto n q mode G sG sigOfHash S pub cert where
  hCert := by
    intro hVer
    rw [hOnly cert hVer]
    exact ⟨[], hAttG, fun p hp => absurd hp List.not_mem_nil, fun t ht => False.elim ht⟩

private lemma mem_filter_of {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α}
    {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p inst s :=
  Finset.mem_filter.mpr h

/-- In every mode (with `era = 2` in mode 2) one symbolic run with `n = 4` producers meets every
premise of the three theorems above. A renter signs a rival
block for slot `2` in it. Slot `2` is one of the slots that `ExposureBounded` counts, in the window
that starts at slot `2`, and the budget of that window is one slot.

Every node has a chain at slot `5` with `0 + n < c.length`. The example does not show more depth:
that chain has length `5`, so only the genesis block is that deep. `symbolic_node_run_joint_example` has
deeper chains, but with `n = 1` and for the other run structure `SymCertNodeRun`. -/
theorem symbolic_tick_finality_joint_example (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (R : SymTickRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ₇ p₇ φ₇ : Nat),
      (mode = .Lock →
        Mode3N7 handleCryptoD ctx 4#u64 1#u64 R.toRun.G (fun w => w) R.toRun.exposed R.toRun.log
          R.toRun.K R.toRun.σ_t 5 rentedAt Stolen σ ℓ₇ p₇ φ₇) ∧
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded (4#u64).val 7 2
        (MoltPetit.Model.exposureUpTo R.toRun.exposed 5) ∧
      (4#u64).val + MoltPetit.Model.maxByzantine (4#u64).val +
          (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤
        MoltPetit.Model.quorum (4#u64).val + 7 ∧
      MoltPetit.Model.maxByzantine (4#u64).val = 1 ∧
      (∃ r, 2 ≤ r + 7 ∧ r < 2 + (4#u64).val + 2 ∧
        MoltPetit.Model.exposureUpTo R.toRun.exposed 5 2 r) ∧
      (∃ ev ∈ R.events 11, ev.honest = false ∧
        ∃ B ∈ R.tickLog 11, B.slot = 2 ∧
          EventSignsBlock256 R.h256 R.S (symKeyOf (4#u64).val) ev B) ∧
      (∀ v : R.toRun.Owner, ∃ c : MoltPetit.Model.Chain,
        R.toRun.NodeChain v 5 c ∧ 0 + (4#u64).val < c.length) := by
  obtain ⟨ctx, q, R, rentedAt, Stolen, σ, ℓ₇, p₇, φ₇, hN7, hN4, hn4, hMap, hPost, hφ, hBudget, hL,
    hLive, hSign, hEv, _, hBad, hNet⟩ := symbolic_rent_joint_example mode hEra
  refine ⟨ctx, q, R, rentedAt, Stolen, σ, ℓ₇, p₇, φ₇, hN7, hφ, hBudget, hL, by decide, ?_, hEv,
    fun v => ?_⟩
  swap
  · obtain ⟨c, hc, _, _, _, hLen⟩ := (symbolic_certified_rent_liveness_of_N7 _ _ _ _ _ _ _ _ _ R
      7 2 rentedAt Stolen σ ℓ₇ p₇ φ₇ hN7 hN4 hn4 hMap hPost hφ hBudget hL hLive 5 le_rfl).2 v
    refine ⟨c, hc, ?_⟩
    have h1 := hLen fun _ => hNet v _
    have h2 : 4 ≤ MoltPetit.Model.honestSlotsIn R.toTickLog.badSlots 1 5 := by
      unfold MoltPetit.Model.honestSlotsIn
      refine Nat.le_trans (by decide : 4 ≤ ({1, 3, 4, 5} : Finset Nat).card)
        (Finset.card_le_card fun s hs => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      refine mem_filter_of _ ⟨Finset.mem_Ico.mpr (by omega), fun hb => ?_⟩
      have := hBad s (by omega) hb
      omega
    have h4 : (4#u64 : U64).val = 4 := rfl
    omega
  obtain ⟨τ, hCan, _, hτ⟩ := hSign
  have hT := R.hT
  have hτ' : τ < (2 + 1) * R.K + R.δ_t := hτ
  have hK : 0 < R.K := by omega
  have hr : τ / R.K < 4 := (Nat.div_lt_iff_lt_mul hK).mpr (by omega)
  have h4 : (4#u64 : U64).val = 4 := rfl
  obtain ⟨r, hrd⟩ : ∃ r, τ / R.K = r := ⟨_, rfl⟩
  rw [hrd] at hr
  exact ⟨r, by omega, by omega, by decide, by omega, Or.inr ⟨τ, hrd, hCan⟩⟩

end Rust
