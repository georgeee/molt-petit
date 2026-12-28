import Rust.RentNodeRun
import Rust.NodeRunExample

/-!
# The premises of `certified_rent_liveness` hold together

The run is the one of `L8_joint_example` (`n = 4`, five slots, every selection mode, slot `2`
offline), with a tick log added. No key is rented in it. For a run with a rented key in every
window of `n` slots, see the model-level example `MoltPetit/Model/RentRunExample.lean`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open private exCtxL8 exCertRunL8 exBase exLog exOwnerOf exSealTrace exRuns exRecvPostWire exWcc1
  exWcc3 exWcc4 exWcc5 exGenCert exG attsGenCert_bs_nil exBadUpTo_subset_two
  exBudget_of_bad_eq_two exDeliveredInTime_of_base from Rust.NodeRunExample

/-- Blocks are signed at the first tick of their real slot. -/
private def exTickLog (mode : SelectMode) : MoltPetit.Model.TimedLog :=
  fun τ => if τ % 10 = 0 then exLog mode (τ / 10) else ∅

private lemma mem_exTickLog {mode : SelectMode} {τ : Nat} {B : MoltPetit.Model.Block} :
    B ∈ exTickLog mode τ ↔ τ % 10 = 0 ∧ B ∈ exLog mode (τ / 10) := by
  unfold exTickLog
  split_ifs with h
  · exact ⟨fun hB => ⟨h, hB⟩, fun hB => hB.2⟩
  · exact ⟨fun hB => absurd hB (Finset.notMem_empty _), fun hB => absurd hB.1 h⟩

private lemma exTick_of_slot {mode : SelectMode} {G B : MoltPetit.Model.Block} {T : Nat}
    (h : MoltPetit.Model.AvailableAt (exLog mode) G B (T / 10)) :
    MoltPetit.Model.AvailableAt (exTickLog mode) G B T := by
  rcases h with h | ⟨ρ, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨10 * ρ, by omega, mem_exTickLog.mpr ⟨by omega, ?_⟩⟩
    rwa [show 10 * ρ / 10 = ρ by omega]

private lemma exSealTrace_tick {mode : SelectMode} {p : Fin 4} {sc : SealCall}
    (h : sc ∈ exSealTrace mode p) : sc.tick % 10 = 0 := by
  fin_cases p <;> simp [exSealTrace] at h
  · subst h; norm_num
  · rcases h with rfl | rfl | rfl <;> norm_num
  · rcases h with rfl | rfl <;> norm_num

private lemma exOwner_ne_none (s : Nat) :
    exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val s) ≠ none := by
  have h4 : (4#u64).val = 4 := rfl
  have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
  simp [MoltPetit.Model.producerForSlot, exOwnerOf, h4, hlt]

private def exTicks (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    (exCertRunL8 mode hEra).TickLog where
  tickLog := exTickLog mode
  canSign := fun _ _ => False
  hLog := fun ρ B _ => by
    change B ∈ exLog mode ρ ↔ ∃ τ, τ / 10 = ρ ∧ B ∈ exTickLog mode τ
    constructor
    · intro h
      refine ⟨10 * ρ, by omega, mem_exTickLog.mpr ⟨by omega, ?_⟩⟩
      rwa [show 10 * ρ / 10 = ρ by omega]
    · rintro ⟨τ, rfl, h⟩
      exact (mem_exTickLog.mp h).2
  hExposed := fun s ρ _ _ => by
    change False ↔ _
    refine ⟨False.elim, ?_⟩
    rintro (h | ⟨_, _, h⟩)
    · exact exOwner_ne_none s h
    · exact h
  hCustody := fun τ B hτ hB hG hLog hAdm hF _ _ => by
    obtain ⟨h0, h1⟩ := mem_exTickLog.mp hLog
    obtain ⟨hs, p, sb, τ', h2, h3, h4, sc, h5, h6, h7, h8, h9, h10⟩ :=
      (exCertRunL8 mode hEra).hN3 (r := τ / 10) hτ hB hG h1 hAdm hF id
    refine ⟨hs, p, sb, h2, h3, h4, sc, h5, h6, h7, h8, ?_⟩
    have h11 := exSealTrace_tick (mode := mode) (p := p) h5
    change τ' / 10 = τ / 10 at h10
    omega
  hOrder := fun τ B C hτ hB hD hs hC hCA hprev =>
    exTick_of_slot ((exCertRunL8 mode hEra).hChainOrder (r := τ / 10) hτ (mem_exTickLog.mp hB).2
      hD hs hC hCA hprev)
  hRecvPre := fun _ _ _ _ _ _ _ _ _ _ _ h B hB => exTick_of_slot (h B hB)
  hRecvPost := fun _ _ _ _ _ _ _ _ _ _ _ h B hB => exTick_of_slot (h B hB)

/-- A concrete run that meets every premise of `certified_rent_liveness`, in every mode. -/
theorem rent_joint_example (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5) (T : r.TickLog),
      r.Mode3PrefixDuty ∧
      r.N4RosterInput ∧
      4 ≤ (4#u64).val ∧
      (∀ s, 1 ≤ s → s ≤ 5 → ¬ T.badSlots s →
        ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val s) = some p ∧
          r.inNet p s ∧
          (let g := MoltPetit.Model.lastHonest T.badSlots (s - 1)
           1 ≤ g → r.inNet p g)) ∧
      (∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ 5 → (s + 1) * r.K ≤ r.post p s + r.σ_t + 1) ∧
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded (4#u64).val 7 2
        (MoltPetit.Model.exposureUpTo r.exposed 5) ∧
      (4#u64).val + MoltPetit.Model.maxByzantine (4#u64).val + (r.σ_t + r.K - 1) / r.K + 1 ≤
        MoltPetit.Model.quorum (4#u64).val + 7 ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget (4#u64).val) (4#u64).val
        (MoltPetit.Model.badUpTo T.badSlots 5) := by
  let ctx := exCtxL8 mode
  let r := exCertRunL8 mode hEra
  refine ⟨ctx, 3#u64, r, exTicks mode hEra, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm p s isPost hs1 hsH now r_slot cands wsfx hmem cert wsfx_tail sc bs hcand_eq hbld hval_ok hAtt hAvail
    subst hm hcand_eq
    have hcert : cert = exGenCert := by
      cases isPost
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands, wireCertListToList] at hmem
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands] at hmem
        have hmem' := hmem.1
        have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRecvPostWire, wireCertListToList, exWcc1, exWcc3, exWcc4, exWcc5] at hmem'
        · exact hmem'.1
        · exact hmem'.1
        · rcases hmem' with h | h <;> exact h.1
        · rcases hmem' with h | h | h <;> exact h.1
        · rcases hmem' with h | h | h | h <;> exact h.1
    subst hcert
    have hbs : bs = [] := attsGenCert_bs_nil rfl rfl rfl hAtt
    subst hbs
    intro B hB
    simp at hB; subst hB
    simp [r, exCertRunL8, exBase, toModelBlock, exG]
  · intro _ p s ρ hs1 hsH hown hmem
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨2, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
    · have hp : p = ⟨3, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨0, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl
  · decide
  · intro s _ _ _
    have h4 : (4#u64).val = 4 := rfl
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    exact ⟨⟨s % 4, hlt⟩,
      by simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf, h4, hlt],
      trivial, fun _ => trivial⟩
  · intro _ s _ _; simp [r, exCertRunL8, exBase]; omega
  · decide
  · intro v; simp [MoltPetit.Model.exposureUpTo, r, exCertRunL8, exBase]
  · simp [r, exCertRunL8, exBase]; decide
  · refine exBudget_of_bad_eq_two fun s hs => ?_
    refine exBadUpTo_subset_two hEra (Or.inr ⟨rfl, rfl⟩) r rfl ?_ s ⟨hs.1, ?_⟩
    · intro p s hs1 hsH hown hs
      exact exDeliveredInTime_of_base hEra (Or.inr ⟨rfl, rfl⟩) r rfl hown hs
    · rcases hs.2 with h | h | h | ⟨_, h, _⟩
      · exact absurd h (exOwner_ne_none s)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact h.elim

end Rust
