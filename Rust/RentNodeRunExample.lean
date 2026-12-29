import Rust.RentNodeRun
import Rust.NodeRunExample

/-!
# The premises of `certified_rent_liveness` hold together

The run is the one of `L8_joint_example` (`n = 4`, five slots, every selection mode, slot `2`
offline), with a tick log added and one rental: during the whole real slot `1`, somebody else can
sign for slot `2`. The renter signs nothing, and slot `2` is also offline. In the model-level
example `MoltPetit/Model/RentRunExample.lean` a rented key signs a rival block in every round, and
the rental alone makes the slot bad.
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

section Expose

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The same run with more exposure. -/
private def expose (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (E : MoltPetit.Model.Exposure) (hE : ∀ s ρ, r.exposed s ρ → E s ρ) :
    CertifiedNodeRun I crypto n q delta mode rosterGen H :=
  { r with
    exposed := E
    hN3 := fun _ _ h1 h2 h3 h4 h5 h6 h7 => r.hN3 h1 h2 h3 h4 h5 h6 fun h => h7 (hE _ _ h) }

variable (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
  (E : MoltPetit.Model.Exposure) (hE : ∀ s ρ, r.exposed s ρ → E s ρ)

private lemma expose_offline (s : Nat) : (expose r E hE).offlineSlot s ↔ r.offlineSlot s := by
  unfold CertifiedNodeRun.offlineSlot
  by_cases h : 1 ≤ s ∧ s ≤ H
  · rw [if_pos h, if_pos h]
    cases hO : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | none =>
      have hO' : (expose r E hE).ownerOf (MoltPetit.Model.producerForSlot n.val s) = none := hO
      rw [hO']
    | some p =>
      have hO' : (expose r E hE).ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      rw [hO']
      exact (Iff.rfl : (expose r E hE).isOffline p s ↔ r.isOffline p s)
  · rw [if_neg h, if_neg h]

private lemma expose_outOfT (s : Nat) : (expose r E hE).outOfTSlot s ↔ r.outOfTSlot s := by
  unfold CertifiedNodeRun.outOfTSlot
  by_cases h : 1 ≤ s ∧ s ≤ H
  · rw [if_pos h, if_pos h]
    cases hO : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | none =>
      have hO' : (expose r E hE).ownerOf (MoltPetit.Model.producerForSlot n.val s) = none := hO
      rw [hO']
    | some p =>
      have hO' : (expose r E hE).ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      rw [hO']
      exact (Iff.rfl : (expose r E hE).isLate p s ↔ r.isLate p s)
  · rw [if_neg h, if_neg h]

end Expose

/-- The run of `L8_joint_example`, with slot `2` exposed in real slot `1`. -/
private noncomputable def exRentRun (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    CertifiedNodeRun handleCryptoD (exCtxL8 mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  expose (exCertRunL8 mode hEra) (fun s ρ => s = 2 ∧ ρ = 1) fun _ _ h => h.elim

private noncomputable def exTicks (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    (exRentRun mode hEra).TickLog where
  tickLog := exTickLog mode
  canSign := fun s τ => s = 2 ∧ τ / 10 = 1
  hLog := fun ρ B _ => by
    change B ∈ exLog mode ρ ↔ ∃ τ, τ / 10 = ρ ∧ B ∈ exTickLog mode τ
    constructor
    · intro h
      refine ⟨10 * ρ, by omega, mem_exTickLog.mpr ⟨by omega, ?_⟩⟩
      rwa [show 10 * ρ / 10 = ρ by omega]
    · rintro ⟨τ, rfl, h⟩
      exact (mem_exTickLog.mp h).2
  hExposed := fun s ρ _ _ => by
    change (s = 2 ∧ ρ = 1) ↔ _ ∨ ∃ τ, τ / 10 = ρ ∧ s = 2 ∧ τ / 10 = 1
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨10, by omega, h1, by omega⟩
    · rintro (h | ⟨τ, h1, h2, h3⟩)
      · exact absurd h (exOwner_ne_none s)
      · exact ⟨h2, by omega⟩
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
  hRecvPre := fun _ _ _ _ _ _ _ _ _ _ _ _ h B hB => exTick_of_slot (h B hB)
  hRecvPost := fun _ _ _ _ _ _ _ _ _ _ _ _ h B hB => exTick_of_slot (h B hB)

private lemma exDuty (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    (exCertRunL8 mode hEra).Mode3PrefixDuty := by
  intro hm p s isPost hs1 hsH now r_slot cands wsfx hmem cert wsfx_tail sc bs
      hcand_eq hbld hval_ok hAtt hAvail
  subst hm hcand_eq
  have hcert : cert = exGenCert := by
    cases isPost
    · simp [cands, exCertRunL8, exBase, filterRosterCands, wireCertListToList] at hmem
    · simp [cands, exCertRunL8, exBase, filterRosterCands] at hmem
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
  simp [exCertRunL8, exBase, toModelBlock, exG]

private lemma exN4 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    (exCertRunL8 mode hEra).N4RosterInput := by
  intro _ p s ρ hs1 hsH hown hmem
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl
  · have hp : p = ⟨1, by decide⟩ := by
      simp [exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp; simp [exCertRunL8, exBase, exRuns] at hmem
    rcases hmem with rfl | rfl <;> rfl
  · have hp : p = ⟨2, by decide⟩ := by
      simp [exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp; simp [exCertRunL8, exBase, exRuns] at hmem
  · have hp : p = ⟨3, by decide⟩ := by
      simp [exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp; simp [exCertRunL8, exBase, exRuns] at hmem
    rcases hmem with rfl | rfl <;> rfl
  · have hp : p = ⟨0, by decide⟩ := by
      simp [exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp; simp [exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl
  · have hp : p = ⟨1, by decide⟩ := by
      simp [exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp; simp [exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl

/-- A concrete run with a rental that meets every premise of `certified_rent_liveness`, in every
mode. -/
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
        (MoltPetit.Model.badUpTo T.badSlots 5) ∧
      -- The rental, before the slot starts
      T.signableByOthers 2 ∧
      (∀ τ, T.canSign 2 τ → τ < 2 * r.K) := by
  let ctx := exCtxL8 mode
  let r := exRentRun mode hEra
  refine ⟨ctx, 3#u64, r, exTicks mode hEra, exDuty mode hEra, exN4 mode hEra, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · decide
  · intro s _ _ _
    have h4 : (4#u64).val = 4 := rfl
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    exact ⟨⟨s % 4, hlt⟩,
      by simp [r, exRentRun, expose, exCertRunL8, exBase, MoltPetit.Model.producerForSlot,
        exOwnerOf, h4, hlt],
      trivial, fun _ => trivial⟩
  · intro _ s _ _; simp [r, exRentRun, expose, exCertRunL8, exBase]; omega
  · decide
  · classical
    intro v
    refine Nat.le_trans (Finset.card_le_card (t := {2}) fun s hs => ?_) (by decide)
    rw [Finset.mem_filter] at hs
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hs
    exact Finset.mem_singleton.mpr h
  · simp [r, exRentRun, expose, exCertRunL8, exBase]; decide
  · refine exBudget_of_bad_eq_two fun s hs => ?_
    have key := exBadUpTo_subset_two hEra (Or.inr ⟨rfl, rfl⟩) (exCertRunL8 mode hEra) rfl
      (fun hs1 hsH hown hs => exDeliveredInTime_of_base hEra (Or.inr ⟨rfl, rfl⟩)
        (exCertRunL8 mode hEra) rfl hown hs)
    rcases hs.2 with h | h | h | ⟨_, h, _⟩
    · exact absurd h (exOwner_ne_none s)
    · exact key s ⟨hs.1, Or.inr (Or.inr (Or.inl ((expose_offline _ _ _ s).mp h)))⟩
    · exact key s ⟨hs.1, Or.inr (Or.inr (Or.inr ((expose_outOfT _ _ _ s).mp h)))⟩
    · exact h.1
  · refine ⟨10, ⟨rfl, rfl⟩, ?_, ?_⟩
    · change (2 + 1) * 10 + 0 ≤ 10 + 4 * 10
      omega
    · change 10 < (2 + 1) * 10 + 0
      omega
  · rintro τ ⟨_, h⟩
    change τ < 2 * 10
    omega

end Rust
