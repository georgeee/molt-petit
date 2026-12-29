import Rust.SymRentNodeRunExample

/-!
# Symbolic run with a non-empty received certificate history

`histRun` extends `symExRun` so that at slot `5` every node receives the pair
`(exCert1, [exB4])` in `recvPreWire`. The certificate `exCert1` attests the non-empty history
`[exB1, exB3]`, and `symbolic_history_joint_example` verifies all joint liveness and finality
premises together with receipt of this pair, which passes `InRecvList`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open MoltPetit.Model (SymTerm SymEvent EventSignsBlock256 symKeyOf)

open private exCtxL8 exCertRunL8 exCert1 exG exSG exB1 exB3 exB4 exSig1 exSig3 exSig4 exKi
  exSfx4 exCc4 exCc4Cert exPairAt exPreStartL8 exRoster exOwnerOf exQuorum4 exHandleCrypto_total
  exCertState_genCert exCertState_cert1 exAttestsMode_cert1 exWellFormedWith_cc4Cert
  exBudget_of_bad_eq_two handleCryptoD_cert_state mkExBlock toWireBlock
  u64OfNat_1 u64OfNat_4 u64_div_4_4 u64_sub_1_1 nat_div_4_4
  from Rust.NodeRunExample

open private exOwner_ne_none exN4 from Rust.RentNodeRunExample

open private validate_deployed_mode_eq_true_of_wellFormed from Rust.CertRunSim

/-- The pair received before slot `5`: `exCert1` with suffix `[exB4]`. -/
private def histWcc (mode : SelectMode) : WireCertifiedChain :=
  .WCC exCert1 (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil)

/-- Receiving `histWcc` before slot `5` does not change `exPreStartL8 mode p 5`. -/
private lemma hist_select_pre5 (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) (p : Fin 4) :
    select_node_wire_list handleCryptoD 4#u64 1#u64 (u64OfNat (5 - 1)) mode exRoster
      (exCtxL8 mode) (exPreStartL8 mode p 5) (.WCCCons (histWcc mode) .WCCNil) =
      ok (exPreStartL8 mode p 5) := by
  have hBuild : build_deployed_suffix handleCryptoD (exCtxL8 mode) exCert1
      (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil) =
      ok (.SCons (exB4 mode) (exSig4 mode) .SNil) := (symExCert1_premises mode hEra).2.1
  have hst1 := exCertState_cert1 mode
  have hstG := exCertState_genCert (exCtxL8 mode) rfl rfl rfl
  have hStrip : strip_sigs (.SCons (exB4 mode) (exSig4 mode) .SNil) =
      ok (.Cons (exB4 mode) .Nil) := by simp [strip_sigs, bind_tc_ok]
  have hVal : validate_deployed_mode handleCryptoD 4#u64 4#u64 1#u64 0#u64 mode (exCtxL8 mode)
      exCert1 (.SCons (exB4 mode) (exSig4 mode) .SNil) = ok true :=
    validate_deployed_mode_eq_true_of_wellFormed
      (by decide) (by scalar_tac) exQuorum4 (by scalar_tac)
      (fun era hm => by have := hEra era hm; subst this; decide)
      (exCertRunL8 mode hEra).hN1Genesis.1 (exCertRunL8 mode hEra).hN1Genesis.2.2.1
      (exWellFormedWith_cc4Cert mode hEra)
      hStrip (by simp)
      (by rw [handleCryptoD_cert_state, hst1])
      (by simp [signed_tip_slot_from, exB4, mkExBlock])
      le_rfl (by decide)
  have hStartup : startup_ok 4#u64 1#u64 4#u64 4#u64 = ok true := by
    rw [startup_ok, if_neg (by decide)]
  have hBetter : chain_better 3#u64 4#u64 3#u64 4#u64 = ok false := by
    rw [chain_better_iff]; simp
  have hSelDep : ∀ cur, cur = exCc4Cert mode ∨ cur = exCc4 mode →
      select_deployed_wire handleCryptoD 4#u64 1#u64 4#u64 mode (exCtxL8 mode) cur
        (histWcc mode) = ok cur := by
    intro cur hcur
    rw [histWcc, select_deployed_wire, hBuild, bind_tc_ok, select_deployed, should_select_deployed]
    rcases hcur with rfl | rfl
    · rw [hVal]
      simp only [↓reduceIte, handleCryptoD_cert_state, hst1, signed_tip_slot_from,
        signed_tip_height_from, exCc4Cert, exB4, mkExBlock, hStartup, hBetter, bind_tc_ok]
      exact if_neg Bool.false_ne_true
    · rw [hVal]
      simp only [↓reduceIte, handleCryptoD_cert_state, hst1, hstG, signed_tip_slot_from,
        signed_tip_height_from, exCc4, exSfx4, exB1, exB3, exB4, mkExBlock, hStartup, hBetter,
        bind_tc_ok]
      exact if_neg Bool.false_ne_true
  have hCur : exPreStartL8 mode p 5 = exCc4Cert mode ∨ exPreStartL8 mode p 5 = exCc4 mode := by
    dsimp [exPreStartL8, exPairAt]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hSel : select_node_wire handleCryptoD 4#u64 1#u64 4#u64 mode exRoster (exCtxL8 mode)
      (exPreStartL8 mode p 5) (histWcc mode) = ok (exPreStartL8 mode p 5) := by
    cases mode with
    | Plain | KeyMono | Sched _ => exact hSelDep _ hCur
    | Lock =>
      have hlt4 : ¬ (4#u64 > 4#u64) := by
        change ¬ ((4#u64).val < (4#u64).val); decide
      have h10 : (1#u64 = 0#u64) = False := eq_false (by decide)
      have hSfxOn : suffix_on_roster 4#u64 4#u64 exRoster
          (.WCons (toWireBlock (exB4 .Lock)) (exSig4 .Lock) .WNil) = ok true := by
        simp only [suffix_on_roster, roster_lookup, exRoster, toWireBlock, exB4, mkExBlock, exKi,
          nat_div_4_4, u64OfNat_1, hlt4, ↓reduceIte, u64_div_4_4, h10, u64_sub_1_1,
          beq_self_eq_true, bind_tc_ok]
        rfl
      rw [histWcc, select_node_wire, hSfxOn, bind_tc_ok, if_pos rfl]
      exact hSelDep _ hCur
  change select_node_wire_list handleCryptoD 4#u64 1#u64 (u64OfNat 4) mode exRoster
    (exCtxL8 mode) (exPreStartL8 mode p 5) (.WCCCons (histWcc mode) .WCCNil) =
    ok (exPreStartL8 mode p 5)
  rw [u64OfNat_4, select_node_wire_list, hSel, bind_tc_ok, select_node_wire_list]

/-- Frame of `exCertRunL8` with `histWcc mode` received before slot `5`. -/
private noncomputable def histFrame (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    NodeRunFrame handleCryptoD (exCtxL8 mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  { (exCertRunL8 mode hEra).frame with
    recvPreWire := fun _ s => if s = 5 then .WCCCons (histWcc mode) .WCCNil else .WCCNil
    hRecvCryptoTotal := fun p s hs1 hsH =>
      ⟨fun cand _ => exHandleCrypto_total (exCtxL8 mode) 4#u64 mode cand,
       ((exCertRunL8 mode hEra).hRecvCryptoTotal p s hs1 hsH).2⟩
    hN6PreSelect := fun p s hs1 hsH => by
      by_cases h5 : s = 5
      · subst h5
        exact hist_select_pre5 mode hEra p
      · simp only [h5, ↓reduceIte]
        exact (exCertRunL8 mode hEra).hN6PreSelect p s hs1 hsH }

/-- Symbolic run matching `symExRun` except for receiving `(exCert1, [exB4])` before slot `5`. -/
noncomputable def histRun (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    SymTickRun handleCryptoD (exCtxL8 mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  { symExRun mode hEra with
    toNodeRunFrame := histFrame mode hEra
    hNetPre := by
      intro p s cert wsfx _ _ hm
      by_cases h5 : s = 5
      · subst h5
        have hm' : WireCertifiedChain.WCC cert wsfx ∈ [histWcc mode] := hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, histWcc] at hm'
        injection hm' with hc hw
        subst hc hw
        exact (symExCert1_premises mode hEra).2.2.1
      · have hm' : WireCertifiedChain.WCC cert wsfx ∈ ([] : List WireCertifiedChain) := by
          simpa [histFrame, h5, wireCertListToList] using hm
        simp at hm'
    hCertPre := by
      intro p s cert wsfx _ _ hm
      by_cases h5 : s = 5
      · subst h5
        have hm' : WireCertifiedChain.WCC cert wsfx ∈ [histWcc mode] := hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, histWcc] at hm'
        injection hm' with hc hw
        subst hc hw
        exact (symExCert1_premises mode hEra).2.2.2
      · have hm' : WireCertifiedChain.WCC cert wsfx ∈ ([] : List WireCertifiedChain) := by
          simpa [histFrame, h5, wireCertListToList] using hm
        simp at hm' }

/-- The received pair does not change which slots are offline. -/
private lemma hist_offline_iff (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (s : Nat) : (histRun mode hEra).toRun.offlineSlot s ↔ (symExRun mode hEra).toRun.offlineSlot s := by
  unfold CertifiedNodeRun.offlineSlot
  by_cases h : 1 ≤ s ∧ s ≤ 5
  · rw [if_pos h, if_pos h]
    cases hO : exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val s) with
    | none =>
      have h1 : (histRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = none := hO
      have h2 : (symExRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = none := hO
      rw [h1, h2]
    | some p =>
      have h1 : (histRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = some p := hO
      have h2 : (symExRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = some p := hO
      rw [h1, h2]
      exact (Iff.rfl : (histRun mode hEra).toRun.isOffline p s ↔ (symExRun mode hEra).toRun.isOffline p s)
  · rw [if_neg h, if_neg h]

/-- The received pair does not change which slots are late. -/
private lemma hist_outOfT_iff (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (s : Nat) : (histRun mode hEra).toRun.outOfTSlot s ↔ (symExRun mode hEra).toRun.outOfTSlot s := by
  unfold CertifiedNodeRun.outOfTSlot
  by_cases h : 1 ≤ s ∧ s ≤ 5
  · rw [if_pos h, if_pos h]
    cases hO : exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val s) with
    | none =>
      have h1 : (histRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = none := hO
      have h2 : (symExRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = none := hO
      rw [h1, h2]
    | some p =>
      have h1 : (histRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = some p := hO
      have h2 : (symExRun mode hEra).toRun.ownerOf
          (MoltPetit.Model.producerForSlot (4#u64).val s) = some p := hO
      rw [h1, h2]
      exact (Iff.rfl : (histRun mode hEra).toRun.isLate p s ↔ (symExRun mode hEra).toRun.isLate p s)
  · rw [if_neg h, if_neg h]

private lemma mem_filter_of {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α}
    {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p inst s :=
  Finset.mem_filter.mpr h

/-- In every mode (with `era = 2` in mode 2) a concrete symbolic run with a rented slot meets
every premise of `symbolic_certified_rent_liveness_of_N7` and of the three finality theorems. At
slot `5` every node receives the pair `(exCert1, [exB4])`, which passes `InRecvList` and whose
certificate attests the non-empty history `[exB1, exB3]`. In this run the pair is valid but not
better than the node's own, so no node switches to it. -/
theorem symbolic_history_joint_example (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (R : SymTickRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ₇ p₇ φ₇ : Nat),
      (mode = .Lock →
        Mode3N7 handleCryptoD ctx 4#u64 1#u64 R.toRun.G (fun w => w) R.toRun.exposed R.toRun.log
          R.toRun.K R.toRun.σ_t 5 rentedAt Stolen σ ℓ₇ p₇ φ₇) ∧
      R.toRun.N4RosterInput ∧
      4 ≤ (4#u64).val ∧
      (∀ s, 1 ≤ s → s ≤ 5 → ¬ R.toTickLog.badSlots s →
        ∃ p : R.toRun.Owner,
          R.toRun.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val s) = some p ∧
          R.toRun.inNet p s ∧
          (let g := MoltPetit.Model.lastHonest R.toTickLog.badSlots (s - 1)
           1 ≤ g → R.toRun.inNet p g)) ∧
      (∀ (p : R.toRun.Owner) (s : Nat), 1 ≤ s → s ≤ 5 →
        (s + 1) * R.toRun.K ≤ R.toRun.post p s + R.toRun.σ_t + 1) ∧
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded (4#u64).val 7 2
        (MoltPetit.Model.exposureUpTo R.toRun.exposed 5) ∧
      (4#u64).val + MoltPetit.Model.maxByzantine (4#u64).val +
          (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤
        MoltPetit.Model.quorum (4#u64).val + 7 ∧
      MoltPetit.Model.maxByzantine (4#u64).val = 1 ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget (4#u64).val) (4#u64).val
        (MoltPetit.Model.badUpTo R.toTickLog.badSlots 5) ∧
      (∃ r, 2 ≤ r + 7 ∧ r < 2 + (4#u64).val + 2 ∧
        MoltPetit.Model.exposureUpTo R.toRun.exposed 5 2 r) ∧
      R.toTickLog.signableByOthers 2 ∧
      (∃ ev ∈ R.events 11, ev.honest = false ∧
        ∃ B ∈ R.tickLog 11, B.slot = 2 ∧
          EventSignsBlock256 R.h256 R.S (symKeyOf (4#u64).val) ev B) ∧
      (∀ v : R.toRun.Owner, ∃ c : MoltPetit.Model.Chain,
        R.toRun.NodeChain v 5 c ∧ 0 + (4#u64).val < c.length) ∧
      (∃ (p : R.toRun.Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
        1 ≤ s ∧ s ≤ 5 ∧
        .WCC cert wsfx ∈ wireCertListToList (R.toRun.recvPreWire p s) ∧
        InRecvList handleCryptoD ctx 4#u64 q mode (fun w => w) R.toRun.G R.toRun.sG
          (.WCC cert wsfx) ∧
        ∃ bs, bs ≠ [] ∧ AttestsMode handleCryptoD ctx 4#u64 q mode R.toRun.G R.toRun.sG cert bs) := by
  have hMap : ∀ s, 1 ≤ s → s ≤ 5 → ¬ (histRun mode hEra).toTickLog.badSlots s →
      ∃ p : (histRun mode hEra).toRun.Owner,
        (histRun mode hEra).toRun.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val s) = some p ∧
        (histRun mode hEra).toRun.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest (histRun mode hEra).toTickLog.badSlots (s - 1)
         1 ≤ g → (histRun mode hEra).toRun.inNet p g) := by
    intro s _ _ _
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    have hown : exOwnerOf (MoltPetit.Model.producerForSlot (4#u64).val s) =
        some (⟨s % 4, hlt⟩ : Fin 4) := dif_pos hlt
    exact ⟨(⟨s % 4, hlt⟩ : Fin 4), hown, True.intro, fun _ => True.intro⟩
  have hPost : ∀ (p : (histRun mode hEra).toRun.Owner) (s : Nat), 1 ≤ s → s ≤ 5 →
      (s + 1) * (histRun mode hEra).toRun.K ≤
        (histRun mode hEra).toRun.post p s + (histRun mode hEra).toRun.σ_t + 1 := by
    intro _ s _ _
    change (s + 1) * 10 ≤ 10 * s + 9 + 0 + 1
    omega
  have hExp : MoltPetit.Model.ExposureBounded (4#u64).val 7 2
      (MoltPetit.Model.exposureUpTo (histRun mode hEra).toRun.exposed 5) := by
    intro v
    refine Nat.le_trans (Finset.card_le_card (t := {2}) fun s hs => ?_) (by decide)
    replace hs := symEx_mem_filter _ hs
    obtain ⟨_, _, _, _, _, _, h⟩ := hs
    rcases h with h | ⟨_, _, h, _⟩
    · exact absurd h (exOwner_ne_none s)
    · exact Finset.mem_singleton.mpr h
  have hL : (4#u64).val + MoltPetit.Model.maxByzantine (4#u64).val +
      ((histRun mode hEra).toRun.σ_t + (histRun mode hEra).toRun.K - 1) /
        (histRun mode hEra).toRun.K + 1 ≤
      MoltPetit.Model.quorum (4#u64).val + 7 := by
    have hK : (histRun mode hEra).toRun.K = 10 := rfl
    have hσ : (histRun mode hEra).toRun.σ_t = 0 := rfl
    have h4 : (4#u64 : U64).val = 4 := rfl
    rw [hK, hσ, h4]
    decide
  have hBadEq : (histRun mode hEra).toTickLog.badSlots =
      (symExRun mode hEra).toTickLog.badSlots := by
    funext t
    exact propext (or_congr Iff.rfl (or_congr (hist_offline_iff mode hEra t)
      (or_congr (hist_outOfT_iff mode hEra t) Iff.rfl)))
  have hExpEq : (histRun mode hEra).toRun.exposed = (symExRun mode hEra).toRun.exposed := rfl
  have hLogEq : (histRun mode hEra).toRun.log = (symExRun mode hEra).toRun.log := rfl
  have hBudget : MoltPetit.Model.ByzantineBoundedG
      (MoltPetit.Model.livenessBudget (4#u64).val) (4#u64).val
      (MoltPetit.Model.badUpTo (histRun mode hEra).toTickLog.badSlots 5) :=
    exBudget_of_bad_eq_two fun s hs => symEx_bad mode hEra (by simpa [hBadEq] using hs)
  have hN7 : mode = .Lock →
      Mode3N7 handleCryptoD (exCtxL8 mode) 4#u64 1#u64 (histRun mode hEra).toRun.G (fun w => w)
        (histRun mode hEra).toRun.exposed (histRun mode hEra).toRun.log
        (histRun mode hEra).toRun.K (histRun mode hEra).toRun.σ_t 5
        (fun v r => v = 2 ∧ r = 1) (fun _ _ => False) 0 7 5 2 := by
    rw [hExpEq, hLogEq]
    exact symEx_N7 mode hEra
  have hN4 : (histRun mode hEra).toRun.N4RosterInput := exN4 mode hEra
  refine ⟨exCtxL8 mode, 3#u64, histRun mode hEra, fun v r => v = 2 ∧ r = 1, fun _ _ => False,
    0, 7, 5, 2, hN7, hN4, by decide, hMap, hPost, by decide, hExp, hL, by decide, hBudget, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨1, by decide, by decide, by decide, by decide,
      Or.inr ⟨10, (by have hK : (histRun mode hEra).K = 10 := rfl; rw [hK]), rfl, rfl⟩⟩
  · refine ⟨10, ⟨rfl, rfl⟩, ?_, ?_⟩
    · change (2 + 1) * 10 + 0 ≤ 10 + 4 * 10
      omega
    · change 10 < (2 + 1) * 10 + 0
      omega
  · exact ⟨symExEvent mode .a2, symEx_event_mem mode .a2, rfl,
      toModelBlock (symExBlk mode .a2), symEx_tickLog_mem mode hEra .a2, rfl,
      symEx_signs mode .a2⟩
  · intro v
    obtain ⟨c, hc, _, _, _, hLen⟩ := (symbolic_certified_rent_liveness_of_N7 _ _ _ _ _ _ _ _ _
      (histRun mode hEra) 7 2 (fun v r => v = 2 ∧ r = 1) (fun _ _ => False) 0 7 5 2
      hN7 hN4 (by decide) hMap hPost (by decide) hExp hL hBudget 5 le_rfl).2 v
    refine ⟨c, hc, ?_⟩
    have h1 := hLen fun _ => True.intro
    have h2 : 4 ≤ MoltPetit.Model.honestSlotsIn (histRun mode hEra).toTickLog.badSlots 1 5 := by
      unfold MoltPetit.Model.honestSlotsIn
      refine Nat.le_trans (by decide : 4 ≤ ({1, 3, 4, 5} : Finset Nat).card)
        (Finset.card_le_card fun s hs => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      refine mem_filter_of _ ⟨Finset.mem_Ico.mpr (by omega), fun hb => ?_⟩
      rw [hBadEq] at hb
      have := symEx_bad mode hEra (s := s) ⟨by omega, hb⟩
      omega
    have h4 : (4#u64 : U64).val = 4 := rfl
    omega
  · refine ⟨⟨0, by decide⟩, 5, exCert1, .WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil,
      by decide, by decide, ?_, ?_,
      [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)], by simp, exAttestsMode_cert1 mode hEra⟩
    · change WireCertifiedChain.WCC exCert1
        (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil) ∈ [histWcc mode]
      exact List.mem_singleton.mpr rfl
    · refine ⟨⟨exCert1, .WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil,
        .SCons (exB4 mode) (exSig4 mode) .SNil, rfl, by simp,
        (symExCert1_premises mode hEra).2.1, ⟨_, exWellFormedWith_cc4Cert mode hEra⟩⟩, ?_⟩
      cases mode with
      | Plain | KeyMono | Sched _ => trivial
      | Lock =>
        intro wb hwb
        simp only [wireBlocks, List.mem_cons, List.not_mem_nil, or_false] at hwb
        subst hwb
        simp [toWireBlock, exB4, mkExBlock, exKi, nat_div_4_4, u64OfNat_1]

end Rust
