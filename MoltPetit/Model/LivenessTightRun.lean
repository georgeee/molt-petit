import MoltPetit.Model.LivenessTightBase

/-!
# Tightness Counterexample Run (`TimedSyncRun`) for `livenessBudget`

Constructs `attackRun` (`n ≥ 6`, arbitrary `Δ`, arbitrary `spec` with `ModeSpecOk spec`)
realizing Attack B (fresh-tip tie-break), plus `attackRun45` (`n ∈ {4, 5}`, static 2-seat
withholding), proving `liveness_budget_tight` and `liveness_budget_tight_all_n`.
-/

namespace MoltPetit.Model.LivenessTight

/-! ### 1. Causal Parent Slot Bound on `attackBlk` -/

private lemma extChain_last_prev_lt {n : Nat} (spec : ModeSpec n) (s : Nat) (c : Chain)
    {tip : Block} (hlast : c.getLast? = some tip) (htip : tip.slot < s) {pid : Nat} :
    ((extChain spec s c).getLast?.getD (genesisBlock 0)).prev = some pid →
      tip.id = tip.slot → pid < s := by
  intro hprev hid
  rw [extChain_getLast? spec s c hlast] at hprev
  simp only [Option.getD_some, nextBlock, Option.some.injEq] at hprev
  omega

theorem attackBlk_prev_lt {n : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) {r pid : Nat}
    (hr1 : 1 ≤ r) (hr2 : r ≤ n)
    (hprev : (attackBlk n spec r).prev = some pid) : pid < r := by
  have hb := two_le_attackB (by omega : 4 ≤ n)
  unfold attackBlk at hprev
  split_ifs at hprev with h1 h2
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rcases aPrefChain_props n spec k with ⟨tip, hlast, hslot, hid, _⟩
    rw [aPrefChain] at hprev
    exact extChain_last_prev_lt spec (k + 1) _ hlast (by omega) hprev (by omega)
  · rcases hChain_props (by omega : 4 ≤ n) spec (r - attackB n) with ⟨tip, hlast, hslot, hid, _⟩
    have hidx : r - attackB n + 1 = (r - attackB n) + 1 := rfl
    have hlt : tip.slot < r := by split at hslot <;> omega
    have hideq : tip.id = tip.slot := by split at hslot <;> split at hid <;> omega
    rw [hidx, hChain, show attackB n + (r - attackB n) = r by omega] at hprev
    exact extChain_last_prev_lt spec r _ hlast hlt hprev hideq
  · by_cases heq : r = 2 * attackB n
    · subst heq
      rw [Nat.sub_self, survChain, aChain] at hprev
      rcases aPrefChain_props n spec (attackB n - 1) with ⟨tip, hlast, hslot, hid, _⟩
      exact extChain_last_prev_lt spec (2 * attackB n) _ hlast (by omega) hprev (by omega)
    · rcases survChain_props (by omega : 4 ≤ n) spec (r - 2 * attackB n - 1) with
        ⟨tip, hlast, hslot, hid, _⟩
      have hsucc : r - 2 * attackB n = (r - 2 * attackB n - 1) + 1 := by omega
      have hidx : 2 * attackB n + (r - 2 * attackB n - 1) + 1 = r := by omega
      rw [hsucc, survChain, hidx] at hprev
      exact extChain_last_prev_lt spec r _ hlast (by omega) hprev (by omega)

/-! ### 2. `TimedRunCore` and `TimedSyncRun` for `n ≥ 6` (Attack B) -/

/-- Underlying `TimedRunCore` for Attack B (`n ≥ 6`, arbitrary `Δ`, arbitrary `spec`). -/
def attackCore (n Δ : Nat) (hn : 6 ≤ n) (spec : ModeSpec n) : TimedRunCore n spec Δ where
  Owner := Fin n
  ownerOf := fun i => if h : i < n ∧ isBadSeat n i = false then some ⟨i, h.1⟩ else none
  inNet := fun _ _ => True
  honestNonempty := ⟨⟨0, by omega⟩⟩
  gid := 0
  Adm := fun _ => True
  exposed := fun slot _ => attackBad n slot
  rented := fun _ => False
  advBad := attackBad n
  offline := fun _ => False
  outOfT := fun _ => False
  honest_mapped := by
    intro s _ hGood
    have hNotBad : isBadSeat n (s % n) = false := by
      cases hb : isBadSeat n (s % n)
      · rfl
      · exfalso
        exact hGood (Or.inr (Or.inl (by simp [attackBad, hb])))
    have hLt : producerForSlot n s < n := Nat.mod_lt s (by omega)
    refine ⟨⟨producerForSlot n s, hLt⟩, ?_, trivial, fun _ => trivial⟩
    simp only [producerForSlot] at hLt ⊢
    rw [dif_pos ⟨hLt, hNotBad⟩]
  log := fun r => if 1 ≤ r ∧ r ≤ n then {attackBlk n spec r} else ∅
  K := 1
  σ_t := 0
  δ_t := 0
  d_net := 0
  pre := fun _ s => s
  post := fun _ s => s
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := fun _ _ => []
  recvPost := fun _ s => (List.range (s + 1)).map (targetChain n spec)

private lemma foldl_sel_targetChain_keep
    {n Δ : Nat} (hn : 6 ≤ n) (spec : ModeSpec n) {t now : Nat}
    (ks : List Nat) (hLe : ∀ k ∈ ks, k ≤ t) :
    (ks.map (targetChain n spec)).foldl (sel n Δ now spec (genesisBlock 0) (fun _ => True))
      (targetChain n spec t) = targetChain n spec t := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hkLe : k ≤ t := hLe k (by simp)
    have hStep : sel n Δ now spec (genesisBlock 0) (fun _ => True)
        (targetChain n spec t) (targetChain n spec k) = targetChain n spec t := by
      unfold sel selCond
      split_ifs with hC
      · exfalso
        obtain ⟨hLen, hTip⟩ := targetChain_lex_mono hn spec hkLe
        rcases hC.2.2.2.2.2.2.2 with hGt | ⟨hEq, hTipGt⟩
        · omega
        · have := hTip hEq
          omega
      · rfl
    rw [hStep]
    exact ih (fun x hx => hLe x (by simp [hx]))

theorem attackCore_postChain {n Δ : Nat} (hn : 6 ≤ n) (spec : ModeSpec n)
    (hMode : ModeSpecOk spec) (p : Fin n) :
    ∀ t : Nat, (attackCore n Δ hn spec).postChain p t = targetChain n spec t := by
  intro t
  induction t with
  | zero =>
    simp [TimedRunCore.postChain, TimedRunCore.G, attackCore, targetChain,
      show 0 < attackB n by unfold attackB; omega]
  | succ t ih =>
    rw [TimedRunCore.postChain, ih]
    have hPre : (attackCore n Δ hn spec).recvPre p (t + 1) = [] := rfl
    have hPost : (attackCore n Δ hn spec).recvPost p (t + 1) =
        (List.range (t + 2)).map (targetChain n spec) := rfl
    have hG : (attackCore n Δ hn spec).G = genesisBlock 0 := rfl
    have hAdm : (attackCore n Δ hn spec).Adm = fun _ => True := rfl
    rw [hPre, hPost, hG, hAdm, List.foldl_nil]
    rw [List.range_succ, List.map_append, List.foldl_append]
    rw [foldl_sel_targetChain_keep hn spec (List.range (t + 1))
      (fun k hk => Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold sel
    by_cases h1 : t + 1 < attackB n
    · have htc1 : targetChain n spec (t + 1) = [genesisBlock 0] := by
        unfold targetChain; rw [if_pos h1]
      have htc0 : targetChain n spec t = [genesisBlock 0] := by
        unfold targetChain; rw [if_pos (by omega)]
      rw [htc1, htc0]
      split_ifs <;> rfl
    · by_cases h2 : t + 1 ≤ n
      · have hCond : selCond n Δ (t + 1) spec (genesisBlock 0) (fun _ => True)
            (targetChain n spec t) (targetChain n spec (t + 1)) := by
          refine ⟨targetChain_valid hn spec (t + 1), (targetChain_modeOk hn hMode (t + 1)).1,
            targetChain_head? n spec (t + 1), ?_, ?_, ?_, ?_, ?_⟩
          · intro B hB
            have hF := (targetChain_modeOk hn hMode (t + 1)).2 B hB
            exact Or.inr ⟨trivial, hF⟩
          · rw [targetChain_tipSlotD hn spec (t + 1), if_neg h1, if_pos h2]
          · rw [targetChain_tipSlotD hn spec (t + 1), if_neg h1, if_pos h2]
            omega
          · intro _ hle
            rw [targetChain_tipSlotD hn spec (t + 1), if_neg h1, if_pos h2]
            omega
          · simpa using targetChain_strict_lex hn spec (by omega) h2
        rw [if_pos hCond]
      · have h2b := two_attackB_add_two_le hn
        have hb := two_le_attackB (by omega : 4 ≤ n)
        have htc1 : targetChain n spec (t + 1) = survChain n spec (n - 2 * attackB n) := by
          unfold targetChain
          rw [if_neg h1, if_neg (by omega), if_neg h2]
        have htc0 : targetChain n spec t = survChain n spec (n - 2 * attackB n) := by
          unfold targetChain
          rw [if_neg (by omega), if_neg (by omega)]
          by_cases htn : t ≤ n
          · have : t = n := by omega
            subst this; rw [if_pos (le_refl _)]
          · rw [if_neg htn]
        rw [htc1, htc0]
        split_ifs <;> rfl

theorem attackCore_preChain {n Δ : Nat} (hn : 6 ≤ n) (spec : ModeSpec n)
    (hMode : ModeSpecOk spec) (p : Fin n) (s : Nat) :
    (attackCore n Δ hn spec).preChain p (s + 1) = targetChain n spec s := by
  rw [TimedRunCore.preChain]
  have hPre : (attackCore n Δ hn spec).recvPre p (s + 1) = [] := rfl
  rw [hPre, List.foldl_nil, attackCore_postChain hn spec hMode p s]

theorem attackCore_produced_eq {n Δ : Nat} (hn : 6 ≤ n) (spec : ModeSpec n)
    (hMode : ModeSpecOk spec) (p : Fin n) (s : Nat) (b : Block) :
    (attackCore n Δ hn spec).produced p s = some b →
      attackB n ≤ s ∧ s ≤ n ∧ s ≠ 2 * attackB n ∧ p.val = s % n ∧ b = attackBlk n spec s := by
  intro hProd
  unfold TimedRunCore.produced at hProd
  split_ifs at hProd with hCond
  · rcases hCond with ⟨hs1, _, hOwn⟩
    have hOwn' : (if h : producerForSlot n s < n ∧ isBadSeat n (producerForSlot n s) = false
        then some ⟨producerForSlot n s, h.1⟩ else none) = some p := hOwn
    split_ifs at hOwn' with hSeat
    · simp only [Option.some.injEq] at hOwn'
      have hpVal : p.val = s % n := by rw [← hOwn']; rfl
      have hsRange : attackB n ≤ s ∧ s ≠ 2 * attackB n := by
        have hBad : isBadSeat n (s % n) = false := hSeat.2
        simp only [isBadSeat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne] at hBad
        by_contra hNot
        have h2b := two_attackB_add_two_le hn
        by_cases hlt : s < attackB n
        · have hmod : s % n = s := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hBad
          omega
        · have heq : s = 2 * attackB n := by omega
          have hmod : s % n = 2 * attackB n := by rw [heq]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hBad
          exact hBad.2 rfl
      have hPre : (attackCore n Δ hn spec).preChain p s = targetChain n spec (s - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
        exact attackCore_preChain hn spec hMode p k
      have hId : (attackCore n Δ hn spec).newId p s = s := rfl
      have hCh : (attackCore n Δ hn spec).ch p s = 0 := rfl
      have hKi : (attackCore n Δ hn spec).kiOwn p = fun _ => 0 := rfl
      rw [hPre, hId, hCh, hKi] at hProd
      by_cases hsLeN : s ≤ n
      · have hAct := (produceBlock_honest_active hn spec hsRange.1 hsLeN hsRange.2).1
        rw [hAct, Option.some.injEq] at hProd
        exact ⟨hsRange.1, hsLeN, hsRange.2, hpVal, hProd.symm⟩
      · have hnLt : n < s := by omega
        by_cases hltHalt : s < n + attackB n
        · exfalso
          have h2b := two_attackB_add_two_le hn
          have hmod : s % n = s - n := by
            have : s = (s - n) + n := by omega
            conv_lhs => rw [this, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega : s - n < n)
          have hBad : isBadSeat n (s % n) = false := hSeat.2
          rw [hmod] at hBad
          simp only [isBadSeat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hBad
          omega
        · rw [produceBlock_halt hn spec (producerForSlot n s) s s 0 _ (by omega)] at hProd
          cases hProd

/-- Complete `TimedSyncRun n spec Δ` for Attack B (`n ≥ 6`, arbitrary `Δ`, `ModeSpecOk spec`). -/
def attackRun (n Δ : Nat) (hn : 6 ≤ n) (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
    TimedSyncRun n spec Δ where
  toTimedRunCore := attackCore n Δ hn spec
  hMode := hMode
  hIdInj := by
    intro B B' hS hS' _ _ hId
    have hSlotId : ∀ X, SignedEver (attackCore n Δ hn spec).log
        (genesisBlock (attackCore n Δ hn spec).gid) X →
        (X = genesisBlock 0 ∧ X.id = 0) ∨
        (∃ r, 1 ≤ r ∧ r ≤ n ∧ X = attackBlk n spec r ∧ X.id = r) := by
      intro X hSX
      rcases hSX with rfl | ⟨r, hr⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [attackCore] at hr
        split_ifs at hr with hRng
        · simp only [Finset.mem_singleton] at hr
          subst hr
          exact Or.inr ⟨r, hRng.1, hRng.2, rfl, attackBlk_id hn spec r⟩
        · simp at hr
    rcases hSlotId B hS with ⟨rfl, h0⟩ | ⟨r, hr1, hr2, rfl, hid⟩
    · rcases hSlotId B' hS' with ⟨rfl, _⟩ | ⟨r', hr1', _, rfl, hid'⟩
      · rfl
      · omega
    · rcases hSlotId B' hS' with ⟨rfl, h0'⟩ | ⟨r', _, _, rfl, hid'⟩
      · omega
      · have : r = r' := by omega
        subst this
        rfl
  hChainOrder := by
    intro r B C hB _ hSC _ hPrev
    dsimp only [attackCore] at hB
    split_ifs at hB with hRng
    · simp only [Finset.mem_singleton] at hB
      subst hB
      rcases hSC with rfl | ⟨r', hr'⟩
      · exact Or.inl rfl
      · dsimp only [attackCore] at hr'
        split_ifs at hr' with hRng'
        · simp only [Finset.mem_singleton] at hr'
          subst hr'
          have hpid : r' < r := by
            apply attackBlk_prev_lt hn spec hRng.1 hRng.2
            simpa [attackBlk_id hn spec r'] using hPrev
          exact Or.inr ⟨r', by omega, by simp [attackCore, hRng']⟩
        · simp at hr'
    · simp at hB
  hT := by simp [attackCore]
  hPreLo := by intro p s _; simp [attackCore]
  hPreHi := by intro p s _; simp [attackCore]
  hPostLo := by intro p s _; simp [attackCore]
  hPostHi := by intro p s _; simp [attackCore]
  hRecvPreAvail := by intro p s c _ hc; simp [attackCore] at hc
  hRecvPostAvail := by
    intro p s c _ hc B hB
    dsimp only [attackCore] at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    rcases targetChain_mem hn spec k hB with ⟨_, rfl⟩ | ⟨hs1, hs2, heq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨B.slot, ?_, ?_⟩
      · simp [attackCore]; omega
      · simp only [attackCore]
        rw [if_pos ⟨hs1, by omega⟩, Finset.mem_singleton]
        exact heq
  hHonAdm := by intro _ _ _ _; trivial
  hUnforge := by
    intro r_sig B hB _ _ _ hUnexp
    dsimp only [attackCore] at hB
    split_ifs at hB with hRng
    · simp only [Finset.mem_singleton] at hB
      subst hB
      have hslot : (attackBlk n spec r_sig).slot = r_sig := attackBlk_slot hn spec r_sig
      rw [hslot] at hUnexp
      have hGood : isBadSeat n (r_sig % n) = false := by
        cases hb : isBadSeat n (r_sig % n)
        · rfl
        · exfalso; exact hUnexp (by simp [attackCore, attackBad, hb])
      have h2b := two_attackB_add_two_le hn
      have hNotLt : ¬ r_sig < attackB n := by
        intro hlt
        have hmod : r_sig % n = r_sig := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hGood
        simp only [isBadSeat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hGood
        omega
      have hNe2b : r_sig ≠ 2 * attackB n := by
        intro heq
        have hmod : r_sig % n = 2 * attackB n := by rw [heq]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hGood
        simp only [isBadSeat, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hGood
        exact hGood.2 rfl
      have hProd : (attackCore n Δ hn spec).produced
          ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ r_sig = some (attackBlk n spec r_sig) := by
        unfold TimedRunCore.produced
        have hOwn : (attackCore n Δ hn spec).ownerOf (producerForSlot n r_sig) =
            some ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ := by
          dsimp only [attackCore, producerForSlot]
          rw [dif_pos ⟨Nat.mod_lt r_sig (by omega), hGood⟩]
        rw [if_pos ⟨hRng.1, by simp [attackCore], hOwn⟩]
        have hPre : (attackCore n Δ hn spec).preChain
            ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ r_sig =
            targetChain n spec (r_sig - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, r_sig = k + 1 := ⟨r_sig - 1, by omega⟩
          exact attackCore_preChain hn spec hMode _ k
        have hId : (attackCore n Δ hn spec).newId ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ r_sig =
            r_sig := rfl
        have hCh : (attackCore n Δ hn spec).ch ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ r_sig =
            0 := rfl
        have hKi : (attackCore n Δ hn spec).kiOwn ⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩ =
            fun _ => 0 := rfl
        rw [hPre, hId, hCh, hKi]
        exact (produceBlock_honest_active hn spec (by omega) hRng.2 hNe2b).1
      exact ⟨⟨r_sig % n, Nat.mod_lt r_sig (by omega)⟩, r_sig, r_sig, hProd,
        by simp [attackCore], by simp [attackCore], by simp [attackCore]⟩
    · simp at hB
  hExpDecomp := by intro _ _ _ _ _ h; exact Or.inr h
  hNet := by
    intro p s b hs1 _ hProd v s' _ hTime
    obtain ⟨hsB, hsN, hsNe, _, rfl⟩ := attackCore_produced_eq hn spec hMode p s b hProd
    have hPre : (attackCore n Δ hn spec).preChain p s = targetChain n spec (s - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      exact attackCore_preChain hn spec hMode p k
    have hPost : (attackCore n Δ hn spec).recvPost v s' =
        (List.range (s' + 1)).map (targetChain n spec) := rfl
    have hTime' : s ≤ s' := hTime
    change (attackCore n Δ hn spec).preChain p s ++ [attackBlk n spec s] ∈
      (attackCore n Δ hn spec).recvPost v s'
    rw [hPre, hPost, (produceBlock_honest_active hn spec hsB hsN hsNe).2, List.mem_map]
    exact ⟨s, List.mem_range.mpr (by omega), rfl⟩

/-- Main tightness theorem (`n ≥ 6`, arbitrary `Δ`, arbitrary sound `ModeSpec`).
    For `n ≥ 7 ∧ n ≠ 9`, the same run also satisfies the safety budgets
    `ByzantineBounded n r.bad` and `∀ ℓ φ, ExposureBounded n ℓ φ r.exposed`. -/
theorem liveness_budget_tight
    (n Δ : Nat) (hn : 6 ≤ n)
    (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
    ∃ (r : TimedSyncRun n spec Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      let t_halt := n + livenessBudget n + 1
      1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
      (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
      (∀ t ≥ t_halt, ∀ v : r.Owner,
        (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) := by
  let r := attackRun n Δ hn spec hMode
  have hBadEq : r.bad = attackBad n := by
    funext s; simp [r, TimedRunCore.bad, TimedRunCore.extra, attackRun, attackCore]
  refine ⟨r, ?_, ?_, fun _ _ => trivial, ?_⟩
  · rw [hBadEq]; exact attackBad_boundedG hn
  · intro hn7 hne9
    refine ⟨?_, ?_⟩
    · rw [hBadEq]; exact attackBad_byzantineBounded hn7 hne9
    · intro ℓ φ
      exact attackBad_exposureBounded hn7 hne9 ℓ φ
  · have h2b := two_attackB_add_two_le hn
    have hb := two_le_attackB (by omega : 4 ≤ n)
    have hBadEq : r.bad = attackBad n := by
      funext s; simp [r, TimedRunCore.bad, TimedRunCore.extra, attackRun, attackCore]
    refine ⟨by unfold livenessBudget; omega, ?_, ?_, ?_⟩
    · rw [hBadEq]
      simpa [attackB, Nat.add_assoc] using attackBad_halt_honest hn
    · intro t ht p
      by_contra hne
      cases hP : r.produced p t with
      | none => exact hne hP
      | some b =>
        obtain ⟨_, hsN, _⟩ := attackCore_produced_eq hn spec hMode p t b hP
        omega
    · intro t ht v
      have hpost : r.postChain v t = targetChain n spec t :=
        attackCore_postChain hn spec hMode v t
      rw [hpost, targetChain_length hn spec t]
      have hn1 : ¬ t < attackB n := by unfold attackB at *; omega
      have hn2 : ¬ t < 2 * attackB n := by unfold attackB at *; omega
      have hn3 : ¬ t ≤ n := by unfold attackB at *; omega
      rw [if_neg hn1, if_neg hn2, if_neg hn3, hBadEq]
      have hHon := honestSlotsIn_ge_of_ge_halt hn (by unfold attackB; omega : n + attackB n ≤ t)
      unfold attackB at hHon ⊢
      omega

/-! ### 3. Companion for `n ∈ {4, 5}` (Static 2-Seat Withholding) -/

/-- Bad seats `{1, 2}` for `n ∈ {4, 5}` (`attackB n = 2`). -/
def isBadSeat45 (i : Nat) : Bool := (i == 1) || (i == 2)

/-- Periodic Byzantine slot predicate for `n ∈ {4, 5}`. -/
def attackBad45 (n : Nat) : ByzantineSlots := fun s => isBadSeat45 (s % n) = true

private lemma attackBad45_boundedG {n : Nat} (hn : n = 4 ∨ n = 5) :
    ByzantineBoundedG (livenessBudget n + 1) n (attackBad45 n) := by
  classical
  have hb : livenessBudget n + 1 = 2 := by
    rcases hn with rfl | rfl <;> simp [livenessBudget, maxByzantine]
  rw [hb]
  intro u
  have hInj : Set.InjOn (fun s => s % n) (badSlotsIn (attackBad45 n) u n : Set Nat) := by
    intro a ha b hb' hmod
    exact mod_injOn_Ico (u := u) (n := n) (by rcases hn with rfl | rfl <;> omega)
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ ha))
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ hb')) hmod
  have hMaps : Set.MapsTo (fun s => s % n) (badSlotsIn (attackBad45 n) u n : Set Nat)
      (({1, 2} : Finset Nat) : Set Nat) := by
    intro s hs
    simp only [badSlotsIn, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico,
      attackBad45, isBadSeat45, Bool.or_eq_true, beq_iff_eq] at hs
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hs.2
  have hCard := Finset.card_le_card_of_injOn _ hMaps hInj
  have hT : ({1, 2} : Finset Nat).card ≤ 2 := by decide
  exact hCard.trans hT

/-- Target chain for `n ∈ {4, 5}`: `[G]` for `n = 4` (or `t < 3`), `[G, B_3]` for `n = 5, t ≥ 3`. -/
def targetChain45 (n : Nat) (spec : ModeSpec n) (t : Nat) : Chain :=
  if n = 5 ∧ 3 ≤ t then extChain spec 3 [genesisBlock 0] else [genesisBlock 0]

private lemma targetChain45_valid {n : Nat} (hn : n = 4 ∨ n = 5) (spec : ModeSpec n) (t : Nat) :
    validChain n (targetChain45 n spec t) = true := by
  unfold targetChain45
  rcases hn with rfl | rfl
  · simp [validChain, genesisOk, genesisBlock, linksOk, maturedWindowsDense]
  · split_ifs
    · simp [extChain, validChain, genesisOk, genesisBlock, linksOk, childOk, nextBlock,
        maturedWindowsDense]
    · simp [validChain, genesisOk, genesisBlock, linksOk, maturedWindowsDense]

private lemma targetChain45_modeOk {n : Nat} (hn : n = 4 ∨ n = 5) {spec : ModeSpec n}
    (hMode : ModeSpecOk spec) (t : Nat) :
    spec.chainCheck (targetChain45 n spec t) = true ∧
      ∀ B ∈ targetChain45 n spec t, spec.blockFilter B := by
  have hG := hMode.genesis_ok 0
  unfold targetChain45
  split_ifs
  · have hExt := hMode.extend_ok [genesisBlock 0] (genesisBlock 0) 3 3 0 (fun _ => 0)
      (by rcases hn with rfl | rfl <;> decide) hG.1 (by simpa using hG.2) rfl (by simp [genesisBlock])
    refine ⟨hExt.1, ?_⟩
    intro B hB
    simp only [extChain, List.getLast?_singleton, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact hG.2
    · exact hExt.2
  · refine ⟨hG.1, ?_⟩
    intro B hB
    simp only [List.mem_singleton] at hB
    subst hB
    exact hG.2

/-- Underlying `TimedRunCore` for `n ∈ {4, 5}` (withholding `{1, 2}`). -/
def attackCore45 (n Δ : Nat) (hn : n = 4 ∨ n = 5) (spec : ModeSpec n) : TimedRunCore n spec Δ where
  Owner := Fin n
  ownerOf := fun i => if h : i < n ∧ isBadSeat45 i = false then some ⟨i, h.1⟩ else none
  inNet := fun _ _ => True
  honestNonempty := ⟨⟨0, by rcases hn with rfl | rfl <;> omega⟩⟩
  gid := 0
  Adm := fun _ => True
  exposed := fun slot _ => attackBad45 n slot
  rented := fun _ => False
  advBad := attackBad45 n
  offline := fun _ => False
  outOfT := fun _ => False
  honest_mapped := by
    intro s _ hGood
    have hNotBad : isBadSeat45 (s % n) = false := by
      cases hb : isBadSeat45 (s % n)
      · rfl
      · exfalso; exact hGood (Or.inr (Or.inl (by simp [attackBad45, hb])))
    have hLt : producerForSlot n s < n := Nat.mod_lt s (by rcases hn with rfl | rfl <;> omega)
    refine ⟨⟨producerForSlot n s, hLt⟩, ?_, trivial, fun _ => trivial⟩
    simp only [producerForSlot] at hLt ⊢
    rw [dif_pos ⟨hLt, hNotBad⟩]
  log := fun r =>
    if n = 5 ∧ r = 3 then
      {nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0]) (genesisBlock 0)}
    else ∅
  K := 1
  σ_t := 0
  δ_t := 0
  d_net := 0
  pre := fun _ s => s
  post := fun _ s => s
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := fun _ _ => []
  recvPost := fun _ s => (List.range (s + 1)).map (targetChain45 n spec)

private lemma attackCore45_postChain {n Δ : Nat} (hn : n = 4 ∨ n = 5) (spec : ModeSpec n)
    (hMode : ModeSpecOk spec) (p : Fin n) :
    ∀ t : Nat, (attackCore45 n Δ hn spec).postChain p t = targetChain45 n spec t := by
  intro t
  induction t with
  | zero =>
    simp [TimedRunCore.postChain, TimedRunCore.G, attackCore45, targetChain45]
  | succ t ih =>
    rw [TimedRunCore.postChain, ih]
    have hPre : (attackCore45 n Δ hn spec).recvPre p (t + 1) = [] := rfl
    have hPost : (attackCore45 n Δ hn spec).recvPost p (t + 1) =
        (List.range (t + 2)).map (targetChain45 n spec) := rfl
    have hG : (attackCore45 n Δ hn spec).G = genesisBlock 0 := rfl
    have hAdm : (attackCore45 n Δ hn spec).Adm = fun _ => True := rfl
    rw [hPre, hPost, hG, hAdm, List.foldl_nil]
    have hkeep : ∀ (ks : List Nat), (∀ k ∈ ks, k ≤ t) →
        (ks.map (targetChain45 n spec)).foldl
          (sel n Δ (t + 1) spec (genesisBlock 0) (fun _ => True)) (targetChain45 n spec t) =
          targetChain45 n spec t := by
      intro ks hLe
      induction ks with
      | nil => rfl
      | cons k rest ihk =>
        simp only [List.map_cons, List.foldl_cons]
        have hkLe := hLe k (by simp)
        have hstep : sel n Δ (t + 1) spec (genesisBlock 0) (fun _ => True)
            (targetChain45 n spec t) (targetChain45 n spec k) = targetChain45 n spec t := by
          have hLen : (targetChain45 n spec k).length ≤ (targetChain45 n spec t).length := by
            unfold targetChain45
            split_ifs <;> simp [extChain] <;> omega
          have hTip : tipSlotD (targetChain45 n spec k) ≤ tipSlotD (targetChain45 n spec t) := by
            unfold targetChain45
            split_ifs <;> simp [extChain, tipSlotD, nextBlock, genesisBlock] <;> omega
          unfold sel selCond
          split_ifs with hC
          · exfalso; rcases hC.2.2.2.2.2.2.2 with h | ⟨_, h⟩ <;> omega
          · rfl
        rw [hstep]
        exact ihk (fun x hx => hLe x (by simp [hx]))
    rw [List.range_succ, List.map_append, List.foldl_append,
      hkeep (List.range (t + 1)) (fun k hk => Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold sel
    by_cases h5 : n = 5 ∧ t + 1 = 3
    · rcases h5 with ⟨rfl, ht3⟩
      have ht2 : t = 2 := by omega
      subst ht2
      have hCond : selCond 5 Δ 3 spec (genesisBlock 0) (fun _ => True)
          (targetChain45 5 spec 2) (targetChain45 5 spec 3) := by
        have hm := targetChain45_modeOk hn hMode 3
        refine ⟨targetChain45_valid hn spec 3, hm.1, ?_, fun B hB => Or.inr ⟨trivial, hm.2 B hB⟩,
          ?_, ?_, ?_, ?_⟩
        · simp [targetChain45, extChain]
        · simp [targetChain45, extChain, tipSlotD, nextBlock]
        · simp [targetChain45, extChain, tipSlotD, nextBlock]
        · intro _ hle; omega
        · left; simp [targetChain45, extChain]
      rw [if_pos hCond]
    · have heq : targetChain45 n spec (t + 1) = targetChain45 n spec t := by
        unfold targetChain45
        split_ifs <;> try rfl
        all_goals omega
      rw [heq]
      split_ifs <;> rfl

private lemma attackCore45_produced_eq {n Δ : Nat} (hn : n = 4 ∨ n = 5) (spec : ModeSpec n)
    (hMode : ModeSpecOk spec) (p : Fin n) (s : Nat) (b : Block) :
    (attackCore45 n Δ hn spec).produced p s = some b →
      n = 5 ∧ s = 3 ∧ p.val = 3 ∧
        b = nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0]) (genesisBlock 0) := by
  intro hProd
  unfold TimedRunCore.produced at hProd
  split_ifs at hProd with hCond
  · rcases hCond with ⟨hs1, _, hOwn⟩
    have hOwn' : (if h : producerForSlot n s < n ∧ isBadSeat45 (producerForSlot n s) = false
        then some ⟨producerForSlot n s, h.1⟩ else none) = some p := hOwn
    split_ifs at hOwn' with hSeat
    · simp only [Option.some.injEq] at hOwn'
      have hPre : (attackCore45 n Δ hn spec).preChain p s = targetChain45 n spec (s - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
        rw [TimedRunCore.preChain]
        have hPre0 : (attackCore45 n Δ hn spec).recvPre p (k + 1) = [] := rfl
        rw [hPre0, List.foldl_nil, attackCore45_postChain hn spec hMode p k]
        simp
      have hId : (attackCore45 n Δ hn spec).newId p s = s := rfl
      have hCh : (attackCore45 n Δ hn spec).ch p s = 0 := rfl
      have hKi : (attackCore45 n Δ hn spec).kiOwn p = fun _ => 0 := rfl
      rw [hPre, hId, hCh, hKi] at hProd
      rcases hn with rfl | rfl
      · have hBad : isBadSeat45 (s % 4) = false := hSeat.2
        simp only [isBadSeat45, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hBad
        have htc : targetChain45 4 spec (s - 1) = [genesisBlock 0] := by simp [targetChain45]
        rw [htc] at hProd
        rw [produceBlock?, if_pos rfl] at hProd
        dsimp only [List.getLast?_singleton] at hProd
        have hfalse : validChain 4 ([genesisBlock 0] ++
            [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s [genesisBlock 0])
              (genesisBlock 0)]) = false := by
          have hmat : maturedWindowsDense 4 ([genesisBlock 0] ++
              [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s [genesisBlock 0])
                (genesisBlock 0)]) s = false := by
            unfold maturedWindowsDense
            rw [List.all_eq_false]
            refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
            simp only [windowDense, windowCount, decide_eq_true_eq, not_le, quorum]
            have hle := List.length_filter_le (blockInWindow 0 4)
              ([genesisBlock 0] ++ [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s [genesisBlock 0])
                (genesisBlock 0)])
            simp only [List.length_append, List.length_singleton] at hle
            omega
          exact validChain_false_of_matured_false rfl (by simpa [nextBlock] using hmat)
        rw [hfalse] at hProd
        simp at hProd
      · have hBad : isBadSeat45 (s % 5) = false := hSeat.2
        simp only [isBadSeat45, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hBad
        by_cases heq3 : s = 3
        · subst heq3
          have htc : targetChain45 5 spec 2 = [genesisBlock 0] := by simp [targetChain45]
          rw [htc] at hProd
          rw [produceBlock?, if_pos rfl] at hProd
          dsimp only [List.getLast?_singleton] at hProd
          have htrue : validChain 5 ([genesisBlock 0] ++
              [nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                (genesisBlock 0)]) = true := by
            simp [validChain, genesisOk, genesisBlock, linksOk, childOk, nextBlock,
              maturedWindowsDense]
          rw [htrue] at hProd
          simp only [if_true, Option.some.injEq] at hProd
          refine ⟨rfl, rfl, by rw [← hOwn']; simp [producerForSlot], hProd.symm⟩
        · have hs4 : 4 ≤ s := by omega
          have htc : targetChain45 5 spec (s - 1) = extChain spec 3 [genesisBlock 0] := by
            simp [targetChain45]; omega
          rw [htc] at hProd
          rw [produceBlock?, if_pos rfl] at hProd
          dsimp only [extChain, List.getLast?_singleton, List.singleton_append] at hProd
          rw [List.getLast?_cons_cons, List.getLast?_singleton] at hProd
          dsimp only at hProd
          have hfalse : validChain 5
              ([genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                (genesisBlock 0)] ++
                [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s
                  [genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                    (genesisBlock 0)])
                  (nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                    (genesisBlock 0))]) = false := by
            have hmat : maturedWindowsDense 5
                ([genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                  (genesisBlock 0)] ++
                  [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s
                    [genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                      (genesisBlock 0)])
                    (nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                      (genesisBlock 0))]) s = false := by
              unfold maturedWindowsDense
              rw [List.all_eq_false]
              refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
              simp only [windowDense, windowCount, decide_eq_true_eq, not_le, quorum]
              have hle := List.length_filter_le (blockInWindow 0 5)
                ([genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                  (genesisBlock 0)] ++
                  [nextBlock s s 0 (spec.chooseKi (fun _ => 0) s
                    [genesisBlock 0, nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                      (genesisBlock 0)])
                    (nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
                      (genesisBlock 0))])
              simp only [List.length_append, List.length_cons, List.length_nil,
                List.length_singleton] at hle
              omega
            exact validChain_false_of_matured_false rfl (by simpa [nextBlock] using hmat)
          simp only [hfalse] at hProd
          simp at hProd

/-- Complete `TimedSyncRun n spec Δ` for `n ∈ {4, 5}` (2-seat withholding). -/
def attackRun45 (n Δ : Nat) (hn : n = 4 ∨ n = 5) (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
    TimedSyncRun n spec Δ where
  toTimedRunCore := attackCore45 n Δ hn spec
  hMode := hMode
  hIdInj := by
    intro B B' hS hS' _ _ hId
    have hSlotId : ∀ X, SignedEver (attackCore45 n Δ hn spec).log
        (genesisBlock (attackCore45 n Δ hn spec).gid) X →
        (X = genesisBlock 0 ∧ X.id = 0) ∨
        (n = 5 ∧ X = nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
          (genesisBlock 0) ∧ X.id = 3) := by
      intro X hSX
      rcases hSX with rfl | ⟨r, hr⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [attackCore45] at hr
        split_ifs at hr with h5
        · simp only [Finset.mem_singleton] at hr
          subst hr
          exact Or.inr ⟨h5.1, rfl, rfl⟩
        · simp at hr
    rcases hSlotId B hS with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      rcases hSlotId B' hS' with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      first | rfl | omega
  hChainOrder := by
    intro r B C hB _ hSC _ hPrev
    dsimp only [attackCore45] at hB
    split_ifs at hB with h5
    · simp only [Finset.mem_singleton] at hB
      subst hB
      rcases hSC with rfl | ⟨r', hr'⟩
      · exact Or.inl rfl
      · dsimp only [attackCore45] at hr'
        split_ifs at hr' with h5'
        · simp only [Finset.mem_singleton] at hr'
          subst hr'
          simp [nextBlock, genesisBlock] at hPrev
        · simp at hr'
    · simp at hB
  hT := by simp [attackCore45]
  hPreLo := by intro p s _; simp [attackCore45]
  hPreHi := by intro p s _; simp [attackCore45]
  hPostLo := by intro p s _; simp [attackCore45]
  hPostHi := by intro p s _; simp [attackCore45]
  hRecvPreAvail := by intro p s c _ hc; simp [attackCore45] at hc
  hRecvPostAvail := by
    intro p s c _ hc B hB
    dsimp only [attackCore45] at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    unfold targetChain45 at hB
    split_ifs at hB with h5
    · simp only [extChain, List.getLast?_singleton, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨3, by simp [attackCore45]; omega, by simp [attackCore45, h5.1]⟩
    · simp only [List.mem_singleton] at hB
      subst hB
      exact Or.inl rfl
  hHonAdm := by intro _ _ _ _; trivial
  hUnforge := by
    intro r_sig B hB _ _ _ _
    dsimp only [attackCore45] at hB
    split_ifs at hB with h5
    · simp only [Finset.mem_singleton] at hB
      subst hB
      rcases h5 with ⟨rfl, rfl⟩
      have hProd : (attackCore45 5 Δ hn spec).produced ⟨3, by omega⟩ 3 =
          some (nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
            (genesisBlock 0)) := by
        unfold TimedRunCore.produced
        have hOwn : (attackCore45 5 Δ hn spec).ownerOf (producerForSlot 5 3) =
            some ⟨3, by omega⟩ := by
          simp [attackCore45, producerForSlot, isBadSeat45]
        rw [if_pos ⟨by omega, by simp [attackCore45], hOwn⟩]
        have hPre : (attackCore45 5 Δ hn spec).preChain ⟨3, by omega⟩ 3 = [genesisBlock 0] := by
          rw [TimedRunCore.preChain]
          have hPre0 : (attackCore45 5 Δ hn spec).recvPre ⟨3, by omega⟩ 3 = [] := rfl
          rw [hPre0, List.foldl_nil, attackCore45_postChain hn spec hMode ⟨3, by omega⟩ 2]
          simp [targetChain45]
        have hId : (attackCore45 5 Δ hn spec).newId ⟨3, by omega⟩ 3 = 3 := rfl
        have hCh : (attackCore45 5 Δ hn spec).ch ⟨3, by omega⟩ 3 = 0 := rfl
        have hKi : (attackCore45 5 Δ hn spec).kiOwn ⟨3, by omega⟩ = fun _ => 0 := rfl
        rw [hPre, hId, hCh, hKi]
        have hval : validChain 5 [genesisBlock 0,
            nextBlock 3 3 0 (spec.chooseKi (fun _ => 0) 3 [genesisBlock 0])
              (genesisBlock 0)] = true := by
          simp [validChain, genesisOk, genesisBlock, linksOk, childOk, nextBlock,
            maturedWindowsDense]
        simp [produceBlock?, producerForSlot, hval]
      exact ⟨⟨3, by omega⟩, 3, 3, hProd, by simp [attackCore45], by simp [attackCore45],
        by simp [attackCore45]⟩
    · simp at hB
  hExpDecomp := by intro _ _ _ _ _ h; exact Or.inr h
  hNet := by
    intro p s b _ _ hProd v s' _ hTime
    obtain ⟨rfl, rfl, _, rfl⟩ := attackCore45_produced_eq hn spec hMode p s b hProd
    have hPre : (attackCore45 5 Δ hn spec).preChain p 3 = [genesisBlock 0] := by
      rw [TimedRunCore.preChain]
      have hPre0 : (attackCore45 5 Δ hn spec).recvPre p 3 = [] := rfl
      rw [hPre0, List.foldl_nil, attackCore45_postChain hn spec hMode p 2]
      simp [targetChain45]
    have hPost : (attackCore45 5 Δ hn spec).recvPost v s' =
        (List.range (s' + 1)).map (targetChain45 5 spec) := rfl
    have hTime' : 3 ≤ s' := hTime
    change (attackCore45 5 Δ hn spec).preChain p 3 ++ _ ∈
      (attackCore45 5 Δ hn spec).recvPost v s'
    rw [hPre, hPost, List.mem_map]
    refine ⟨3, List.mem_range.mpr (by omega), ?_⟩
    simp [targetChain45, extChain]

/-- Full `4 ≤ n` tightness theorem (dispatching `n ∈ {4, 5}` to `attackRun45` and `n ≥ 6` to
    `liveness_budget_tight`). -/
theorem liveness_budget_tight_all_n
    (n Δ : Nat) (hn : 4 ≤ n)
    (spec : ModeSpec n) (hMode : ModeSpecOk spec) :
    ∃ (r : TimedSyncRun n spec Δ),
      ByzantineBoundedG (livenessBudget n + 1) n r.bad ∧
      (n ≥ 7 → n ≠ 9 →
        ByzantineBounded n r.bad ∧ ∀ ℓ φ, ExposureBounded n ℓ φ r.exposed) ∧
      (∀ p s, r.inNet p s) ∧
      ∃ t_halt : Nat,
        1 ≤ t_halt ∧ ¬ r.bad t_halt ∧
        (∀ t ≥ t_halt, ∀ p : r.Owner, r.produced p t = none) ∧
        (∀ t ≥ t_halt, ∀ v : r.Owner,
          (r.postChain v t).length < 1 + honestSlotsIn r.bad 1 t) := by
  by_cases hn6 : 6 ≤ n
  · obtain ⟨r, hB, hS, hNet, h1, h2, h3, h4⟩ := liveness_budget_tight n Δ hn6 spec hMode
    exact ⟨r, hB, hS, hNet, n + livenessBudget n + 1, h1, h2, h3, h4⟩
  · have hn45 : n = 4 ∨ n = 5 := by omega
    let r := attackRun45 n Δ hn45 spec hMode
    have hBadEq : r.bad = attackBad45 n := by
      funext s; simp [r, TimedRunCore.bad, TimedRunCore.extra, attackRun45, attackCore45]
    refine ⟨r, ?_, fun h7 _ => by omega, fun _ _ => trivial, n - 1, ?_, ?_, ?_, ?_⟩
    · simpa [hBadEq] using attackBad45_boundedG hn45
    · omega
    · rw [hBadEq]
      rcases hn45 with rfl | rfl <;> simp [attackBad45, isBadSeat45]
    · intro t ht p
      by_contra hne
      cases hP : r.produced p t with
      | none => exact hne hP
      | some b =>
        obtain ⟨rfl, rfl, _⟩ := attackCore45_produced_eq hn45 spec hMode p t b hP
        omega
    · intro t ht v
      have hpost : r.postChain v t = targetChain45 n spec t :=
        attackCore45_postChain hn45 spec hMode v t
      rw [hpost, hBadEq]
      classical
      rcases hn45 with rfl | rfl
      · have hlen : (targetChain45 4 spec t).length = 1 := by simp [targetChain45]
        have h3mem : 3 ∈ (Finset.Ico 1 (1 + t)).filter (fun s => ¬ attackBad45 4 s) := by
          simp [Finset.mem_filter, Finset.mem_Ico, attackBad45, isBadSeat45]; omega
        have hpos : 1 ≤ honestSlotsIn (attackBad45 4) 1 t :=
          Finset.card_pos.mpr ⟨3, h3mem⟩
        omega
      · have hlen : (targetChain45 5 spec t).length = 2 := by
          rw [targetChain45, if_pos ⟨rfl, by omega⟩]; rfl
        have h3mem : 3 ∈ (Finset.Ico 1 (1 + t)).filter (fun s => ¬ attackBad45 5 s) := by
          simp [Finset.mem_filter, Finset.mem_Ico, attackBad45, isBadSeat45]; omega
        have h4mem : 4 ∈ (Finset.Ico 1 (1 + t)).filter (fun s => ¬ attackBad45 5 s) := by
          simp [Finset.mem_filter, Finset.mem_Ico, attackBad45, isBadSeat45]; omega
        have hsub : ({3, 4} : Finset Nat) ⊆
            (Finset.Ico 1 (1 + t)).filter (fun s => ¬ attackBad45 5 s) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ honestSlotsIn (attackBad45 5) 1 t := by
          calc 2 = ({3, 4} : Finset Nat).card := by decide
            _ ≤ honestSlotsIn (attackBad45 5) 1 t := Finset.card_le_card hsub
        omega

end MoltPetit.Model.LivenessTight
