import Spec.Model
import MoltPetit.Model.Model
import MoltPetit.Model.Soundness
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.LivenessSync
import MoltPetit.Model.RentedStamp
import MoltPetit.Model.LivenessSyncRunCore
import MoltPetit.Model.LivenessSyncModes
import MoltPetit.Model.LivenessSyncRunWitnessBase

/-!
# Global Synchronous Liveness over a Timed Run

Consolidates:
- `MoltPetit.Model.RentedStamp` (abstract rented-stamp lemma)
- `MoltPetit.Model.LivenessSyncRunCore` (`ModeSpec`, `TimedSyncRun`, `sel`, timing/bridge)
- `MoltPetit.Model.LivenessSyncModes` (Mode 1/2/3 extension and exposure decomposition)
- `MoltPetit.Model.LivenessSyncRunWitnessBase` (`n = 4` skipped-slot witness chain)

Proves `liveness_global_timed` (parametric over `ModeSpec`), the three per-mode corollaries
(`liveness_global_timed_k`, `liveness_global_timed_sched`, `liveness_global_timed_lock`),
and non-vacuity instances covering Plain + Modes 1, 2, 3 with `0 < σ_t ∧ 0 < δ_t` and
`Δ + 1 = c_max 4`.
-/

namespace MoltPetit.Model

/-! ## Section 1: Honest-Slot Block Characterization via RentedStamp -/

/-- Every non-genesis block on an accepted chain whose slot is not bad (`¬ r.bad X.slot`)
    was produced honestly by the run at its first signing slot `sigSlot r.log r.G X`. -/
theorem TimedSyncRun.accepted_block_honest_of_not_bad
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    {now : Nat} {c : Chain} (hAcc : r.Accepted now c)
    {X : Block} (hX : X ∈ c) (hNeG : X ≠ r.G) (hGood : ¬ r.bad X.slot) :
    r.HonestPart (sigSlot r.log r.G X) X := by
  have ⟨hValid, _hChk, hHead, hAdmAll, _hTipLe, _hRec, hL1Guard, _hAvailAll⟩ := hAcc
  set r0 := sigSlot r.log r.G X with hr0Def
  have hAdmFilt : r.Adm X ∧ spec.blockFilter X := by
    rcases hAdmAll X hX with hEq | hAF
    · exact absurd hEq hNeG
    · exact hAF
  have hLogX : X ∈ r.log r0 := accepted_sigSlot_mem r.toTimedRunCore hAcc hX hNeG
  by_cases hExp : r.exposed X.slot r0
  · exfalso
    rcases r.hExpDecomp r0 X hAdmFilt.1 hAdmFilt.2 hNeG hExp with ⟨hRent, hMod⟩ | hAdv
    · have hNeNil : c ≠ [] := by
        intro hNil
        simp [hNil] at hHead
      cases hTip : c.getLast? with
      | none =>
        exact absurd (List.getLast?_eq_none_iff.mp hTip) hNeNil
      | some tip =>
        have hEqSlot : X.slot = r0 := by
          by_cases hSmall : now < n ∧ tip.slot < n - 1
          · exact accepted_small_now_exact r.toTimedRunCore hAcc hTip hSmall.1 hSmall.2
              X hX hNeG hRent hMod
          · have hL1 : 3 ≤ Δ + 1 → n - 1 ≤ tip.slot := by
              intro h3
              by_cases hNow : n ≤ now
              · have hG := hL1Guard h3 hNow
                simp [tipSlotD, hTip] at hG
                omega
              · omega
            have hValidSem : ValidChain n c := validChain_sound hValid
            have hOrdIdx : ∀ ⦃i j : Nat⦄ ⦃P C : Block⦄,
                blockAt? c i = some P → blockAt? c j = some C → i ≤ j →
                sigSlot r.log r.G P ≤ sigSlot r.log r.G C := by
              intro i j P C hP hC hij
              have hPmem := mem_of_blockAt hP
              have hCmem := mem_of_blockAt hC
              have hSlotLe : P.slot ≤ C.slot := by
                rcases Nat.eq_or_lt_of_le hij with rfl | hlt
                · rw [hP] at hC
                  cases hC
                  exact le_rfl
                · exact Nat.le_of_lt (strictSlots_lt hValidSem.2.1 hP hC hlt)
              exact accepted_hOrd r hAcc hPmem hCmem hSlotLe
            have hRA : RentedStamp.RentedAt n r.G (sigSlot r.log r.G) r.rented r0 X :=
              ⟨hNeG, hr0Def.symm, hRent, hMod.symm⟩
            exact RentedStamp.rented_exact hn hHead (by rfl) hTip hValidSem hBudget
              hOrdIdx (fun Y hY hNe => accepted_hClass r hAcc Y hY hNe)
              (fun Y hY => accepted_hAvail r.toTimedRunCore hAcc Y hY)
              (accepted_hRec r.toTimedRunCore hAcc hTip) hΔ hL1 hX hRA
        rw [← hEqSlot] at hRent
        exact hGood (Or.inl hRent)
    · exact hGood (Or.inr (Or.inl hAdv))
  · exact r.hUnforge r0 X hLogX hAdmFilt.1 hAdmFilt.2 hNeG hExp

/-! ## Section 2: Finiteness of `recordSet s` -/

/-- Every slot's accepted-block set `r.recordSet s` is finite, bounded inside
    `insert r.G ((Finset.range (s + n + Δ + 1)).biUnion r.log)`. -/
theorem TimedSyncRun.recordSet_finite
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (s : Nat) : (r.recordSet s).Finite := by
  let bound : Finset Block :=
    insert r.G ((Finset.range (s + n + Δ + 1)).biUnion r.log)
  refine (bound.finite_toSet).subset ?_
  intro B hB
  simp only [Finset.mem_coe, bound, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
  rcases hB with ⟨hBslot, now, c, hAcc, hBmem⟩ | hZero
  · by_cases hEqG : B = r.G
    · exact Or.inl hEqG
    · right
      have hAvailBound : AvailableAt r.log r.G B (s + n + Δ) := by
        have ⟨hValid, _hChk, hHead, hAdmAll, _hTipLe, hRec, _hL1, hAvailAll⟩ := hAcc
        have hNeNil : c ≠ [] := by
          intro hNil
          simp [hNil] at hHead
        cases hTip : c.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hTip) hNeNil
        | some tip =>
          by_cases hTipLt : tip.slot < s + n
          · have hNowLe : now + 1 ≤ s + n + Δ := by
              simp [tipSlotD, hTip] at hRec
              omega
            exact availableAt_mono hNowLe (hAvailAll B hBmem)
          · have hTipGe : s + n ≤ tip.slot := Nat.le_of_not_lt hTipLt
            have hValidSem : ValidChain n c := validChain_sound hValid
            have hDense : quorum n ≤ windowCount c (s + 1) n :=
              hValidSem.2.2.2 (blockAt_getLast hTip) (s + 1) (by omega)
            have hCardChain : quorum n ≤ (chainSlotsIn c (s + 1) n).card := by
              rw [chainSlotsIn_card hValidSem.2.1 (s + 1) n]
              exact hDense
            have hCardBad : (badSlotsIn r.bad (s + 1) n).card ≤ livenessBudget n :=
              hBudget (s + 1)
            have hBudLe : livenessBudget n ≤ maxByzantine n := Nat.min_le_left _ _
            have hQGe : maxByzantine n + 2 ≤ quorum n :=
              quorum_ge_maxByzantine_add_two n (by omega)
            have hCardLt : (badSlotsIn r.bad (s + 1) n).card < (chainSlotsIn c (s + 1) n).card := by
              omega
            have hExists : ∃ sh ∈ chainSlotsIn c (s + 1) n, sh ∉ badSlotsIn r.bad (s + 1) n := by
              by_contra hAll
              push Not at hAll
              have hSub : chainSlotsIn c (s + 1) n ⊆ badSlotsIn r.bad (s + 1) n :=
                fun x hx => hAll x hx
              have hLe := Finset.card_le_card hSub
              omega
            obtain ⟨sh, hShMem, hShNotBad⟩ := hExists
            obtain ⟨H, hHmem, ⟨hHlo, hHhi⟩, hHslot⟩ := mem_chainSlotsIn.mp hShMem
            have hHneG : H ≠ r.G := by
              intro hEq
              rw [hEq] at hHlo
              simp [TimedRunCore.G, genesisBlock] at hHlo
            have hHgood : ¬ r.bad H.slot := by
              intro hBadH
              simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico] at hShNotBad
              exact hShNotBad ⟨⟨by omega, by omega⟩, by rwa [← hHslot]⟩
            have hHonH : r.HonestPart (sigSlot r.log r.G H) H :=
              r.accepted_block_honest_of_not_bad hn hΔ hBudget hAcc hHmem hHneG hHgood
            obtain ⟨pH, sH, τH, hProdH, _, hτLe, hPreEq⟩ := hHonH
            obtain ⟨hSlotH, hOneH, _, _⟩ := produced_slot_eq r.toTimedRunCore hProdH
            have hSigLe : sigSlot r.log r.G H ≤ s + n := by
              have hDiv := tau_div_le_of_le_pre_add_dnet r pH sH τH hOneH hτLe
              omega
            have hHlog : H ∈ r.log (sigSlot r.log r.G H) :=
              accepted_sigSlot_mem r.toTimedRunCore hAcc hHmem hHneG
            have hHead0 : blockAt? c 0 = some r.G := by
              unfold blockAt?
              rw [← List.head?_eq_getElem?]
              exact hHead
            have hAdmOnly : ∀ X ∈ c, X ≠ r.G → r.Adm X := by
              intro X hX hNe
              rcases hAdmAll X hX with hG | hAF
              · exact absurd hG hNe
              · exact hAF.1
            obtain ⟨mH, hmH⟩ := exists_blockAt_of_mem hHmem
            have hAvailH : AvailableAt r.log r.G B (sigSlot r.log r.G H) :=
              availableAt_of_slot_le r.hChainOrder hValidSem hHead0 hAdmOnly hAvailAll
                hmH hHlog hBmem (by omega)
            exact availableAt_mono (by omega) hAvailH
      rcases hAvailBound with hEq | ⟨r0, hr0Le, hr0Log⟩
      · exact absurd hEq hEqG
      · exact ⟨r0, by omega, hr0Log⟩
  · split_ifs at hZero with hs0
    · left
      simpa using hZero
    · exact absurd hZero (Set.notMem_empty B)

/-! ## Section 3: Helper Lemmas for `toDynSyncExecution` -/

private lemma honestOf_some_ownerOf
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ)
    {s i : Nat} {v : r.Owner} (h : r.honestOf s i = some v) :
    r.ownerOf i = some v ∧ r.inNet v s := by
  unfold TimedRunCore.honestOf at h
  cases hO : r.ownerOf i with
  | none => simp [hO] at h
  | some p =>
    simp only [hO] at h
    split_ifs at h with hIn
    cases h
    exact ⟨rfl, hIn⟩

private lemma recordSet_zero_eq_G
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ)
    {B : Block} (hB : B ∈ r.recordSet 0) : B = r.G := by
  rcases hB with ⟨hSlot0, _now, c, hAcc, hBmem⟩ | hIn
  · have hValidSem : ValidChain n c := validChain_sound hAcc.1
    have hHead0 : blockAt? c 0 = some r.G := by
      unfold blockAt?
      rw [← List.head?_eq_getElem?]
      exact hAcc.2.2.1
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hBmem
    cases k with
    | zero =>
      rw [hHead0] at hk
      cases hk
      rfl
    | succ k' =>
      have hlt := strictSlots_lt hValidSem.2.1 hHead0 hk (Nat.succ_pos k')
      simp [TimedRunCore.G, genesisBlock, hSlot0] at hlt
  · simpa using hIn

private lemma recordSet_honest_produced
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    {s : Nat} {B : Block} (hs : 1 ≤ s) (hGood : ¬ r.bad s)
    (hB : B ∈ r.recordSet s) :
    ∃ p : r.Owner, r.produced p s = some B := by
  have hsNe : s ≠ 0 := by omega
  rcases hB with ⟨hSlot, now, c, hAcc, hBmem⟩ | hZero
  · have hNeG : B ≠ r.G := by
      intro hEq
      rw [hEq] at hSlot
      simp [TimedRunCore.G, genesisBlock] at hSlot
      omega
    have hGoodB : ¬ r.bad B.slot := by rwa [hSlot]
    have hHon := r.accepted_block_honest_of_not_bad hn hΔ hBudget hAcc hBmem hNeG hGoodB
    obtain ⟨p, s', _τ, hProd, _⟩ := hHon
    obtain ⟨hSlot', _, _, _⟩ := produced_slot_eq r.toTimedRunCore hProd
    have hEqS : s' = s := by omega
    subst hEqS
    exact ⟨p, hProd⟩
  · simp [hsNe] at hZero

private lemma recordSet_signed_adm
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ)
    {s : Nat} {B : Block} (hB : B ∈ r.recordSet s) :
    SignedEver r.log r.G B ∧ (B = r.G ∨ r.Adm B) := by
  rcases hB with ⟨_hSlot, _now, c, hAcc, hBmem⟩ | hZero
  · refine ⟨signedEver_of_availableAt (hAcc.2.2.2.2.2.2.2 B hBmem), ?_⟩
    rcases hAcc.2.2.2.1 B hBmem with hG | hAF
    · exact Or.inl hG
    · exact Or.inr hAF.1
  · split_ifs at hZero with hs0
    · have hEq : B = r.G := by simpa using hZero
      exact ⟨Or.inl hEq, Or.inl hEq⟩
    · exact absurd hZero (Set.notMem_empty B)

private lemma produceBlock_unfold_some
    {n me s newId ch ki : Nat} {c : Chain} {b : Block}
    (h : produceBlock? n me s newId ch ki c = some b) :
    ∃ tip : Block,
      producerForSlot n s = me ∧
      c.getLast? = some tip ∧
      b = nextBlock s newId ch ki tip ∧
      validChain n (c ++ [b]) = true := by
  unfold produceBlock? at h
  by_cases hMe : producerForSlot n s = me
  · rw [if_pos hMe] at h
    cases hTip : c.getLast? with
    | none => simp [hTip] at h
    | some tip =>
      simp only [hTip] at h
      by_cases hV : validChain n (c ++ [nextBlock s newId ch ki tip]) = true
      · rw [if_pos hV] at h
        cases h
        exact ⟨tip, hMe, by simp [hTip], rfl, hV⟩
      · simp [hV] at h
  · simp [hMe] at h

private lemma produced_valid_check_filter
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s)
    {p : r.Owner} {k : Nat} {b : Block}
    (hProd : r.produced p (k + 1) = some b) :
    validChain n (r.preChain p (k + 1) ++ [b]) = true ∧
    spec.chainCheck (r.preChain p (k + 1) ++ [b]) = true ∧
    spec.blockFilter b ∧
    b.slot = k + 1 := by
  have hInv := preChain_runInv r hn hRecSub p k
  unfold TimedRunCore.produced at hProd
  split_ifs at hProd with hCond
  obtain ⟨tip, _hMe, hTip, hBeq, hV⟩ := produceBlock_unfold_some hProd
  have hTipLt : tip.slot < k + 1 := by
    have hLe := hInv.2.2.2.2.1
    simp [tipSlotD, hTip] at hLe
    omega
  have hPreFilt : ∀ B ∈ r.preChain p (k + 1), spec.blockFilter B := by
    intro B hB
    rcases hInv.2.2.2.1 B hB with hG | hAF
    · rw [hG]
      exact (r.hMode.genesis_ok r.gid).2
    · exact hAF.2
  have hExt := r.hMode.extend_ok (r.preChain p (k + 1)) tip (k + 1)
    (r.newId p (k + 1)) (r.ch p (k + 1)) (r.kiOwn p)
    hInv.1 hInv.2.1 hPreFilt hTip hTipLt
  rw [← hBeq] at hExt
  refine ⟨hV, hExt.1, hExt.2, ?_⟩
  rw [hBeq]
  rfl

private lemma timedRun_honest_delivery
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) {record : SlotRecord}
    (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s)
    {s : Nat} {p : r.Owner} {b : Block} {newId ch ki : Nat}
    (hs : 1 ≤ s) (hGood : ¬ r.bad s)
    (hHonOf : r.honestOf s (producerForSlot n s) = some p)
    (hProdB : produceBlock? n (producerForSlot n s) s newId ch ki (r.preChain p s) = some b)
    (v : r.Owner) (hv : r.inNet v s) :
    (r.postChain v s).length > (r.preChain p s ++ [b]).length ∨
    ((r.postChain v s).length = (r.preChain p s ++ [b]).length ∧
     s ≤ tipSlotD (r.postChain v s)) := by
  cases s with
  | zero => omega
  | succ k =>
    have hOwner := (honestOf_some_ownerOf r.toTimedRunCore hHonOf).1
    have hNotOff : ¬ r.offline (k + 1) := fun h => hGood (Or.inr (Or.inr (Or.inl h)))
    have hNotOut : ¬ r.outOfT (k + 1) := fun h => hGood (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨b', hProdB', _hSlotEq, hLenEq⟩ :=
      produceBlock_indep
        (newId2 := r.newId p (k + 1))
        (ch2 := r.ch p (k + 1))
        (ki2 := spec.chooseKi (r.kiOwn p) (k + 1) (r.preChain p (k + 1)))
        hProdB
    have hProduced : r.produced p (k + 1) = some b' := by
      simp [TimedRunCore.produced, hNotOff, hOwner, hProdB']
    have hMemPost : r.preChain p (k + 1) ++ [b'] ∈ r.recvPost v (k + 1) :=
      timing_implies_delivery r hs hNotOut hProduced v hv
    have hPreInv := preChain_runInv r hn hRecSub p k
    obtain ⟨hCandV, hCandChk, hB'Filt, hB'Slot⟩ :=
      produced_valid_check_filter r hn hRecSub hProduced
    have hCandHead : (r.preChain p (k + 1) ++ [b']).head? = some r.G := by
      have hNeNil : r.preChain p (k + 1) ≠ [] := by
        intro hNil
        have hH := hPreInv.2.2.1
        simp [hNil] at hH
      rw [List.head?_append_of_ne_nil _ hNeNil]
      exact hPreInv.2.2.1
    have hCandAdm : ∀ B ∈ r.preChain p (k + 1) ++ [b'],
        B = r.G ∨ (r.Adm B ∧ spec.blockFilter B) := by
      intro B hB
      rcases List.mem_append.mp hB with hInPre | hInSing
      · exact hPreInv.2.2.2.1 B hInPre
      · simp only [List.mem_singleton] at hInSing
        rw [hInSing]
        exact Or.inr ⟨r.hHonAdm p (k + 1) b' hProduced, hB'Filt⟩
    have hCandTip : tipSlotD (r.preChain p (k + 1) ++ [b']) = k + 1 := by
      simp [tipSlotD, hB'Slot]
    have hFold := foldl_sel_ge_mem n Δ (k + 1) spec r.G r.Adm
      (r.recvPost v (k + 1)) (r.preChain v (k + 1)) (r.preChain p (k + 1) ++ [b'])
      hMemPost hCandV hCandChk hCandHead hCandAdm
      (by omega) (by omega) (fun _ hN => by omega)
    rw [← r.toTimedRunCore.postChain_succ v k] at hFold
    rw [hLenEq, hCandTip] at hFold
    exact hFold

/-! ## Section 4: `toDynSyncExecution` -/

/-- Bridges a `TimedSyncRun` into `DynSyncExecution` expected by `dyn_liveness_global_sync`. -/
noncomputable def TimedSyncRun.toDynSyncExecution
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n) (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    DynSyncExecution n r.bad := by
  let recFn : SlotRecord := fun s => (r.recordSet_finite hn hΔ hBudget s).toFinset
  have hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ recFn s :=
    fun s B h => (Set.Finite.mem_toFinset _).mpr h
  have hRecToSet : ∀ s B, B ∈ recFn s → B ∈ r.recordSet s :=
    fun s B h => (Set.Finite.mem_toFinset _).mp h
  refine
    { Node := r.Owner
      nodeNonempty := r.honestNonempty
      inNet := r.inNet
      honestOf := r.honestOf
      honest_mapped := by
        intro s hs hGood
        obtain ⟨p, hp, hIn, hLast⟩ := r.honest_mapped s hs hGood
        refine ⟨p, ?_, hIn, hLast⟩
        simp [TimedRunCore.honestOf, hp, hIn]
      honestOf_inNet_last := by
        intro s p hs hGood hHonOf
        obtain ⟨hOwn, hIn⟩ := honestOf_some_ownerOf r.toTimedRunCore hHonOf
        obtain ⟨p0, hp0, _, hLast⟩ := r.honest_mapped s hs hGood
        rw [hOwn] at hp0
        cases hp0
        exact ⟨hIn, hLast⟩
      genesisId := r.gid
      preChain := r.preChain
      postChain := r.postChain
      record := recFn
      init_post := by
        intro v
        have hInv := postChain_runInv r hn hRecSub v 0
        refine ⟨hInv.1, hInv.2.2.2.2.1, ?_, hInv.2.2.2.2.2⟩
        simp [TimedRunCore.postChain]
      genesis_rec := hRecSub 0 r.G (Or.inr (by simp))
      head_genesis := fun v t =>
        ⟨(postChain_runInv r hn hRecSub v t).2.2.1,
         (preChain_runInv r hn hRecSub v t).2.2.1⟩
      post_valid := fun v t =>
        let h := postChain_runInv r hn hRecSub v t
        ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      pre_step := by
        intro v t
        have h := preChain_runInv r hn hRecSub v t
        have hMono := foldl_sel_mono n Δ t spec r.G r.Adm
          (r.recvPre v (t + 1)) (r.postChain v t)
        exact ⟨h.1, Nat.le_succ_of_le h.2.2.2.2.1, h.2.2.2.2.2, hMono⟩
      pre_to_post := by
        intro v s hs
        cases s with
        | zero => omega
        | succ k =>
          rw [r.toTimedRunCore.postChain_succ v k]
          exact foldl_sel_mono n Δ (k + 1) spec r.G r.Adm
            (r.recvPost v (k + 1)) (r.preChain v (k + 1))
      honest_delivery := fun s p b newId ch ki hs hGood hHonOf hProdB v hv =>
        timedRun_honest_delivery r hn hRecSub hs hGood hHonOf hProdB v hv
      honest_height_invariant := by
        intro s hGood B hBrec v hv
        have hB := hRecToSet s B hBrec
        cases s with
        | zero =>
          have hEqG := recordSet_zero_eq_G r.toTimedRunCore hB
          rw [hEqG]
          simp [TimedRunCore.G, genesisBlock, TimedRunCore.postChain]
        | succ k =>
          have hv' : r.inNet v (k + 1) := hv (Nat.succ_pos k)
          obtain ⟨p, hProd⟩ := recordSet_honest_produced r hn hΔ hBudget (Nat.succ_pos k) hGood hB
          obtain ⟨p', hp', hIn', _⟩ := r.honest_mapped (k + 1) (Nat.succ_pos k) hGood
          obtain ⟨_, _, _, hOwnerP⟩ := produced_slot_eq r.toTimedRunCore hProd
          rw [hOwnerP] at hp'
          cases hp'
          have hHonOf : r.honestOf (k + 1) (producerForSlot n (k + 1)) = some p := by
            simp [TimedRunCore.honestOf, hOwnerP, hIn']
          have hProdUnf := hProd
          unfold TimedRunCore.produced at hProdUnf
          split_ifs at hProdUnf with hCond
          obtain ⟨_tip, _hMe, _hTip, _hBeq, hExtV⟩ := produceBlock_unfold_some hProdUnf
          have hExtSem : ValidChain n (r.preChain p (k + 1) ++ [B]) := validChain_sound hExtV
          have hBAt :
              blockAt? (r.preChain p (k + 1) ++ [B]) ((r.preChain p (k + 1) ++ [B]).length - 1) =
                some B :=
            blockAt_getLast List.getLast?_concat
          have hBHt : B.height + 1 = (r.preChain p (k + 1) ++ [B]).length := by
            have hSeq := hExtSem.1 hBAt
            simp only [List.length_append, List.length_singleton] at hSeq ⊢
            omega
          have hDel := timedRun_honest_delivery r hn hRecSub (Nat.succ_pos k) hGood hHonOf
            hProdUnf v hv'
          rw [hBHt]
          rcases hDel with hGt | ⟨hEq, _⟩
          · exact Nat.le_of_lt hGt
          · exact Nat.le_of_eq hEq.symm
      honestSlotsUnique := by
        intro s hGood B B' hBrec hB'rec
        have hB := hRecToSet s B hBrec
        have hB' := hRecToSet s B' hB'rec
        cases s with
        | zero =>
          rw [recordSet_zero_eq_G r.toTimedRunCore hB, recordSet_zero_eq_G r.toTimedRunCore hB']
        | succ k =>
          obtain ⟨p, hP⟩ := recordSet_honest_produced r hn hΔ hBudget (Nat.succ_pos k) hGood hB
          obtain ⟨p', hP'⟩ := recordSet_honest_produced r hn hΔ hBudget (Nat.succ_pos k) hGood hB'
          obtain ⟨_, _, _, hOp⟩ := produced_slot_eq r.toTimedRunCore hP
          obtain ⟨_, _, _, hOp'⟩ := produced_slot_eq r.toTimedRunCore hP'
          rw [hOp] at hOp'
          cases hOp'
          rw [hP] at hP'
          cases hP'
          rfl
      idInjective := by
        intro s t B B' hBrec hB'rec hId
        have ⟨hS, hA⟩ := recordSet_signed_adm r.toTimedRunCore (hRecToSet s B hBrec)
        have ⟨hS', hA'⟩ := recordSet_signed_adm r.toTimedRunCore (hRecToSet t B' hB'rec)
        exact r.hIdInj hS hS' hA hA' hId
      pre_honest_strict := fun v t _ =>
        (preChain_runInv r hn hRecSub v t).2.2.2.2.1
      honest_record_from_pre := by
        intro s p B hs hGood hHonOf hBrec
        have hB := hRecToSet s B hBrec
        obtain ⟨p', hProd⟩ := recordSet_honest_produced r hn hΔ hBudget hs hGood hB
        have hOwnerV := (honestOf_some_ownerOf r.toTimedRunCore hHonOf).1
        obtain ⟨_, _, _, hOwnerP'⟩ := produced_slot_eq r.toTimedRunCore hProd
        rw [hOwnerV] at hOwnerP'
        cases hOwnerP'
        unfold TimedRunCore.produced at hProd
        split_ifs at hProd with hCond
        exact ⟨r.newId p s, r.ch p s,
          spec.chooseKi (r.kiOwn p) s (r.preChain p s), hProd⟩ }

/-! ## Section 5: Main Theorem `liveness_global_timed` -/

/-- Global synchronous liveness over a timed run (parametric over `ModeSpec`: plain,
    Mode 1 `K`, Mode 2 `Sched`, Mode 3 `Lock`). Conclusion matches `thm_liveness_global_timed`
    in `Spec/Statements.lean`, plus the mode's `spec.chainCheck` invariant and concrete
    run-level `produced` success. -/
theorem liveness_global_timed
    {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        DynProdSucceeds (r.toDynSyncExecution hn hΔ hBudget) t ∧
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        spec.chainCheck (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  have hSync := dyn_liveness_global_sync hn (r.toDynSyncExecution hn hΔ hBudget) hBudget
  let recFn : SlotRecord := fun s => (r.recordSet_finite hn hΔ hBudget s).toFinset
  have hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ recFn s :=
    fun s B h => (Set.Finite.mem_toFinset _).mpr h
  intro t
  obtain ⟨hProdSync, hPostSync⟩ := hSync t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    have hPS := hProdSync htPos htGood
    refine ⟨hPS, ?_⟩
    obtain ⟨p, b0, newId0, ch0, ki0, hHonOf, hProd0⟩ := hPS
    obtain ⟨hOwner, hInT⟩ := honestOf_some_ownerOf r.toTimedRunCore hHonOf
    have hNotOff : ¬ r.offline t := fun h => htGood (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨b, hProdB, _, _⟩ :=
      produceBlock_indep
        (newId2 := r.newId p t)
        (ch2 := r.ch p t)
        (ki2 := spec.chooseKi (r.kiOwn p) t (r.preChain p t))
        hProd0
    have hProduced : r.produced p t = some b := by
      unfold TimedRunCore.produced
      rw [if_pos ⟨htPos, hNotOff, hOwner⟩]
      exact hProdB
    cases t with
    | zero => omega
    | succ k =>
      obtain ⟨hV, hChk, _, _⟩ := produced_valid_check_filter r hn hRecSub hProduced
      exact ⟨p, b, hOwner, hInT, hProduced, hV, hChk⟩
  · intro v
    obtain ⟨hV, hLen⟩ := hPostSync v
    have hChk := (postChain_runInv r hn hRecSub v t).2.1
    exact ⟨hV, hChk, hLen⟩

/-- A block at least `n` below a node's chain tip at slot `t` stays at the same height on that node's chain at every later slot. -/
theorem liveness_finality
    {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k :=
  dyn_sync_finality hn (r.toDynSyncExecution hn hΔ hBudget) hBudget v ht hDeep

/-- A block at least `n` below both nodes' chain tips agrees across nodes and slots. -/
theorem liveness_finality_cross
    {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k :=
  dyn_sync_finality_cross hn (r.toDynSyncExecution hn hΔ hBudget) hBudget v v' t t' hDeep hDeep'

/-- (B) Cross-node, cross-time agreement for safety-only timed runs under `ExposureBounded`
    (`fmax`), syntactically free of `livenessBudget`, `Δ + 1 ≤ c_max n`, `hNet`,
    `honest_mapped`, `hMode`, `hPostLo`, `hHonAdm`, and `hExpDecomp`. -/
theorem timed_safety_finality_cross
    {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k := by
  have hAcc₁ : ∃ now ≤ t, r.Accepted now (r.postChain v t) := by
    rcases safety_postChain_eq_genesis_or_accepted r v t with hG | hAcc
    · rw [hG] at hDeep; simp at hDeep; omega
    · exact hAcc
  have hAcc₂ : ∃ now ≤ t', r.Accepted now (r.postChain v' t') := by
    rcases safety_postChain_eq_genesis_or_accepted r v' t' with hG | hAcc
    · rw [hG] at hDeep'; simp at hDeep'; omega
    · exact hAcc
  obtain ⟨now₁, _, hA₁⟩ := hAcc₁
  obtain ⟨now₂, _, hA₂⟩ := hAcc₂
  have hc₁ : ValidChain n (r.postChain v t) := validChain_sound hA₁.1
  have hc₂ : ValidChain n (r.postChain v' t') := validChain_sound hA₂.1
  have hHead₁ : blockAt? (r.postChain v t) 0 = some r.G := by
    unfold blockAt?
    rw [← List.head?_eq_getElem?]
    exact hA₁.2.2.1
  have hHead₂ : blockAt? (r.postChain v' t') 0 = some r.G := by
    unfold blockAt?
    rw [← List.head?_eq_getElem?]
    exact hA₂.2.2.1
  have hAdm₁ : ∀ B ∈ r.postChain v t, B ≠ r.G → r.Adm B ∧ spec.blockFilter B := by
    intro B hB hNeG
    rcases hA₁.2.2.2.1 B hB with hG | hAF
    · exact absurd hG hNeG
    · exact hAF
  have hAdm₂ : ∀ B ∈ r.postChain v' t', B ≠ r.G → r.Adm B ∧ spec.blockFilter B := by
    intro B hB hNeG
    rcases hA₂.2.2.2.1 B hB with hG | hAF
    · exact absurd hG hNeG
    · exact hAF
  have hNeNil₁ : r.postChain v t ≠ [] := by
    intro hNil
    have hH := hA₁.2.2.1
    simp [hNil] at hH
  have hNeNil₂ : r.postChain v' t' ≠ [] := by
    intro hNil
    have hH := hA₂.2.2.1
    simp [hNil] at hH
  cases hTip₁ : (r.postChain v t).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hTip₁) hNeNil₁
  | some tip₁ =>
    cases hTip₂ : (r.postChain v' t').getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hTip₂) hNeNil₂
    | some tip₂ =>
      have hRec₁ : now₁ + 1 ≤ tip₁.slot + φ :=
        le_trans (safety_accepted_hRec r hA₁ hTip₁) (Nat.add_le_add_left hφ tip₁.slot)
      have hRec₂ : now₂ + 1 ≤ tip₂.slot + φ :=
        le_trans (safety_accepted_hRec r hA₂ hTip₂) (Nat.add_le_add_left hφ tip₂.slot)
      exact exposure_agreement_cross_time_on hn (safetyRun_signingExecutionOn r)
        (safetyRun_honestClockOn r) (safetyRun_honestLagOn r) (by omega)
        hBudget hL' hc₁ hc₂ hHead₁ hHead₂ hAdm₁ hAdm₂
        hA₁.2.2.2.2.2.2.2 hA₂.2.2.2.2.2.2.2
        hTip₁ hTip₂ hRec₁ hRec₂ hDeep hDeep'

/-- (A) Single-node non-reversion for safety-only timed runs under `ExposureBounded` (`fmax`). -/
theorem timed_safety_finality
    {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k :=
  timed_safety_finality_cross r hn hφ hBudget hL' v v t t' hDeep
    (lt_of_lt_of_le hDeep (safetyRun_postChain_length_mono r v ht))

/-- (B) Cross-node, cross-time agreement for timed runs under `ExposureBounded` (`fmax`),
    without `livenessBudget`, `Δ + 1 ≤ c_max n`, or liveness/delivery. -/
theorem timed_run_finality_cross
    {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k :=
  timed_safety_finality_cross r.toSafetyRun hn hφ hBudget hL' v v' t t' hDeep hDeep'

/-- (A) Single-node non-reversion for timed runs under `ExposureBounded` (`fmax`). -/
theorem timed_run_finality
    {n Δ ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t')
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k :=
  timed_safety_finality r.toSafetyRun hn hφ hBudget hL' v ht hDeep

/-! ## Section 6: `ModeSpecOk` Soundness Proofs and Per-Mode Corollaries -/

/-- Plain (unindexed) mode soundness. -/
def ModeSpec.plain_ok (n : Nat) : ModeSpecOk (ModeSpec.plain n) where
  genesis_ok := fun _ => ⟨rfl, trivial⟩
  extend_ok := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, trivial⟩

/-- Mode 1 (`K`, in-band monotone key index) soundness. -/
def ModeSpec.mode1_ok (n : Nat) : ModeSpecOk (ModeSpec.mode1 n) where
  genesis_ok := fun gid => ⟨keyMonoOk_genesis n gid, trivial⟩
  extend_ok := fun _ _ _ _ _ _ _ hK _ hTip _ =>
    ⟨keyMonoOk_extend_floorAware hK hTip, trivial⟩

/-- Mode 2 (`Sched`, scheduled key rotation) soundness. -/
def ModeSpec.mode2_ok (n : Nat) (schedule : Nat → Nat) (hG0 : schedule 0 = 0) :
    ModeSpecOk (ModeSpec.mode2 n schedule) where
  genesis_ok := fun gid => ⟨schedPinned_genesis hG0 gid, trivial⟩
  extend_ok := fun _ _ _ _ _ _ _ hP _ _ _ => ⟨schedPinned_extend hP, trivial⟩

/-- Mode 3 (`Lock`, lockstep roster-generation rotation) soundness. -/
def ModeSpec.mode3_ok (n : Nat) (rosterGen : Nat → Nat)
    (hMono : Monotone rosterGen) (hG0 : rosterGen 0 = 0) :
    ModeSpecOk (ModeSpec.mode3 n rosterGen) where
  genesis_ok := fun gid =>
    ⟨by simp [ModeSpec.mode3, keyMonoOk_genesis, lockstepOk_genesis],
     by simp [ModeSpec.mode3, genesisBlock, hG0]⟩
  extend_ok := fun _ _ _ _ _ _ hV hChk hFilt hTip hLt => by
    simp only [ModeSpec.mode3, Bool.and_eq_true] at hChk ⊢
    obtain ⟨hK', hL', hF'⟩ :=
      lockstep_extend_rosterGen hMono hV hChk.1 hChk.2 hFilt hTip hLt
    exact ⟨⟨hK', hL'⟩, hF'⟩

/-- Mode 1 (`K`) global synchronous liveness corollary: concludes `validChainK` and length
    growth `≥ 1 + honestSlotsIn r.bad 1 t`. -/
theorem liveness_global_timed_k
    {n Δ : Nat}
    (r : TimedSyncRun n (ModeSpec.mode1 n) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        DynProdSucceeds (r.toDynSyncExecution hn hΔ hBudget) t ∧
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  have hMain := liveness_global_timed r hn hΔ hBudget
  intro t
  obtain ⟨hProd, hPost⟩ := hMain t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    obtain ⟨hPS, p, b, hOwn, hIn, hP, hV, hK⟩ := hProd htPos htGood
    exact ⟨hPS, p, b, hOwn, hIn, hP, by rw [validChainK, Bool.and_eq_true]; exact ⟨hV, hK⟩⟩
  · intro v
    obtain ⟨hV, hK, hLen⟩ := hPost v
    exact ⟨by rw [validChainK, Bool.and_eq_true]; exact ⟨hV, hK⟩, hLen⟩

/-- Mode 2 (`Sched`) global synchronous liveness corollary:
    concludes `validChain` + `schedPinned` and length growth (`hG0 : schedule 0 = 0` is carried in `r.hMode`). -/
theorem liveness_global_timed_sched
    {n Δ : Nat} {schedule : Nat → Nat}
    (r : TimedSyncRun n (ModeSpec.mode2 n schedule) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        DynProdSucceeds (r.toDynSyncExecution hn hΔ hBudget) t ∧
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          schedPinned schedule (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        schedPinned schedule (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) :=
  liveness_global_timed r hn hΔ hBudget

/-- Mode 3 (`Lock`) global synchronous liveness corollary:
    concludes `validChainK` + `lockstepOk` and length growth (`hMono` and `hG0` are carried in `r.hMode`). -/
theorem liveness_global_timed_lock
    {n Δ : Nat} {rosterGen : Nat → Nat}
    (r : TimedSyncRun n (ModeSpec.mode3 n rosterGen) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        DynProdSucceeds (r.toDynSyncExecution hn hΔ hBudget) t ∧
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true ∧
          lockstepOk n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChainK n (r.postChain v t) = true ∧
        lockstepOk n (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  have hMain := liveness_global_timed r hn hΔ hBudget
  intro t
  obtain ⟨hProd, hPost⟩ := hMain t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    obtain ⟨hPS, p, b, hOwn, hIn, hP, hV, hKL⟩ := hProd htPos htGood
    obtain ⟨hK, hL⟩ := Bool.and_eq_true _ _ |>.mp hKL
    exact ⟨hPS, p, b, hOwn, hIn, hP, by rw [validChainK, Bool.and_eq_true]; exact ⟨hV, hK⟩, hL⟩
  · intro v
    obtain ⟨hV, hKL, hLen⟩ := hPost v
    obtain ⟨hK, hL⟩ := Bool.and_eq_true _ _ |>.mp hKL
    exact ⟨by rw [validChainK, Bool.and_eq_true]; exact ⟨hV, hK⟩, hL, hLen⟩

/-! ### Run-Wide `inNet` Generality Bridges -/

/-- Exact `aa49e86` run-wide `TimedRunCore` (with `inNet : Owner → Prop`). -/
structure TimedRunCoreRunWide (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  Owner          : Type
  ownerOf        : Nat → Option Owner
  inNet          : Owner → Prop
  honestNonempty : Nonempty { p : Owner // inNet p }
  gid            : Nat
  Adm            : Block → Prop
  exposed        : Exposure
  rented         : ByzantineSlots
  advBad         : ByzantineSlots
  offline        : ByzantineSlots
  outOfT         : ByzantineSlots
  honest_mapped  : ∀ s, 1 ≤ s → ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                     ∃ p : Owner, ownerOf (producerForSlot n s) = some p ∧ inNet p
  log            : TimedLog
  K              : Nat
  σ_t            : Nat
  δ_t            : Nat
  d_net          : Nat
  pre            : Owner → Nat → Nat
  post           : Owner → Nat → Nat
  newId          : Owner → Nat → Nat
  ch             : Owner → Nat → Nat
  kiOwn          : Owner → Nat → Nat
  recvPre        : Owner → Nat → List Chain
  recvPost       : Owner → Nat → List Chain

/-- Embed a run-wide `TimedRunCoreRunWide` into per-slot `TimedRunCore` with `inNet := fun p _ => r.inNet p`. -/
def TimedRunCoreRunWide.toTimedRunCore {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) : TimedRunCore n spec Δ where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := fun p _ => r.inNet p
  honestNonempty := ⟨r.honestNonempty.some.1⟩
  gid := r.gid
  Adm := r.Adm
  exposed := r.exposed
  rented := r.rented
  advBad := r.advBad
  offline := r.offline
  outOfT := r.outOfT
  honest_mapped := fun s hs hGood =>
    let ⟨p, hp, hIn⟩ := r.honest_mapped s hs hGood
    ⟨p, hp, hIn, fun _ => hIn⟩
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.newId
  ch := r.ch
  kiOwn := r.kiOwn
  recvPre := r.recvPre
  recvPost := r.recvPost

def TimedRunCoreRunWide.G {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCoreRunWide n spec Δ) : Block :=
  genesisBlock r.gid

abbrev TimedRunCoreRunWide.Honest {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) : Type :=
  { p : r.Owner // r.inNet p }

def TimedRunCoreRunWide.extra {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) : ByzantineSlots :=
  fun s => r.offline s ∨ r.outOfT s

def TimedRunCoreRunWide.bad {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ r.extra s

noncomputable def TimedRunCoreRunWide.postChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) (p : r.Owner) (s : Nat) : Chain :=
  r.toTimedRunCore.postChain p s

noncomputable def TimedRunCoreRunWide.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) (p : r.Owner) (s : Nat) : Chain :=
  r.toTimedRunCore.preChain p s

noncomputable def TimedRunCoreRunWide.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  r.toTimedRunCore.produced p s

def TimedRunCoreRunWide.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreRunWide n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  r.toTimedRunCore.HonestPart r_sig B

/-- Exact `aa49e86` run-wide `TimedSyncRun` (with `inNet : Owner → Prop`). -/
structure TimedSyncRunRunWide (n : Nat) (spec : ModeSpec n) (Δ : Nat)
    extends TimedRunCoreRunWide n spec Δ where
  hMode          : ModeSpecOk spec
  hIdInj         : ∀ ⦃B B' : Block⦄, SignedEver log (genesisBlock gid) B →
                     SignedEver log (genesisBlock gid) B' →
                     (B = genesisBlock gid ∨ Adm B) → (B' = genesisBlock gid ∨ Adm B') →
                     B.id = B'.id → B = B'
  hChainOrder    : ChainOrderOn Adm log (genesisBlock gid)
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostLo        : ∀ (p : Owner) (s : Nat), 1 ≤ s → (s + 1) * K ≤ post p s + σ_t + 1
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreAvail  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (pre p s / K)
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (post p s / K)
  hHonAdm        : ∀ (p : Owner) (s : Nat) (b : Block),
                     toTimedRunCoreRunWide.produced p s = some b → Adm b
  hUnforge       : ∀ (r_sig : Nat) (B : Block),
                     B ∈ log r_sig → Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     ¬ exposed B.slot r_sig → toTimedRunCoreRunWide.HonestPart r_sig B
  hExpDecomp     : ∀ (r_sig : Nat) (B : Block),
                     Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     exposed B.slot r_sig →
                     (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  hNet           : ∀ (p : Owner) (s : Nat) (b : Block),
                     1 ≤ s → ¬ outOfT s → toTimedRunCoreRunWide.produced p s = some b →
                     ∀ (v : Owner), inNet v → ∀ (s' : Nat),
                       pre p s + d_net ≤ post v s' →
                       toTimedRunCoreRunWide.preChain p s ++ [b] ∈ recvPost v s'

/-- Every run meeting the old run-wide `inNet` premises constructs a per-slot `TimedSyncRun`. -/
def TimedSyncRunRunWide.ofRunWide {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunRunWide n spec Δ) : TimedSyncRun n spec Δ where
  toTimedRunCore := r.toTimedRunCoreRunWide.toTimedRunCore
  hMode := r.hMode
  hIdInj := r.hIdInj
  hChainOrder := r.hChainOrder
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostLo := r.hPostLo
  hPostHi := r.hPostHi
  hRecvPreAvail := r.hRecvPreAvail
  hRecvPostAvail := r.hRecvPostAvail
  hHonAdm := r.hHonAdm
  hUnforge := r.hUnforge
  hExpDecomp := r.hExpDecomp
  hNet := fun p s b hs hOut hProd v s' hv hTime =>
    r.hNet p s b hs hOut hProd v hv s' hTime

/-- Generality bridge: every run meeting the old run-wide `inNet` premises satisfies
    the exact `aa49e86` `liveness_global_timed` conclusion via `ofRunWide`. -/
theorem liveness_global_timed_runwide
    {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunRunWide n spec Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Honest,
        validChain n (r.postChain v.1 t) = true ∧
        spec.chainCheck (r.postChain v.1 t) = true ∧
        (r.postChain v.1 t).length ≥ 1 + honestSlotsIn r.bad 1 t := by
  have hMain := liveness_global_timed r.ofRunWide hn hΔ hBudget
  intro t
  obtain ⟨hProd, hPost⟩ := hMain t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    obtain ⟨_, p, b, hOwn, hIn, hP, hV, hChk⟩ := hProd htPos htGood
    exact ⟨p, b, hOwn, hIn, hP, hV, hChk⟩
  · intro v
    obtain ⟨hV, hChk, hLen⟩ := hPost v.1
    exact ⟨hV, hChk, hLen (fun _ => v.2)⟩

theorem liveness_global_timed_k_runwide
    {n Δ : Nat}
    (r : TimedSyncRunRunWide n (ModeSpec.mode1 n) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Honest,
        validChainK n (r.postChain v.1 t) = true ∧
        (r.postChain v.1 t).length ≥ 1 + honestSlotsIn r.bad 1 t := by
  have hMain := liveness_global_timed_k r.ofRunWide hn hΔ hBudget
  intro t
  obtain ⟨hProd, hPost⟩ := hMain t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    obtain ⟨_, p, b, hOwn, hIn, hP, hVK⟩ := hProd htPos htGood
    exact ⟨p, b, hOwn, hIn, hP, hVK⟩
  · intro v
    obtain ⟨hVK, hLen⟩ := hPost v.1
    exact ⟨hVK, hLen (fun _ => v.2)⟩

theorem liveness_global_timed_sched_runwide
    {n Δ : Nat} {schedule : Nat → Nat}
    (r : TimedSyncRunRunWide n (ModeSpec.mode2 n schedule) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p ∧
          r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          schedPinned schedule (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Honest,
        validChain n (r.postChain v.1 t) = true ∧
        schedPinned schedule (r.postChain v.1 t) = true ∧
        (r.postChain v.1 t).length ≥ 1 + honestSlotsIn r.bad 1 t :=
  liveness_global_timed_runwide r hn hΔ hBudget

theorem liveness_global_timed_lock_runwide
    {n Δ : Nat} {rosterGen : Nat → Nat}
    (r : TimedSyncRunRunWide n (ModeSpec.mode3 n rosterGen) Δ)
    (hn : 4 ≤ n)
    (hΔ : Δ + 1 ≤ c_max n)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p ∧
          r.produced p t = some b ∧
          validChainK n (r.preChain p t ++ [b]) = true ∧
          lockstepOk n (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Honest,
        validChainK n (r.postChain v.1 t) = true ∧
        lockstepOk n (r.postChain v.1 t) = true ∧
        (r.postChain v.1 t).length ≥ 1 + honestSlotsIn r.bad 1 t := by
  have hMain := liveness_global_timed_lock r.ofRunWide hn hΔ hBudget
  intro t
  obtain ⟨hProd, hPost⟩ := hMain t
  refine ⟨?_, ?_⟩
  · intro htPos htGood
    obtain ⟨_, p, b, hOwn, hIn, hP, hVK, hL⟩ := hProd htPos htGood
    exact ⟨p, b, hOwn, hIn, hP, hVK, hL⟩
  · intro v
    obtain ⟨hVK, hL, hLen⟩ := hPost v.1
    exact ⟨hVK, hL, hLen (fun _ => v.2)⟩

/-! ## Section 7: Non-Vacuity Witness (All 4 Modes, `n = 4, K = 4, σ_t = δ_t = d_net = 1, Δ = 2`) -/

namespace RunWitness

/-- Trivial unit signature scheme for constructing concrete signed-mode non-vacuity runs. -/
def unitSigOps : SigOps Unit Unit Unit where
  sign := fun _ _ => ()
  verify := fun _ _ _ => true

def unitRegistry : KeyRegistry Unit := fun _ _ => ()
def unitSkOf : Nat → Nat → Unit := fun _ _ => ()

private lemma wLog_mem_iff (r : Nat) (B : Block) :
    B ∈ (if 1 ≤ r ∧ r % 4 ≠ 3 then ({wBlk r} : Finset Block) else ∅) ↔
      1 ≤ r ∧ r % 4 ≠ 3 ∧ B = wBlk r := by
  split_ifs with h
  · simp [h]
  · simp only [Finset.notMem_empty, false_iff]
    intro ⟨h1, h2, _⟩
    exact h ⟨h1, h2⟩

private lemma wChain_tipSlot_mono {k t : Nat} (h : k ≤ t) :
    tipSlotD (wChain k) ≤ tipSlotD (wChain t) := by
  rw [wChain_tipSlot, wChain_tipSlot]
  split_ifs <;> omega

/-- Core witness run constructor parametric over any `ModeSpec 4` that accepts `wChain`
    and selects key index `s / 4` at honest slots. -/
def mkWitnessCore (spec : ModeSpec 4) (Adm : Block → Prop)
    (exposed : Exposure) (advBad : ByzantineSlots)
    (hBadEq : ∀ s, advBad s ↔ wBad s) : TimedRunCore 4 spec 2 where
  Owner := Fin 3
  ownerOf := fun i => if h : i < 3 then some ⟨i, h⟩ else none
  inNet := fun _ _ => True
  honestNonempty := ⟨⟨0, by decide⟩⟩
  gid := 0
  Adm := Adm
  exposed := exposed
  rented := fun _ => False
  advBad := advBad
  offline := fun _ => False
  outOfT := fun _ => False
  honest_mapped := by
    intro s _ hGood
    have hNotW : ¬ wBad s := fun hW =>
      hGood (Or.inr (Or.inl ((hBadEq s).mpr hW)))
    have hLt : producerForSlot 4 s < 3 := by
      simp only [wBad] at hNotW
      simp only [producerForSlot]
      omega
    exact ⟨⟨producerForSlot 4 s, hLt⟩, by simp [hLt], trivial, fun _ => trivial⟩
  log := fun r => if 1 ≤ r ∧ r % 4 ≠ 3 then {wBlk r} else ∅
  K := 4
  σ_t := 1
  δ_t := 1
  d_net := 1
  pre := fun _ s => 4 * s
  post := fun _ s => 4 * s + 3
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ s => s / 4
  recvPre := fun _ _ => []
  recvPost := fun _ s => (List.range (s + 1)).map wChain

private lemma foldl_sel_wChain_keep
    {spec : ModeSpec 4} {Adm : Block → Prop} {t now : Nat}
    (ks : List Nat) (hLe : ∀ k ∈ ks, k ≤ t) :
    (ks.map wChain).foldl (sel 4 2 now spec (genesisBlock 0) Adm) (wChain t) = wChain t := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hkLe : k ≤ t := hLe k (by simp)
    have hStep : sel 4 2 now spec (genesisBlock 0) Adm (wChain t) (wChain k) = wChain t := by
      unfold sel selCond
      split_ifs with hC
      · exfalso
        have hLenLe := wChain_length_mono hkLe
        have hTipLe := wChain_tipSlot_mono hkLe
        rcases hC.2.2.2.2.2.2.2 with hGt | ⟨_, hTipGt⟩ <;> omega
      · rfl
    rw [hStep]
    exact ih (fun x hx => hLe x (by simp [hx]))

private lemma mkWitnessCore_postChain
    (spec : ModeSpec 4) (Adm : Block → Prop)
    (exposed : Exposure) (advBad : ByzantineSlots)
    (hBadEq : ∀ s, advBad s ↔ wBad s)
    (hSpecChain : ∀ t, spec.chainCheck (wChain t) = true)
    (hSpecFilter : ∀ t, ∀ B ∈ wChain t, spec.blockFilter B)
    (hAdmBlk : ∀ s, 1 ≤ s → s % 4 ≠ 3 → Adm (wBlk s))
    (p : Fin 3) :
    ∀ t : Nat, (mkWitnessCore spec Adm exposed advBad hBadEq).postChain p t = wChain t := by
  intro t
  induction t with
  | zero =>
    simp [TimedRunCore.postChain, TimedRunCore.G, mkWitnessCore, wChain, wBlk_zero]
  | succ t ih =>
    simp only [TimedRunCore.postChain, mkWitnessCore, List.foldl_nil] at ih ⊢
    rw [ih]
    rw [List.range_succ, List.map_append, List.foldl_append]
    have hKeep :
        ((List.range (t + 1)).map wChain).foldl
          (sel 4 2 (t + 1) spec (genesisBlock 0) Adm) (wChain t) = wChain t :=
      foldl_sel_wChain_keep (List.range (t + 1)) (fun k hk => by
        rw [List.mem_range] at hk
        omega)
    change (((List.range (t + 1)).map wChain).foldl
      (sel 4 2 (t + 1) spec (genesisBlock 0) Adm) (wChain t) |> fun c =>
        ([wChain (t + 1)]).foldl (sel 4 2 (t + 1) spec (genesisBlock 0) Adm) c) = wChain (t + 1)
    rw [hKeep]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hSkip : (t + 1) % 4 = 3
    · have hEqW : wChain (t + 1) = wChain t := by simp [wChain, hSkip]
      rw [hEqW]
      unfold sel selCond
      split_ifs with hC
      · rfl
      · rfl
    · unfold sel selCond
      rw [if_pos]
      have hTip : tipSlotD (wChain (t + 1)) = t + 1 := by
        rw [wChain_tipSlot]
        simp [hSkip]
      refine ⟨wChain_valid (t + 1), hSpecChain (t + 1), wChain_head (t + 1), ?_,
        by omega, by omega, fun _ h4 => by omega, Or.inl (wChain_length_lt (Nat.lt_succ_self t) hSkip)⟩
      intro B hB
      obtain ⟨j, _hjLe, hjGood, rfl⟩ := wChain_mem_iff.mp hB
      by_cases hj0 : j = 0
      · left
        subst hj0
        exact wBlk_zero
      · right
        exact ⟨hAdmBlk j (by omega) hjGood, hSpecFilter (t + 1) (wBlk j) hB⟩

private lemma mkWitnessCore_preChain
    (spec : ModeSpec 4) (Adm : Block → Prop)
    (exposed : Exposure) (advBad : ByzantineSlots)
    (hBadEq : ∀ s, advBad s ↔ wBad s)
    (hSpecChain : ∀ t, spec.chainCheck (wChain t) = true)
    (hSpecFilter : ∀ t, ∀ B ∈ wChain t, spec.blockFilter B)
    (hAdmBlk : ∀ s, 1 ≤ s → s % 4 ≠ 3 → Adm (wBlk s))
    (p : Fin 3) (t : Nat) :
    (mkWitnessCore spec Adm exposed advBad hBadEq).preChain p (t + 1) = wChain t := by
  simp only [TimedRunCore.preChain, mkWitnessCore, List.foldl_nil]
  exact mkWitnessCore_postChain spec Adm exposed advBad hBadEq hSpecChain hSpecFilter hAdmBlk p t

private lemma mkWitnessCore_produced
    (spec : ModeSpec 4) (Adm : Block → Prop)
    (exposed : Exposure) (advBad : ByzantineSlots)
    (hBadEq : ∀ s, advBad s ↔ wBad s)
    (hSpecChain : ∀ t, spec.chainCheck (wChain t) = true)
    (hSpecFilter : ∀ t, ∀ B ∈ wChain t, spec.blockFilter B)
    (hAdmBlk : ∀ s, 1 ≤ s → s % 4 ≠ 3 → Adm (wBlk s))
    (hSpecKi : ∀ s, 1 ≤ s → s % 4 ≠ 3 → spec.chooseKi (fun s => s / 4) s (wChain (s - 1)) = s / 4)
    (p : Fin 3) (s : Nat) (b : Block) :
    (mkWitnessCore spec Adm exposed advBad hBadEq).produced p s = some b ↔
      1 ≤ s ∧ s % 4 ≠ 3 ∧ p.val = s % 4 ∧ b = wBlk s := by
  constructor
  · intro hProd
    unfold TimedRunCore.produced at hProd
    split_ifs at hProd with hCond
    obtain ⟨hs, _hOff, hOwn⟩ := hCond
    simp only [mkWitnessCore, producerForSlot] at hOwn
    by_cases hLt : s % 4 < 3
    · rw [dif_pos hLt] at hOwn
      cases hOwn
      have hGood : s % 4 ≠ 3 := by omega
      cases s with
      | zero => omega
      | succ k =>
        have hPre := mkWitnessCore_preChain spec Adm exposed advBad hBadEq
          hSpecChain hSpecFilter hAdmBlk ⟨(k + 1) % 4, hLt⟩ k
        rw [hPre] at hProd
        have hKi := hSpecKi (k + 1) (Nat.succ_pos k) hGood
        simp only [Nat.add_sub_cancel] at hKi
        simp only [mkWitnessCore, producerForSlot] at hProd
        rw [hKi] at hProd
        have hWP := wChain_produce (k + 1) (Nat.succ_pos k) hGood
        simp only [Nat.add_sub_cancel] at hWP
        rw [hWP] at hProd
        cases hProd
        exact ⟨Nat.succ_pos k, hGood, rfl, rfl⟩
    · rw [dif_neg hLt] at hOwn
      cases hOwn
  · rintro ⟨hs, hGood, hPval, rfl⟩
    cases s with
    | zero => omega
    | succ k =>
      have hLt : (k + 1) % 4 < 3 := by omega
      have hPeq : p = ⟨(k + 1) % 4, hLt⟩ := Fin.ext hPval
      subst hPeq
      have hPre := mkWitnessCore_preChain spec Adm exposed advBad hBadEq
        hSpecChain hSpecFilter hAdmBlk ⟨(k + 1) % 4, hLt⟩ k
      have hKi := hSpecKi (k + 1) (Nat.succ_pos k) hGood
      simp only [Nat.add_sub_cancel] at hKi
      unfold TimedRunCore.produced
      have hOwn : (mkWitnessCore spec Adm exposed advBad hBadEq).ownerOf
          (producerForSlot 4 (k + 1)) = some ⟨(k + 1) % 4, hLt⟩ := by
        simp [mkWitnessCore, producerForSlot, hLt]
      rw [if_pos ⟨Nat.succ_pos k, by simp [mkWitnessCore], hOwn⟩]
      rw [hPre]
      simp only [mkWitnessCore, producerForSlot]
      rw [hKi]
      exact wChain_produce (k + 1) (Nat.succ_pos k) hGood

/-- Full `TimedSyncRun 4 spec 2` witness builder with `K = 4, σ_t = δ_t = d_net = 1, Δ = 2`. -/
def mkWitnessRun (spec : ModeSpec 4) (hMode : ModeSpecOk spec) (Adm : Block → Prop)
    (exposed : Exposure) (advBad : ByzantineSlots)
    (hBadEq : ∀ s, advBad s ↔ wBad s)
    (hSpecChain : ∀ t, spec.chainCheck (wChain t) = true)
    (hSpecFilter : ∀ t, ∀ B ∈ wChain t, spec.blockFilter B)
    (hAdmBlk : ∀ s, 1 ≤ s → s % 4 ≠ 3 → Adm (wBlk s))
    (hSpecKi : ∀ s, 1 ≤ s → s % 4 ≠ 3 → spec.chooseKi (fun s => s / 4) s (wChain (s - 1)) = s / 4)
    (hExpDecomp : ∀ (r_sig : Nat) (B : Block),
      Adm B → spec.blockFilter B → B ≠ genesisBlock 0 →
      exposed B.slot r_sig →
      (False ∧ r_sig % 4 = B.slot % 4) ∨ advBad B.slot) :
    TimedSyncRun 4 spec 2 where
  toTimedRunCore := mkWitnessCore spec Adm exposed advBad hBadEq
  hMode := hMode
  hIdInj := by
    intro B1 B2 hS1 hS2 _ _ hId
    have h1 : ∃ k1, B1 = wBlk k1 := by
      rcases hS1 with rfl | ⟨r1, hr1⟩
      · exact ⟨0, wBlk_zero.symm⟩
      · exact ⟨r1, ((wLog_mem_iff r1 B1).mp hr1).2.2⟩
    have h2 : ∃ k2, B2 = wBlk k2 := by
      rcases hS2 with rfl | ⟨r2, hr2⟩
      · exact ⟨0, wBlk_zero.symm⟩
      · exact ⟨r2, ((wLog_mem_iff r2 B2).mp hr2).2.2⟩
    obtain ⟨k1, rfl⟩ := h1
    obtain ⟨k2, rfl⟩ := h2
    simp only [wBlk] at hId
    rw [hId]
  hChainOrder := by
    intro r B C hBlog _ hCsigned _ hPrev
    obtain ⟨hrPos, hrGood, rfl⟩ := (wLog_mem_iff r B).mp hBlog
    have hCk : ∃ k, C = wBlk k := by
      rcases hCsigned with rfl | ⟨rc, hrc⟩
      · exact ⟨0, wBlk_zero.symm⟩
      · exact ⟨rc, ((wLog_mem_iff rc C).mp hrc).2.2⟩
    obtain ⟨k, rfl⟩ := hCk
    have hrNe0 : r ≠ 0 := by omega
    simp only [wBlk, hrNe0, ↓reduceIte, Option.some.injEq] at hPrev
    by_cases hk0 : k = 0
    · left
      subst hk0
      exact wBlk_zero
    · right
      refine ⟨k, by split_ifs at hPrev <;> omega, ?_⟩
      exact (wLog_mem_iff k (wBlk k)).mpr ⟨by omega, by split_ifs at hPrev <;> omega, rfl⟩
  hT := by simp [mkWitnessCore]
  hPreLo := fun _ s _ => by simp [mkWitnessCore]; omega
  hPreHi := fun _ s _ => by simp [mkWitnessCore]; omega
  hPostLo := fun _ s _ => by simp [mkWitnessCore]; omega
  hPostHi := fun _ s _ => by simp [mkWitnessCore]; omega
  hRecvPreAvail := fun _ _ _ _ hMem => by simp [mkWitnessCore] at hMem
  hRecvPostAvail := by
    intro p s c _ hMem B hB
    simp only [mkWitnessCore, List.mem_map, List.mem_range] at hMem
    obtain ⟨k, hkLt, rfl⟩ := hMem
    obtain ⟨j, hjLe, hjGood, rfl⟩ := wChain_mem_iff.mp hB
    by_cases hj0 : j = 0
    · left
      subst hj0
      exact wBlk_zero
    · right
      refine ⟨j, by simp [mkWitnessCore]; omega, ?_⟩
      exact (wLog_mem_iff j (wBlk j)).mpr ⟨by omega, hjGood, rfl⟩
  hHonAdm := by
    intro p s b hProd
    obtain ⟨hs, hGood, _, rfl⟩ :=
      (mkWitnessCore_produced spec Adm exposed advBad hBadEq hSpecChain hSpecFilter hAdmBlk
        hSpecKi p s b).mp hProd
    exact hAdmBlk s hs hGood
  hUnforge := by
    intro r_sig B hLog _ _ _ _
    obtain ⟨hrPos, hrGood, rfl⟩ := (wLog_mem_iff r_sig B).mp hLog
    have hLt : r_sig % 4 < 3 := by omega
    refine ⟨⟨r_sig % 4, hLt⟩, r_sig,
      (mkWitnessCore spec Adm exposed advBad hBadEq).pre ⟨r_sig % 4, hLt⟩ r_sig,
      ?_, le_rfl, Nat.le_add_right _ _, by simp [mkWitnessCore]⟩
    exact (mkWitnessCore_produced spec Adm exposed advBad hBadEq hSpecChain hSpecFilter hAdmBlk
      hSpecKi ⟨r_sig % 4, hLt⟩ r_sig (wBlk r_sig)).mpr ⟨hrPos, hrGood, rfl, rfl⟩
  hExpDecomp := hExpDecomp
  hNet := by
    intro p s b hs _ hProd v s' _ hTime
    obtain ⟨_, hGood, _, rfl⟩ :=
      (mkWitnessCore_produced spec Adm exposed advBad hBadEq hSpecChain hSpecFilter hAdmBlk
        hSpecKi p s b).mp hProd
    cases s with
    | zero => omega
    | succ k =>
      have hPre := mkWitnessCore_preChain spec Adm exposed advBad hBadEq
        hSpecChain hSpecFilter hAdmBlk p k
      rw [hPre]
      have hChainEq : wChain k ++ [wBlk (k + 1)] = wChain (k + 1) := by
        simp [wChain, hGood]
      rw [hChainEq]
      simp only [mkWitnessCore] at hTime ⊢
      exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩

private lemma mkWitnessRun_budget
    {spec : ModeSpec 4} {hMode : ModeSpecOk spec} {Adm : Block → Prop}
    {exposed : Exposure} {advBad : ByzantineSlots}
    {hBadEq : ∀ s, advBad s ↔ wBad s}
    {hSpecChain : ∀ t, spec.chainCheck (wChain t) = true}
    {hSpecFilter : ∀ t, ∀ B ∈ wChain t, spec.blockFilter B}
    {hAdmBlk : ∀ s, 1 ≤ s → s % 4 ≠ 3 → Adm (wBlk s)}
    {hSpecKi : ∀ s, 1 ≤ s → s % 4 ≠ 3 → spec.chooseKi (fun s => s / 4) s (wChain (s - 1)) = s / 4}
    {hExpDecomp : ∀ (r_sig : Nat) (B : Block),
      Adm B → spec.blockFilter B → B ≠ genesisBlock 0 →
      exposed B.slot r_sig →
      (False ∧ r_sig % 4 = B.slot % 4) ∨ advBad B.slot} :
    ByzantineBoundedG (livenessBudget 4) 4
      (mkWitnessRun spec hMode Adm exposed advBad hBadEq hSpecChain hSpecFilter
        hAdmBlk hSpecKi hExpDecomp).bad := by
  intro u
  have hEqFin :
      badSlotsIn
        (mkWitnessRun spec hMode Adm exposed advBad hBadEq hSpecChain hSpecFilter
          hAdmBlk hSpecKi hExpDecomp).bad u 4 =
      badSlotsIn wBad u 4 := by
    ext s
    simp only [badSlotsIn, Finset.mem_filter, TimedRunCore.bad, TimedRunCore.extra,
      mkWitnessRun, mkWitnessCore, false_or, or_false, hBadEq s]
  rw [hEqFin]
  exact wBad_budget u

/-- Plain mode non-vacuity run (`n = 4, K = 4, σ_t = δ_t = d_net = 1, Δ = 2`). -/
def witnessPlain : TimedSyncRun 4 (ModeSpec.plain 4) 2 :=
  mkWitnessRun (ModeSpec.plain 4) (ModeSpec.plain_ok 4) (fun _ => True)
    (fun s _ => wBad s) wBad (fun _ => Iff.rfl)
    (fun _ => rfl) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ h => Or.inr h)

/-- Mode 1 (`K`) non-vacuity run with `SignedFormed`, `mode1Exposed`, `mode1AdvBad`. -/
def witnessMode1 : TimedSyncRun 4 (ModeSpec.mode1 4) 2 :=
  mkWitnessRun (ModeSpec.mode1 4) (ModeSpec.mode1_ok 4)
    (SignedFormed 4 unitSigOps unitRegistry (fun _ => True))
    (mode1Exposed 4 (fun i => i = 3) (fun _ => False) (fun _ => False) (fun _ _ => False))
    (mode1AdvBad 4 (fun i => i = 3) (fun _ => False) (fun _ _ => False))
    (fun s => by simp [mode1AdvBad, wBad])
    wChain_keyMonoOk
    (fun _ _ _ => trivial)
    (fun s _ _ =>
      ⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf) (i := producerForSlot 4 (wBlk s).slot)
        (j := (wBlk s).keyIndex) (fun _ _ => rfl) rfl rfl, trivial⟩)
    (fun s hs _ => by
      simp only [ModeSpec.mode1, producerForSlot]
      exact Nat.max_eq_left (wChain_keyFloor_le (s - 1) s (by omega)))
    (fun _ _ _ _ _ h => mode1_exposed_decomp h)

/-- Mode 2 (`Sched`) non-vacuity run with `SchedAdmissible`, `mode2Exposed`, `mode2AdvBad`. -/
def witnessMode2 : TimedSyncRun 4 (ModeSpec.mode2 4 (fun s => s / 4)) 2 :=
  mkWitnessRun (ModeSpec.mode2 4 (fun s => s / 4)) (ModeSpec.mode2_ok 4 (fun s => s / 4) (by decide))
    (fun B => SchedAdmissible 4 (fun s => s / 4) unitSigOps unitRegistry B ∧ True)
    (mode2Exposed 4 (fun s => s / 4) (fun i => i = 3) (fun _ => False)
      (fun _ => False) (fun _ _ _ => False))
    (mode2AdvBad 4 (fun s => s / 4) (fun i => i = 3) (fun _ => False) (fun _ _ _ => False))
    (fun s => by simp [mode2AdvBad, theftSched, wBad])
    wChain_schedPinned
    (fun _ _ _ => trivial)
    (fun s _ _ =>
      ⟨⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf) (i := producerForSlot 4 (wBlk s).slot)
          (j := (wBlk s).keyIndex) (fun _ _ => rfl) rfl rfl,
        by simp [wBlk]⟩, trivial⟩)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => mode2_exposed_decomp h)

/-- Mode 3 (`Lock`) non-vacuity run with `SignedFormed`, `mode3Exposed`, `mode3AdvBad`. -/
def witnessMode3 : TimedSyncRun 4 (ModeSpec.mode3 4 id) 2 :=
  mkWitnessRun (ModeSpec.mode3 4 id) (ModeSpec.mode3_ok 4 id monotone_id rfl)
    (SignedFormed 4 unitSigOps unitRegistry (fun _ => True))
    (mode3Exposed 4 id (fun i => i = 3) (fun _ => False) (fun _ => False) (fun _ _ _ => False))
    (mode3AdvBad 4 id (fun i => i = 3) (fun _ => False) (fun _ _ _ => False))
    (fun s => by simp [mode3AdvBad, wBad])
    (fun t => by simp [ModeSpec.mode3, wChain_keyMonoOk t, wChain_lockstepOk t])
    (fun t B hB => wChain_rosterGen t B hB)
    (fun s _ _ =>
      ⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf) (i := producerForSlot 4 (wBlk s).slot)
        (j := (wBlk s).keyIndex) (fun _ _ => rfl) rfl rfl, trivial⟩)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ h => mode3_exposed_decomp h)

/-- Non-vacuity witness: all 4 modes instantiate their liveness theorems with
    `0 < σ_t ∧ 0 < δ_t` and `Δ + 1 = c_max 4 = 3`. -/
theorem witness_all_modes_nonvacuous :
    (0 < witnessPlain.σ_t ∧ 0 < witnessPlain.δ_t ∧ 2 + 1 = c_max 4) ∧
    (∀ t (v : witnessPlain.Owner),
      validChain 4 (witnessPlain.postChain v t) = true ∧
      (witnessPlain.postChain v t).length ≥ 1 + honestSlotsIn witnessPlain.bad 1 t) ∧
    (∀ t (v : witnessMode1.Owner),
      validChainK 4 (witnessMode1.postChain v t) = true ∧
      (witnessMode1.postChain v t).length ≥ 1 + honestSlotsIn witnessMode1.bad 1 t) ∧
    (∀ t (v : witnessMode2.Owner),
      validChain 4 (witnessMode2.postChain v t) = true ∧
      schedPinned (fun s => s / 4) (witnessMode2.postChain v t) = true ∧
      (witnessMode2.postChain v t).length ≥ 1 + honestSlotsIn witnessMode2.bad 1 t) ∧
    (∀ t (v : witnessMode3.Owner),
      validChainK 4 (witnessMode3.postChain v t) = true ∧
      lockstepOk 4 (witnessMode3.postChain v t) = true ∧
      (witnessMode3.postChain v t).length ≥ 1 + honestSlotsIn witnessMode3.bad 1 t) := by
  have h4 : (4 : Nat) ≤ 4 := le_rfl
  have hΔ : (2 : Nat) + 1 ≤ c_max 4 := by decide
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro t v
    have h := (liveness_global_timed witnessPlain h4 hΔ mkWitnessRun_budget t).2 v
    exact ⟨h.1, h.2.2 (fun _ => trivial)⟩
  · intro t v
    have h := (liveness_global_timed_k witnessMode1 h4 hΔ mkWitnessRun_budget t).2 v
    exact ⟨h.1, h.2 (fun _ => trivial)⟩
  · intro t v
    have h := (liveness_global_timed_sched witnessMode2 h4 hΔ mkWitnessRun_budget t).2 v
    exact ⟨h.1, h.2.1, h.2.2 (fun _ => trivial)⟩
  · intro t v
    have h := (liveness_global_timed_lock witnessMode3 h4 hΔ mkWitnessRun_budget t).2 v
    exact ⟨h.1, h.2.1, h.2.2 (fun _ => trivial)⟩

end RunWitness

#print axioms liveness_global_timed
#print axioms liveness_global_timed_runwide
#print axioms liveness_global_timed_k
#print axioms liveness_global_timed_sched
#print axioms liveness_global_timed_lock
#print axioms timedRun_honestClockOn
#print axioms liveness_finality
#print axioms liveness_finality_cross
#print axioms timed_safety_finality
#print axioms timed_safety_finality_cross
#print axioms timed_run_finality
#print axioms timed_run_finality_cross

end MoltPetit.Model
