import Rust.SelectBase

/-!
# Verified Rust Chain Selection (Targets A1, A2, A3)

- **Target A1 (`select_certified_chain_equiv`, `select_certified_chain_invalid_cur`,
  `select_certified_chain_sound`):** Exact refinement between
  `molt_petit.select_certified_chain` and `MoltPetit.Model.selectCertifiedChain`
  under `Crypto` dictionary agreement and `SuffixNoOverflow`.
- **Target A2 (`select_chain_equiv`, `select_chain_list_equiv`,
  `select_signed_chain_equiv`, `select_signed_chain_sound`):** Exact refinement
  between `molt_petit.select_chain` / `select_chain_list` / `select_signed_chain`
  and `MoltPetit.Model.sel` across all four `SelectMode`s.
- **Target A3 (`select_deployed_sound`):** Soundness of
  `molt_petit.select_deployed` (either keeps `cur` or switches to a `cand`
  passing `validate_deployed_mode`, `startup_ok`, `recent_ok`, and `future_ok`).
-/

open Aeneas Std Result

namespace Rust

/-! ## Target A1: `select_certified_chain_equiv` -/

/-- Exact equality between `molt_petit.select_certified_chain` and
    `MoltPetit.Model.selectCertifiedChain` on `CertifiedChain.CC` inputs under
    total `Crypto` dictionary agreement and `SuffixNoOverflow`. -/
theorem select_certified_chain_equiv
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (certOps : MoltPetit.Model.CertOps molt_petit.Hash)
    (hClaim : ∀ h, ∃ cl, I.cert_claim crypto h = ok cl ∧ toModelClaim cl = certOps.claim h)
    (hVerify : ∀ h, I.cert_verify crypto h = ok (certOps.verify h))
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
                            (toModelBlock b) s))
    {n now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {curCert candCert : molt_petit.Hash} {curSfx candSfx : molt_petit.SignedChain}
    (hNoOv : SuffixNoOverflow n (certOps.claim candCert) (toModelSignedChain candSfx)) :
    ∃ resCert resSfx,
      molt_petit.select_certified_chain I n now crypto
        (.CC curCert curSfx) (.CC candCert candSfx) = ok (.CC resCert resSfx) ∧
      ({ cert := resCert, suffix := toModelSignedChain resSfx } :
          MoltPetit.Model.CertifiedChain molt_petit.Hash molt_petit.Hash) =
        MoltPetit.Model.selectCertifiedChain n.val now.val sigOps registry certOps
          { cert := curCert, suffix := toModelSignedChain curSfx }
          { cert := candCert, suffix := toModelSignedChain candSfx } := by
  obtain ⟨candCl, hCandCl, hCandClM⟩ := hClaim candCert
  obtain ⟨curCl, hCurCl, hCurClM⟩ := hClaim curCert
  obtain ⟨candStr, hCandStr, hCandStrM⟩ := strip_sigs_eq candSfx
  have hCandVerify := hVerify candCert
  have hSigs := sigs_ok_iff I crypto sigOps registry hSig hn candSfx
  have hNoOv' : SuffixNoOverflow n (toModelClaim candCl) (toModelSignedChain candSfx) := by
    rw [hCandClM]; exact hNoOv
  have hValSfx := validate_suffix_eq hn hnMax hCandStrM hNoOv'
  rw [hCandClM] at hValSfx
  have hValCert : molt_petit.validate_certified_chain I n crypto (.CC candCert candSfx) =
      ok (MoltPetit.Model.validateCertifiedChain n.val sigOps registry certOps
        { cert := candCert, suffix := toModelSignedChain candSfx }) := by
    rw [molt_petit.validate_certified_chain]
    simp only [bind_tc_ok, hCandCl, hCandStr, hCandVerify, hSigs]
    rw [MoltPetit.Model.validateCertifiedChain, MoltPetit.Model.validateSuffix]
    cases hv1 : certOps.verify candCert <;>
    cases hv2 : MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain candSfx) <;>
    simp [hValSfx] <;> rfl
  obtain ⟨candSlot, hCandSlot, hCandSlotV⟩ := signed_tip_slot_from_total candSfx candCl.tip_slot
  obtain ⟨candHeight, hCandHeight, hCandHeightV⟩ := signed_tip_height_from_total candSfx candCl.tip_height
  obtain ⟨curHeight, hCurHeight, hCurHeightV⟩ := signed_tip_height_from_total curSfx curCl.tip_height
  obtain ⟨curSlot, hCurSlot, hCurSlotV⟩ := signed_tip_slot_from_total curSfx curCl.tip_slot
  have hCandSlotM : candSlot.val = MoltPetit.Model.certTipSlot certOps
      { cert := candCert, suffix := toModelSignedChain candSfx } := by
    rw [hCandSlotV, MoltPetit.Model.certTipSlot, ← hCandClM]; rfl
  have hCandHeightM : candHeight.val = MoltPetit.Model.certTipHeight certOps
      { cert := candCert, suffix := toModelSignedChain candSfx } := by
    rw [hCandHeightV, MoltPetit.Model.certTipHeight, ← hCandClM]; rfl
  have hCurSlotM : curSlot.val = MoltPetit.Model.certTipSlot certOps
      { cert := curCert, suffix := toModelSignedChain curSfx } := by
    rw [hCurSlotV, MoltPetit.Model.certTipSlot, ← hCurClM]; rfl
  have hCurHeightM : curHeight.val = MoltPetit.Model.certTipHeight certOps
      { cert := curCert, suffix := toModelSignedChain curSfx } := by
    rw [hCurHeightV, MoltPetit.Model.certTipHeight, ← hCurClM]; rfl
  have hBetter := chain_better_iff curHeight curSlot candHeight candSlot
  rw [hCurHeightM, hCurSlotM, hCandHeightM, hCandSlotM] at hBetter
  rw [molt_petit.select_certified_chain, molt_petit.should_select_certified]
  simp only [bind_tc_ok, hValCert]
  rw [MoltPetit.Model.selectCertifiedChain]
  cases hv : MoltPetit.Model.validateCertifiedChain n.val sigOps registry certOps
      { cert := candCert, suffix := toModelSignedChain candSfx } with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    exact ⟨curCert, curSfx, rfl, rfl⟩
  | true =>
    simp only [ite_true, bind_tc_ok, hCandCl, hCandSlot, Bool.true_and]
    by_cases hnow : candSlot ≤ now
    · have hnow_m : MoltPetit.Model.certTipSlot certOps
          { cert := candCert, suffix := toModelSignedChain candSfx } ≤ now.val := by
        rw [← hCandSlotM]; scalar_tac
      simp only [hnow, ite_true, bind_tc_ok, hCandHeight, hCurCl, hCurHeight, hCurSlot, hBetter,
        hnow_m, decide_true, Bool.true_and]
      by_cases hb : MoltPetit.Model.certTipHeight certOps
            { cert := candCert, suffix := toModelSignedChain candSfx } >
          MoltPetit.Model.certTipHeight certOps
            { cert := curCert, suffix := toModelSignedChain curSfx } ∨
          (MoltPetit.Model.certTipHeight certOps
            { cert := candCert, suffix := toModelSignedChain candSfx } =
          MoltPetit.Model.certTipHeight certOps
            { cert := curCert, suffix := toModelSignedChain curSfx } ∧
          MoltPetit.Model.certTipSlot certOps
            { cert := candCert, suffix := toModelSignedChain candSfx } >
          MoltPetit.Model.certTipSlot certOps
            { cert := curCert, suffix := toModelSignedChain curSfx })
      · simp only [hb, decide_true, ite_true]
        exact ⟨candCert, candSfx, rfl, rfl⟩
      · simp only [hb, decide_false, ite_false, Bool.false_eq_true]
        exact ⟨curCert, curSfx, rfl, rfl⟩
    · have hnow_m : ¬ (MoltPetit.Model.certTipSlot certOps
          { cert := candCert, suffix := toModelSignedChain candSfx } ≤ now.val) := by
        rw [← hCandSlotM]; scalar_tac
      simp only [hnow, ite_false, hnow_m, decide_false, Bool.false_and, Bool.false_eq_true]
      exact ⟨curCert, curSfx, rfl, rfl⟩

/-- When `cur = CertifiedChain.Invalid`, `select_certified_chain` switches to a
    valid `CC` candidate whose tip slot is `≤ now`. -/
theorem select_certified_chain_invalid_cur
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {n now : U64} {candCert : molt_petit.Hash} {candSfx : molt_petit.SignedChain}
    (cl : molt_petit.CertClaim) (hCl : I.cert_claim crypto candCert = ok cl)
    (candSlot : U64) (hSlot : molt_petit.signed_tip_slot_from cl.tip_slot candSfx = ok candSlot)
    (hVal : molt_petit.validate_certified_chain I n crypto (.CC candCert candSfx) = ok true)
    (hNow : candSlot ≤ now) :
    molt_petit.select_certified_chain I n now crypto .Invalid (.CC candCert candSfx) =
      ok (.CC candCert candSfx) := by
  rw [molt_petit.select_certified_chain, molt_petit.should_select_certified]
  obtain ⟨candH, hCandH, _⟩ := signed_tip_height_from_total candSfx cl.tip_height
  have hnow' : candSlot.val ≤ now.val := by scalar_tac
  simp [bind_tc_ok, hVal, hCl, hSlot, hnow', hCandH]

/-- Soundness of `select_certified_chain`: the result is either `cur` or a
    `cand` passing `validate_certified_chain`. -/
theorem select_certified_chain_sound
    {C : Type} {I : molt_petit.Crypto C} {crypto : C} {n now : U64}
    {cur cand res : molt_petit.CertifiedChain}
    (h : molt_petit.select_certified_chain I n now crypto cur cand = ok res) :
    res = cur ∨ (res = cand ∧ molt_petit.validate_certified_chain I n crypto cand = ok true) := by
  rw [molt_petit.select_certified_chain] at h
  obtain ⟨b, hb, h⟩ := molt_petit.bind_inv h
  cases b with
  | false => simp at h; left; exact h.symm
  | true =>
    simp at h
    right
    refine ⟨h.symm, ?_⟩
    unfold molt_petit.should_select_certified at hb
    obtain ⟨v, hv, hb⟩ := molt_petit.bind_inv hb
    cases v with
    | false => simp at hb
    | true => exact hv

/-! ## Target A2: `select_chain_equiv`, `select_chain_list_equiv`, `select_signed_chain_equiv` -/

theorem validChain_linksOk {n : Nat} :
    ∀ {c : MoltPetit.Model.Chain},
      MoltPetit.Model.validChain n c = true → MoltPetit.Model.linksOk c = true
  | [], _ => rfl
  | _ :: _, h => by
    rw [MoltPetit.Model.validChain] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2

theorem should_select_chain_iff
    {n delta now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {g : molt_petit.Block} {cur cand : molt_petit.Chain}
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B ∈ toModelChain cand,
      B = toModelBlock g ∨ (Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B))
    (hCurLen : (toModelChain cur).length ≤ U64.max)
    (hCandOv : ChainNoOverflow n (toModelChain cand)) :
    ∃ b : Bool,
      molt_petit.should_select_chain n delta now mode g cur cand = ok b ∧
      (b = true ↔ MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock g) Adm
        (toModelChain cur) (toModelChain cand)) := by
  obtain ⟨candTip, hCandTip, hCandTipV⟩ := tip_slot_from_zero cand
  obtain ⟨curTip, hCurTip, hCurTipV⟩ := tip_slot_from_zero cur
  obtain ⟨candLen, hCandLen, hCandLenV⟩ := chain_len_eq cand hCandOv.1
  obtain ⟨curLen, hCurLen', hCurLenV⟩ := chain_len_eq cur hCurLen
  have hValid := valid_chain_iff hn hnMax hCandOv
  rw [molt_petit.should_select_chain]
  simp only [bind_tc_ok, hCandTip, hCurTip, hCandLen, hCurLen']
  by_cases hnow : candTip ≤ now
  · have hnow_m : MoltPetit.Model.tipSlotD (toModelChain cand) ≤ now.val := by
      rw [← hCandTipV]; scalar_tac
    simp only [hnow, ite_true, bind_tc_ok, hValid]
    cases hval : MoltPetit.Model.validChain n.val (toModelChain cand) with
    | false =>
      refine ⟨false, rfl, ?_⟩
      simp only [MoltPetit.Model.selCond, hval]
      constructor
      · intro h; cases h
      · intro ⟨h1, _⟩; cases h1
    | true =>
      have hlinks : MoltPetit.Model.linksOk (toModelChain cand) = true := validChain_linksOk hval
      have hMode := mode_chain_ok_iff n hn mode rosterGen hEra cand hlinks
      have hHead := head_eq_iff cand g
      have hRecent := recent_ok_iff now delta candTip
      have hStartup := startup_ok_iff n delta now candTip
      have hBetter := chain_better_iff curLen curTip candLen candTip
      simp only [ite_true, bind_tc_ok, hMode]
      cases hmode : (toModelMode n.val rosterGen mode).chainCheck (toModelChain cand) with
      | false =>
        refine ⟨false, rfl, ?_⟩
        simp only [MoltPetit.Model.selCond, hmode]
        constructor
        · intro h; cases h
        · intro ⟨_, h2, _⟩; cases h2
      | true =>
        simp only [ite_true, bind_tc_ok, hHead]
        cases hhead : decide ((toModelChain cand).head? = some (toModelBlock g)) with
        | false =>
          refine ⟨false, rfl, ?_⟩
          simp only [MoltPetit.Model.selCond]
          constructor
          · intro h; cases h
          · intro ⟨_, _, h3, _⟩; simp [h3] at hhead
        | true =>
          simp only [ite_true, bind_tc_ok, hRecent]
          cases hrec : decide (now.val ≤ candTip.val + delta.val) with
          | false =>
            refine ⟨false, rfl, ?_⟩
            simp only [MoltPetit.Model.selCond, ← hCandTipV]
            constructor
            · intro h; cases h
            · intro ⟨_, _, _, _, _, h5, _⟩; simp [h5] at hrec
          | true =>
            simp only [ite_true, bind_tc_ok, hStartup]
            cases hst : decide (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ candTip.val) with
            | false =>
              refine ⟨false, rfl, ?_⟩
              simp only [MoltPetit.Model.selCond, ← hCandTipV]
              constructor
              · intro h; cases h
              · intro ⟨_, _, _, _, _, _, h6, _⟩
                simp only [decide_eq_false_iff_not] at hst
                exact absurd h6 hst
            | true =>
              simp only [ite_true, hBetter]
              refine ⟨_, rfl, ?_⟩
              simp only [MoltPetit.Model.selCond, decide_eq_true_eq]
              have hhead' : (toModelChain cand).head? = some (toModelBlock g) := of_decide_eq_true hhead
              have hrec' : now.val ≤ MoltPetit.Model.tipSlotD (toModelChain cand) + delta.val := by
                rw [← hCandTipV]; exact of_decide_eq_true hrec
              have hst' : 3 ≤ delta.val + 1 → n.val ≤ now.val →
                  n.val - 1 ≤ MoltPetit.Model.tipSlotD (toModelChain cand) := by
                rw [← hCandTipV]; exact of_decide_eq_true hst
              rw [hCandTipV, hCurTipV, hCandLenV, hCurLenV]
              constructor
              · intro h
                exact ⟨hval, hmode, hhead', hAdm, hnow_m, hrec', hst', h⟩
              · intro ⟨_, _, _, _, _, _, _, h7⟩
                exact h7
  · refine ⟨false, by simp [hnow], ?_⟩
    simp only [MoltPetit.Model.selCond]
    constructor
    · intro h; cases h
    · intro ⟨_, _, _, _, h4, _⟩; exact absurd (by rw [← hCandTipV] at h4; scalar_tac) hnow

/-- Exact equality between `molt_petit.select_chain` and `MoltPetit.Model.sel`
    across all four `SelectMode` variants (`Plain`, `KeyMono`, `Sched`, `Lock`).
    Assumes `1 ≤ n`, `2n + 2 ≤ U64.max`, `0 < era` for `Sched`, candidate
    admissibility (`Adm ∧ blockFilter`), and `U64` non-overflow bounds. -/
theorem select_chain_equiv
    {n delta now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {g : molt_petit.Block} {cur cand : molt_petit.Chain}
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B ∈ toModelChain cand,
      B = toModelBlock g ∨ (Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B))
    (hCurLen : (toModelChain cur).length ≤ U64.max)
    (hCandOv : ChainNoOverflow n (toModelChain cand)) :
    ∃ res : molt_petit.Chain,
      molt_petit.select_chain n delta now mode g cur cand = ok res ∧
      toModelChain res =
        MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) Adm
          (toModelChain cur) (toModelChain cand) := by
  obtain ⟨b, hb, hbiff⟩ := should_select_chain_iff hn hnMax hEra hAdm hCurLen hCandOv
  rw [MoltPetit.Model.sel]
  cases b with
  | true =>
    have hc : MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock g) Adm
        (toModelChain cur) (toModelChain cand) := hbiff.mp rfl
    refine ⟨cand, ?_, by rw [if_pos hc]⟩
    rw [molt_petit.select_chain, hb, bind_tc_ok]
    rfl
  | false =>
    have hc : ¬ MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock g) Adm
        (toModelChain cur) (toModelChain cand) := fun h => by
      have := hbiff.mpr h; cases this
    refine ⟨cur, ?_, by rw [if_neg hc]⟩
    rw [molt_petit.select_chain, hb, bind_tc_ok]
    rfl

/-- Batch fold equivalence: `molt_petit.select_chain_list` computes the exact
    `List.foldl` of `MoltPetit.Model.sel` over the projected `ChainList`. -/
theorem select_chain_list_equiv
    {n delta now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {g : molt_petit.Block} {Adm : MoltPetit.Model.Block → Prop} :
    ∀ (cands : molt_petit.ChainList) (cur : molt_petit.Chain),
      (∀ c ∈ toChainList cands, ChainNoOverflow n (toModelChain c)) →
      (∀ c ∈ toChainList cands, ∀ B ∈ toModelChain c,
        B = toModelBlock g ∨ (Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B)) →
      (toModelChain cur).length ≤ U64.max →
      ∃ res : molt_petit.Chain,
        molt_petit.select_chain_list n delta now mode g cur cands = ok res ∧
        toModelChain res =
          ((toChainList cands).map toModelChain).foldl
            (MoltPetit.Model.sel n.val delta.val now.val
              (toModelMode n.val rosterGen mode) (toModelBlock g) Adm)
            (toModelChain cur)
  | .CNil, cur, _, _, _ =>
    ⟨cur, by rw [molt_petit.select_chain_list], rfl⟩
  | .CCons cand rest, cur, hOv, hAdm, hCurLen => by
    have hCandOv : ChainNoOverflow n (toModelChain cand) := hOv cand (by simp [toChainList])
    have hCandAdm : ∀ B ∈ toModelChain cand,
        B = toModelBlock g ∨ (Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) :=
      hAdm cand (by simp [toChainList])
    obtain ⟨next, hnext, hnextM⟩ := select_chain_equiv hn hnMax hEra hCandAdm hCurLen hCandOv
    have hNextLen : (toModelChain next).length ≤ U64.max := by
      rw [hnextM, MoltPetit.Model.sel]
      split_ifs
      · exact hCandOv.1
      · exact hCurLen
    obtain ⟨res, hres, hresM⟩ := select_chain_list_equiv hn hnMax hEra rest next
      (fun c hc => hOv c (by simp [toChainList, hc]))
      (fun c hc => hAdm c (by simp [toChainList, hc]))
      hNextLen
    refine ⟨res, ?_, ?_⟩
    · rw [molt_petit.select_chain_list, hnext, bind_tc_ok]
      exact hres
    · rw [hresM, toChainList, List.map_cons, List.foldl_cons, hnextM]

/-- Soundness of `select_signed_chain`: either keeps `cur` or switches to
    `strip_sigs cand` passing `sigs_ok` and `should_select_chain`. -/
theorem select_signed_chain_sound
    {C : Type} {I : molt_petit.Crypto C} {n delta now : U64}
    {mode : molt_petit.SelectMode} {g : molt_petit.Block} {crypto : C}
    {cur res : molt_petit.Chain} {cand : molt_petit.SignedChain}
    (h : molt_petit.select_signed_chain I n delta now mode g crypto cur cand = ok res) :
    res = cur ∨
      (∃ stripped, molt_petit.strip_sigs cand = ok stripped ∧
        res = stripped ∧
        molt_petit.sigs_ok I n crypto cand = ok true ∧
        molt_petit.should_select_chain n delta now mode g cur stripped = ok true) := by
  rw [molt_petit.select_signed_chain] at h
  obtain ⟨stripped, hstrip, h⟩ := molt_petit.bind_inv h
  obtain ⟨bsig, hbsig, h⟩ := molt_petit.bind_inv h
  cases bsig with
  | false => simp at h; left; exact h.symm
  | true =>
    obtain ⟨bsel, hbsel, h⟩ := molt_petit.bind_inv h
    cases bsel with
    | false => simp at h; left; exact h.symm
    | true =>
      simp at h
      right
      exact ⟨stripped, hstrip, h.symm, hbsig, hbsel⟩

/-- Equivalence on correctly signed candidates (`hSigsOk : sigsOk = true`),
    instantiating `Adm := RustSigned I crypto n`; `select_signed_chain_sound`
    covers every candidate unconditionally (including candidates rejected by
    `sigs_ok`). -/
theorem select_signed_chain_equiv
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
                            (toModelBlock b) s))
    {n delta now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {g : molt_petit.Block} {cur : molt_petit.Chain} {cand : molt_petit.SignedChain}
    (hSigsOk : MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true)
    (hFilter : ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B)
    (hCurLen : (toModelChain cur).length ≤ U64.max)
    (hCandOv : ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand))) :
    ∃ res : molt_petit.Chain,
      molt_petit.select_signed_chain I n delta now mode g crypto cur cand = ok res ∧
      toModelChain res =
        MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I crypto n)
          (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
  obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq cand
  have hSigs := sigs_ok_iff I crypto sigOps registry hSig hn cand
  rw [hSigsOk] at hSigs
  have hCandOv' : ChainNoOverflow n (toModelChain stripped) := by
    rw [hstripM]; exact hCandOv
  have hRustSigned : ∀ B ∈ toModelChain stripped, RustSigned I crypto n B :=
    fun B hB => sigs_ok_signed cand hSigs hstrip B hB
  have hAdm : ∀ B ∈ toModelChain stripped,
      B = toModelBlock g ∨ (RustSigned I crypto n B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
    intro B hB
    rw [hstripM] at hB
    rcases hFilter B hB with rfl | hf
    · left; rfl
    · right; exact ⟨hRustSigned B (by rw [hstripM]; exact hB), hf⟩
  obtain ⟨b, hb, hbiff⟩ := should_select_chain_iff hn hnMax hEra hAdm hCurLen hCandOv'
  rw [molt_petit.select_signed_chain]
  simp only [bind_tc_ok, hstrip, hSigs, ite_true]
  rw [hb]
  simp only [bind_tc_ok]
  rw [MoltPetit.Model.sel]
  cases b with
  | true =>
    have hc : MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I crypto n)
        (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      rw [← hstripM]; exact hbiff.mp rfl
    exact ⟨stripped, rfl, by simp [hc, hstripM]⟩
  | false =>
    have hc : ¬ MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I crypto n)
        (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := fun h => by
      rw [← hstripM] at h
      have := hbiff.mpr h; cases this
    exact ⟨cur, rfl, by rw [if_neg hc]⟩

/-! ## Target A3: `select_deployed_sound` -/

theorem tip_slot_from_eq_signed_tip_slot_from (cur : U64) :
    ∀ (sc : molt_petit.SignedChain) (c : molt_petit.Chain),
      molt_petit.strip_sigs sc = ok c →
      molt_petit.tip_slot_from cur c = molt_petit.signed_tip_slot_from cur sc
  | .SNil, .Nil, _ => by
    rw [molt_petit.tip_slot_from, molt_petit.signed_tip_slot_from]
  | .SNil, .Cons _ _, h => by
    rw [molt_petit.strip_sigs] at h; cases h
  | .SCons b _ tl, c, h => by
    rw [molt_petit.strip_sigs] at h
    obtain ⟨c', hc', hcc'⟩ := molt_petit.bind_inv h
    injection hcc' with hcc'
    subst hcc'
    rw [molt_petit.tip_slot_from, molt_petit.signed_tip_slot_from]
    exact tip_slot_from_eq_signed_tip_slot_from b.slot tl c' hc'

theorem validate_deployed_mode_to_base
    {C : Type} {I : molt_petit.CryptoD C} {n now delta lead : U64}
    {mode : molt_petit.SelectMode} {crypto : C}
    {cert : molt_petit.Hash} {sfx : molt_petit.SignedChain}
    (h : molt_petit.validate_deployed_mode I n now delta lead mode crypto cert sfx = ok true) :
    molt_petit.validate_deployed I n now delta lead crypto cert sfx = ok true := by
  cases mode with
  | Plain => simpa [molt_petit.validate_deployed_mode] using h
  | KeyMono =>
    rw [molt_petit.validate_deployed_mode, molt_petit.validate_deployed_k] at h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨b, hb, h⟩ := molt_petit.bind_inv h
    cases b with
    | false => simp at h
    | true => exact hb
  | Sched era =>
    rw [molt_petit.validate_deployed_mode, molt_petit.validate_deployed_sched] at h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨b, hb, h⟩ := molt_petit.bind_inv h
    cases b with
    | false => simp at h
    | true => exact hb
  | Lock =>
    rw [molt_petit.validate_deployed_mode, molt_petit.validate_deployed_lock] at h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨_, _, h⟩ := molt_petit.bind_inv h
    obtain ⟨b, hb, h⟩ := molt_petit.bind_inv h
    cases b with
    | false => simp at h
    | true => exact hb

/-- Soundness of `select_deployed`: either keeps `cur` or switches to a `CC`
    candidate passing `validate_deployed_mode`, the startup guard, `tipS ≤ now`,
    and `now ≤ tipS + delta`. -/
theorem select_deployed_sound
    {C : Type} {I : molt_petit.CryptoD C} {n delta now : U64} {mode : molt_petit.SelectMode}
    {crypto : C} {cur cand res : molt_petit.CertifiedChain}
    (h : molt_petit.select_deployed I n delta now mode crypto cur cand = ok res) :
    res = cur ∨
      (res = cand ∧ ∃ cert sfx st tipH tipS,
        cand = .CC cert sfx ∧
        molt_petit.validate_deployed_mode I n now delta 0#u64 mode crypto cert sfx = ok true ∧
        I.cert_state crypto cert = ok st ∧
        molt_petit.signed_tip_height_from st.tip_height sfx = ok tipH ∧
        molt_petit.signed_tip_slot_from st.tip_slot sfx = ok tipS ∧
        (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ tipS.val) ∧
        tipS.val ≤ now.val ∧ now.val ≤ tipS.val + delta.val) := by
  rw [molt_petit.select_deployed] at h
  obtain ⟨b, hb, h⟩ := molt_petit.bind_inv h
  cases b with
  | false => simp at h; left; exact h.symm
  | true =>
    simp at h
    right
    refine ⟨h.symm, ?_⟩
    unfold molt_petit.should_select_deployed at hb
    cases cand with
    | Invalid => simp at hb
    | CC cert sfx =>
      obtain ⟨v, hv, hb⟩ := molt_petit.bind_inv hb
      cases v with
      | false => simp at hb
      | true =>
        obtain ⟨st, hst, hb⟩ := molt_petit.bind_inv hb
        obtain ⟨tipS, htipS, hb⟩ := molt_petit.bind_inv hb
        obtain ⟨tipH, htipH, hb⟩ := molt_petit.bind_inv hb
        obtain ⟨b1, hb1, hb⟩ := molt_petit.bind_inv hb
        cases b1 with
        | false => simp at hb
        | true =>
          have hst_ok : (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ tipS.val) := by
            rw [startup_ok_iff] at hb1
            injection hb1 with hb1
            exact of_decide_eq_true hb1
          have hbase := validate_deployed_mode_to_base hv
          obtain ⟨st', cl, stripped, tip', _, _, _, hst', hcl, hstrip, _, htip', _, _, _, _, _, hrec_ok, hfut_ok⟩ :=
            validate_deployed_sound hbase
          rw [hst] at hst'; injection hst' with hst'; subst st'
          have hcl_slot : cl.tip_slot = st.tip_slot := by
            rw [molt_petit.claim_of_state] at hcl
            obtain ⟨_, _, hcl⟩ := molt_petit.bind_inv hcl
            obtain ⟨_, _, hcl⟩ := molt_petit.bind_inv hcl
            injection hcl with hcl
            rw [← hcl]
          have htip_eq : tip' = tipS := by
            rw [← hcl_slot] at htipS
            rw [← tip_slot_from_eq_signed_tip_slot_from cl.tip_slot sfx stripped hstrip] at htipS
            rw [htip'] at htipS
            exact ok.inj htipS
          subst tip'
          have hrec := recent_ok_sound hrec_ok
          have hfut := future_ok_sound hfut_ok
          have h0 : (0#u64 : U64).val = 0 := rfl
          rw [h0, Nat.add_zero] at hfut
          exact ⟨cert, sfx, st, tipH, tipS, rfl, hv, hst, htipH, htipS, hst_ok, hfut, hrec⟩

end Rust
