import MoltPetit.TS.Bridge
import MoltPetit.TS.TimedResults

/-!
# MoltPetit — soundness bridge for the TS certificate-state decoder

Draft PR 2 bridge (`#40`) targeting the predicted Thales Lean emission for the
PR 1 additions in `moltPetit.ts` (`Tail`, `CertState`, `suffixLo`,
`tailOfBuffer`, `claimOfState`, `validateDeployedState`).

Main results:

* `ts_claim_of_state_sound` — for a TS `CertState` with nonnegative tip fields, `claimOfState`
  returns the `toTSClaim` image of a model `CertClaim` whose `claimView` equals
  `tsStateView n st` (with unbounded `Int`, no `2^64` overflow bound is needed).
* `ts_validateSuffix_sound_view` — `claimView`-transported suffix validation soundness:
  a suffix passing `validateSuffix` against a claim `cl` that shares `claimView` with
  `cl₀` satisfies linking and `windowCount` density against `cl₀`.
* `ts_validate_deployed_state_eq` — `validateDeployedState` equals
  `validateDeployed` with `certOps.claim` replaced by `fun c => claimOfState n (stateOf c)`.
* `ts_deployed_state_agreement_hUnf` — universal-`hUnf` deployed light-client safety for
  `validateDeployedState`, taking the `claimView` split (`claimOfState = toTSClaim mcl` with
  `claimView mcl = claimView cl₀`) because `claimOfState` zeroes non-slot tail fields whereas
  `GroundedCert`/`GroundedHistory` keep folded prefix blocks.
-/

namespace MoltPetit.Model

/-! ## Tail-buffer decoding (`tsTailSlots` & `tsStateView` live in `Spec/Model.lean`) -/

/-- Model-level decoding of a TS tail buffer matching `MoltPetit.tailOfBuffer`:
one dummy block (zeroed fields except `slot := s.toNat`) per present entry at or
above `lo`. -/
def tsTailToModelChain : MoltPetit.Tail → Int → Chain
  | .tnil, _ => []
  | .tcons f s tl, lo =>
      let rest := tsTailToModelChain tl lo
      if f = 1 ∧ lo ≤ s then
        { slot := s.toNat, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 } :: rest
      else rest

/-! ## `claimOfState` soundness -/

/-- `MoltPetit.suffixLo` on `n : Nat` is always nonnegative (`Int`). -/
-- CONFIDENCE: high — single `if/else` over linear `Int` arithmetic (`0 ≤ ↑n`).
theorem ts_suffixLo_nonneg (n : Nat) (tipSlot : Int) :
    0 ≤ MoltPetit.suffixLo (n : Int) tipSlot := by
  unfold MoltPetit.suffixLo
  split_ifs <;> omega

/-- `MoltPetit.suffixLo` on `n : Nat` and nonnegative `tipSlot : Int` equals
the truncated `Nat` subtraction `(tipSlot.toNat + 2 - n : Nat) : Int`. -/
-- CONFIDENCE: high — `suffixLo` has a single `if/else` over linear `Int` arithmetic;
-- `Int.toNat_of_nonneg` + `omega` discharges both branches with no `2^64` bound.
theorem ts_suffixLo_eq (n : Nat) {tipSlot : Int} (hslot : 0 ≤ tipSlot) :
    MoltPetit.suffixLo (n : Int) tipSlot = ((tipSlot.toNat + 2 - n : Nat) : Int) := by
  unfold MoltPetit.suffixLo
  have htp : (tipSlot.toNat : Int) = tipSlot := Int.toNat_of_nonneg hslot
  split_ifs <;> omega

/-- Under `0 ≤ lo`, `toTSChain` sends `tsTailToModelChain t lo` to
`MoltPetit.tailOfBuffer t lo` (negative slots fail `lo ≤ s` and are dropped). -/
-- CONFIDENCE: medium — depends on exact `MoltPetit.tailOfBuffer` match/binder
-- reduction (`if (f == 1 && lo <= s) then ... (.cons s 0 .none z z 0 rest)`) and
-- `simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]`.
theorem toTSChain_tsTailToModelChain (t : MoltPetit.Tail) {lo : Int}
    (hlo : 0 ≤ lo) :
    toTSChain (tsTailToModelChain t lo) = MoltPetit.tailOfBuffer t lo := by
  induction t with
  | tnil =>
    simp only [tsTailToModelChain, toTSChain, MoltPetit.tailOfBuffer]
  | tcons f s tl ih =>
    dsimp only [tsTailToModelChain, MoltPetit.tailOfBuffer]
    by_cases h1 : f = 1 ∧ lo ≤ s
    · have hs0 : 0 ≤ s := le_trans hlo h1.2
      rw [if_pos h1]
      split_ifs with h2
      · simp only [toTSChain, ih, Option.map_none, Nat.cast_zero, Int.toNat_of_nonneg hs0]
      · exfalso
        apply h2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact h1
    · rw [if_neg h1]
      split_ifs with h2
      · exfalso
        apply h1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        exact h2
      · exact ih

/-- Mapping `.slot` over `tsTailToModelChain t (lo : Int)` equals filtering
`tsTailSlots t` by `lo ≤ s`, mirroring Rust `tail_of_buffer_corr`. -/
-- CONFIDENCE: high — purely model-side list induction using `Int.toNat_of_nonneg`,
-- `List.filter_cons`, and `split` (same pattern as `windowCount_cons` in `Bridge.lean`).
theorem tsTailToModelChain_map_slot (t : MoltPetit.Tail) (lo : Nat) :
    (tsTailToModelChain t (lo : Int)).map (·.slot) =
      (tsTailSlots t).filter (fun s => decide (lo ≤ s)) := by
  induction t with
  | tnil =>
    simp only [tsTailToModelChain, tsTailSlots, List.map_nil, List.filter_nil]
  | tcons f s tl ih =>
    dsimp only [tsTailToModelChain, tsTailSlots]
    by_cases hfs : f = 1 ∧ 0 ≤ s
    · have hs0 : 0 ≤ s := hfs.2
      by_cases hlo : lo ≤ s.toNat
      · have hloI : (lo : Int) ≤ s := by
          have := Int.toNat_of_nonneg hs0
          omega
        rw [if_pos (And.intro hfs.1 hloI), if_pos hfs, List.map_cons, List.filter_cons]
        split
        · exact congrArg (s.toNat :: ·) ih
        · rename_i hdec
          exact False.elim (hdec (decide_eq_true hlo))
      · have hloI : ¬ ((lo : Int) ≤ s) := by
          have := Int.toNat_of_nonneg hs0
          omega
        rw [if_neg (fun h => hloI h.2), if_pos hfs, List.filter_cons]
        split
        · rename_i hdec
          exact False.elim (hlo (of_decide_eq_true hdec))
        · exact ih
    · have hnot : ¬ (f = 1 ∧ (lo : Int) ≤ s) := by
        intro h
        apply hfs
        exact ⟨h.1, by omega⟩
      rw [if_neg hnot, if_neg hfs]
      exact ih

/--
**TS `claimOfState` soundness.** If a TS certificate state `st` has nonnegative
tip fields, then `MoltPetit.claimOfState n st` is the `toTSClaim` image of a
model `CertClaim` whose `claimView` equals `tsStateView n st` (with no `2^64`
upper bound and no hypothesis on `st.tail`).
-/
-- CONFIDENCE: high — direct composition of `Int.toNat_of_nonneg`,
-- `ts_suffixLo_nonneg`, `ts_suffixLo_eq`, `toTSChain_tsTailToModelChain`,
-- and `tsTailToModelChain_map_slot`.
theorem ts_claim_of_state_sound {n : Nat} {st : MoltPetit.CertState}
    (hid : 0 ≤ st.tipId) (hslot : 0 ≤ st.tipSlot) (hheight : 0 ≤ st.tipHeight) :
    ∃ mcl : CertClaim,
      MoltPetit.claimOfState (n : Int) st = toTSClaim mcl ∧
      claimView mcl = tsStateView n st := by
  refine ⟨{
    tipId := st.tipId.toNat
    tipSlot := st.tipSlot.toNat
    tipHeight := st.tipHeight.toNat
    tail := tsTailToModelChain st.tail (MoltPetit.suffixLo (n : Int) st.tipSlot)
  }, ?_, ?_⟩
  · unfold MoltPetit.claimOfState toTSClaim
    dsimp only
    rw [Int.toNat_of_nonneg hid, Int.toNat_of_nonneg hslot, Int.toNat_of_nonneg hheight,
      toTSChain_tsTailToModelChain st.tail (ts_suffixLo_nonneg n st.tipSlot)]
  · unfold claimView tsStateView
    dsimp only
    rw [ts_suffixLo_eq n hslot,
      tsTailToModelChain_map_slot st.tail (st.tipSlot.toNat + 2 - n)]

/-! ## View transport & validator reduction -/

private theorem windowCount_eq_of_map_slot (u len : Nat) :
    ∀ {c₁ c₂ : Chain}, c₁.map (·.slot) = c₂.map (·.slot) →
      windowCount c₁ u len = windowCount c₂ u len
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: xs, b :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hbin : blockInWindow u len a = blockInWindow u len b := by
      simp [blockInWindow, h.1]
    rw [windowCount_cons, windowCount_cons, hbin, windowCount_eq_of_map_slot u len h.2]

private theorem getD_getLast_cons {g tip : Block} {rest : Chain}
    (f : Block → Nat) (hTip : (g :: rest).getLast? = some tip) :
    ((rest.getLast?.map f).getD (f g)) = f tip := by
  cases rest with
  | nil =>
    simp at hTip
    simp [hTip]
  | cons b2 rest2 =>
    rw [List.getLast?_cons_cons] at hTip
    simp [hTip]

/--
**View transport for TS suffix validation** (counterpart to Rust's
`validate_suffix_sound_view`). If `MoltPetit.validateSuffix` accepts
`s₁ :: srest` against `toTSClaim cl`, and `claimView cl₀ = claimView cl`, then
the boundary link, internal suffix links, and `windowCount` density hold against
`cl₀` (whose tail may retain full block fields while `cl.tail` only keeps slots).
-/
-- CONFIDENCE: high — direct projection of `claimView` fields plus `windowCount_eq_of_map_slot`
-- and `ts_validateSuffix_sound`, mirroring `Rust/Deployed.lean:validate_suffix_sound_view`.
theorem ts_validateSuffix_sound_view {n : Nat} {cl cl₀ : CertClaim}
    {s₁ : Block} {srest : Chain} {sTip : Block}
    (hTip : (s₁ :: srest).getLast? = some sTip)
    (h : MoltPetit.validateSuffix n (toTSClaim cl) (toTSChain (s₁ :: srest)) = true)
    (hcv : claimView cl₀ = claimView cl) :
    (s₁.height = cl₀.tipHeight + 1 ∧ cl₀.tipSlot < s₁.slot ∧ s₁.prev = some cl₀.tipId) ∧
    linksOk (s₁ :: srest) = true ∧
    (∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl₀.tail ++ s₁ :: srest) u n) := by
  have h_tipId : cl₀.tipId = cl.tipId := congrArg (fun v => v.1) hcv
  have h_tipSlot : cl₀.tipSlot = cl.tipSlot := congrArg (fun v => v.2.1) hcv
  have h_tipHeight : cl₀.tipHeight = cl.tipHeight := congrArg (fun v => v.2.2.1) hcv
  have h_tail : cl₀.tail.map (·.slot) = cl.tail.map (·.slot) := congrArg (fun v => v.2.2.2) hcv
  obtain ⟨⟨hh, hs, hp⟩, hlinks, hdense⟩ := ts_validateSuffix_sound hTip h
  refine ⟨⟨?_, ?_, ?_⟩, hlinks, ?_⟩
  · rw [h_tipHeight]; exact hh
  · rw [h_tipSlot]; exact hs
  · rw [h_tipId]; exact hp
  · intro u hu1 hu2
    rw [h_tipSlot] at hu1
    have hq := hdense u hu1 hu2
    have heq : windowCount (cl₀.tail ++ s₁ :: srest) u n =
        windowCount (cl.tail ++ s₁ :: srest) u n := by
      apply windowCount_eq_of_map_slot
      simp only [List.map_append, h_tail]
    omega

/--
**Reduction of `validateDeployedState` to `validateDeployed`.**
Replacing `certOps.claim` with `fun c => MoltPetit.claimOfState n (stateOf c)`
makes `MoltPetit.validateDeployed` equal `MoltPetit.validateDeployedState`
for every `CertifiedChain`.
-/
-- CONFIDENCE: high — `validateDeployedState` in `moltPetit.ts` has the
-- exact same 7 conjuncts in the exact same order as `validateDeployed` expanded
-- with `validateCertifiedChain`; `simp only` closes `.invalid` and `dsimp only` closes `.cc`.
theorem ts_validate_deployed_state_eq (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (stateOf : MoltPetit.RawCertificate → MoltPetit.CertState)
    (cc : MoltPetit.CertifiedChain) :
    MoltPetit.validateDeployedState n now delta lead sigOps certOps stateOf cc =
      MoltPetit.validateDeployed n now delta lead sigOps
        { certOps with claim := fun c => MoltPetit.claimOfState n (stateOf c) } cc := by
  cases cc with
  | invalid =>
    simp only [MoltPetit.validateDeployedState, MoltPetit.validateDeployed]
  | cc cert suffix =>
    dsimp only [MoltPetit.validateDeployedState, MoltPetit.validateDeployed,
      MoltPetit.validateCertifiedChain]

private lemma ts_deployed_state_extract
    {n φ : Nat} {G : Block} {R : Nat} {sigOps : MoltPetit.SigOps}
    {Δ now lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    {certOps : MoltPetit.CertOps}
    {stateOf : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h : MoltPetit.RawCertificate} {sc : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    {cl₀ mcl : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcv : claimView mcl = claimView cl₀)
    (hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h)) :
    ∃ (sb : SignedBlock MoltPetit.RawSignature) (sbrest : SignedChain MoltPetit.RawSignature)
      (sTip : Block),
      sc = sb :: sbrest ∧
      (sb.block :: stripSigs sbrest).getLast? = some sTip ∧
      R ≤ sTip.slot + φ ∧
      (sb.block.height = cl₀.tipHeight + 1 ∧ cl₀.tipSlot < sb.block.slot ∧
        sb.block.prev = some cl₀.tipId) ∧
      linksOk (sb.block :: stripSigs sbrest) = true ∧
      (∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
        quorum n ≤ windowCount (cl₀.tail ++ sb.block :: stripSigs sbrest) u n) ∧
      (∀ B ∈ sb.block :: stripSigs sbrest, TSSigned n sigOps B ∧ TSFormed n sigOps G B) := by
  let decCertOps : MoltPetit.CertOps :=
    { certOps with claim := fun c => MoltPetit.claimOfState (n : Int) (stateOf c) }
  have hval_old : MoltPetit.validateDeployed n now Δ lead sigOps decCertOps
      (.cc h (toTSSigned sc)) = true :=
    (ts_validate_deployed_state_eq n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc))).symm.trans hval
  dsimp [MoltPetit.validateDeployed] at hval_old
  simp only [Bool.and_eq_true] at hval_old
  obtain ⟨⟨⟨⟨hvalCC, hlen⟩, hids⟩, hrec⟩, -⟩ := hval_old
  have hlen_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc) := of_decide_eq_true hlen
  rw [lengthOfSigned_toTSSigned] at hlen_int
  have hlen_sc : 0 < sc.length := by omega
  have hsc_ne : sc ≠ [] := fun h_nil => by subst h_nil; simp at hlen_sc
  obtain ⟨sb, sbrest, rfl⟩ := List.exists_cons_of_ne_nil hsc_ne
  let s₁ := sb.block
  let srest := stripSigs sbrest
  have ⟨sTip, hTipS⟩ : ∃ t, (s₁ :: srest).getLast? = some t := by
    cases h_t : (s₁ :: srest).getLast? with
    | some t => exact ⟨t, rfl⟩
    | none => simp at h_t
  obtain ⟨_, hsig, hsfx⟩ := ts_validateCertifiedChain_sound hvalCC
  have hsfx_cl : MoltPetit.validateSuffix n (toTSClaim mcl) (toTSChain (s₁ :: srest)) = true := by
    change MoltPetit.validateSuffix n (MoltPetit.claimOfState (n : Int) (stateOf h))
      (toTSChain (stripSigs (sb :: sbrest))) = true at hsfx
    rw [hcl] at hsfx
    exact hsfx
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound_view hTipS hsfx_cl hcv.symm
  obtain ⟨T, hT_id, -, -, hT_formed, hT_sig⟩ := hTipSig
  have hs1_prev : s₁.prev = some T.id := by rw [hLink.2.2, hT_id]
  have hlinks : TSChainLinks T.id (s₁ :: srest) :=
    ts_chainLinks_of_linksOk srest hs1_prev hLinks
  have hids_cert : MoltPetit.idsOk sigOps (certOps.tipSig h) (toTSSigned (sb :: sbrest)) = true := hids
  have hFormedS : ∀ B ∈ s₁ :: srest, TSFormed n sigOps G B :=
    ts_idsOk_formed T (certOps.tipSig h) (sb :: sbrest) hT_formed hT_sig hsig hids_cert hlinks
  have hSigned : ∀ B ∈ s₁ :: srest, TSSigned n sigOps B ∧ TSFormed n sigOps G B := by
    have hs := ts_sigsOk_signed hsig
    intro B hB
    exact ⟨hs B hB, hFormedS B hB⟩
  have hRecent : R ≤ sTip.slot + φ := by
    simp only [MoltPetit.recentOk] at hrec
    have hrec_le :
        now ≤ MoltPetit.tipSlotFrom (decCertOps.claim h).tipSlot
          (MoltPetit.stripSigs (toTSSigned (sb :: sbrest))) + Δ :=
      of_decide_eq_true hrec
    rw [show toTSSigned (sb :: sbrest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig
        (toTSSigned sbrest) from rfl] at hrec_le
    dsimp [MoltPetit.stripSigs, MoltPetit.tipSlotFrom] at hrec_le
    rw [ts_stripSigs, ts_tipSlotFrom, getD_getLast_cons Block.slot hTipS] at hrec_le
    omega
  exact ⟨sb, sbrest, sTip, rfl, hTipS, hRecent, hLink, hLinks, hDense, hSigned⟩

/--
**Per-certificate view-split safety core for `validateDeployedState`.**
Same agreement conclusion as `ts_deployed_state_agreement_hUnf`, without requiring a
universal `∀ hc, certOps.verify hc = true → ...` premise: takes only the view
match and `TSTipSigned` witness for the two validated certificates `h` and `h'`.
-/
theorem ts_deployed_state_agreement_of_cert
    {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl₀ cl₀' mcl mcl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl')
    (hcv : claimView mcl = claimView cl₀)
    (hcv' : claimView mcl' = claimView cl₀')
    (hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h))
    (hTipSig' : TSTipSigned n sigOps G cl₀' (certOps'.tipSig h'))
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  have hClk_max : ((max R R' : Nat) : Int) + Δ ≤ now + φ := by rw [Nat.cast_max]; exact hClk
  have hClk'_max : ((max R R' : Nat) : Int) + Δ ≤ now' + φ := by rw [Nat.cast_max]; exact hClk'
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, hRecent, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_state_extract hClk_max hval hcl hcv hTipSig
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', hRecent', hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_state_extract hClk'_max hval' hcl' hcv' hTipSig'
  have hAvail_max : ∀ B ∈ c ++ sb.block :: stripSigs sbrest,
      AvailableAt log G B (max R R') :=
    fun B hB => availableAt_mono (le_max_left R R') (hAvail B hB)
  have hAvail'_max : ∀ B ∈ c' ++ sb'.block :: stripSigs sbrest',
      AvailableAt log G B (max R R') :=
    fun B hB => availableAt_mono (le_max_right R R') (hAvail' B hB)
  exact exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail_max hAvail'_max hDeep hDeep'

/-- **Cross-time finality core (by tip height) for `validateDeployedState`.** -/
theorem ts_deployed_state_finality_of_cert
    {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl₀ cl₀' mcl mcl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl')
    (hcv : claimView mcl = claimView cl₀)
    (hcv' : claimView mcl' = claimView cl₀')
    (hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h))
    (hTipSig' : TSTipSigned n sigOps G cl₀' (certOps'.tipSig h'))
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    (hHeightLe : tipHeightD (c ++ stripSigs sc) ≤ tipHeightD (c' ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n ≤ tipHeightD (c ++ stripSigs sc)) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, hRecent, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_state_extract hClk hval hcl hcv hTipSig
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', hRecent', hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_state_extract hClk' hval' hcl' hcv' hTipSig'
  have hTipFull : (c ++ sb.block :: stripSigs sbrest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]; rfl
  have hTipFull' : (c' ++ sb'.block :: stripSigs sbrest').getLast? = some sTip' := by
    rw [List.getLast?_append, hTipS']; rfl
  have hTH : tipHeightD (c ++ sb.block :: stripSigs sbrest) = sTip.height := by
    simp [tipHeightD, hTipFull]
  have hTH' : tipHeightD (c' ++ sb'.block :: stripSigs sbrest') = sTip'.height := by
    simp [tipHeightD, hTipFull']
  rw [show stripSigs (sb :: sbrest) = sb.block :: stripSigs sbrest from rfl] at hHeightLe hDeep ⊢
  rw [show stripSigs (sb' :: sbrest') = sb'.block :: stripSigs sbrest' from rfl] at hHeightLe ⊢
  rw [hTH, hTH'] at hHeightLe
  rw [hTH] at hDeep
  exact exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time agreement core for `validateDeployedState`.** -/
theorem ts_deployed_state_cross_agreement_of_cert
    {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl₀ cl₀' mcl mcl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl')
    (hcv : claimView mcl = claimView cl₀)
    (hcv' : claimView mcl' = claimView cl₀')
    (hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h))
    (hTipSig' : TSTipSigned n sigOps G cl₀' (certOps'.tipSig h'))
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, hRecent, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_state_extract hClk hval hcl hcv hTipSig
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', hRecent', hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_state_extract hClk' hval' hcl' hcv' hTipSig'
  exact exposure_certified_cross_agreement_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time finality core for `validateDeployedState`.** -/
theorem ts_deployed_state_finality_slot_of_cert
    {σ δ_s ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hLag : HonestLagOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (R : Int) + Δ ≤ now + φ)
    (hClk' : (R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl₀ cl₀' mcl mcl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl')
    (hcv : claimView mcl = claimView cl₀)
    (hcv' : claimView mcl' = claimView cl₀')
    (hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h))
    (hTipSig' : TSTipSigned n sigOps G cl₀' (certOps'.tipSig h'))
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    (hTipLe : tipSlotD (c ++ stripSigs sc) ≤ tipSlotD (c' ++ stripSigs sc'))
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  obtain ⟨sb, sbrest, sTip, rfl, hTipS, hRecent, hLink, hLinks, hDense, hSigned⟩ :=
    ts_deployed_state_extract hClk hval hcl hcv hTipSig
  obtain ⟨sb', sbrest', sTip', rfl, hTipS', hRecent', hLink', hLinks', hDense', hSigned'⟩ :=
    ts_deployed_state_extract hClk' hval' hcl' hcv' hTipSig'
  have hTipFull : (c ++ sb.block :: stripSigs sbrest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]; rfl
  have hTipFull' : (c' ++ sb'.block :: stripSigs sbrest').getLast? = some sTip' := by
    rw [List.getLast?_append, hTipS']; rfl
  have hTS : tipSlotD (c ++ sb.block :: stripSigs sbrest) = sTip.slot := by
    simp [tipSlotD, hTipFull]
  have hTS' : tipSlotD (c' ++ sb'.block :: stripSigs sbrest') = sTip'.slot := by
    simp [tipSlotD, hTipFull']
  rw [show stripSigs (sb :: sbrest) = sb.block :: stripSigs sbrest from rfl] at hTipLe hDeep ⊢
  rw [show stripSigs (sb' :: sbrest') = sb'.block :: stripSigs sbrest' from rfl] at hTipLe ⊢
  rw [hTS, hTS'] at hTipLe
  exact exposure_certified_finality_slot_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense' hSigned hSigned'
    hRecent hRecent' hc hc' hAvail hAvail' hTipLe hDeep

/--
**Held-certificate deployed light-client safety for `validateDeployedState`.**
-/
theorem ts_deployed_state_agreement_hUnf
    {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {Δ now now' : Int}
    {lead : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hUnf : certOps.verify h = true →
      ∃ cl₀ mcl : CertClaim,
        MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl ∧
        claimView mcl = claimView cl₀ ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ ∧
        TSTipSigned n sigOps G cl₀ (certOps.tipSig h))
    (hUnf' : certOps'.verify h' = true →
      ∃ cl₀ mcl : CertClaim,
        MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl ∧
        claimView mcl = claimView cl₀ ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ ∧
        TSTipSigned n sigOps G cl₀ (certOps'.tipSig h'))
    (hval : MoltPetit.validateDeployedState n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl₀ cl₀' mcl mcl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim mcl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim mcl')
    (hcv : claimView mcl = claimView cl₀)
    (hcv' : claimView mcl' = claimView cl₀')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀ c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl₀' c')
    (hAvail : ∀ B ∈ c ++ stripSigs sc, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c' ++ stripSigs sc', AvailableAt log G B R')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  have hver : certOps.verify h = true := by
    have h1 := (ts_validate_deployed_state_eq n now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc))).symm.trans hval
    dsimp [MoltPetit.validateDeployed] at h1
    simp only [Bool.and_eq_true] at h1
    exact (ts_validateCertifiedChain_sound h1.1.1.1.1).1
  have hver' : certOps'.verify h' = true := by
    have h1 := (ts_validate_deployed_state_eq n now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc'))).symm.trans hval'
    dsimp [MoltPetit.validateDeployed] at h1
    simp only [Bool.and_eq_true] at h1
    exact (ts_validateCertifiedChain_sound h1.1.1.1.1).1
  obtain ⟨cl_u, mcl_u, hmcl_u_eq, hcv_u, -, hTipSig_u⟩ := hUnf hver
  obtain ⟨cl'_u, mcl'_u, hmcl'_u_eq, hcv'_u, -, hTipSig'_u⟩ := hUnf' hver'
  have hmcl_eq : mcl = mcl_u := toTSClaim_injective (hcl.symm.trans hmcl_u_eq)
  have hmcl'_eq : mcl' = mcl'_u := toTSClaim_injective (hcl'.symm.trans hmcl'_u_eq)
  have hTipSig : TSTipSigned n sigOps G cl₀ (certOps.tipSig h) := by
    obtain ⟨T, hTid, hTslot, hTheight, hTform, hTsig⟩ := hTipSig_u
    have hview_u : claimView cl₀ = claimView cl_u := by
      rw [← hcv, hmcl_eq, hcv_u]
    exact ⟨T, hTid.trans (congrArg (fun v => v.1) hview_u).symm,
      hTslot.trans (congrArg (fun v => v.2.1) hview_u).symm,
      hTheight.trans (congrArg (fun v => v.2.2.1) hview_u).symm,
      hTform, hTsig⟩
  have hTipSig' : TSTipSigned n sigOps G cl₀' (certOps'.tipSig h') := by
    obtain ⟨T', hT'id, hT'slot, hT'height, hT'form, hT'sig⟩ := hTipSig'_u
    have hview'_u : claimView cl₀' = claimView cl'_u := by
      rw [← hcv', hmcl'_eq, hcv'_u]
    exact ⟨T', hT'id.trans (congrArg (fun v => v.1) hview'_u).symm,
      hT'slot.trans (congrArg (fun v => v.2.1) hview'_u).symm,
      hT'height.trans (congrArg (fun v => v.2.2.1) hview'_u).symm,
      hT'form, hT'sig⟩
  exact ts_deployed_state_agreement_of_cert
    hn hexec hClock hBudget hL' hClk hClk'
    hval hval' hcl hcl' hcv hcv' hTipSig hTipSig' hc hc' hAvail hAvail' hDeep hDeep'

end MoltPetit.Model
