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
* `ts_validate_deployed_state_eq` — `validateDeployedState` equals
  `validateDeployed` with `certOps.claim` replaced by `fun c => claimOfState n (stateOf c)`.
* `ts_deployed_state_agreement` — the existing `ts_deployed_agreement` safety
  corollary transferred verbatim to `validateDeployedState`.
-/

namespace MoltPetit.Model

/-! ## State-view definitions and helpers -/

/-- Slots of nonnegative present (`flag = 1 ∧ 0 ≤ s`) entries in a TS tail buffer,
oldest first, projected to `Nat`. Negative slots are ignored because
`suffixLo ≥ 0` causes `tailOfBuffer` to drop them automatically. -/
def tsTailSlots : MoltPetit.Tail → List Nat
  | .tnil => []
  | .tcons f s tl => if f = 1 ∧ 0 ≤ s then s.toNat :: tsTailSlots tl else tsTailSlots tl

/-- Model-level view of a TS certificate's public state: `(tipId, tipSlot,
tipHeight, filtered tail slots)` retaining entries with `tipSlot.toNat + 2 - n ≤ s`,
mirroring Rust `stateView`. -/
def tsStateView (n : Nat) (st : MoltPetit.CertState) : Nat × Nat × Nat × List Nat :=
  (st.tipId.toNat, st.tipSlot.toNat, st.tipHeight.toNat,
    (tsTailSlots st.tail).filter fun s => decide (st.tipSlot.toNat + 2 - n ≤ s))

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

/-! ## Validator reduction and agreement corollary -/

/--
**Reduction of `validateDeployedState` to `validateDeployed`.**
Replacing `certOps.claim` with `fun c => MoltPetit.claimOfState n (stateOf c)`
makes `MoltPetit.validateDeployed` equal `MoltPetit.validateDeployedState`
for every `CertifiedChain`.
-/
-- CONFIDENCE: high — `validateDeployedState` (`moltPetit.ts:1030-1048`) has the
-- exact same 6 conjuncts in the exact same order as `validateDeployed` expanded
-- with `validateCertifiedChain`; `cases cc` + unfolding + `Bool.and_assoc` closes both arms.
theorem ts_validate_deployed_state_eq (n now delta : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (stateOf : MoltPetit.RawCertificate → MoltPetit.CertState)
    (cc : MoltPetit.CertifiedChain) :
    MoltPetit.validateDeployedState n now delta sigOps certOps stateOf cc =
      MoltPetit.validateDeployed n now delta sigOps
        { certOps with claim := fun c => MoltPetit.claimOfState n (stateOf c) } cc := by
  cases cc with
  | invalid =>
    simp only [MoltPetit.validateDeployedState, MoltPetit.validateDeployed]
  | cc cert suffix =>
    dsimp only [MoltPetit.validateDeployedState, MoltPetit.validateDeployed,
      MoltPetit.validateCertifiedChain]
    simp only [Bool.and_assoc]

/--
**Deployed certified light-client safety for `validateDeployedState`.**
Restatement of `ts_deployed_agreement` (`TS/TimedResults.lean`) with the claim
read via `fun c => MoltPetit.claimOfState n (stateOf c)` instead of `certOps.claim`,
discharged immediately by `ts_validate_deployed_state_eq`.
-/
-- CONFIDENCE: high — purely transports `hval`/`hval'` across `ts_validate_deployed_state_eq`
-- and delegates to `ts_deployed_agreement` with `{ certOps with claim := ... }`.
theorem ts_deployed_state_agreement
    {σ ℓ φ : Nat}
    {n : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block} {R R' : Nat}
    {sigOps : MoltPetit.SigOps}
    (hexec : SigningExecutionOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) exposed log G)
    (hClock : HonestClockOn (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    (hbridge : ∀ ⦃B : Block⦄, TSSigned n sigOps B → TSFormed n sigOps G B →
      ∃ r ≤ max R R', B ∈ log r)
    {Δ now now' : Int}
    (hClk : (max R R' : Int) + Δ ≤ now + φ)
    (hClk' : (max R R' : Int) + Δ ≤ now' + φ)
    {certOps certOps' : MoltPetit.CertOps}
    {stateOf stateOf' : MoltPetit.RawCertificate → MoltPetit.CertState}
    (hUnf : ∀ hc : MoltPetit.RawCertificate, certOps.verify hc = true →
      ∃ cl : CertClaim, MoltPetit.claimOfState (n : Int) (stateOf hc) = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
        TSTipSigned n sigOps G cl (certOps.tipSig hc))
    (hUnf' : ∀ hc : MoltPetit.RawCertificate, certOps'.verify hc = true →
      ∃ cl : CertClaim, MoltPetit.claimOfState (n : Int) (stateOf' hc) = toTSClaim cl ∧
        GroundedCert n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl ∧
        TSTipSigned n sigOps G cl (certOps'.tipSig hc))
    {h h' : MoltPetit.RawCertificate} {sc sc' : SignedChain MoltPetit.RawSignature}
    (hval : MoltPetit.validateDeployedState n now Δ sigOps certOps stateOf
      (.cc h (toTSSigned sc)) = true)
    (hval' : MoltPetit.validateDeployedState n now' Δ sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc')) = true)
    {cl cl' : CertClaim}
    (hcl : MoltPetit.claimOfState (n : Int) (stateOf h) = toTSClaim cl)
    (hcl' : MoltPetit.claimOfState (n : Int) (stateOf' h') = toTSClaim cl')
    {c c' : Chain}
    (hc : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl c)
    (hc' : GroundedHistory n (fun B => TSSigned n sigOps B ∧ TSFormed n sigOps G B) G cl' c')
    {k : Nat}
    (hDeep : k + n < (c ++ stripSigs sc).length)
    (hDeep' : k + n < (c' ++ stripSigs sc').length) :
    blockAt? (c ++ stripSigs sc) k = blockAt? (c' ++ stripSigs sc') k := by
  let decCertOps : MoltPetit.CertOps :=
    { certOps with claim := fun c => MoltPetit.claimOfState (n : Int) (stateOf c) }
  let decCertOps' : MoltPetit.CertOps :=
    { certOps' with claim := fun c => MoltPetit.claimOfState (n : Int) (stateOf' c) }
  have hval_old : MoltPetit.validateDeployed n now Δ sigOps decCertOps
      (.cc h (toTSSigned sc)) = true :=
    (ts_validate_deployed_state_eq n now Δ sigOps certOps stateOf
      (.cc h (toTSSigned sc))).symm.trans hval
  have hval'_old : MoltPetit.validateDeployed n now' Δ sigOps decCertOps'
      (.cc h' (toTSSigned sc')) = true :=
    (ts_validate_deployed_state_eq n now' Δ sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc'))).symm.trans hval'
  exact ts_deployed_agreement (certOps := decCertOps) (certOps' := decCertOps')
    hn hexec hClock hBudget hL' hbridge hClk hClk'
    hUnf hUnf' hval_old hval'_old hcl hcl' hc hc' hDeep hDeep'

end MoltPetit.Model
