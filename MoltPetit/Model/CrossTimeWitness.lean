import Spec.Statements
import MoltPetit.Model.ExposureCert
import MoltPetit.Model.Pass28
import MoltPetit.Model.KeyRotationLoss
import MoltPetit.Model.KeyRotationLossSchedLock
import MoltPetit.Model.SchedExposure
import MoltPetit.TS.TimedResults

/-!
# Joint Non-Vacuity Witnesses for Q11 + Q7 Model & TS Theorems

Provides concrete joint non-vacuity witnesses for all 34 changed (Q11) and new (Q7)
Model and TS theorems in `Spec/Statements.lean` (plus `wNotBoundedOld` separating
the cross-time theorem at `R = 5, R' = 1000` from the old same-time theorem):

* Parameters: `n = 4`, `ℓ = 3`, `φ = 2`, `δ_s = 0`, `σ = 0`, `Δ = 2`, `lead = 0`.
* Exposure: `wExposed s r := (s = 1 ∨ s = 2) ∧ r = 500` (leaking two keys at slots 1, 2
  at real slot 500). `ExposureBounded 4 3 2 wExposed` holds, while
  `ExposureBounded 4 3 996 wExposed` fails (two exposed stamps in `[0, 4)`), showing
  the old same-time theorem does not apply across `[R = 5, R' = 1000]`.
* Disjoint TS verifiers `wTSCertOps 4`/`998` vs `wTSCertOps 999` on the
  shared chain `wChain 5` (`R = 5`) and `wChain 1000` (`R' = 1000`, `R = 1000` with
  `wChain 999` vs `wChain 1000` for single-time Q11 witnesses).
-/

namespace MoltPetit.Model

section CrossTimeWitness

/-- Shared witness block at slot `s` and height `s`. -/
def wBlk (s : Nat) : Block :=
  { slot := s
    height := s
    prev := if s = 0 then none else some (s - 1)
    id := s
    contentsHash := 0
    keyIndex := s / 4 }

/-- Witness genesis block `wG = wBlk 0`. -/
def wG : Block := wBlk 0

/-- Witness prefix `[wBlk 0, ..., wBlk m]` of length `m + 1`. -/
def wChain (m : Nat) : Chain :=
  (List.range (m + 1)).map wBlk

/-- Fast `O(1)` tail representation matching
    `(wChain m).filter (fun x => decide (m + 2 - 4 ≤ x.slot))`. -/
def wTail : Nat → Chain
  | 0 => [wBlk 0]
  | 1 => [wBlk 0, wBlk 1]
  | m + 2 => [wBlk m, wBlk (m + 1), wBlk (m + 2)]

/-- Certificate claim with filtered chain tail (matches `GroundedCert.extend`). -/
def wClaim (m : Nat) : CertClaim :=
  { tipId := m
    tipSlot := m
    tipHeight := m
    tail := (wChain m).filter fun x => decide (m + 2 - 4 ≤ x.slot) }

/-- Certificate claim using `O(1)` `wTail` so TS `validateSuffix` stays constant-time. -/
def wClaimFast (m : Nat) : CertClaim :=
  { tipId := m
    tipSlot := m
    tipHeight := m
    tail := wTail m }

/-- Exposure leaking two keys at slots `1` and `2` at real slot `500`. -/
def wExposed : Exposure := fun s r => (s = 1 ∨ s = 2) ∧ r = 500

/-- Execution log signing `wBlk r` at real slot `r` for all `r ≥ 1`. -/
def wLog : TimedLog := fun r => if 1 ≤ r then {wBlk r} else ∅

theorem wChain_succ (m : Nat) : wChain (m + 1) = wChain m ++ [wBlk (m + 1)] := by
  simp [wChain, List.range_succ]

theorem wChain_len (m : Nat) : (wChain m).length = m + 1 := by
  simp [wChain]

theorem wChain_blockAt (m k : Nat) (hk : k ≤ m) :
    blockAt? (wChain m) k = some (wBlk k) := by
  have hk' : k < m + 1 := Nat.lt_succ_of_le hk
  simp [blockAt?, wChain, List.getElem?_range hk']

theorem wChain_head (m : Nat) : blockAt? (wChain m) 0 = some wG :=
  wChain_blockAt m 0 (Nat.zero_le m)

theorem wChain_tip (m : Nat) : (wChain m).getLast? = some (wBlk m) := by
  induction m with
  | zero => rfl
  | succ m _ =>
    rw [wChain_succ, List.getLast?_append]
    rfl

theorem wChain_tipHeightD (m : Nat) : tipHeightD (wChain m) = m := by
  simp [tipHeightD, wChain_tip m, wBlk]

theorem wChain_mem_iff {m : Nat} {B : Block} :
    B ∈ wChain m ↔ ∃ s ≤ m, B = wBlk s := by
  simp [wChain, List.mem_map, List.mem_range, eq_comm]

theorem wTail_eq_filter (m : Nat) :
    wTail m = (wChain m).filter fun x => decide (m + 2 - 4 ≤ x.slot) := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ j =>
        rw [wChain_succ, List.filter_append]
        have hf : ((wChain (j + 2)).filter fun x => decide (j + 3 + 2 - 4 ≤ x.slot)) =
            [wBlk (j + 1), wBlk (j + 2)] := by
          have hsub : ((wChain (j + 2)).filter fun x => decide (j + 3 + 2 - 4 ≤ x.slot)) =
              ((wChain (j + 2)).filter fun x => decide (j + 2 + 2 - 4 ≤ x.slot)).filter
                (fun x => decide (j + 3 + 2 - 4 ≤ x.slot)) := by
            rw [List.filter_filter]
            congr 1
            funext x
            by_cases h1 : j + 3 + 2 - 4 ≤ x.slot <;> by_cases h2 : j + 2 + 2 - 4 ≤ x.slot
            · rw [decide_eq_true h1, decide_eq_true h2]; rfl
            · omega
            · rw [decide_eq_false h1]; rfl
            · rw [decide_eq_false h1]; rfl
          rw [hsub, ← ih]
          simp [wTail, wBlk]
        rw [hf]
        simp [wTail, wBlk]

theorem wClaimFast_eq (m : Nat) : wClaimFast m = wClaim m := by
  unfold wClaimFast wClaim
  rw [wTail_eq_filter]

open Classical in
theorem wBounded : ExposureBounded 4 3 2 wExposed := by
  intro v
  have hZero : ((Finset.Ico v (v + 4)).filter fun s =>
      ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ wExposed s r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs hEx
    rw [Finset.mem_Ico] at hs
    rcases hEx with ⟨r, _, hrLt, hs12, hr500⟩
    subst hr500
    rcases hs12 with rfl | rfl <;> omega
  simp [hZero]

open Classical in
/-- Separation witness: the old same-time theorem would need `φ ≥ 995` here
(`≥ 997` for the deployed forms with `Δ = 2`), so its budget fails for every
`ℓ` and every `φ ≥ 497` it could use (window `v = 0`). -/
theorem wNotBoundedOld (l phi : Nat) (hphi : 497 ≤ phi) :
    ¬ ExposureBounded 4 l phi wExposed := by
  intro hB
  have h0 := hB 0
  have hSub : ({1, 2} : Finset Nat) ⊆
      ((Finset.Ico 0 (0 + 4)).filter fun s =>
        ∃ r, 0 ≤ r + l ∧ r < 0 + 4 + phi ∧ wExposed s r) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨by omega, 500, by omega, by omega, Or.inl rfl, rfl⟩
    · exact ⟨by omega, 500, by omega, by omega, Or.inr rfl, rfl⟩
  have h12 : ({1, 2} : Finset Nat).card = 2 := by decide
  have hCard := Finset.card_le_card hSub
  rw [h12] at hCard
  have hMax : maxByzantine 4 = 1 := by decide
  omega

open Classical in
theorem wBoundedEver : ExposureBoundedEver 4 2 wExposed := by
  intro v
  have hZero : ((Finset.Ico v (v + 4)).filter fun s => ∃ r, r < v + 4 + 2 ∧ wExposed s r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs hEx
    rw [Finset.mem_Ico] at hs
    rcases hEx with ⟨r, hrLt, hs12, hr500⟩
    subst hr500
    rcases hs12 with rfl | rfl <;> omega
  simp [hZero]

theorem wL' : 4 + maxByzantine 4 + 0 + 1 ≤ quorum 4 + 3 := by decide
theorem wL : 4 ≤ 3 + 1 := by decide
theorem wLagLt : (0 : Nat) < 2 := by decide

theorem wExec (Adm : Block → Prop) : SigningExecutionOn Adm wExposed wLog wG where
  honest_once := by
    intro r r' B B' hB hB' _ _ hEq _ _
    simp only [wLog] at hB hB'
    split_ifs at hB hB' with hr hr'
    · simp only [Finset.mem_singleton] at hB hB'
      subst hB hB'
      have hss : r = r' := hEq
      subst hss
      rfl
    · simp at hB'
    · simp at hB
    · simp at hB
  chain_order := by
    intro r B C hB _ hC _ hPrev
    simp only [wLog] at hB
    split_ifs at hB with hr
    · simp only [Finset.mem_singleton] at hB
      subst hB
      have hPr : (wBlk r).prev = some (r - 1) := by simp [wBlk, Nat.ne_of_gt hr]
      rw [hPr] at hPrev
      injection hPrev with hCid
      rcases hC with rfl | ⟨rC, hCrC⟩
      · exact Or.inl rfl
      · simp only [wLog] at hCrC
        split_ifs at hCrC with hrC
        · simp only [Finset.mem_singleton] at hCrC
          subst hCrC
          have hEq : rC = r - 1 := hCid.symm
          exact Or.inr ⟨rC, by omega, by simp [wLog, hrC]⟩
        · simp at hCrC
    · simp at hB
  id_inj := by
    intro B B' hB hB' _ _ hId
    have eqS : ∀ X, SignedEver wLog wG X → ∃ s, X = wBlk s := by
      intro X hX
      rcases hX with rfl | ⟨r, hr⟩
      · exact ⟨0, rfl⟩
      · simp only [wLog] at hr
        split_ifs at hr with h1
        · simp only [Finset.mem_singleton] at hr
          exact ⟨r, hr⟩
        · simp at hr
    obtain ⟨s, rfl⟩ := eqS B hB
    obtain ⟨s', rfl⟩ := eqS B' hB'
    have : s = s' := hId
    subst this
    rfl

theorem wClock (Adm : Block → Prop) : HonestClockOn Adm 0 wExposed wLog := by
  intro r B hB _ _
  simp only [wLog] at hB
  split_ifs at hB with hr
  · simp only [Finset.mem_singleton] at hB
    subst hB
    simp [wBlk]
  · simp at hB

theorem wLag (Adm : Block → Prop) : HonestLagOn Adm 0 wExposed wLog wG := by
  intro r B hB _ _ _
  simp only [wLog] at hB
  split_ifs at hB with hr
  · simp only [Finset.mem_singleton] at hB
    subst hB
    simp [wBlk]
  · simp at hB

theorem wAvail {m R : Nat} (hm : m ≤ R) : ∀ B ∈ wChain m, AvailableAt wLog wG B R := by
  intro B hB
  rcases wChain_mem_iff.mp hB with ⟨s, hsm, rfl⟩
  cases s with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨k + 1, by omega, by simp [wLog]⟩

theorem wBlk_childOk (m : Nat) : childOk (wBlk m) (wBlk (m + 1)) = true := by
  simp [childOk, wBlk]

theorem wChain_linksOk (m : Nat) : linksOk (wChain m) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wChain_succ]
    exact (linksOk_snoc _ _ _ (wChain_tip m)).mpr ⟨ih, wBlk_childOk m⟩

open Classical in
theorem windowCount_wChain_ge (m u : Nat) (hu : u + 4 ≤ m + 1) :
    quorum 4 ≤ windowCount (wChain m) u 4 := by
  have hmem : ∀ s ∈ [u, u + 1, u + 2, u + 3], wBlk s ∈ (wChain m).filter (blockInWindow u 4) := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [List.mem_filter, wChain_mem_iff]
    refine ⟨⟨s, by omega, rfl⟩, ?_⟩
    simp only [blockInWindow, wBlk, decide_eq_true_eq]
    omega
  have hnd : ([u, u + 1, u + 2, u + 3].map wBlk).Nodup := by
    change ([0, 1, 2, 3].map fun d => wBlk (u + d)).Nodup
    exact (by decide : ([0, 1, 2, 3] : List Nat).Nodup).map fun a b h => by
      have hs := congrArg Block.slot h; dsimp [wBlk] at hs; omega
  have hsub : ([u, u + 1, u + 2, u + 3].map wBlk).toFinset ⊆
      ((wChain m).filter (blockInWindow u 4)).toFinset := by
    intro B hB
    rw [List.mem_toFinset] at hB ⊢
    simp only [List.mem_map] at hB
    rcases hB with ⟨s, hs, rfl⟩
    exact hmem s hs
  have hCard1 : 4 = ([u, u + 1, u + 2, u + 3].map wBlk).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  have hlen : 4 ≤ ((wChain m).filter (blockInWindow u 4)).length := by
    calc 4 = ([u, u + 1, u + 2, u + 3].map wBlk).toFinset.card := hCard1
      _ ≤ ((wChain m).filter (blockInWindow u 4)).toFinset.card := Finset.card_le_card hsub
      _ ≤ ((wChain m).filter (blockInWindow u 4)).length := List.toFinset_card_le _
  have hq : quorum 4 = 3 := by decide
  unfold windowCount
  omega

theorem windowCount_extend_ge (m u : Nat) (_hlo : (m : Int) + 2 - 4 ≤ (u : Int))
    (hhi : u + 4 ≤ (m + 1) + 1) :
    quorum 4 ≤ windowCount ((wClaim m).tail ++ [wBlk (m + 1)]) u 4 := by
  have hEq : windowCount ((wClaim m).tail ++ [wBlk (m + 1)]) u 4 = windowCount (wChain (m + 1)) u 4 := by
    rw [wChain_succ]
    simp only [wClaim, windowCount, List.filter_append, List.length_append]
    have hf : (((wChain m).filter fun x => decide (m + 2 - 4 ≤ x.slot)).filter (blockInWindow u 4)) =
        (wChain m).filter (blockInWindow u 4) := by
      rw [List.filter_filter]
      congr 1
      funext x
      simp only [blockInWindow]
      by_cases h1 : u ≤ x.slot ∧ x.slot < u + 4 <;> by_cases h2 : m + 2 - 4 ≤ x.slot <;>
        simp [h1, h2] <;> omega
    rw [hf]
  rw [hEq]
  exact windowCount_wChain_ge (m + 1) u hhi

theorem wChain_validChain (m : Nat) : validChain 4 (wChain m) = true := by
  have hNonNil : ∃ g rest, wChain m = g :: rest := by
    cases m with
    | zero => exact ⟨wG, [], rfl⟩
    | succ k =>
      have hlen : 0 < (wChain (k + 1)).length := by rw [wChain_len]; omega
      cases hEq : wChain (k + 1) with
      | nil => simp [hEq] at hlen
      | cons g rest => exact ⟨g, rest, rfl⟩
  rcases hNonNil with ⟨g, rest, hEq⟩
  have hG : wG = g := by
    have h0 := wChain_head m
    rw [hEq] at h0
    simp only [blockAt?, List.getElem?_cons_zero, Option.some.injEq] at h0
    exact h0.symm
  subst hG
  have hLast : (wG :: rest).getLast? = some (wBlk m) := by
    rw [← hEq]; exact wChain_tip m
  have hLinks : linksOk (wG :: rest) = true := by
    rw [← hEq]; exact wChain_linksOk m
  have hDense : maturedWindowsDense 4 (wG :: rest) (wBlk m).slot = true := by
    rw [← hEq]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    have hSlot : (wBlk m).slot = m := rfl
    rw [hSlot] at hu
    unfold windowDense
    rw [decide_eq_true_eq]
    exact windowCount_wChain_ge m u (by omega)
  rw [hEq]
  dsimp [validChain]
  rw [hLast, hLinks]
  dsimp only
  rw [hDense]
  decide

theorem wChain_ValidChain (m : Nat) : ValidChain 4 (wChain m) :=
  validChain_sound (wChain_validChain m)

theorem wChain_keyMonoOk (m : Nat) : keyMonoOk 4 (wChain m) = true := by
  rw [keyMonoOk_iff_pairwise]
  have hPair : (wChain m).Pairwise (fun a b => a.keyIndex ≤ b.keyIndex) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [wChain, List.getElem_map, List.getElem_range]
    exact Nat.div_le_div_right (Nat.le_of_lt hij)
  exact hPair.imp fun {a b} (h : a.keyIndex ≤ b.keyIndex)
    (_ : producerForSlot 4 a.slot = producerForSlot 4 b.slot) => h

theorem wChain_validChainK (m : Nat) : validChainK 4 (wChain m) = true := by
  simp [validChainK, wChain_validChain m, wChain_keyMonoOk m]

theorem wChain_schedPinned (m : Nat) : schedPinned (fun s => s / 4) (wChain m) = true := by
  rw [schedPinned, List.all_eq_true]
  intro B hB
  rcases wChain_mem_iff.mp hB with ⟨s, _, rfl⟩
  simp [wBlk]

theorem wChain_lockstepOk (m : Nat) : lockstepOk 4 (wChain m) = true := by
  suffices ∀ (l : Chain), l.Pairwise (fun a b => a.slot ≤ b.slot ∧ a.keyIndex = a.slot / 4 ∧ b.keyIndex = b.slot / 4) →
      lockstepOk 4 l = true by
    apply this
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [wChain, List.getElem_map, List.getElem_range]
    exact ⟨Nat.le_of_lt hij, rfl, rfl⟩
  intro l hp
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    simp only [lockstepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun y hy => ?_, ih hp.2⟩
    rcases hp.1 y hy with ⟨hle, hx, hyk⟩
    refine ⟨fun hdiv => ?_, ?_⟩
    · rw [hx, hyk, hdiv]
    · rw [hx, hyk]; exact Nat.div_le_div_right hle

theorem wChain_groundedCertBounded (S : Block → Prop) :
    ∀ (m : Nat), (∀ k, 1 ≤ k → k ≤ m → S (wBlk k)) → GroundedCert 4 S wG (wClaim m)
  | 0, _ => by
    simpa [wClaim, wChain, wG] using
      GroundedCert.genesis (n := 4) (Signed := S) (G := wG) (by decide) rfl
  | m + 1, hS => by
    have ih := wChain_groundedCertBounded S m (fun k hk1 hkm => hS k hk1 (by omega))
    have hD : ∀ u : Nat, (wClaim m).tipSlot + 2 ≤ u + 4 → u + 4 ≤ (wBlk (m + 1)).slot + 1 →
        quorum 4 ≤ windowCount ((wClaim m).tail ++ [wBlk (m + 1)]) u 4 := by
      intro u hu1 hu2
      exact windowCount_extend_ge m u (by dsimp [wClaim] at hu1; omega) (by dsimp [wBlk] at hu2; omega)
    have hext := GroundedCert.extend (wClaim m) (wBlk (m + 1)) ih rfl
      (by simp [wClaim, wBlk]) (by simp [wClaim, wBlk]) (hS (m + 1) (by omega) (by omega)) hD
    have hTail : ((wClaim m).tail ++ [wBlk (m + 1)]).filter
        (fun x => decide ((wBlk (m + 1)).slot + 2 - 4 ≤ x.slot)) = (wClaim (m + 1)).tail := by
      dsimp [wClaim]
      rw [wChain_succ, List.filter_append, List.filter_append, List.filter_filter]
      congr 1
      congr 1
      funext x
      have hSlot1 : (wBlk (m + 1)).slot = m + 1 := rfl
      rw [hSlot1]
      by_cases h1 : m + 1 + 2 - 4 ≤ x.slot <;> by_cases h2 : m + 2 - 4 ≤ x.slot
      · rw [decide_eq_true h1, decide_eq_true h2]; rfl
      · omega
      · rw [decide_eq_false h1]; rfl
      · rw [decide_eq_false h1]; rfl
    have hEqClaim : CertClaim.mk (wBlk (m + 1)).id (wBlk (m + 1)).slot (wBlk (m + 1)).height
        (((wClaim m).tail ++ [wBlk (m + 1)]).filter
          (fun x => decide ((wBlk (m + 1)).slot + 2 - 4 ≤ x.slot))) = wClaim (m + 1) := by
      rw [hTail]; rfl
    exact hEqClaim ▸ hext

theorem wChain_groundedCert (S : Block → Prop) (hS : ∀ k, 1 ≤ k → S (wBlk k)) (m : Nat) :
    GroundedCert 4 S wG (wClaim m) :=
  wChain_groundedCertBounded S m (fun k hk _ => hS k hk)

theorem wChain_groundedHistoryBounded (S : Block → Prop) (m : Nat)
    (hS : ∀ k, 1 ≤ k → k ≤ m → S (wBlk k)) :
    GroundedHistory 4 S wG (wClaim m) (wChain m) where
  valid := wChain_validChain m
  head := wChain_head m
  tip := ⟨wBlk m, wChain_tip m, rfl, rfl, rfl⟩
  tail_eq := rfl
  len_eq := wChain_len m
  signed := fun B hB => by
    rcases wChain_mem_iff.mp hB with ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (hS (j + 1) (by omega) hk)

theorem wChain_groundedHistory (S : Block → Prop) (hS : ∀ k, 1 ≤ k → S (wBlk k)) (m : Nat) :
    GroundedHistory 4 S wG (wClaim m) (wChain m) :=
  wChain_groundedHistoryBounded S m (fun k hk _ => hS k hk)

theorem wChain_groundedCertSched (S : Block → Prop) (hS : ∀ k, S (wBlk k)) (m : Nat) :
    GroundedCertSched 4 (fun s => s / 4) S wG (wClaim m) := by
  induction m with
  | zero =>
    simpa [wClaim, wChain, wG] using
      GroundedCertSched.genesis (n := 4) (schedule := fun s => s / 4) (Signed := S) (G := wG)
        (by decide) rfl (hS 0) (by decide)
  | succ m ih =>
    have hD : ∀ u : Nat, (wClaim m).tipSlot + 2 ≤ u + 4 → u + 4 ≤ (wBlk (m + 1)).slot + 1 →
        quorum 4 ≤ windowCount ((wClaim m).tail ++ [wBlk (m + 1)]) u 4 := by
      intro u hu1 hu2
      exact windowCount_extend_ge m u (by dsimp [wClaim] at hu1; omega) (by dsimp [wBlk] at hu2; omega)
    have hext := GroundedCertSched.extend (wClaim m) (wBlk (m + 1)) ih rfl
      (by simp [wClaim, wBlk]) (by simp [wClaim, wBlk]) (hS (m + 1)) (by simp [wBlk]) hD
    have hTail : ((wClaim m).tail ++ [wBlk (m + 1)]).filter
        (fun x => decide ((wBlk (m + 1)).slot + 2 - 4 ≤ x.slot)) = (wClaim (m + 1)).tail := by
      dsimp [wClaim]
      rw [wChain_succ, List.filter_append, List.filter_append, List.filter_filter]
      congr 1
      congr 1
      funext x
      have hSlot1 : (wBlk (m + 1)).slot = m + 1 := rfl
      rw [hSlot1]
      by_cases h1 : m + 1 + 2 - 4 ≤ x.slot <;> by_cases h2 : m + 2 - 4 ≤ x.slot
      · rw [decide_eq_true h1, decide_eq_true h2]; rfl
      · omega
      · rw [decide_eq_false h1]; rfl
      · rw [decide_eq_false h1]; rfl
    have hEqClaim : CertClaim.mk (wBlk (m + 1)).id (wBlk (m + 1)).slot (wBlk (m + 1)).height
        (((wClaim m).tail ++ [wBlk (m + 1)]).filter
          (fun x => decide ((wBlk (m + 1)).slot + 2 - 4 ≤ x.slot))) = wClaim (m + 1) := by
      rw [hTail]; rfl
    exact hEqClaim ▸ hext

theorem wChain_groundedHistorySched (S : Block → Prop) (hS : ∀ k, S (wBlk k)) (m : Nat) :
    GroundedHistorySched 4 (fun s => s / 4) S wG (wClaim m) (wChain m) where
  valid := wChain_validChain m
  pinned := wChain_schedPinned m
  head := wChain_head m
  tip := ⟨wBlk m, wChain_tip m, rfl, rfl, rfl⟩
  tail_eq := rfl
  len_eq := wChain_len m
  signed := fun B hB => by
    rcases wChain_mem_iff.mp hB with ⟨k, _, rfl⟩
    exact hS k

/-! ## Model Certified & `timed_light_client_*` Witnesses (6 theorems) -/

theorem exposure_certified_agreement_on_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 998 ++ [wBlk 999]) = wChain 999 := (wChain_succ 998).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := exposure_certified_agreement_on (n := 4) (σ := 0) (ℓ := 3) (φ := 2) (by decide)
    (Signed := fun B => ∃ s, 1 ≤ s ∧ B = wBlk s) (exposed := wExposed) (log := wLog) (G := wG)
    (wExec _) (wClock _) wBounded wL'
    (R := 1000) (cl := wClaim 998) (cl' := wClaim 999)
    (s₁ := wBlk 999) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 999) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 998 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨999, by omega, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨1000, by omega, rfl⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 998) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 998)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 999)
    (by rw [hL]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, wChain_len]; omega) (by rw [hR, wChain_len]; omega)
  simpa [hL, hR] using hRes

theorem timed_light_client_safety_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 :=
  exposure_certified_agreement_on_witness

theorem timed_light_client_finality_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := exposure_certified_finality_on (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (Signed := fun B => ∃ s, 1 ≤ s ∧ B = wBlk s) (exposed := wExposed) (log := wLog) (G := wG)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨5, by omega, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨1000, by omega, rfl⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 4)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)
  simpa [hL, hR] using hRes

theorem timed_light_client_cross_agreement_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := exposure_certified_cross_agreement_on (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (Signed := fun B => ∃ s, 1 ≤ s ∧ B = wBlk s) (exposed := wExposed) (log := wLog) (G := wG)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨5, by omega, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨1000, by omega, rfl⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 4)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, wChain_len]; omega) (by rw [hR, wChain_len]; omega)
  simpa [hL, hR] using hRes

theorem timed_light_client_finality_slot_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := exposure_certified_finality_slot_on (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (Signed := fun B => ∃ s, 1 ≤ s ∧ B = wBlk s) (exposed := wExposed) (log := wLog) (G := wG)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨5, by omega, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨1000, by omega, rfl⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 4)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hL, wChain_len]; omega)
  simpa [hL, hR] using hRes

theorem exposure_certified_agreement_ever_on_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 998 ++ [wBlk 999]) = wChain 999 := (wChain_succ 998).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := exposure_certified_agreement_ever_on (n := 4) (φ := 2) (by decide)
    (Signed := fun B => ∃ s, 1 ≤ s ∧ B = wBlk s) (exposed := wExposed) (log := wLog) (G := wG)
    (wExec _).toCustodyId wBoundedEver
    (R := 1000) (cl := wClaim 998) (cl' := wClaim 999)
    (s₁ := wBlk 999) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 999) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 998 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨999, by omega, rfl⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨1000, by omega, rfl⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 998) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 998)
    (wChain_groundedHistory _ (fun k hk => ⟨k, hk, rfl⟩) 999)
    (by rw [hL]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, wChain_len]; omega) (by rw [hR, wChain_len]; omega)
  simpa [hL, hR] using hRes

/-! ## Model Key-Loss & Scheduled-Exposure Witnesses (20 theorems) -/

def wOps : SigOps Nat Nat Nat :=
  { sign := fun _ b => b.slot
    verify := fun _ b sig => decide (sig = b.slot) }

def wReg : KeyRegistry Nat := fun i j => i + j

def wSignedChain (m : Nat) : SignedChain Nat :=
  (wChain m).map fun B => { block := B, sig := B.slot }

theorem wSignedChain_strip (m : Nat) : stripSigs (wSignedChain m) = wChain m := by
  simp [wSignedChain, stripSigs, Function.comp_def]

theorem wSignedChain_sigsOk (m : Nat) : sigsOk 4 wOps wReg (wSignedChain m) = true := by
  simp [sigsOk, wSignedChain, sigOk, wOps]

theorem wSignedChain_validK (m : Nat) : validSignedChainK 4 wOps wReg (wSignedChain m) = true := by
  simp [validSignedChainK, wSignedChain_sigsOk, wSignedChain_strip, wChain_validChainK]

theorem wSignedChain_validSched (m : Nat) :
    validSignedChainSched 4 (fun s => s / 4) wOps wReg (wSignedChain m) = true := by
  simp [validSignedChainSched, wSignedChain_sigsOk, wSignedChain_strip, wChain_validChain, wChain_schedPinned]

theorem wSignedChain_validLock (m : Nat) :
    validSignedChainLock 4 wOps wReg (wSignedChain m) = true := by
  simp [validSignedChainLock, wSignedChain_sigsOk, wSignedChain_strip, wChain_validChainK, wChain_lockstepOk]

theorem keyrot_loss_agreement_witness :
    blockAt? (stripSigs (wSignedChain 999)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 999
  have hs2 := wSignedChain_strip 1000
  exact keyrot_loss_agreement (n := 4) (σ := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) wBounded wL'
    (R := 1000) (sc := wSignedChain 999) (sc' := wSignedChain 1000)
    (wSignedChain_validK 999) (wSignedChain_validK 1000)
    (by rw [hs1]; exact wChain_head 999) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 999) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem keyrot_loss_finality_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact keyrot_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validK 5) (wSignedChain_validK 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)

theorem keyrot_loss_cross_agreement_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact keyrot_loss_cross_agreement (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validK 5) (wSignedChain_validK 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem keyrot_loss_finality_slot_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact keyrot_loss_finality_slot (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validK 5) (wSignedChain_validK 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hs1, wChain_len]; omega)

theorem sched_loss_agreement_witness :
    blockAt? (stripSigs (wSignedChain 999)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 999
  have hs2 := wSignedChain_strip 1000
  exact sched_loss_agreement (n := 4) (σ := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) wBounded wL'
    (R := 1000) (sc := wSignedChain 999) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 999) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 999) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 999) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem sched_loss_finality_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)

theorem sched_loss_cross_agreement_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_loss_cross_agreement (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem sched_loss_finality_slot_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_loss_finality_slot (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hs1, wChain_len]; omega)

theorem lockstep_loss_agreement_witness :
    blockAt? (stripSigs (wSignedChain 999)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 999
  have hs2 := wSignedChain_strip 1000
  exact lockstep_loss_agreement (n := 4) (σ := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) wBounded wL'
    (R := 1000) (sc := wSignedChain 999) (sc' := wSignedChain 1000)
    (wSignedChain_validLock 999) (wSignedChain_validLock 1000)
    (by rw [hs1]; exact wChain_head 999) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 999) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem lockstep_loss_finality_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact lockstep_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validLock 5) (wSignedChain_validLock 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)

theorem lockstep_loss_cross_agreement_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact lockstep_loss_cross_agreement (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validLock 5) (wSignedChain_validLock 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem lockstep_loss_finality_slot_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact lockstep_loss_finality_slot (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validLock 5) (wSignedChain_validLock 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hs1, wChain_len]; omega)

def wControlled : Nat → Nat → Prop := fun _ _ => False
def wStolen : Nat → Nat → Nat → Prop := fun i j r => (i = 1 ∨ i = 2) ∧ j = 0 ∧ r = 500

theorem wSchedExposed_eq (s r : Nat) :
    schedExposed 4 (fun x => x / 4) wControlled wStolen s r ↔ wExposed s r := by
  constructor
  · intro h
    rcases h with hC | ⟨j, hj, hi, rfl, rfl⟩
    · cases hC
    · refine ⟨?_, rfl⟩
      dsimp only at hj
      have hs4 : s < 4 := by omega
      have hmod : producerForSlot 4 s = s % 4 := rfl
      rw [hmod] at hi
      omega
  · rintro ⟨hs, rfl⟩
    refine Or.inr ⟨0, ?_, ?_, rfl, rfl⟩
    · rcases hs with rfl | rfl <;> decide
    · rcases hs with rfl | rfl <;> decide

open Classical in
theorem wSchedBounded : ExposureBounded 4 3 2 (schedExposed 4 (fun s => s / 4) wControlled wStolen) := by
  intro v
  have hEq : (fun s => ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ schedExposed 4 (fun x => x / 4) wControlled wStolen s r) =
      (fun s => ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ wExposed s r) := by
    funext s
    exact propext ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (wSchedExposed_eq s r).mp h3⟩,
                   fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (wSchedExposed_eq s r).mpr h3⟩⟩
  simp only [hEq]
  exact wBounded v

theorem wSchedExec (Adm : Block → Prop) :
    SigningExecutionOn Adm (schedExposed 4 (fun s => s / 4) wControlled wStolen) wLog wG := by
  refine ⟨?_, (wExec Adm).chain_order, (wExec Adm).id_inj⟩
  intro r r' B B' hB hB' hAB hAB' hSlot hN1 hN2
  exact (wExec Adm).honest_once hB hB' hAB hAB' hSlot
    (fun h => hN1 ((wSchedExposed_eq _ _).mpr h))
    (fun h => hN2 ((wSchedExposed_eq _ _).mpr h))

theorem wSchedClock (Adm : Block → Prop) :
    HonestClockOn Adm 0 (schedExposed 4 (fun s => s / 4) wControlled wStolen) wLog := by
  intro r B hB hAB hN
  exact wClock Adm hB hAB (fun h => hN ((wSchedExposed_eq _ _).mpr h))

theorem wSchedLag (Adm : Block → Prop) :
    HonestLagOn Adm 0 (schedExposed 4 (fun s => s / 4) wControlled wStolen) wLog wG := by
  intro r B hB hAB hBG hN
  exact wLag Adm hB hAB hBG (fun h => hN ((wSchedExposed_eq _ _).mpr h))

theorem sched_exposure_agreement_witness :
    blockAt? (stripSigs (wSignedChain 999)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 999
  have hs2 := wSignedChain_strip 1000
  exact sched_exposure_agreement (n := 4) (σ := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) wSchedBounded wL'
    (R := 1000) (sc := wSignedChain 999) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 999) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 999) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 999) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem sched_exposure_finality_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_exposure_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)

theorem sched_exposure_cross_agreement_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_exposure_cross_agreement (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hs1, wChain_len]; omega) (by rw [hs2, wChain_len]; omega)

theorem sched_exposure_finality_slot_witness :
    blockAt? (stripSigs (wSignedChain 5)) 1 = blockAt? (stripSigs (wSignedChain 1000)) 1 := by
  have hs1 := wSignedChain_strip 5
  have hs2 := wSignedChain_strip 1000
  exact sched_exposure_finality_slot (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (sc := wSignedChain 5) (sc' := wSignedChain 1000)
    (wSignedChain_validSched 5) (wSignedChain_validSched 1000)
    (by rw [hs1]; exact wChain_head 5) (by rw [hs2]; exact wChain_head 1000)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (by rw [hs1]; exact wChain_tip 5) (by rw [hs2]; exact wChain_tip 1000)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (by rw [hs1]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hs2]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hs1, wChain_len]; omega)

theorem wSignedDeclared_wBlk (k : Nat) : SignedDeclared 4 wOps wReg (wBlk k) :=
  ⟨k, by simp [wOps, wBlk]⟩

theorem wSchedAdmissible_wBlk (k : Nat) :
    SchedAdmissible 4 (fun s => s / 4) wOps wReg (wBlk k) :=
  ⟨wSignedDeclared_wBlk k, by simp [wBlk]⟩

theorem sched_exposure_certified_agreement_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 998 ++ [wBlk 999]) = wChain 999 := (wChain_succ 998).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := sched_exposure_certified_agreement (n := 4) (σ := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) wSchedBounded wL'
    (R := 1000) (cl := wClaim 998) (cl' := wClaim 999)
    (s₁ := wBlk 999) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 999) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 998 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 999, trivial⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 1000, trivial⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 998) (c' := wChain 999)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 998)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 999)
    (by rw [hL]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, wChain_len]; omega) (by rw [hR, wChain_len]; omega)
  simpa [hL, hR] using hRes

theorem sched_exposure_certified_finality_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := sched_exposure_certified_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 5, trivial⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 1000, trivial⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 4)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by dsimp [wBlk]; omega)
  simpa [hL, hR] using hRes

theorem sched_exposure_certified_cross_agreement_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := sched_exposure_certified_cross_agreement (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 5, trivial⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 1000, trivial⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 4)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, wChain_len]; omega) (by rw [hR, wChain_len]; omega)
  simpa [hL, hR] using hRes

theorem sched_exposure_certified_finality_slot_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := sched_exposure_certified_finality_slot (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (ops := wOps) (registry := wReg) (Controlled := wControlled) (Stolen := wStolen) (Formed := fun _ => True)
    (wSchedExec _) (wSchedClock _) (wSchedLag _) wLagLt wSchedBounded wL'
    (R := 5) (R' := 1000) (cl := wClaim 4) (cl' := wClaim 999)
    (s₁ := wBlk 5) (s₁' := wBlk 1000) (srest := []) (srest' := [])
    (sTip := wBlk 5) (sTip' := wBlk 1000)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 4 u hu1 hu2)
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide) (fun u hu1 hu2 => windowCount_extend_ge 999 u hu1 hu2)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 5, trivial⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨wSchedAdmissible_wBlk 1000, trivial⟩)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 4)
    (wChain_groundedHistorySched _ (fun k => ⟨wSignedDeclared_wBlk k, trivial⟩) 999)
    (by rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (h := 1) (by rw [hL, wChain_len]; omega)
  simpa [hL, hR] using hRes

/-! ## TS Certified & Deployed Witnesses (8 theorems) -/

def wTSSigOps : MoltPetit.SigOps :=
  { sign := fun _ s _ _ _ => if s == 0 then 0 else 1
    verify := fun pk s _ _ _ sig =>
      decide (0 ≤ s) && decide (pk = s % 4) &&
      ((decide (s = 0) && decide (sig = 0)) || (decide (0 < s) && (decide (sig = 1) || decide (sig = 2))))
    keyFor := fun i _ => i
    blockId := fun s _ _ _ _ _ => s }

def wTSCertOps (allowed : Int) : MoltPetit.CertOps :=
  { verify := fun cert => decide (cert = allowed)
    claim := fun cert => toTSClaim (wClaimFast cert.toNat)
    certFor := fun _ => allowed
    tipSig := fun cert => if cert == 0 then 0 else 1 }

theorem wTSSigned_wBlk (k : Nat) : TSSigned 4 wTSSigOps (wBlk k) := by
  refine ⟨if k = 0 then 0 else 1, ?_⟩
  cases k with
  | zero => decide
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j)]
    have hm : producerForSlot 4 (j + 1) = (j + 1) % 4 := rfl
    dsimp [wTSSigOps, wBlk]
    rw [hm]
    simp only [Int.natCast_mod, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by simp⟩, Or.inr ⟨by omega, Or.inl (by decide)⟩⟩

theorem wTSFormed_wBlk (k : Nat) : TSFormed 4 wTSSigOps wG (wBlk k) := by
  induction k with
  | zero => exact TSFormed.genesis
  | succ j ih =>
    refine TSFormed.step (ps := if j = 0 then 0 else 1) ih ?_ (by simp [wBlk]) rfl
    cases j with
    | zero => unfold TSSigOn; decide
    | succ a =>
      rw [if_neg (Nat.succ_ne_zero a)]
      have hm : producerForSlot 4 (a + 1) = (a + 1) % 4 := rfl
      dsimp [TSSigOn, wTSSigOps, wBlk]
      rw [hm]
      simp only [Int.natCast_mod, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by simp⟩, Or.inr ⟨by omega, Or.inl (by decide)⟩⟩

theorem wTSTipSigned (m : Nat) (hm : 1 ≤ m) :
    TSTipSigned 4 wTSSigOps wG (wClaim m) ((wTSCertOps m).tipSig m) := by
  refine ⟨wBlk m, rfl, rfl, rfl, wTSFormed_wBlk m, ?_⟩
  have hm0 : ((m : Int) == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Int.natCast_eq_zero]
    omega
  have hMod : producerForSlot 4 m = m % 4 := rfl
  dsimp [TSSigOn, wTSCertOps, wTSSigOps, wBlk]
  rw [hm0, hMod]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mod, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, by simp⟩, Or.inr ⟨by omega, Or.inl (by decide)⟩⟩

theorem tsVC_4 : MoltPetit.validateCertifiedChain 4 wTSSigOps (wTSCertOps 4)
    (.cc 4 (toTSSigned [{ block := wBlk 5, sig := 1 }])) = true := by decide
theorem tsVC_998 : MoltPetit.validateCertifiedChain 4 wTSSigOps (wTSCertOps 998)
    (.cc 998 (toTSSigned [{ block := wBlk 999, sig := 1 }])) = true := by decide
theorem tsVC_999 : MoltPetit.validateCertifiedChain 4 wTSSigOps (wTSCertOps 999)
    (.cc 999 (toTSSigned [{ block := wBlk 1000, sig := 2 }])) = true := by decide

theorem tsVD_4 : MoltPetit.validateDeployed 4 5 2 0 wTSSigOps (wTSCertOps 4)
    (.cc 4 (toTSSigned [{ block := wBlk 5, sig := 1 }])) = true := by decide
theorem tsVD_998 : MoltPetit.validateDeployed 4 1000 2 0 wTSSigOps (wTSCertOps 998)
    (.cc 998 (toTSSigned [{ block := wBlk 999, sig := 1 }])) = true := by decide
theorem tsVD_999 : MoltPetit.validateDeployed 4 1000 2 0 wTSSigOps (wTSCertOps 999)
    (.cc 999 (toTSSigned [{ block := wBlk 1000, sig := 2 }])) = true := by decide

theorem ts_timed_certified_agreement_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 998 ++ [wBlk 999]) = wChain 999 := (wChain_succ 998).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_timed_certified_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 1000)
    (sigOps := wTSSigOps) (Formed := fun _ => True)
    (wExec _) (wClock _) wBounded wL'
    (certOps := wTSCertOps 998) (certOps' := wTSCertOps 999)
    (h := 998) (h' := 999)
    (sc := [{ block := wBlk 999, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 998, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 998⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999⟩)
    tsVC_998 tsVC_999
    rfl rfl rfl rfl (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (cl := wClaim 998) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 998) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 998)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
    (by dsimp only [stripSigs, List.map]; rw [hR, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_timed_certified_finality_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_timed_certified_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000)
    (sigOps := wTSSigOps) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999⟩)
    tsVC_4 tsVC_999
    rfl rfl rfl rfl (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (k := 1) (by dsimp [wBlk]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_timed_certified_cross_agreement_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_timed_certified_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000)
    (sigOps := wTSSigOps) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999⟩)
    tsVC_4 tsVC_999
    rfl rfl rfl rfl (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
    (by dsimp only [stripSigs, List.map]; rw [hR, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_timed_certified_finality_slot_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_timed_certified_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000)
    (sigOps := wTSSigOps) (Formed := fun _ => True)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999⟩)
    tsVC_4 tsVC_999
    rfl rfl rfl rfl (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [wBlk]; omega) (by dsimp [wBlk]; omega)
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, trivial⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [wBlk]; omega)
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_deployed_agreement_witness :
    blockAt? (wChain 999) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 998 ++ [wBlk 999]) = wChain 999 := (wChain_succ 998).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_deployed_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 1000) (R' := 1000) (sigOps := wTSSigOps)
    (wExec _) (wClock _) wBounded wL' (Δ := 2) (now := 1000) (now' := 1000) (lead := 0)
    (by omega) (by omega)
    (certOps := wTSCertOps 998) (certOps' := wTSCertOps 999)
    (h := 998) (h' := 999)
    (sc := [{ block := wBlk 999, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 998, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 998,
      wTSTipSigned 998 (by omega)⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999,
      wTSTipSigned 999 (by omega)⟩)
    tsVD_998 tsVD_999
    (cl := wClaim 998) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 998) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 998)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 999) (R := 1000) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
    (by dsimp only [stripSigs, List.map]; rw [hR, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_deployed_finality_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_deployed_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000) (sigOps := wTSSigOps)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4,
      wTSTipSigned 4 (by omega)⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999,
      wTSTipSigned 999 (by omega)⟩)
    tsVD_4 tsVD_999
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hL, hR, wChain_tipHeightD 5, wChain_tipHeightD 1000]; omega)
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_tipHeightD 5])
  simpa [stripSigs, hL, hR] using hRes

theorem ts_deployed_cross_agreement_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_deployed_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000) (sigOps := wTSSigOps)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4,
      wTSTipSigned 4 (by omega)⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999,
      wTSTipSigned 999 (by omega)⟩)
    tsVD_4 tsVD_999
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
    (by dsimp only [stripSigs, List.map]; rw [hR, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

theorem ts_deployed_finality_slot_witness :
    blockAt? (wChain 5) 1 = blockAt? (wChain 1000) 1 := by
  have hL : (wChain 4 ++ [wBlk 5]) = wChain 5 := (wChain_succ 4).symm
  have hR : (wChain 999 ++ [wBlk 1000]) = wChain 1000 := (wChain_succ 999).symm
  have hRes := ts_deployed_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4) (by decide)
    (exposed := wExposed) (log := wLog) (G := wG) (R := 5) (R' := 1000) (sigOps := wTSSigOps)
    (wExec _) (wClock _) (wLag _) wLagLt wBounded wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := wTSCertOps 4) (certOps' := wTSCertOps 999)
    (h := 4) (h' := 999)
    (sc := [{ block := wBlk 5, sig := 1 }]) (sc' := [{ block := wBlk 1000, sig := 2 }])
    (fun _ => ⟨wClaim 4, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4,
      wTSTipSigned 4 (by omega)⟩)
    (fun _ => ⟨wClaim 999, by simp [wTSCertOps, wClaimFast_eq],
      wChain_groundedCert _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999,
      wTSTipSigned 999 (by omega)⟩)
    tsVD_4 tsVD_999
    (cl := wClaim 4) (cl' := wClaim 999)
    (by simp [wTSCertOps, wClaimFast_eq]) (by simp [wTSCertOps, wClaimFast_eq])
    (c := wChain 4) (c' := wChain 999)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 4)
    (wChain_groundedHistory _ (fun k _ => ⟨wTSSigned_wBlk k, wTSFormed_wBlk k⟩) 999)
    (by dsimp only [stripSigs, List.map]; rw [hL]; exact wAvail (m := 5) (R := 5) (by omega))
    (by dsimp only [stripSigs, List.map]; rw [hR]; exact wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp only [stripSigs, List.map]
        rw [hL, hR, show tipSlotD (wChain 5) = 5 by simp [tipSlotD, wChain_tip 5, wBlk],
          show tipSlotD (wChain 1000) = 1000 by simp [tipSlotD, wChain_tip 1000, wBlk]]
        omega)
    (k := 1) (by dsimp only [stripSigs, List.map]; rw [hL, wChain_len]; omega)
  simpa [stripSigs, hL, hR] using hRes

/-! ## Real-Attacker Witnesses with Fork at Exposed Slot 9 (2 theorems) -/

/-- Attacker's block `aE` at exposed slot `9`, with height `9`, parent `wBlk 8`, and distinct `id = 999`. -/
def aE : Block :=
  { slot := 9, height := 9, prev := some 8, id := 999, contentsHash := 1, keyIndex := 9 / 4 }

/-- Finite timed log cut off after slot `9`: slots `1..8` sign `wBlk r`, slot `9` signs both `wBlk 9` and `aE`. -/
def aLog : TimedLog :=
  fun r =>
    if 1 ≤ r ∧ r ≤ 8 then {wBlk r}
    else if r = 9 then {wBlk 9, aE}
    else ∅

/-- Only slot `9` is exposed, at real time `9` when both `wBlk 9` and `aE` are signed. -/
def aExposed : Exposure := fun s r => s = 9 ∧ r = 9

theorem aLog_mem_iff {r : Nat} {B : Block} :
    B ∈ aLog r ↔ (1 ≤ r ∧ r ≤ 8 ∧ B = wBlk r) ∨ (r = 9 ∧ (B = wBlk 9 ∨ B = aE)) := by
  unfold aLog
  split_ifs with h1 h2
  · simp [h1.1, h1.2, show r ≠ 9 by omega]
  · simp [h2]
  · constructor
    · intro hB; simp at hB
    · rintro (⟨ha, hb, _⟩ | ⟨rfl, _⟩)
      · exact (h1 ⟨ha, hb⟩).elim
      · exact (h2 rfl).elim

theorem aSignedEver_cases {C : Block} (hC : SignedEver aLog wG C) :
    (∃ k ≤ 9, C = wBlk k ∧ (1 ≤ k → C ∈ aLog k)) ∨ C = aE := by
  rcases hC with rfl | ⟨r, hr⟩
  · exact Or.inl ⟨0, by omega, rfl, fun h => by omega⟩
  · rcases aLog_mem_iff.mp hr with ⟨h1, h8, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact Or.inl ⟨r, by omega, rfl, fun _ => hr⟩
    · exact Or.inl ⟨9, by omega, rfl, fun _ => hr⟩
    · exact Or.inr rfl

theorem aExec (Adm : Block → Prop) : SigningExecutionOn Adm aExposed aLog wG where
  honest_once := by
    intro r r' B B' hB hB' _ _ hSlot hUnexp _
    rcases aLog_mem_iff.mp hB with ⟨h1, h8, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases aLog_mem_iff.mp hB' with ⟨h1', h8', rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have hrr : r = r' := by simpa [wBlk] using hSlot
      subst hrr; rfl
    · have hrr : r = 9 := by simpa [wBlk] using hSlot
      omega
    · have hrr : r = 9 := by simpa [wBlk, aE] using hSlot
      omega
    · have hrr : 9 = r' := by simpa [wBlk] using hSlot
      omega
    · exfalso; apply hUnexp; exact ⟨rfl, rfl⟩
    · exfalso; apply hUnexp; exact ⟨rfl, rfl⟩
    · have hrr : 9 = r' := by simpa [wBlk, aE] using hSlot
      omega
    · exfalso; apply hUnexp; exact ⟨rfl, rfl⟩
    · exfalso; apply hUnexp; exact ⟨rfl, rfl⟩
  chain_order := by
    intro r B C hB _ hC _ hPrev
    have hBprev : 1 ≤ r ∧ r ≤ 9 ∧ B.prev = some (r - 1) := by
      rcases aLog_mem_iff.mp hB with ⟨h1, h8, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact ⟨h1, by omega, by dsimp [wBlk]; simp [show r ≠ 0 by omega]⟩
      · exact ⟨by omega, by omega, by decide⟩
      · exact ⟨by omega, by omega, rfl⟩
    rw [hBprev.2.2] at hPrev
    injection hPrev with hCid
    rcases aSignedEver_cases hC with ⟨k, hk9, rfl, hkLog⟩ | rfl
    · have hkeq : k = r - 1 := by dsimp [wBlk] at hCid; exact hCid.symm
      subst hkeq
      by_cases hk0 : r - 1 = 0
      · rw [hk0]; exact Or.inl rfl
      · exact Or.inr ⟨r - 1, by omega, hkLog (by omega)⟩
    · dsimp [aE] at hCid; omega
  id_inj := by
    intro B B' hB hB' _ _ hId
    rcases aSignedEver_cases hB with ⟨k, hk9, rfl, _⟩ | rfl <;>
    rcases aSignedEver_cases hB' with ⟨k', hk9', rfl, _⟩ | rfl
    · have hkk : k = k' := by simpa [wBlk] using hId
      subst hkk; rfl
    · dsimp [wBlk, aE] at hId; omega
    · dsimp [wBlk, aE] at hId; omega
    · rfl

theorem aClock (Adm : Block → Prop) : HonestClockOn Adm 0 aExposed aLog := by
  intro r B hB _ _
  rcases aLog_mem_iff.mp hB with ⟨h1, h8, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · dsimp [wBlk]; omega
  · dsimp [wBlk]; omega
  · dsimp [aE]; omega

theorem aLag (Adm : Block → Prop) : HonestLagOn Adm 0 aExposed aLog wG := by
  intro r B hB _ _ _
  rcases aLog_mem_iff.mp hB with ⟨h1, h8, rfl⟩ | ⟨rfl, rfl | rfl⟩
  · dsimp [wBlk]; omega
  · dsimp [wBlk]; omega
  · dsimp [aE]; omega

open Classical in
theorem aBounded : ExposureBounded 4 3 2 aExposed := by
  intro v
  have hSub :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ aExposed s r) ⊆ {9} := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rcases hs.2 with ⟨r, _, _, hs9, _⟩
    simp [hs9]
  have hCard := Finset.card_le_card hSub
  have hOne : ({9} : Finset Nat).card = 1 := by decide
  have hMax : maxByzantine 4 = 1 := by decide
  omega

open Classical in
theorem aWindowCounts9 (v : Nat) (hv1 : 6 ≤ v) (hv2 : v ≤ 9) :
    ((Finset.Ico v (v + 4)).filter fun s =>
      ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ aExposed s r).card = maxByzantine 4 := by
  have hEq :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ aExposed s r) = {9} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨_, r, _, _, hs9, _⟩; exact hs9
    · rintro rfl; exact ⟨⟨by omega, by omega⟩, 9, by omega, by omega, rfl, rfl⟩
  rw [hEq]
  decide

open Classical in
/-- Real-attacker joint cross-time finality witness for `thm_timed_light_client_finality`:
honest prefix `0..7`, two-block suffixes `[8, 9]` vs `[8, aE]` (`aE.id = 999`) forking at
exposed slot `9` (`aExposed 9 9`), counted as `1 = maxByzantine 4` in every window `[v, v+4)`
containing `9` (`6 ≤ v ≤ 9`), agreeing at `h = H - n = 5` across `R = 9`, `R' = 11`. -/
theorem timed_light_client_attacker_finality_witness :
    let cHon := wChain 7 ++ [wBlk 8, wBlk 9]
    let cAtt := wChain 7 ++ [wBlk 8, aE]
    aExposed 9 9 ∧
    wBlk 9 ∈ aLog 9 ∧ aE ∈ aLog 9 ∧ wBlk 9 ≠ aE ∧
    cHon ≠ cAtt ∧
    (∀ v, 6 ≤ v → v ≤ 9 →
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ aExposed s r).card = maxByzantine 4) ∧
    blockAt? cHon 5 = blockAt? cAtt 5 := by
  dsimp only
  have hExp9 : aExposed 9 9 := ⟨rfl, rfl⟩
  have hLogH : wBlk 9 ∈ aLog 9 := aLog_mem_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hLogA : aE ∈ aLog 9 := aLog_mem_iff.mpr (Or.inr ⟨rfl, Or.inr rfl⟩)
  have hBlkNe : wBlk 9 ≠ aE := by
    intro h
    have hid := congrArg Block.id h
    dsimp [wBlk, aE] at hid
    omega
  have hChainNe : wChain 7 ++ [wBlk 8, wBlk 9] ≠ wChain 7 ++ [wBlk 8, aE] := by
    intro h
    have hLast := congrArg List.getLast? h
    simp only [List.getLast?_append] at hLast
    have hEq : some (wBlk 9) = some aE := hLast
    injection hEq with hB
    exact hBlkNe hB
  have hAvailH : ∀ B ∈ wChain 7 ++ [wBlk 8, wBlk 9], AvailableAt aLog wG B 9 := by
    intro B hB
    rcases List.mem_append.mp hB with h7 | hsfx
    · rcases wChain_mem_iff.mp h7 with ⟨k, hk7, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsfx
      rcases hsfx with rfl | rfl
      · exact Or.inr ⟨8, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
      · exact Or.inr ⟨9, by omega, hLogH⟩
  have hAvailA : ∀ B ∈ wChain 7 ++ [wBlk 8, aE], AvailableAt aLog wG B 11 := by
    intro B hB
    rcases List.mem_append.mp hB with h7 | hsfx
    · rcases wChain_mem_iff.mp h7 with ⟨k, hk7, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsfx
      rcases hsfx with rfl | rfl
      · exact Or.inr ⟨8, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
      · exact Or.inr ⟨9, by omega, hLogA⟩
  have hAgree := exposure_certified_finality_on (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (Signed := fun _ => True) (exposed := aExposed) (log := aLog) (G := wG)
    (aExec _) (aClock _) (aLag _) wLagLt aBounded wL'
    (R := 9) (R' := 11) (cl := wClaim 7) (cl' := wClaim 7)
    (s₁ := wBlk 8) (s₁' := wBlk 8) (srest := [wBlk 9]) (srest' := [aE])
    (sTip := wBlk 9) (sTip' := aE)
    rfl rfl
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide)
    (fun u hu1 hu2 => by
      have hu : u = 5 ∨ u = 6 := by dsimp [wClaim, wBlk, aE] at hu1 hu2; omega
      rcases hu with rfl | rfl <;> (rw [← wClaimFast_eq 7]; decide))
    ⟨rfl, by simp [wClaim, wBlk]⟩ (by decide)
    (fun u hu1 hu2 => by
      have hu : u = 5 ∨ u = 6 := by dsimp [wClaim, wBlk, aE] at hu1 hu2; omega
      rcases hu with rfl | rfl <;> (rw [← wClaimFast_eq 7]; decide))
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [wBlk]; omega) (by dsimp [aE]; omega)
    (c := wChain 7) (c' := wChain 7)
    (wChain_groundedHistory _ (fun _ _ => trivial) 7)
    (wChain_groundedHistory _ (fun _ _ => trivial) 7)
    hAvailH hAvailA
    (by dsimp [wBlk, aE]; omega)
    (h := 5) (by dsimp [wBlk]; omega)
  exact ⟨hExp9, hLogH, hLogA, hBlkNe, hChainNe, aWindowCounts9, hAgree⟩

def aSignedHon : SignedChain Nat := wSignedChain 9
def aSignedAtt : SignedChain Nat := (wChain 8 ++ [aE]).map fun B => { block := B, sig := B.slot }

/-- Real-attacker joint cross-time finality witness for `thm_keyrot_loss_finality` on the
same `[0..8, wBlk 9]` vs `[0..8, aE]` fork at exposed slot `9`, agreeing at `h = 5`. -/
theorem keyrot_loss_attacker_finality_witness :
    stripSigs aSignedHon ≠ stripSigs aSignedAtt ∧
    blockAt? (stripSigs aSignedHon) 5 = blockAt? (stripSigs aSignedAtt) 5 := by
  have hs1 : stripSigs aSignedHon = wChain 9 := wSignedChain_strip 9
  have hs2 : stripSigs aSignedAtt = wChain 8 ++ [aE] := by
    simp [aSignedAtt, stripSigs, Function.comp_def]
  have hNe : stripSigs aSignedHon ≠ stripSigs aSignedAtt := by
    intro h
    have hLast := congrArg List.getLast? h
    rw [hs1, hs2, wChain_tip 9, List.getLast?_append] at hLast
    have hEq : some (wBlk 9) = some aE := hLast
    injection hEq with hB
    have hid := congrArg Block.id hB
    dsimp [wBlk, aE] at hid
    omega
  have hValid1 : validSignedChainK 4 wOps wReg aSignedHon = true := wSignedChain_validK 9
  have hValid2 : validSignedChainK 4 wOps wReg aSignedAtt = true := by decide
  have hHead1 : blockAt? (stripSigs aSignedHon) 0 = some wG := by rw [hs1]; exact wChain_head 9
  have hHead2 : blockAt? (stripSigs aSignedAtt) 0 = some wG := by
    rw [hs2]; decide
  have hTip1 : (stripSigs aSignedHon).getLast? = some (wBlk 9) := by rw [hs1]; exact wChain_tip 9
  have hTip2 : (stripSigs aSignedAtt).getLast? = some aE := by
    rw [hs2, List.getLast?_append]; rfl
  have hAvail1 : ∀ B ∈ stripSigs aSignedHon, AvailableAt aLog wG B 9 := by
    rw [hs1]
    intro B hB
    rcases wChain_mem_iff.mp hB with ⟨k, hk9, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl rfl
    · by_cases hk9' : k = 9
      · subst hk9'; exact Or.inr ⟨9, by omega, aLog_mem_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
      · exact Or.inr ⟨k, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  have hAvail2 : ∀ B ∈ stripSigs aSignedAtt, AvailableAt aLog wG B 11 := by
    rw [hs2]
    intro B hB
    rcases List.mem_append.mp hB with h8 | hE
    · rcases wChain_mem_iff.mp h8 with ⟨k, hk8, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, aLog_mem_iff.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
    · simp only [List.mem_singleton] at hE
      subst hE
      exact Or.inr ⟨9, by omega, aLog_mem_iff.mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
  have hAgree := keyrot_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    (ops := wOps) (registry := wReg) (Formed := fun _ => True)
    (aExec _) (aClock _) (aLag _) wLagLt aBounded wL'
    (R := 9) (R' := 11) (sc := aSignedHon) (sc' := aSignedAtt)
    hValid1 hValid2 hHead1 hHead2
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    hTip1 hTip2
    (by dsimp [wBlk]; omega) (by dsimp [aE]; omega)
    hAvail1 hAvail2
    (by dsimp [wBlk, aE]; omega)
    (h := 5) (by dsimp [wBlk]; omega)
  exact ⟨hNe, hAgree⟩

end CrossTimeWitness

end MoltPetit.Model
