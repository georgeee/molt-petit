import Spec.Model
import MoltPetit.Model.Soundness
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.LivenessSync

/-!
# MoltPetit — timed synchronous run core

Core definitions, structures, active selection `sel`, timing lemmas,
`HonestClockOn` derivation, `produceBlock_indep`, and precondition
bridge lemmas for `liveness_global_timed`.
-/

namespace MoltPetit.Model

/-! ## Run-core helpers (`honestOf`, `sigSlot`, `Accepted`, `recordSet`, `RunChainInv`) -/
-- (`ModeSpec`, `ModeSpecOk`, `TimedRunCore`, `selCond`, `sel`, `postChain`, `preChain`,
-- `produced`, `HonestPart`, and `TimedSyncRun` are defined in `Spec.Model`.)

open Classical in
/-- Restrict `ownerOf` to owners connected at slot `s`. -/
noncomputable def TimedRunCore.honestOf {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (s i : Nat) : Option r.Owner :=
  match r.ownerOf i with
  | some p => if r.inNet p s then some p else none
  | none => none

open Classical in
/-- Earliest real slot at which `B` was logged (0 for genesis `G`). -/
noncomputable def sigSlot (log : TimedLog) (G B : Block) : Nat :=
  if B = G then 0 else sInf { r : Nat | B ∈ log r }

/-- Chain admissibility predicate at observation slot `now` (static validity, recency, and availability by `now + 1`; does not assert that a node holds `c`). -/
def TimedRunCore.Accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  now ≤ tipSlotD c + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD c) ∧
  (∀ B ∈ c, AvailableAt r.log r.G B (now + 1))

/-- Safety-only counterpart of `TimedRunCore.Accepted` for `TimedSafetyRun`. -/
def TimedSafetyRun.Accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  now ≤ tipSlotD c + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD c) ∧
  (∀ B ∈ c, AvailableAt r.log r.G B (now + 1))

/-- Set of blocks stamped `s` appearing on some chain admissible at some `now` (plus genesis at slot `0`). -/
def TimedRunCore.recordSet {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (s : Nat) : Set Block :=
  { B | B.slot = s ∧ ∃ now c, r.Accepted now c ∧ B ∈ c } ∪ (if s = 0 then {r.G} else ∅)

/-- Per-chain invariant preserved by `sel`, `preChain`, and `postChain`. -/
def RunChainInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (record : SlotRecord) (now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD c ≤ now ∧
  ChainInRecord record c

/-! ## Timing, production slot, and `HonestClockOn` lemmas -/

/-- Under `hT`, `pre p s / K ≤ s` for every `1 ≤ s` (`TimedSafetyRun`). -/
lemma safety_pre_div_le {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ)
    (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    r.pre p s / r.K ≤ s := by
  have hT := r.hT
  have hHi := r.hPreHi p s hs
  have hMod := Nat.div_add_mod (r.pre p s) r.K
  by_contra hGt
  have hGe : s + 1 ≤ r.pre p s / r.K := by omega
  have hMul : r.K * (s + 1) ≤ r.K * (r.pre p s / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 1) = s * r.K + r.K := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  omega

/-- Under `hT`, `pre p s / K ≤ s` for every `1 ≤ s`. -/
lemma pre_div_le {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    r.pre p s / r.K ≤ s :=
  safety_pre_div_le r.toSafetyRun p s hs

/-- Under `hT`, any tick `τ ≤ pre p s + d_net` satisfies `τ / K ≤ s` for `1 ≤ s`
    (`TimedSafetyRun`). -/
lemma safety_tau_div_le_of_le_pre_add_dnet {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ)
    (p : r.Owner) (s τ : Nat) (hs : 1 ≤ s) (hτ : τ ≤ r.pre p s + r.d_net) :
    τ / r.K ≤ s := by
  have hT := r.hT
  have hHi := r.hPreHi p s hs
  have hMod := Nat.div_add_mod τ r.K
  by_contra hGt
  have hGe : s + 1 ≤ τ / r.K := by omega
  have hMul : r.K * (s + 1) ≤ r.K * (τ / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 1) = s * r.K + r.K := by
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  omega

/-- Under `hT`, any tick `τ ≤ pre p s + d_net` satisfies `τ / K ≤ s` for `1 ≤ s`. -/
lemma tau_div_le_of_le_pre_add_dnet {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (p : r.Owner) (s τ : Nat) (hs : 1 ≤ s) (hτ : τ ≤ r.pre p s + r.d_net) :
    τ / r.K ≤ s :=
  safety_tau_div_le_of_le_pre_add_dnet r.toSafetyRun p s τ hs hτ

/-- Under `(T)`, `post p s / K ≤ s + 1` for every `1 ≤ s` (`TimedSafetyRun`). -/
lemma safety_post_div_le {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ)
    (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    r.post p s / r.K ≤ s + 1 := by
  have hT := r.hT
  have hHi := r.hPostHi p s hs
  have hMod := Nat.div_add_mod (r.post p s) r.K
  by_contra hGt
  have hGe : s + 2 ≤ r.post p s / r.K := by omega
  have hMul : r.K * (s + 2) ≤ r.K * (r.post p s / r.K) := Nat.mul_le_mul_left r.K hGe
  have hExpand : r.K * (s + 2) = (s + 1) * r.K + r.K := by
    rw [Nat.mul_comm, show s + 2 = (s + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

/-- Under `(T)`, `post p s / K ≤ s + 1` for every `1 ≤ s`. -/
lemma post_div_le {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ)
    (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    r.post p s / r.K ≤ s + 1 :=
  safety_post_div_le r.toSafetyRun p s hs

/-- Under `(T)` and `hPreLo`, `s ≤ pre p s / K + ⌈σ_t / K⌉` (`TimedSafetyRun`). -/
lemma safety_slot_le_pre_div_add_ceil {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    s ≤ r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K := by
  have hT := r.hT
  have hK : 0 < r.K := by omega
  have hLo := r.hPreLo p s hs
  have hModPre := Nat.div_add_mod (r.pre p s) r.K
  have hRemPre := Nat.mod_lt (r.pre p s) hK
  have hModCeil := Nat.div_add_mod (r.σ_t + r.K - 1) r.K
  have hRemCeil := Nat.mod_lt (r.σ_t + r.K - 1) hK
  by_contra hGt
  have hGe : r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1 ≤ s := by omega
  have hMul : r.K * (r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1) ≤ r.K * s :=
    Nat.mul_le_mul_left r.K hGe
  have hComm : r.K * s = s * r.K := Nat.mul_comm r.K s
  have hDist :
      r.K * (r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K + 1) =
      r.K * (r.pre p s / r.K) + r.K * ((r.σ_t + r.K - 1) / r.K) + r.K := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- Under `(T)` and `hPreLo`, `s ≤ pre p s / K + ⌈σ_t / K⌉`. -/
lemma slot_le_pre_div_add_ceil {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    s ≤ r.pre p s / r.K + (r.σ_t + r.K - 1) / r.K :=
  safety_slot_le_pre_div_add_ceil r.toSafetyRun p s hs

/-- Under `(T)` (`σ_t + 1 ≤ K`), `s ≤ pre p s / K + 1`. -/
lemma slot_le_pre_div_add_one {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (p : r.Owner) (s : Nat) (hs : 1 ≤ s) :
    s ≤ r.pre p s / r.K + 1 := by
  have hCeil := slot_le_pre_div_add_ceil r p s hs
  have hT := r.hT
  have hMod := Nat.div_add_mod (r.σ_t + r.K - 1) r.K
  have hLe1 : (r.σ_t + r.K - 1) / r.K ≤ 1 := by
    by_contra hGt
    have hGe : 2 ≤ (r.σ_t + r.K - 1) / r.K := by omega
    have hMul : r.K * 2 ≤ r.K * ((r.σ_t + r.K - 1) / r.K) := Nat.mul_le_mul_left r.K hGe
    omega
  omega

/-- Any honestly produced block at slot `s` carries stamp `s ≥ 1`, differs from genesis,
    and pins `p` as the owner of `producerForSlot n s`. -/
lemma produced_slot_eq {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ)
    {p : r.Owner} {s : Nat} {B : Block}
    (hProd : r.produced p s = some B) :
    B.slot = s ∧ 1 ≤ s ∧ B ≠ r.G ∧ r.ownerOf (producerForSlot n s) = some p := by
  unfold TimedRunCore.produced at hProd
  split_ifs at hProd with hCond
  rcases hCond with ⟨hs, _, hOwn⟩
  unfold produceBlock? at hProd
  simp only [↓reduceIte] at hProd
  cases hLast : (r.preChain p s).getLast? with
  | none => simp [hLast] at hProd
  | some tip =>
    simp only [hLast] at hProd
    split_ifs at hProd
    injection hProd with hEq
    subst hEq
    refine ⟨rfl, hs, ?_, hOwn⟩
    intro hG
    have hSlot : (nextBlock s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s (r.preChain p s)) tip).slot = r.G.slot :=
      congrArg Block.slot hG
    simp [nextBlock, TimedRunCore.G, genesisBlock] at hSlot
    omega

/-- Sub-slot delivery: under `hT`, an in-time (`¬ outOfT s`) honest block produced at `s ≥ 1`
    arrives in `recvPost v s` for every node `v` connected at `s`. -/
lemma timing_implies_delivery {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) {p : r.Owner} {s : Nat} {b : Block}
    (hs : 1 ≤ s) (hOut : ¬ r.outOfT s) (hProd : r.produced p s = some b) :
    ∀ (v : r.Owner), r.inNet v s → r.preChain p s ++ [b] ∈ r.recvPost v s := by
  intro v hv
  refine r.hNet p s b hs hOut hProd v s hv ?_
  have hT := r.hT
  have hPre := r.hPreHi p s hs
  have hPost := r.hPostLo v s hs
  have hSucc : (s + 1) * r.K = s * r.K + r.K := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Any honestly produced block at slot `s` carries stamp `s ≥ 1`, differs from genesis,
    and pins `p` as the owner of `producerForSlot n s` (`TimedSafetyRun`). -/
lemma safety_produced_slot_eq {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ)
    {p : r.Owner} {s : Nat} {B : Block}
    (hProd : r.produced p s = some B) :
    B.slot = s ∧ 1 ≤ s ∧ B ≠ r.G ∧ r.ownerOf (producerForSlot n s) = some p := by
  unfold TimedSafetyRun.produced safetyProduced at hProd
  split_ifs at hProd with hCond
  rcases hCond with ⟨hs, _, hOwn⟩
  unfold produceBlock? at hProd
  simp only [↓reduceIte] at hProd
  cases hLast : (safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p s).getLast? with
  | none => simp [hLast] at hProd
  | some tip =>
    simp only [hLast] at hProd
    split_ifs at hProd
    injection hProd with hEq
    subst hEq
    refine ⟨rfl, hs, ?_, hOwn⟩
    intro hG
    have hSlot : (nextBlock s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s
          (safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p s)) tip).slot = r.G.slot :=
      congrArg Block.slot hG
    simp [nextBlock, TimedSafetyRun.G, genesisBlock] at hSlot
    omega

/-- Derived honest-clock bound for `TimedSafetyRun`: unexposed admissible blocks passing
    `spec.blockFilter` have stamp at most `⌈σ_t / K⌉` ahead of their signing slot. -/
theorem safetyRun_honestClockOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ) :
    HonestClockOn (fun B => r.Adm B ∧ spec.blockFilter B)
      ((r.σ_t + r.K - 1) / r.K) r.exposed r.log := by
  intro r_sig B hLog hAdmFilt hUnexp
  by_cases hG : B = r.G
  · subst hG
    simp [TimedSafetyRun.G, genesisBlock]
  · obtain ⟨p, s, τ, hProd, hPreLe, _hτLe, hDiv⟩ :=
      r.hUnforge r_sig B hLog hAdmFilt.1 hAdmFilt.2 hG hUnexp
    obtain ⟨hSlot, hs, _, _⟩ := safety_produced_slot_eq r hProd
    have hPreDiv : r.pre p s / r.K ≤ τ / r.K := Nat.div_le_div_right hPreLe
    have hCeil := safety_slot_le_pre_div_add_ceil r p s hs
    omega

/-- Derived honest-clock bound: unexposed admissible blocks satisfying `spec.blockFilter`
    have stamp at most `⌈σ_t / K⌉` ahead of their signing slot. -/
theorem timedRun_honestClockOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ) :
    HonestClockOn (fun B => r.Adm B ∧ spec.blockFilter B)
      ((r.σ_t + r.K - 1) / r.K) r.exposed r.log :=
  safetyRun_honestClockOn r.toSafetyRun

/-! ## Selection and fold lemmas -/

/-- A singleton genesis chain is valid whenever `2 ≤ n`. -/
lemma validChain_genesis {n gid : Nat} (hn : 2 ≤ n) :
    validChain n [genesisBlock gid] = true := by
  simp [validChain, genesisOk, linksOk, maturedWindowsDense, genesisBlock,
    Nat.sub_eq_zero_of_le hn]

/-- `RunChainInv` is monotone in the slot bound `now`. -/
lemma RunChainInv.mono_now {n Δ : Nat} {spec : ModeSpec n}
    {r : TimedRunCore n spec Δ} {record : SlotRecord} {now now' : Nat} {c : Chain}
    (hInv : RunChainInv r record now c) (hLe : now ≤ now') :
    RunChainInv r record now' c :=
  ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, le_trans hInv.2.2.2.2.1 hLe, hInv.2.2.2.2.2⟩

/-- Definitional unfolding of `postChain` at `s + 1` in terms of `preChain`. -/
lemma TimedRunCore.postChain_succ {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) (s : Nat) :
    r.postChain p (s + 1) =
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) (r.preChain p (s + 1)) :=
  rfl

/-- Lexicographic `(length, tipSlotD)` monotonicity of one `sel` step. -/
lemma sel_mono (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain) :
    let res := sel n Δ now spec G Adm cur cand
    res.length > cur.length ∨ (res.length = cur.length ∧ tipSlotD cur ≤ tipSlotD res) := by
  dsimp only
  unfold sel
  split_ifs with h
  · rcases h.2.2.2.2.2.2.2 with hLen | ⟨hEq, hTip⟩
    · exact Or.inl hLen
    · exact Or.inr ⟨hEq, Nat.le_of_lt hTip⟩
  · exact Or.inr ⟨rfl, Nat.le_refl _⟩

/-- If `cand` passes the 7 static predicates of `sel`, the result is lexicographically `≥ cand`. -/
lemma sel_ge_cand (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain)
    (hV : validChain n cand = true)
    (hChk : spec.chainCheck cand = true)
    (hHead : cand.head? = some G)
    (hAdm : ∀ B ∈ cand, B = G ∨ (Adm B ∧ spec.blockFilter B))
    (hTipLe : tipSlotD cand ≤ now)
    (hRec : now ≤ tipSlotD cand + Δ)
    (hL1 : 3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD cand) :
    let res := sel n Δ now spec G Adm cur cand
    res.length > cand.length ∨ (res.length = cand.length ∧ tipSlotD cand ≤ tipSlotD res) := by
  dsimp only
  unfold sel
  split_ifs with h
  · exact Or.inr ⟨rfl, Nat.le_refl _⟩
  · have hNotLex : ¬ (cand.length > cur.length ∨
        (cand.length = cur.length ∧ tipSlotD cand > tipSlotD cur)) := by
      intro hLex
      exact h ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hLex⟩
    rcases lt_trichotomy cand.length cur.length with hLt | hEq | hGt
    · exact Or.inl hLt
    · right
      refine ⟨hEq.symm, ?_⟩
      by_contra hTip
      exact hNotLex (Or.inr ⟨hEq, by omega⟩)
    · exact False.elim (hNotLex (Or.inl hGt))

/-- One `sel` step preserves `RunChainInv` whenever `cand` is available by `now + 1`. -/
lemma sel_preserves_runInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (record : SlotRecord) (now : Nat) (cur cand : Chain)
    (hCur : RunChainInv r record now cur)
    (hAvail : ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1))
    (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s) :
    RunChainInv r record now (sel n Δ now spec r.G r.Adm cur cand) := by
  unfold sel
  split_ifs with h
  · rcases h with ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, _⟩
    have hAcc : r.Accepted now cand := ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hAvail⟩
    refine ⟨hV, hChk, hHead, hAdm, hTipLe, ?_⟩
    intro k B hAt
    have hMem : B ∈ cand := mem_of_blockAt hAt
    exact hRecSub B.slot B (Or.inl ⟨rfl, now, cand, hAcc, hMem⟩)
  · exact hCur

/-- Folding `sel` over a list of available candidates preserves `RunChainInv`. -/
lemma foldl_sel_runInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (record : SlotRecord) (now : Nat)
    (cs : List Chain) (cur : Chain)
    (hCur : RunChainInv r record now cur)
    (hAvail : ∀ cand ∈ cs, ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1))
    (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s) :
    RunChainInv r record now (cs.foldl (sel n Δ now spec r.G r.Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    dsimp only [List.foldl]
    refine ih (sel n Δ now spec r.G r.Adm cur cand) ?_ ?_
    · exact sel_preserves_runInv r record now cur cand hCur
        (hAvail cand (List.mem_cons_self ..)) hRecSub
    · intro c hc
      exact hAvail c (List.mem_cons_of_mem _ hc)

/-- Lexicographic `(length, tipSlotD)` monotonicity of folding `sel`. -/
lemma foldl_sel_mono (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cs : List Chain) (cur : Chain) :
    let res := cs.foldl (sel n Δ now spec G Adm) cur
    res.length > cur.length ∨ (res.length = cur.length ∧ tipSlotD cur ≤ tipSlotD res) := by
  induction cs generalizing cur with
  | nil => exact Or.inr ⟨rfl, Nat.le_refl _⟩
  | cons cand rest ih =>
    dsimp only [List.foldl]
    have h1 := sel_mono n Δ now spec G Adm cur cand
    have h2 := ih (sel n Δ now spec G Adm cur cand)
    dsimp only at h1 h2
    rcases h1 with hLen1 | ⟨hEq1, hTip1⟩ <;> rcases h2 with hLen2 | ⟨hEq2, hTip2⟩
    · exact Or.inl (lt_trans hLen1 hLen2)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans hTip1 hTip2⟩

/-- Folding `sel` over `cs` ends lexicographically `≥ cand` for any valid static
    member `cand ∈ cs`. -/
lemma foldl_sel_ge_mem (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cs : List Chain) (cur cand : Chain)
    (hMem : cand ∈ cs)
    (hV : validChain n cand = true)
    (hChk : spec.chainCheck cand = true)
    (hHead : cand.head? = some G)
    (hAdm : ∀ B ∈ cand, B = G ∨ (Adm B ∧ spec.blockFilter B))
    (hTipLe : tipSlotD cand ≤ now)
    (hRec : now ≤ tipSlotD cand + Δ)
    (hL1 : 3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD cand) :
    let res := cs.foldl (sel n Δ now spec G Adm) cur
    res.length > cand.length ∨ (res.length = cand.length ∧ tipSlotD cand ≤ tipSlotD res) := by
  induction cs generalizing cur with
  | nil => cases hMem
  | cons hd tl ih =>
    dsimp only [List.foldl]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have h1 := sel_ge_cand n Δ now spec G Adm cur cand hV hChk hHead hAdm hTipLe hRec hL1
      have h2 := foldl_sel_mono n Δ now spec G Adm tl (sel n Δ now spec G Adm cur cand)
      dsimp only at h1 h2
      rcases h1 with hLen1 | ⟨hEq1, hTip1⟩ <;> rcases h2 with hLen2 | ⟨hEq2, hTip2⟩
      · exact Or.inl (lt_trans hLen1 hLen2)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, le_trans hTip1 hTip2⟩
    · exact ih (sel n Δ now spec G Adm cur hd) hTl

/-- Every `postChain p t` satisfies `RunChainInv` at slot `t`. -/
lemma postChain_runInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (hn : 4 ≤ n)
    {record : SlotRecord} (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s)
    (p : r.Owner) :
    ∀ t : Nat, RunChainInv r.toTimedRunCore record t (r.postChain p t)
  | 0 => by
    refine ⟨validChain_genesis (by omega), (r.hMode.genesis_ok r.gid).1, rfl, ?_, ?_, ?_⟩
    · intro B hB
      left
      simpa [TimedRunCore.postChain] using hB
    · simp [TimedRunCore.postChain, tipSlotD, TimedRunCore.G, genesisBlock]
    · intro k B hAt
      have hMem : B ∈ [r.G] := mem_of_blockAt hAt
      simp only [List.mem_singleton] at hMem
      subst hMem
      have hSlot : r.G.slot = 0 := rfl
      rw [hSlot]
      exact hRecSub 0 r.G (Or.inr (by simp))
  | t + 1 => by
    have ih := postChain_runInv r hn hRecSub p t
    have hPre : RunChainInv r.toTimedRunCore record t (r.preChain p (t + 1)) :=
      foldl_sel_runInv r.toTimedRunCore record t (r.recvPre p (t + 1)) (r.postChain p t) ih
        (fun cand hCand B hB =>
          availableAt_mono (pre_div_le r p (t + 1) (by omega))
            (r.hRecvPreAvail p (t + 1) cand (by omega) hCand B hB))
        hRecSub
    exact foldl_sel_runInv r.toTimedRunCore record (t + 1) (r.recvPost p (t + 1))
      (r.preChain p (t + 1)) (hPre.mono_now (Nat.le_succ t))
      (fun cand hCand B hB =>
        availableAt_mono (post_div_le r p (t + 1) (by omega))
          (r.hRecvPostAvail p (t + 1) cand (by omega) hCand B hB))
      hRecSub

/-- Every `preChain p (t + 1)` satisfies `RunChainInv` at slot `t` (hence `tipSlotD ≤ t`). -/
lemma preChain_runInv {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (hn : 4 ≤ n)
    {record : SlotRecord} (hRecSub : ∀ s B, B ∈ r.recordSet s → B ∈ record s)
    (p : r.Owner) (t : Nat) :
    RunChainInv r.toTimedRunCore record t (r.preChain p (t + 1)) :=
  foldl_sel_runInv r.toTimedRunCore record t (r.recvPre p (t + 1)) (r.postChain p t)
    (postChain_runInv r hn hRecSub p t)
    (fun cand hCand B hB =>
      availableAt_mono (pre_div_le r p (t + 1) (by omega))
        (r.hRecvPreAvail p (t + 1) cand (by omega) hCand B hB))
    hRecSub

/-! ## `produceBlock_indep` -/

private lemma linksOk_append_singleton_eq {b1 b2 : Block}
    (hSlot : b1.slot = b2.slot) (hHeight : b1.height = b2.height)
    (hPrev : b1.prev = b2.prev) :
    ∀ (xs : Chain), linksOk (xs ++ [b1]) = linksOk (xs ++ [b2])
  | [] => rfl
  | [a] => by
    simp only [List.cons_append, List.nil_append, linksOk, childOk, hSlot, hHeight, hPrev]
  | a :: x :: rest => by
    simp only [List.cons_append, linksOk]
    congr 1
    exact linksOk_append_singleton_eq hSlot hHeight hPrev (x :: rest)

private lemma windowCount_append_singleton_eq {c : Chain} {b1 b2 : Block}
    (hSlot : b1.slot = b2.slot) (u len : Nat) :
    windowCount (c ++ [b1]) u len = windowCount (c ++ [b2]) u len := by
  simp only [windowCount, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil, blockInWindow, hSlot]
  split_ifs <;> rfl

private lemma validChain_append_singleton_eq {n : Nat} {c : Chain} {b1 b2 : Block}
    (hSlot : b1.slot = b2.slot) (hHeight : b1.height = b2.height)
    (hPrev : b1.prev = b2.prev) (hc : c ≠ []) :
    validChain n (c ++ [b1]) = validChain n (c ++ [b2]) := by
  cases c with
  | nil => exact False.elim (hc rfl)
  | cons g rest =>
    have hLinks : linksOk (g :: (rest ++ [b1])) = linksOk (g :: (rest ++ [b2])) := by
      simpa [List.cons_append] using linksOk_append_singleton_eq hSlot hHeight hPrev (g :: rest)
    have hLast1 : (g :: (rest ++ [b1])).getLast? = some b1 := by
      simpa [List.cons_append] using
        (List.getLast?_concat : ((g :: rest) ++ [b1]).getLast? = some b1)
    have hLast2 : (g :: (rest ++ [b2])).getLast? = some b2 := by
      simpa [List.cons_append] using
        (List.getLast?_concat : ((g :: rest) ++ [b2]).getLast? = some b2)
    have hMat : maturedWindowsDense n (g :: (rest ++ [b1])) b1.slot =
                maturedWindowsDense n (g :: (rest ++ [b2])) b2.slot := by
      unfold maturedWindowsDense windowDense
      rw [hSlot]
      congr 1
      funext u
      have hWc := windowCount_append_singleton_eq (c := g :: rest) hSlot u n
      simpa [List.cons_append] using congrArg (fun k => decide (quorum n ≤ k)) hWc
    simp only [List.cons_append, validChain, hLinks, hLast1, hLast2, hMat]

/-- `produceBlock?` success, produced slot, and extended length are independent of
    `newId`, `contentsHash`, and `keyIndex`. -/
lemma produceBlock_indep {n me s newId1 ch1 ki1 newId2 ch2 ki2 : Nat} {c : Chain} {b1 : Block}
    (h1 : produceBlock? n me s newId1 ch1 ki1 c = some b1) :
    ∃ b2 : Block,
      produceBlock? n me s newId2 ch2 ki2 c = some b2 ∧
      b2.slot = b1.slot ∧
      (c ++ [b2]).length = (c ++ [b1]).length := by
  unfold produceBlock? at h1 ⊢
  split_ifs at h1 with hProd
  cases hLast : c.getLast? with
  | none => simp [hLast] at h1
  | some tip =>
    simp only [hLast] at h1
    split_ifs at h1 with hV1
    injection h1 with hEq
    subst hEq
    have hcNe : c ≠ [] := by
      intro hNil
      simp [hNil] at hLast
    have hVEq : validChain n (c ++ [nextBlock s newId1 ch1 ki1 tip]) =
                validChain n (c ++ [nextBlock s newId2 ch2 ki2 tip]) :=
      validChain_append_singleton_eq rfl rfl rfl hcNe
    have hV2 : validChain n (c ++ [nextBlock s newId2 ch2 ki2 tip]) = true := by
      rw [← hVEq]
      exact hV1
    refine ⟨nextBlock s newId2 ch2 ki2 tip, ?_, rfl, by simp⟩
    simp [hProd, hV2]

/-! ## Precondition bridge lemmas -/

private lemma blockAt_zero_of_head {c : Chain} {G : Block} (h : c.head? = some G) :
    blockAt? c 0 = some G := by
  cases c with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [blockAt?, h]

private lemma slot_pos_of_ne_head {c : Chain} (hS : StrictSlots c)
    {G : Block} (hHead : c.head? = some G) (hGSlot : G.slot = 0)
    {X : Block} (hX : X ∈ c) (hNeG : X ≠ G) :
    1 ≤ X.slot := by
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  have h0 := blockAt_zero_of_head hHead
  by_cases hk0 : k = 0
  · rw [hk0, h0] at hk
    injection hk with hEq
    exact False.elim (hNeG hEq.symm)
  · have hLt := strictSlots_lt hS h0 hk (by omega)
    omega

private lemma slot_le_of_getLast {c : Chain} (hS : StrictSlots c)
    {tip : Block} (hTip : c.getLast? = some tip) {X : Block} (hX : X ∈ c) :
    X.slot ≤ tip.slot := by
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX
  have hTipAt := blockAt_getLast hTip
  have hkLen : k < c.length := by
    unfold blockAt? at hk
    exact (List.getElem?_eq_some_iff.mp hk).1
  by_cases hEq : k = c.length - 1
  · rw [hEq, hTipAt] at hk
    injection hk with hEq'
    rw [hEq']
  · exact Nat.le_of_lt (strictSlots_lt hS hk hTipAt (by omega))

/-- Every non-genesis block of an accepted chain was logged at its `sigSlot`. -/
lemma accepted_sigSlot_mem {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) {X : Block} (hX : X ∈ c) (hNeG : X ≠ r.G) :
    X ∈ r.log (sigSlot r.log r.G X) := by
  rcases hAcc.2.2.2.2.2.2.2 X hX with hEq | ⟨k, _, hk⟩
  · exact False.elim (hNeG hEq)
  · simp only [sigSlot, hNeG, ↓reduceIte]
    exact Nat.sInf_mem (⟨k, hk⟩ : { j : Nat | X ∈ r.log j }.Nonempty)

/-- Every block of an accepted chain at `now` has `sigSlot ≤ now + 1`. -/
lemma accepted_hAvail {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) :
    ∀ X ∈ c, sigSlot r.log r.G X ≤ now + 1 := by
  intro X hX
  by_cases hG : X = r.G
  · simp [sigSlot, hG]
  · rcases hAcc.2.2.2.2.2.2.2 X hX with hEq | ⟨k, hk, hMem⟩
    · exact False.elim (hG hEq)
    · simp only [sigSlot, hG, ↓reduceIte]
      exact le_trans (Nat.sInf_le hMem) hk

/-- Causal signing order along an accepted chain: `A.slot ≤ B.slot → sigSlot A ≤ sigSlot B`. -/
lemma accepted_hOrd {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) :
    ∀ ⦃A B : Block⦄, A ∈ c → B ∈ c → A.slot ≤ B.slot →
      sigSlot r.log r.G A ≤ sigSlot r.log r.G B := by
  intro A B hA hB hSlot
  by_cases hAG : A = r.G
  · simp [sigSlot, hAG]
  · have hValid : ValidChain n c := validChain_sound hAcc.1
    have hHead : c.head? = some r.G := hAcc.2.2.1
    have hAPos : 1 ≤ A.slot := slot_pos_of_ne_head hValid.2.1 hHead rfl hA hAG
    have hBNeG : B ≠ r.G := by
      intro hBG
      have hB0 : B.slot = 0 := by rw [hBG]; rfl
      omega
    have hBLog : B ∈ r.log (sigSlot r.log r.G B) :=
      accepted_sigSlot_mem r.toTimedRunCore hAcc hB hBNeG
    obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
    have hHead0 : blockAt? c 0 = some r.G := blockAt_zero_of_head hHead
    have hAdm : ∀ X ∈ c, X ≠ r.G → r.Adm X := by
      intro X hX hNe
      rcases hAcc.2.2.2.1 X hX with hEq | ⟨hA', _⟩
      · exact False.elim (hNe hEq)
      · exact hA'
    have hAAvail : AvailableAt r.log r.G A (sigSlot r.log r.G B) :=
      availableAt_of_slot_le r.hChainOrder hValid hHead0 hAdm hAcc.2.2.2.2.2.2.2 hm hBLog hA hSlot
    rcases hAAvail with hEq | ⟨rA, hrA_le, hALog⟩
    · exact False.elim (hAG hEq)
    · simp only [sigSlot, hAG, ↓reduceIte]
      exact le_trans (Nat.sInf_le hALog) hrA_le

/-- Classification of every non-genesis block on an accepted chain into honest timing,
    rented signing slot, or adversarial slot. -/
lemma accepted_hClass {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) {now : Nat} {c : Chain}
    (hAcc : r.Accepted now c) :
    ∀ X ∈ c, X ≠ r.G →
      (sigSlot r.log r.G X ≤ X.slot ∧ X.slot ≤ sigSlot r.log r.G X + 1) ∨
      (r.rented (sigSlot r.log r.G X) ∧ sigSlot r.log r.G X % n = X.slot % n) ∨
      r.advBad X.slot := by
  intro X hX hNeG
  have hAdmFilt : r.Adm X ∧ spec.blockFilter X := by
    rcases hAcc.2.2.2.1 X hX with hEq | h
    · exact False.elim (hNeG hEq)
    · exact h
  have hLog : X ∈ r.log (sigSlot r.log r.G X) :=
    accepted_sigSlot_mem r.toTimedRunCore hAcc hX hNeG
  by_cases hExp : r.exposed X.slot (sigSlot r.log r.G X)
  · exact Or.inr (r.hExpDecomp (sigSlot r.log r.G X) X hAdmFilt.1 hAdmFilt.2 hNeG hExp)
  · obtain ⟨p, s, τ, hProd, hPreLe, hτLe, hDiv⟩ :=
      r.hUnforge (sigSlot r.log r.G X) X hLog hAdmFilt.1 hAdmFilt.2 hNeG hExp
    obtain ⟨hSlot, hs, _, _⟩ := produced_slot_eq r.toTimedRunCore hProd
    left
    refine ⟨?_, ?_⟩
    · rw [← hDiv, hSlot]
      exact tau_div_le_of_le_pre_add_dnet r p s τ hs hτLe
    · rw [← hDiv, hSlot]
      have hPreDiv : r.pre p s / r.K ≤ τ / r.K := Nat.div_le_div_right hPreLe
      have hSlotLe := slot_le_pre_div_add_one r p s hs
      omega

/-- Recency bound in the `rver = now + 1`, `cc = Δ + 1` form expected by `RentedStamp.rented_exact`. -/
lemma accepted_hRec {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) {now : Nat} {c : Chain} {tip : Block}
    (hAcc : r.Accepted now c) (hTip : c.getLast? = some tip) :
    now + 1 ≤ tip.slot + (Δ + 1) := by
  have hRec := hAcc.2.2.2.2.2.1
  have hTipEq : tipSlotD c = tip.slot := by simp [tipSlotD, hTip]
  omega

/-- Bootstrap exact-stamp lemma: when `now < n` and `tip.slot < n - 1`, any non-genesis block
    on an accepted chain with `sigSlot X % n = X.slot % n` satisfies `X.slot = sigSlot X`. -/
lemma accepted_small_now_exact {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) {now : Nat} {c : Chain} {tip : Block}
    (hAcc : r.Accepted now c) (hTip : c.getLast? = some tip)
    (hNow : now < n) (hTipLt : tip.slot < n - 1) :
    ∀ X ∈ c, X ≠ r.G →
      r.rented (sigSlot r.log r.G X) →
      sigSlot r.log r.G X % n = X.slot % n →
      X.slot = sigSlot r.log r.G X := by
  intro X hX hNeG _ hMod
  have hValid : ValidChain n c := validChain_sound hAcc.1
  have hXPos : 1 ≤ X.slot := slot_pos_of_ne_head hValid.2.1 hAcc.2.2.1 rfl hX hNeG
  have hXLeTip : X.slot ≤ tip.slot := slot_le_of_getLast hValid.2.1 hTip hX
  have hSigLe : sigSlot r.log r.G X ≤ now + 1 := accepted_hAvail r hAcc X hX
  have hX_lt : X.slot < n := by omega
  have hX_mod : X.slot % n = X.slot := Nat.mod_eq_of_lt hX_lt
  by_cases hEq : sigSlot r.log r.G X = n
  · rw [hEq, Nat.mod_self, hX_mod] at hMod
    omega
  · have hSig_lt : sigSlot r.log r.G X < n := by omega
    rw [Nat.mod_eq_of_lt hSig_lt, hX_mod] at hMod
    exact hMod.symm

/-! ## Exposure-bounded cross-time safety helpers -/

/-- Recency bound for `TimedSafetyRun.Accepted`. -/
lemma safety_accepted_hRec {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) {now : Nat} {c : Chain} {tip : Block}
    (hAcc : r.Accepted now c) (hTip : c.getLast? = some tip) :
    now + 1 ≤ tip.slot + (Δ + 1) := by
  have hRec := hAcc.2.2.2.2.2.1
  have hTipEq : tipSlotD c = tip.slot := by simp [tipSlotD, hTip]
  omega

/-- Every `TimedSafetyRun` induces a `SigningExecutionOn` over admissible blocks passing
    `spec.blockFilter`. -/
theorem safetyRun_signingExecutionOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ) :
    SigningExecutionOn (fun B => r.Adm B ∧ spec.blockFilter B) r.exposed r.log r.G where
  honest_once := by
    intro r₁ r₂ B B' hLog₁ hLog₂ hAdm₁ hAdm₂ hSlot hUnexp₁ hUnexp₂
    by_cases hBG : B = r.G <;> by_cases hB'G : B' = r.G
    · rw [hBG, hB'G]
    · obtain ⟨p', s', τ', hProd', _⟩ :=
        r.hUnforge r₂ B' hLog₂ hAdm₂.1 hAdm₂.2 hB'G (by rw [← hSlot]; exact hUnexp₂)
      obtain ⟨hSlot', hs', _, _⟩ := safety_produced_slot_eq r hProd'
      have hB0 : B.slot = 0 := by rw [hBG]; rfl
      omega
    · obtain ⟨p, s, τ, hProd, _⟩ :=
        r.hUnforge r₁ B hLog₁ hAdm₁.1 hAdm₁.2 hBG hUnexp₁
      obtain ⟨hSlot1, hs, _, _⟩ := safety_produced_slot_eq r hProd
      have hB'0 : B'.slot = 0 := by rw [hB'G]; rfl
      omega
    · obtain ⟨p, s, τ, hProd, _⟩ :=
        r.hUnforge r₁ B hLog₁ hAdm₁.1 hAdm₁.2 hBG hUnexp₁
      obtain ⟨p', s', τ', hProd', _⟩ :=
        r.hUnforge r₂ B' hLog₂ hAdm₂.1 hAdm₂.2 hB'G (by rw [← hSlot]; exact hUnexp₂)
      obtain ⟨hSlot1, _, _, hOwn⟩ := safety_produced_slot_eq r hProd
      obtain ⟨hSlot2, _, _, hOwn'⟩ := safety_produced_slot_eq r hProd'
      have hsEq : s = s' := by omega
      subst hsEq
      have hpEq : p = p' := Option.some.inj (hOwn.symm.trans hOwn')
      subst hpEq
      exact Option.some.inj (hProd.symm.trans hProd')
  chain_order := fun _ _ _ hr hB hCsigned hC hprev =>
    r.hChainOrder hr hB.1 hCsigned (hC.elim Or.inl (fun h => Or.inr h.1)) hprev
  id_inj := fun _ _ hB hB' hAdmB hAdmB' hid =>
    r.hIdInj hB hB' (hAdmB.elim Or.inl (fun h => Or.inr h.1))
      (hAdmB'.elim Or.inl (fun h => Or.inr h.1)) hid

/-- Every `TimedSyncRun` induces a `SigningExecutionOn` over admissible blocks passing
    `spec.blockFilter`. -/
theorem timedRun_signingExecutionOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ) :
    SigningExecutionOn (fun B => r.Adm B ∧ spec.blockFilter B) r.exposed r.log r.G :=
  safetyRun_signingExecutionOn r.toSafetyRun

/-- Derived honest signing lag bound for `TimedSafetyRun`: every unexposed admissible block
    passing `spec.blockFilter` was signed no later than its stamp (`δ_s = 0`). -/
theorem safetyRun_honestLagOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ) :
    HonestLagOn (fun B => r.Adm B ∧ spec.blockFilter B) 0 r.exposed r.log r.G := by
  intro r_sig B hLog hAdmFilt hNeG hUnexp
  obtain ⟨p, s, τ, hProd, _, hτLe, hDiv⟩ :=
    r.hUnforge r_sig B hLog hAdmFilt.1 hAdmFilt.2 hNeG hUnexp
  obtain ⟨hSlot, hs, _, _⟩ := safety_produced_slot_eq r hProd
  have hDivLe := safety_tau_div_le_of_le_pre_add_dnet r p s τ hs hτLe
  omega

/-- Derived honest signing lag bound: every unexposed admissible block passing `spec.blockFilter`
    was signed no later than its stamp (`δ_s = 0`). -/
theorem timedRun_honestLagOn
    {n Δ : Nat} {spec : ModeSpec n} (r : TimedSyncRun n spec Δ) :
    HonestLagOn (fun B => r.Adm B ∧ spec.blockFilter B) 0 r.exposed r.log r.G :=
  safetyRun_honestLagOn r.toSafetyRun

private lemma sel_preserves_genesis_or_accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (now : Nat) (cur cand : Chain)
    (hCur : cur = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ cur)
    (hAvail : ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1)) :
    let res := sel n Δ now spec r.G r.Adm cur cand
    res = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ res := by
  dsimp only
  unfold sel
  split_ifs with h
  · rcases h with ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, _⟩
    exact Or.inr ⟨now, le_rfl, ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hAvail⟩⟩
  · exact hCur

private lemma foldl_sel_genesis_or_accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (now : Nat) (cs : List Chain) (cur : Chain)
    (hCur : cur = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ cur)
    (hAvail : ∀ cand ∈ cs, ∀ B ∈ cand, AvailableAt r.log r.G B (now + 1)) :
    let res := cs.foldl (sel n Δ now spec r.G r.Adm) cur
    res = [r.G] ∨ ∃ now₀ ≤ now, r.Accepted now₀ res := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    dsimp only [List.foldl]
    refine ih (sel n Δ now spec r.G r.Adm cur cand) ?_ ?_
    · exact sel_preserves_genesis_or_accepted r now cur cand hCur
        (hAvail cand (List.mem_cons_self ..))
    · intro c hc
      exact hAvail c (List.mem_cons_of_mem _ hc)

/-- Every `postChain p t` of a `TimedSafetyRun` is either `[r.G]` or was accepted at some
    slot `now ≤ t`. Holds for all `n` with no liveness/delivery/mode assumptions. -/
theorem safety_postChain_eq_genesis_or_accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (p : r.Owner) :
    ∀ t : Nat, r.postChain p t = [r.G] ∨ ∃ now ≤ t, r.Accepted now (r.postChain p t)
  | 0 => Or.inl (r.hPostZero p)
  | t + 1 => by
    have ih := safety_postChain_eq_genesis_or_accepted r p t
    let preC := (r.recvPre p (t + 1)).foldl (sel n Δ t spec r.G r.Adm) (r.postChain p t)
    have hPre : preC = [r.G] ∨ ∃ now ≤ t, r.Accepted now preC :=
      foldl_sel_genesis_or_accepted r t (r.recvPre p (t + 1)) (r.postChain p t) ih
        (fun cand hCand B hB =>
          availableAt_mono (safety_pre_div_le r p (t + 1) (by omega))
            (r.hRecvPreAvail p (t + 1) cand (by omega) hCand B hB))
    have hPre' : preC = [r.G] ∨ ∃ now ≤ t + 1, r.Accepted now preC := by
      rcases hPre with hG | ⟨now, hnow, hAcc⟩
      · exact Or.inl hG
      · exact Or.inr ⟨now, le_trans hnow (Nat.le_succ t), hAcc⟩
    rw [r.hPostSucc p t]
    exact foldl_sel_genesis_or_accepted r (t + 1) (r.recvPost p (t + 1)) preC hPre'
      (fun cand hCand B hB =>
        availableAt_mono (safety_post_div_le r p (t + 1) (by omega))
          (r.hRecvPostAvail p (t + 1) cand (by omega) hCand B hB))

/-- Every `postChain p t` is either the singleton genesis chain `[r.G]` or was accepted
    at some slot `now ≤ t`. Holds for all `n` with no liveness/delivery/mode assumptions. -/
theorem postChain_eq_genesis_or_accepted {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (p : r.Owner) :
    ∀ t : Nat, r.postChain p t = [r.G] ∨ ∃ now ≤ t, r.Accepted now (r.postChain p t) :=
  safety_postChain_eq_genesis_or_accepted r.toSafetyRun p

private lemma foldl_sel_length_le (n Δ now : Nat) (spec : ModeSpec n) (G : Block)
    (Adm : Block → Prop) (cs : List Chain) (cur : Chain) :
    cur.length ≤ (cs.foldl (sel n Δ now spec G Adm) cur).length := by
  rcases foldl_sel_mono n Δ now spec G Adm cs cur with hLt | ⟨hEq, _⟩
  · exact Nat.le_of_lt hLt
  · exact Nat.le_of_eq hEq.symm

/-- Chain length of `r.postChain v t` is nondecreasing in `t` (`TimedSafetyRun`). -/
theorem safetyRun_postChain_length_mono {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (v : r.Owner) {t t' : Nat} (ht : t ≤ t') :
    (r.postChain v t).length ≤ (r.postChain v t').length := by
  obtain ⟨d, rfl⟩ : ∃ d, t' = t + d := ⟨t' - t, by omega⟩
  clear ht
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    let preC := (r.recvPre v (t + d + 1)).foldl (sel n Δ (t + d) spec r.G r.Adm)
      (r.postChain v (t + d))
    have h1 : (r.postChain v (t + d)).length ≤ preC.length :=
      foldl_sel_length_le n Δ (t + d) spec r.G r.Adm (r.recvPre v (t + d + 1))
        (r.postChain v (t + d))
    have h2 : preC.length ≤ (r.postChain v (t + d + 1)).length := by
      rw [r.hPostSucc v (t + d)]
      exact foldl_sel_length_le n Δ (t + d + 1) spec r.G r.Adm (r.recvPost v (t + d + 1)) preC
    exact le_trans ih (le_trans h1 h2)

/-- Chain length of `r.postChain v t` is nondecreasing in `t`. -/
theorem timedRun_postChain_length_mono {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) (v : r.Owner) {t t' : Nat} (ht : t ≤ t') :
    (r.postChain v t).length ≤ (r.postChain v t').length :=
  safetyRun_postChain_length_mono r.toSafetyRun v ht

end MoltPetit.Model
