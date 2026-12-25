import Spec.Model
import MoltPetit.Model.LivenessSyncRunCore
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.LivenessSyncHorizon

/-!
# Finite-Horizon Finality for Running Nodes (`FinalityHorizon`)

Model-level finality of running nodes for a bare timed run up to slot `H`
(`TimedRunCoreH n spec Δ H`).

Proof plan (via continuation after `H` to `TimedSafetyRun n spec Δ`, using
`timed_safety_finality_cross` and `timed_safety_finality`):
- Cut `Adm` to `fun B => r.Adm B ∧ B.slot ≤ H` so admissible blocks have slot `≤ H`
  (preserving `sel` for `now ≤ H` since `validChain` and `tipSlotD ≤ now ≤ H` force all
  blocks of a candidate chain to have slot `≤ H`).
- Cut `exposed` to `exposureUpTo r.exposed H` (`s ≤ H ∧ r_sig ≤ H + 1 ∧ r.exposed s r_sig`).
- Mark all slots `s > H` offline (`fun s => s > H ∨ r.offline s`), cut `log` to
  `if r_sig ≤ H + 1 then r.log r_sig else ∅`, clear `recvPre`/`recvPost` for `s > H`,
  and set nominal clocks `pre p s := s * r.K` and `post p s := (s + 1) * r.K - 1` for `s > H`.
- Every field of `TimedSafetyRun` (`hIdInj`, `hChainOrder`, `hT`, `hPreLo`, `hPreHi`, `hPostHi`,
  `hRecvPreAvail` via `r.pre p s / r.K ≤ s ≤ H + 1`, `hRecvPostAvail` via
  `r.post p s / r.K ≤ s + 1 ≤ H + 1`, `hUnforge`) and every premise of
  `timed_safety_finality_cross` / `timed_safety_finality` is then filled from `TimedSafetyCondH`
  and `hBudget`.
-/

namespace MoltPetit.Model

/-- Exposure relation truncated to block slots `≤ H` and real slots `≤ H + 1`. -/
def exposureUpTo (exposed : Exposure) (H : Nat) : Exposure :=
  fun s r_sig => s ≤ H ∧ r_sig ≤ H + 1 ∧ exposed s r_sig

/-- Horizon-`H` safety conditions over a bare `TimedRunCoreH n spec Δ H`:
    every condition of `TimedSafetyRun` asked only for slots `≤ H`, admissible blocks
    with `slot ≤ H`, and real slots `≤ H + 1`. -/
structure TimedSafetyCondH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) : Prop where
  hIdInj : ∀ ⦃B B' : Block⦄,
    AvailableAt r.log r.G B (H + 1) →
    AvailableAt r.log r.G B' (H + 1) →
    (B = r.G ∨ (r.Adm B ∧ B.slot ≤ H)) →
    (B' = r.G ∨ (r.Adm B' ∧ B'.slot ≤ H)) →
    B.id = B'.id → B = B'
  hChainOrder : ∀ ⦃r_sig : Nat⦄ ⦃B C : Block⦄, r_sig ≤ H + 1 →
    B ∈ r.log r_sig → r.Adm B → B.slot ≤ H →
    AvailableAt r.log r.G C (H + 1) →
    (C = r.G ∨ (r.Adm C ∧ C.slot ≤ H)) →
    B.prev = some C.id → AvailableAt r.log r.G C r_sig
  hT : r.σ_t + r.δ_t + r.d_net + 1 ≤ r.K
  hPreLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H → s * r.K ≤ r.pre p s + r.σ_t
  hPreHi : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H → r.pre p s ≤ s * r.K + r.δ_t
  hPostHi : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H → r.post p s + 1 ≤ (s + 1) * r.K + r.δ_t
  hRecvPreAvail : ∀ (p : r.Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H →
    c ∈ r.recvPre p s → ∀ B ∈ c, AvailableAt r.log r.G B (r.pre p s / r.K)
  hRecvPostAvail : ∀ (p : r.Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H →
    c ∈ r.recvPost p s → ∀ B ∈ c, AvailableAt r.log r.G B (r.post p s / r.K)
  hUnforge : ∀ (r_sig : Nat) (B : Block), r_sig ≤ H + 1 → B.slot ≤ H →
    B ∈ r.log r_sig → r.Adm B → spec.blockFilter B → B ≠ r.G →
    ¬ r.exposed B.slot r_sig → r.HonestPart r_sig B

private lemma slot_le_tipSlotD_of_validChain {n : Nat} {c : Chain} {B : Block}
    (hV : validChain n c = true) (hB : B ∈ c) :
    B.slot ≤ tipSlotD c := by
  have hS : StrictSlots c := (validChain_sound hV).2.1
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hB
  have hmLen : m < c.length := (List.getElem?_eq_some_iff.mp hm).1
  have hNe : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  cases hLast : c.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hLast) hNe
  | some tip =>
    have hTipEq : tipSlotD c = tip.slot := by simp [tipSlotD, hLast]
    rw [hTipEq]
    have hLastIdx : blockAt? c (c.length - 1) = some tip := by
      unfold blockAt?
      rw [← List.getLast?_eq_getElem?]
      exact hLast
    have hmAt : blockAt? c m = some B := hm
    by_cases hEq : m = c.length - 1
    · subst hEq
      rw [hmAt] at hLastIdx
      cases hLastIdx
      exact le_rfl
    · have hLt : m < c.length - 1 := by omega
      exact Nat.le_of_lt (strictSlots_lt hS hmAt hLastIdx hLt)

private lemma sel_cut_eq_of_le {n Δ H now : Nat} {spec : ModeSpec n} {G : Block}
    {Adm : Block → Prop} (hNow : now ≤ H) (cur cand : Chain) :
    sel n Δ now spec G (fun B => Adm B ∧ B.slot ≤ H) cur cand =
      sel n Δ now spec G Adm cur cand := by
  classical
  unfold sel
  have hCond :
      selCond n Δ now spec G (fun B => Adm B ∧ B.slot ≤ H) cur cand ↔
        selCond n Δ now spec G Adm cur cand := by
    constructor
    · rintro ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hBetter⟩
      refine ⟨hV, hChk, hHead, ?_, hTipLe, hRec, hL1, hBetter⟩
      intro B hB
      rcases hAdm B hB with hG | ⟨hAB, hFilt⟩
      · exact Or.inl hG
      · exact Or.inr ⟨hAB.1, hFilt⟩
    · rintro ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hBetter⟩
      refine ⟨hV, hChk, hHead, ?_, hTipLe, hRec, hL1, hBetter⟩
      intro B hB
      rcases hAdm B hB with hG | ⟨hAB, hFilt⟩
      · exact Or.inl hG
      · have hSlot : B.slot ≤ H :=
          le_trans (slot_le_tipSlotD_of_validChain hV hB) (le_trans hTipLe hNow)
        exact Or.inr ⟨⟨hAB, hSlot⟩, hFilt⟩
  by_cases h : selCond n Δ now spec G Adm cur cand
  · simp [hCond.mpr h, h]
  · simp [mt hCond.mp h, h]

private lemma foldl_sel_cut_eq_of_le {n Δ H now : Nat} {spec : ModeSpec n} {G : Block}
    {Adm : Block → Prop} (hNow : now ≤ H) (cs : List Chain) (cur : Chain) :
    cs.foldl (sel n Δ now spec G (fun B => Adm B ∧ B.slot ≤ H)) cur =
      cs.foldl (sel n Δ now spec G Adm) cur := by
  induction cs generalizing cur with
  | nil => rfl
  | cons cand rest ih =>
    dsimp only [List.foldl]
    rw [sel_cut_eq_of_le hNow cur cand]
    exact ih _

private noncomputable def contPostChain {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 =>
      let recvPre' := if s + 1 ≤ H then r.recvPre p (s + 1) else []
      let recvPost' := if s + 1 ≤ H then r.recvPost p (s + 1) else []
      let Adm' := fun B => r.Adm B ∧ B.slot ≤ H
      let preC := recvPre'.foldl (sel n Δ s spec r.G Adm') (contPostChain r p s)
      recvPost'.foldl (sel n Δ (s + 1) spec r.G Adm') preC

private lemma contPostChain_eq_of_le {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) :
    ∀ t, t ≤ H → contPostChain r p t = r.postChain p t
  | 0, _ => rfl
  | s + 1, hs => by
    have ih := contPostChain_eq_of_le r p s (by omega)
    have hs' : s ≤ H := by omega
    change ((if s + 1 ≤ H then r.recvPost p (s + 1) else []).foldl
        (sel n Δ (s + 1) spec r.G (fun B => r.Adm B ∧ B.slot ≤ H))
        ((if s + 1 ≤ H then r.recvPre p (s + 1) else []).foldl
          (sel n Δ s spec r.G (fun B => r.Adm B ∧ B.slot ≤ H))
          (contPostChain r p s))) =
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm)
        ((r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s))
    rw [if_pos hs, if_pos hs, ih]
    rw [foldl_sel_cut_eq_of_le hs', foldl_sel_cut_eq_of_le hs]

private lemma contPreChain_eq_of_le {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    safetyPreChain n Δ spec r.G (fun B => r.Adm B ∧ B.slot ≤ H)
      (fun p' s' => if s' ≤ H then r.recvPre p' s' else [])
      (contPostChain r) p s = r.preChain p s := by
  cases s with
  | zero => omega
  | succ t =>
    change (if t + 1 ≤ H then r.recvPre p (t + 1) else []).foldl
        (sel n Δ t spec r.G (fun B => r.Adm B ∧ B.slot ≤ H))
        (contPostChain r p t) =
      (r.recvPre p (t + 1)).foldl (sel n Δ t spec r.G r.Adm) (r.postChain p t)
    rw [if_pos hsH, contPostChain_eq_of_le r p t (by omega),
      foldl_sel_cut_eq_of_le (by omega : t ≤ H)]

private lemma contProduced_eq_of_le {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    safetyProduced n Δ spec r.G (fun B => r.Adm B ∧ B.slot ≤ H)
      (fun u => u > H ∨ r.offline u) r.ownerOf r.newId r.ch r.kiOwn
      (fun p' s' => if s' ≤ H then r.recvPre p' s' else [])
      (contPostChain r) p s = r.produced p s := by
  classical
  unfold safetyProduced TimedRunCoreH.produced
  have hPre := contPreChain_eq_of_le r p hs1 hsH
  by_cases hOff : r.offline s
  · rw [if_neg (by tauto), if_neg (by tauto)]
  · have hNotOff' : ¬ (s > H ∨ r.offline s) := fun h => h.elim (by omega) hOff
    by_cases hOwn : r.ownerOf (producerForSlot n s) = some p
    · rw [if_pos ⟨hs1, hNotOff', hOwn⟩, if_pos ⟨hs1, hOff, hOwn⟩, hPre]
    · rw [if_neg (by tauto), if_neg (by tauto)]

private noncomputable def toSafetyRun {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (hs : TimedSafetyCondH r) :
    TimedSafetyRun n spec Δ where
  Owner          := r.Owner
  ownerOf        := r.ownerOf
  gid            := r.gid
  Adm            := fun B => r.Adm B ∧ B.slot ≤ H
  exposed        := exposureUpTo r.exposed H
  offline        := fun s => s > H ∨ r.offline s
  log            := fun r_sig => if r_sig ≤ H + 1 then r.log r_sig else ∅
  K              := r.K
  σ_t            := r.σ_t
  δ_t            := r.δ_t
  d_net          := r.d_net
  pre            := fun p s => if s ≤ H then r.pre p s else s * r.K
  post           := fun p s => if s ≤ H then r.post p s else (s + 1) * r.K - 1
  newId          := r.newId
  ch             := r.ch
  kiOwn          := r.kiOwn
  recvPre        := fun p s => if s ≤ H then r.recvPre p s else []
  recvPost       := fun p s => if s ≤ H then r.recvPost p s else []
  postChain      := contPostChain r
  hPostZero      := fun _ => rfl
  hPostSucc      := fun _ _ => rfl
  hIdInj         := by
    intro B B' hSB hSB' hAdmB hAdmB' hId
    have hToAvail : ∀ {X : Block},
        SignedEver (fun r_sig => if r_sig ≤ H + 1 then r.log r_sig else ∅) r.G X →
        AvailableAt r.log r.G X (H + 1) := by
      intro X hSX
      rcases hSX with rfl | ⟨r_sig, hrX⟩
      · exact Or.inl rfl
      · dsimp only at hrX
        by_cases hrH : r_sig ≤ H + 1
        · rw [if_pos hrH] at hrX
          exact Or.inr ⟨r_sig, hrH, hrX⟩
        · rw [if_neg hrH] at hrX
          simp at hrX
    exact hs.hIdInj (hToAvail hSB) (hToAvail hSB') hAdmB hAdmB' hId
  hChainOrder    := by
    intro r_sig B C hrB hAdmB hSC hAdmC hPrev
    dsimp only at hrB
    by_cases hrH : r_sig ≤ H + 1
    · rw [if_pos hrH] at hrB
      have hAvC : AvailableAt r.log r.G C (H + 1) := by
        rcases hSC with rfl | ⟨r', hr'C⟩
        · exact Or.inl rfl
        · dsimp only at hr'C
          by_cases hr'H : r' ≤ H + 1
          · rw [if_pos hr'H] at hr'C
            exact Or.inr ⟨r', hr'H, hr'C⟩
          · rw [if_neg hr'H] at hr'C
            simp at hr'C
      rcases hs.hChainOrder hrH hrB hAdmB.1 hAdmB.2 hAvC hAdmC hPrev with rfl | ⟨r', hr', hCr'⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨r', hr', ?_⟩
        dsimp only
        rw [if_pos (le_trans hr' hrH)]
        exact hCr'
    · rw [if_neg hrH] at hrB
      simp at hrB
  hT             := hs.hT
  hPreLo         := by
    intro p s hs1
    by_cases hsH : s ≤ H
    · rw [if_pos hsH]; exact hs.hPreLo p s hs1 hsH
    · rw [if_neg hsH]; omega
  hPreHi         := by
    intro p s hs1
    by_cases hsH : s ≤ H
    · rw [if_pos hsH]; exact hs.hPreHi p s hs1 hsH
    · rw [if_neg hsH]; omega
  hPostHi        := by
    intro p s hs1
    by_cases hsH : s ≤ H
    · rw [if_pos hsH]; exact hs.hPostHi p s hs1 hsH
    · rw [if_neg hsH]
      have hT := hs.hT
      have hK : 1 ≤ r.K := by omega
      have hMul : 1 ≤ (s + 1) * r.K := Nat.mul_pos (by omega) hK
      omega
  hRecvPreAvail  := by
    intro p s c hs1 hc B hB
    by_cases hsH : s ≤ H
    · rw [if_pos hsH] at hc ⊢
      have hAv := hs.hRecvPreAvail p s c hs1 hsH hc B hB
      have hT := hs.hT
      have hPreHi := hs.hPreHi p s hs1 hsH
      have hMod := Nat.div_add_mod (r.pre p s) r.K
      have hDivLe : r.pre p s / r.K ≤ s := by
        by_contra hGt
        have hGe : s + 1 ≤ r.pre p s / r.K := by omega
        have hMul : r.K * (s + 1) ≤ r.K * (r.pre p s / r.K) := Nat.mul_le_mul_left r.K hGe
        have hExpand : r.K * (s + 1) = s * r.K + r.K := by
          rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
        omega
      rcases hAv with hBG | ⟨r', hr', hLog'⟩
      · exact Or.inl hBG
      · refine Or.inr ⟨r', hr', ?_⟩
        dsimp only
        rw [if_pos (by omega)]
        exact hLog'
    · rw [if_neg hsH] at hc
      simp at hc
  hRecvPostAvail := by
    intro p s c hs1 hc B hB
    by_cases hsH : s ≤ H
    · rw [if_pos hsH] at hc ⊢
      have hAv := hs.hRecvPostAvail p s c hs1 hsH hc B hB
      have hT := hs.hT
      have hPostHi := hs.hPostHi p s hs1 hsH
      have hMod := Nat.div_add_mod (r.post p s) r.K
      have hDivLe : r.post p s / r.K ≤ s + 1 := by
        by_contra hGt
        have hGe : s + 2 ≤ r.post p s / r.K := by omega
        have hMul : r.K * (s + 2) ≤ r.K * (r.post p s / r.K) := Nat.mul_le_mul_left r.K hGe
        have hExpand : r.K * (s + 2) = (s + 1) * r.K + r.K := by
          rw [Nat.mul_comm, show s + 2 = (s + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        omega
      rcases hAv with hBG | ⟨r', hr', hLog'⟩
      · exact Or.inl hBG
      · refine Or.inr ⟨r', hr', ?_⟩
        dsimp only
        rw [if_pos (by omega)]
        exact hLog'
    · rw [if_neg hsH] at hc
      simp at hc
  hUnforge       := by
    intro r_sig B hLog hAdm hFilt hNeG hUnexp
    by_cases hrH : r_sig ≤ H + 1
    · rw [if_pos hrH] at hLog
      have hUnexp' : ¬ r.exposed B.slot r_sig := fun hExp => hUnexp ⟨hAdm.2, hrH, hExp⟩
      obtain ⟨p, s, τ, hs1, hsH, hProd, hLe1, hLe2, hDiv⟩ :=
        hs.hUnforge r_sig B hrH hAdm.2 hLog hAdm.1 hFilt hNeG hUnexp'
      refine ⟨p, s, τ, ?_, ?_, ?_, hDiv⟩
      · change safetyProduced n Δ spec r.G (fun B => r.Adm B ∧ B.slot ≤ H)
          (fun u => u > H ∨ r.offline u) r.ownerOf r.newId r.ch r.kiOwn
          (fun p' s' => if s' ≤ H then r.recvPre p' s' else [])
          (contPostChain r) p s = some B
        rw [contProduced_eq_of_le r p hs1 hsH]
        exact hProd
      · dsimp only; rw [if_pos hsH]; exact hLe1
      · dsimp only; rw [if_pos hsH]; exact hLe2
    · rw [if_neg hrH] at hLog
      simp at hLog

/-- Global `ExposureBounded` implies the horizon-truncated `ExposureBounded` over
    `exposureUpTo`. -/
theorem exposureBounded_exposureUpTo {n ℓ φ H : Nat} {exposed : Exposure}
    (hBudget : ExposureBounded n ℓ φ exposed) :
    ExposureBounded n ℓ φ (exposureUpTo exposed H) := by
  classical
  intro v
  refine le_trans (Finset.card_le_card ?_) (hBudget v)
  intro s hs
  rcases Finset.mem_filter.mp hs with ⟨hsIco, r_sig, h1, h2, _, _, hExp⟩
  exact Finset.mem_filter.mpr ⟨hsIco, r_sig, h1, h2, hExp⟩

/-- Forgetful projection from `TimedSyncRunH` to `TimedSafetyCondH`. -/
theorem TimedSyncRunH.toSafetyCondH {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H) :
    TimedSafetyCondH r.toTimedRunCoreH :=
  { hIdInj := fun _ _ hA hB hGA hGB hid =>
      r.hIdInj hA hB (hGA.elim Or.inl (fun h => Or.inr h.1))
        (hGB.elim Or.inl (fun h => Or.inr h.1)) hid
    hChainOrder := fun _ _ _ hr hB hAdm _ hAvC hC hPrev =>
      r.hChainOrder hr hB hAdm hAvC (hC.elim Or.inl (fun h => Or.inr h.1)) hPrev
    hT := r.hT
    hPreLo := r.hPreLo
    hPreHi := r.hPreHi
    hPostHi := r.hPostHi
    hRecvPreAvail := r.hRecvPreAvail
    hRecvPostAvail := r.hRecvPostAvail
    hUnforge := r.hUnforge }

/-- **(B) Horizon-`H` cross-node, cross-time agreement** for a bare timed run `TimedRunCoreH`
    with horizon-`H` safety conditions under `ExposureBounded` (`fmax`), for any two slots
    `t, t' ≤ H`: the chains of two honest nodes agree on every block at least `n` blocks
    below both tips. -/
theorem timed_safety_finality_crossH
    {n Δ H ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H)
    (hs : TimedSafetyCondH r)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ (exposureUpTo r.exposed H))
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    (ht : t ≤ H) (ht' : t' ≤ H)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k := by
  let r' := toSafetyRun r hs
  have hEq1 : r'.postChain v t = r.postChain v t := contPostChain_eq_of_le r v t ht
  have hEq2 : r'.postChain v' t' = r.postChain v' t' := contPostChain_eq_of_le r v' t' ht'
  rw [← hEq1, ← hEq2]
  exact timed_safety_finality_cross r' hn hφ hBudget hL' v v' t t'
    (by rwa [hEq1]) (by rwa [hEq2])

/-- **(A) Horizon-`H` single-node non-reversion** for a bare timed run `TimedRunCoreH`
    with horizon-`H` safety conditions under `ExposureBounded` (`fmax`): a block at depth `n`
    on an honest node's chain at the end of slot `t` stays on that node's chain at every
    later slot `t' ≤ H`. -/
theorem timed_safety_finalityH
    {n Δ H ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H)
    (hs : TimedSafetyCondH r)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ (exposureUpTo r.exposed H))
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k := by
  let r' := toSafetyRun r hs
  have hEq1 : r'.postChain v t = r.postChain v t :=
    contPostChain_eq_of_le r v t (le_trans ht ht')
  have hEq2 : r'.postChain v t' = r.postChain v t' :=
    contPostChain_eq_of_le r v t' ht'
  rw [← hEq1, ← hEq2]
  exact timed_safety_finality r' hn hφ hBudget hL' v ht (by rwa [hEq1])

/-- **(B) Horizon-`H` cross-node, cross-time agreement** for `TimedSyncRunH` under
    `ExposureBounded` (`fmax`). -/
theorem timed_run_finality_crossH
    {n Δ H ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ (exposureUpTo r.exposed H))
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v v' : r.Owner) (t t' : Nat)
    (ht : t ≤ H) (ht' : t' ≤ H)
    {k : Nat}
    (hDeep  : k + n < (r.postChain v t).length)
    (hDeep' : k + n < (r.postChain v' t').length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v' t') k :=
  timed_safety_finality_crossH r.toTimedRunCoreH r.toSafetyCondH
    hn hφ hBudget hL' v v' t t' ht ht' hDeep hDeep'

/-- **(A) Horizon-`H` single-node non-reversion** for `TimedSyncRunH` under
    `ExposureBounded` (`fmax`). -/
theorem timed_run_finalityH
    {n Δ H ℓ φ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRunH n spec Δ H)
    (hn : 1 ≤ n)
    (hφ : Δ + 1 ≤ φ)
    (hBudget : ExposureBounded n ℓ φ (exposureUpTo r.exposed H))
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n < (r.postChain v t).length) :
    blockAt? (r.postChain v t) k = blockAt? (r.postChain v t') k :=
  timed_safety_finalityH r.toTimedRunCoreH r.toSafetyCondH
    hn hφ hBudget hL' v ht ht' hDeep

end MoltPetit.Model
