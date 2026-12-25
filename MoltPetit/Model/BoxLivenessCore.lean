import Spec.Model
import MoltPetit.Model.LivenessSyncRunCore
import MoltPetit.Model.LivenessSyncHorizon

/-!
# Box Liveness Core

- **Horizon-`H` adapter**: `TimedRunCoreH.toTimedRunCore` embeds a horizon-`H` run core into
  `TimedRunCore` by marking all slots `> H` offline, with agreement of `postChain`,
  `preChain`, and `produced` up to `H`.
- **Chain invariants**: chain invariants for `postChain` and `preChain` on a bare
  `TimedRunCoreH` (requiring only genesis `chainCheck` / `ModeSpecOk`, with no record, timing,
  clock, availability, or `4 ≤ n` premises), `produceBlock?` independence on `preChain`, and
  `ModeSpecOk.extend_ok` preservation on `preChain`.
-/

namespace MoltPetit.Model

private lemma lastHonest_congr_le {bad1 bad2 : Nat → Prop} :
    ∀ k : Nat, (∀ u ≤ k, bad1 u ↔ bad2 u) → lastHonest bad1 k = lastHonest bad2 k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : lastHonest bad1 k = lastHonest bad2 k :=
      lastHonest_congr_le k (fun u hu => h u (Nat.le_succ_of_le hu))
    have h1 : bad1 (k + 1) ↔ bad2 (k + 1) := h (k + 1) (le_refl _)
    by_cases hbad : bad1 (k + 1)
    · have hbad2 : bad2 (k + 1) := h1.mp hbad
      simp [lastHonest, hbad, hbad2, hk]
    · have hbad2 : ¬ bad2 (k + 1) := fun hx => hbad (h1.mpr hx)
      simp [lastHonest, hbad, hbad2]

/-! ## Horizon-`H` adapter to `TimedRunCore` -/

/-- Embed a horizon-`H` run core into `TimedRunCore` by marking all slots `> H` offline. -/
def TimedRunCoreH.toTimedRunCore {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) : TimedRunCore n spec Δ where
  Owner          := r.Owner
  ownerOf        := r.ownerOf
  inNet          := r.inNet
  honestNonempty := r.honestNonempty
  gid            := r.gid
  Adm            := r.Adm
  exposed        := r.exposed
  rented         := r.rented
  advBad         := r.advBad
  offline        := fun s => s > H ∨ r.offline s
  outOfT         := r.outOfT
  honest_mapped  := by
    intro s hs hNotBad
    have hsH : s ≤ H := by
      by_contra hGt
      have hGt' : s > H := Nat.lt_of_not_le hGt
      exact hNotBad (Or.inr (Or.inr (Or.inl (Or.inl hGt'))))
    have hNotBadH : ¬ (r.rented s ∨ r.advBad s ∨ (r.offline s ∨ r.outOfT s)) := by
      intro hBad
      rcases hBad with h | h | h | h
      · exact hNotBad (Or.inl h)
      · exact hNotBad (Or.inr (Or.inl h))
      · exact hNotBad (Or.inr (Or.inr (Or.inl (Or.inr h))))
      · exact hNotBad (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨p, hOwn, hNet, hPrev⟩ := r.honest_mapped s hs hsH hNotBadH
    have hLastEq :
        lastHonest
          (fun u => r.rented u ∨ r.advBad u ∨ ((u > H ∨ r.offline u) ∨ r.outOfT u)) (s - 1) =
        lastHonest (fun u => r.rented u ∨ r.advBad u ∨ (r.offline u ∨ r.outOfT u)) (s - 1) := by
      apply lastHonest_congr_le
      intro u hu
      have huH : ¬ (u > H) := by omega
      simp [huH]
    refine ⟨p, hOwn, hNet, ?_⟩
    simpa [hLastEq] using hPrev
  log            := r.log
  K              := r.K
  σ_t            := r.σ_t
  δ_t            := r.δ_t
  d_net          := r.d_net
  pre            := r.pre
  post           := r.post
  newId          := r.newId
  ch             := r.ch
  kiOwn          := r.kiOwn
  recvPre        := r.recvPre
  recvPost       := r.recvPost

/-- `postChain` of the adapted `TimedRunCore` agrees with `TimedRunCoreH.postChain`
    at every slot. -/
theorem TimedRunCoreH.toTimedRunCore_postChain_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) (s : Nat) :
    r.toTimedRunCore.postChain p s = r.postChain p s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm)
        ((r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.toTimedRunCore.postChain p s)) =
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm)
        ((r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s))
    rw [ih]

/-- `preChain` of the adapted `TimedRunCore` agrees with `TimedRunCoreH.preChain`
    at every slot. -/
theorem TimedRunCoreH.toTimedRunCore_preChain_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) (s : Nat) :
    r.toTimedRunCore.preChain p s = r.preChain p s := by
  cases s with
  | zero => rfl
  | succ s =>
    change (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.toTimedRunCore.postChain p s) =
      (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s)
    rw [r.toTimedRunCore_postChain_eq p s]

/-- `produced` of the adapted `TimedRunCore` agrees with `TimedRunCoreH.produced`
    for every slot `s ≤ H`. -/
theorem TimedRunCoreH.toTimedRunCore_produced_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) {s : Nat} (hsH : s ≤ H) :
    r.toTimedRunCore.produced p s = r.produced p s := by
  unfold TimedRunCore.produced TimedRunCoreH.produced
  have hNotGt : ¬ (s > H) := Nat.not_lt.mpr hsH
  have hOff : r.toTimedRunCore.offline s ↔ r.offline s := by
    simp [TimedRunCoreH.toTimedRunCore, hNotGt]
  have hPre := r.toTimedRunCore_preChain_eq p s
  split_ifs with h1 h2 h2
  · rw [hPre]
    rfl
  · exfalso
    exact h2 ⟨h1.1, fun h => h1.2.1 (hOff.mpr h), h1.2.2⟩
  · exfalso
    exact h1 ⟨h2.1, fun h => h2.2.1 (hOff.mp h), h2.2.2⟩
  · rfl

/-- `produced` of the adapted `TimedRunCore` is `none` for every slot `s > H`. -/
theorem TimedRunCoreH.toTimedRunCore_produced_of_gt {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) {s : Nat} (hsH : H < s) :
    r.toTimedRunCore.produced p s = none := by
  unfold TimedRunCore.produced
  have hOff : r.toTimedRunCore.offline s := Or.inl hsH
  simp [hOff]

/-- `HonestPart` of the adapted `TimedRunCore` is equivalent to `TimedRunCoreH.HonestPart`. -/
theorem TimedRunCoreH.toTimedRunCore_honestPart_iff {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (r_sig : Nat) (B : Block) :
    r.toTimedRunCore.HonestPart r_sig B ↔ r.HonestPart r_sig B := by
  constructor
  · rintro ⟨p, s, τ, hProd, hLe1, hLe2, hDiv⟩
    have hsH : s ≤ H := by
      by_contra hGt
      have hNone := r.toTimedRunCore_produced_of_gt p (Nat.lt_of_not_le hGt)
      rw [hNone] at hProd
      cases hProd
    have hs1 : 1 ≤ s := by
      by_contra hLt
      have hNone : r.toTimedRunCore.produced p s = none := by
        unfold TimedRunCore.produced
        simp [hLt]
      rw [hNone] at hProd
      cases hProd
    rw [r.toTimedRunCore_produced_eq p hsH] at hProd
    exact ⟨p, s, τ, hs1, hsH, hProd, hLe1, hLe2, hDiv⟩
  · rintro ⟨p, s, τ, _hs1, hsH, hProd, hLe1, hLe2, hDiv⟩
    rw [← r.toTimedRunCore_produced_eq p hsH] at hProd
    exact ⟨p, s, τ, hProd, hLe1, hLe2, hDiv⟩

/-! ## Bare `TimedRunCoreH` chain invariants and `produceBlock?` properties -/

/-- Minimal chain invariant preserved by `sel` at observation slot `now` on a bare
    `TimedRunCoreH`. -/
def TimedRunCoreH.ChainInv {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (c : Chain) : Prop :=
  c ≠ [] ∧
  c.head? = some r.G ∧
  validChain n c = true ∧
  spec.chainCheck c = true ∧
  (∀ B ∈ c, B ≠ r.G → r.Adm B ∧ spec.blockFilter B) ∧
  tipSlotD c ≤ now

private lemma validChain_genesis_any (n gid : Nat) :
    validChain n [genesisBlock gid] = true := by
  rcases n with _ | _ | n <;>
    simp [validChain, genesisOk, linksOk, maturedWindowsDense, windowDense, windowCount,
      blockInWindow, quorum, genesisBlock]

private lemma ChainInv.mono_now {n Δ H : Nat} {spec : ModeSpec n}
    {r : TimedRunCoreH n spec Δ H} {now now' : Nat} {c : Chain}
    (hInv : r.ChainInv now c) (hLe : now ≤ now') :
    r.ChainInv now' c :=
  ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, le_trans hInv.2.2.2.2.2 hLe⟩

private lemma sel_preserves_chainInv {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (cur cand : Chain)
    (hCur : r.ChainInv now cur) :
    r.ChainInv now (sel n Δ now spec r.G r.Adm cur cand) := by
  unfold sel
  split_ifs with h
  · rcases h with ⟨hV, hChk, hHead, hAdm, hTipLe, _⟩
    refine ⟨?_, hHead, hV, hChk, ?_, hTipLe⟩
    · intro hNil; simp [hNil] at hHead
    · intro B hB hNe
      rcases hAdm B hB with hG | hAB
      · exact absurd hG hNe
      · exact hAB
  · exact hCur

private lemma foldl_sel_chainInv {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (now : Nat) (cs : List Chain) (cur : Chain)
    (hCur : r.ChainInv now cur) :
    r.ChainInv now (cs.foldl (sel n Δ now spec r.G r.Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    exact ih (sel n Δ now spec r.G r.Adm cur cand) (sel_preserves_chainInv r now cur cand hCur)

/-- Every `postChain p t` satisfies `ChainInv` at slot `t` whenever
    `spec.chainCheck [r.G] = true`. -/
theorem TimedRunCoreH.postChain_chainInv {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (hGen : spec.chainCheck [r.G] = true)
    (p : r.Owner) (t : Nat) :
    r.ChainInv t (r.postChain p t) := by
  induction t with
  | zero =>
    refine ⟨by simp [TimedRunCoreH.postChain], rfl, validChain_genesis_any n r.gid, hGen, ?_, ?_⟩
    · intro B hB hNe
      simp only [TimedRunCoreH.postChain, List.mem_singleton] at hB
      exact absurd hB hNe
    · simp [TimedRunCoreH.postChain, tipSlotD, TimedRunCoreH.G, genesisBlock]
  | succ t ih =>
    have hPre : r.ChainInv t (r.preChain p (t + 1)) :=
      foldl_sel_chainInv r t (r.recvPre p (t + 1)) (r.postChain p t) ih
    exact foldl_sel_chainInv r (t + 1) (r.recvPost p (t + 1)) (r.preChain p (t + 1))
      (ChainInv.mono_now hPre (Nat.le_succ t))

/-- Every `preChain p s` satisfies `ChainInv` at observation slot `s - 1` whenever
    `spec.chainCheck [r.G] = true`. -/
theorem TimedRunCoreH.preChain_chainInv {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (hGen : spec.chainCheck [r.G] = true)
    (p : r.Owner) (s : Nat) :
    r.ChainInv (s - 1) (r.preChain p s) := by
  cases s with
  | zero =>
    refine ⟨by simp [TimedRunCoreH.preChain], rfl, validChain_genesis_any n r.gid, hGen, ?_, ?_⟩
    · intro B hB hNe
      simp only [TimedRunCoreH.preChain, List.mem_singleton] at hB
      exact absurd hB hNe
    · simp [TimedRunCoreH.preChain, tipSlotD, TimedRunCoreH.G, genesisBlock]
  | succ t =>
    exact foldl_sel_chainInv r t (r.recvPre p (t + 1)) (r.postChain p t)
      (r.postChain_chainInv hGen p t)

/-- Under `ModeSpecOk spec`, every block in `preChain p s` (including `r.G`) satisfies
    `spec.blockFilter`. -/
theorem TimedRunCoreH.preChain_blockFilter {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (hMode : ModeSpecOk spec)
    (p : r.Owner) (s : Nat) :
    ∀ B ∈ r.preChain p s, spec.blockFilter B := by
  have hGen := hMode.genesis_ok r.gid
  have hInv := r.preChain_chainInv hGen.1 p s
  intro B hB
  by_cases hEq : B = r.G
  · rw [hEq]
    exact hGen.2
  · exact (hInv.2.2.2.2.1 B hB hEq).2

private lemma sel_preserves_tipSlot_le {n Δ : Nat} {spec : ModeSpec n}
    {G : Block} {Adm : Block → Prop} (now : Nat) (cur cand : Chain)
    (hCur : tipSlotD cur ≤ now) :
    tipSlotD (sel n Δ now spec G Adm cur cand) ≤ now := by
  unfold sel
  split_ifs with h
  · exact h.2.2.2.2.1
  · exact hCur

private lemma foldl_sel_tipSlot_le {n Δ : Nat} {spec : ModeSpec n}
    {G : Block} {Adm : Block → Prop} (now : Nat) (cs : List Chain) (cur : Chain)
    (hCur : tipSlotD cur ≤ now) :
    tipSlotD (cs.foldl (sel n Δ now spec G Adm) cur) ≤ now := by
  induction cs generalizing cur with
  | nil => exact hCur
  | cons cand rest ih =>
    exact ih (sel n Δ now spec G Adm cur cand) (sel_preserves_tipSlot_le now cur cand hCur)

private lemma postChain_tipSlot_le {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) :
    ∀ t : Nat, tipSlotD (r.postChain p t) ≤ t
  | 0 => by simp [TimedRunCoreH.postChain, tipSlotD, TimedRunCoreH.G, genesisBlock]
  | t + 1 => by
    have ih := postChain_tipSlot_le r p t
    have hPre : tipSlotD (r.preChain p (t + 1)) ≤ t :=
      foldl_sel_tipSlot_le t (r.recvPre p (t + 1)) (r.postChain p t) ih
    exact foldl_sel_tipSlot_le (t + 1) (r.recvPost p (t + 1)) (r.preChain p (t + 1))
      (Nat.le_trans hPre (Nat.le_succ t))

/-- For `1 ≤ s`, the tip slot of `preChain p s` is strictly less than `s`. -/
theorem TimedRunCoreH.preChain_tipSlot_lt {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H)
    (p : r.Owner) {s : Nat} (hs : 1 ≤ s) :
    tipSlotD (r.preChain p s) < s := by
  cases s with
  | zero => omega
  | succ t =>
    have hLe : tipSlotD (r.preChain p (t + 1)) ≤ t :=
      foldl_sel_tipSlot_le t (r.recvPre p (t + 1)) (r.postChain p t) (postChain_tipSlot_le r p t)
    exact Nat.lt_succ_of_le hLe

/-- Whether `produceBlock?` on `preChain p s` returns a block is independent of `newId`,
    `contentsHash`, and `keyIndex`. -/
theorem TimedRunCoreH.preChain_produceBlock_isSome_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (p : r.Owner) (s : Nat)
    (me newId1 ch1 ki1 newId2 ch2 ki2 : Nat) :
    (produceBlock? n me s newId1 ch1 ki1 (r.preChain p s)).isSome =
      (produceBlock? n me s newId2 ch2 ki2 (r.preChain p s)).isSome := by
  cases h1 : produceBlock? n me s newId1 ch1 ki1 (r.preChain p s) with
  | none =>
    cases h2 : produceBlock? n me s newId2 ch2 ki2 (r.preChain p s) with
    | none => rfl
    | some b2 =>
      obtain ⟨b1, h1', _⟩ := produceBlock_indep (newId2 := newId1) (ch2 := ch1) (ki2 := ki1) h2
      rw [h1] at h1'
      cases h1'
  | some b1 =>
    obtain ⟨b2, h2', _⟩ := produceBlock_indep (newId2 := newId2) (ch2 := ch2) (ki2 := ki2) h1
    rw [h2']
    rfl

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
      · rw [if_pos hV] at h; cases h; exact ⟨tip, hMe, rfl, rfl, hV⟩
      · simp [hV] at h
  · simp [hMe] at h

/-- Extending `preChain p s` with a block produced under `spec.chooseKi` is valid,
    preserves `spec.chainCheck`, satisfies `spec.blockFilter`, and has slot `s`. -/
theorem TimedRunCoreH.preChain_produceBlock_extend_ok {n Δ H : Nat} {spec : ModeSpec n}
    (r : TimedRunCoreH n spec Δ H) (hMode : ModeSpecOk spec)
    (p : r.Owner) (s me newId ch : Nat) (kiOwn : Nat → Nat) {b : Block}
    (hProd : produceBlock? n me s newId ch (spec.chooseKi kiOwn s (r.preChain p s))
      (r.preChain p s) = some b) :
    validChain n (r.preChain p s ++ [b]) = true ∧
    spec.chainCheck (r.preChain p s ++ [b]) = true ∧
    spec.blockFilter b ∧
    b.slot = s := by
  obtain ⟨tip, _hMe, hTip, hBeq, hVProd⟩ := produceBlock_unfold_some hProd
  have hInv := r.preChain_chainInv (hMode.genesis_ok r.gid).1 p s
  have hTipLt : tip.slot < s := by
    cases s with
    | zero =>
      exfalso
      have hPre0 : r.preChain p 0 = [r.G] := rfl
      rw [hPre0] at hTip hVProd
      simp only [List.getLast?_singleton, Option.some.injEq] at hTip
      subst hTip
      simp only [List.singleton_append, validChain, linksOk, childOk, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hVProd
      have hSlotGt : r.G.slot < b.slot := hVProd.1.2.2.1
      have hBSlot : b.slot = 0 := by rw [hBeq]; rfl
      have hGSlot : r.G.slot = 0 := rfl
      omega
    | succ t =>
      have hLe : tipSlotD (r.preChain p (t + 1)) < t + 1 :=
        r.preChain_tipSlot_lt p (Nat.succ_pos t)
      have hTipEq : tipSlotD (r.preChain p (t + 1)) = tip.slot := by
        simp [tipSlotD, hTip]
      rw [hTipEq] at hLe
      exact hLe
  have hPreFilt : ∀ B ∈ r.preChain p s, spec.blockFilter B :=
    r.preChain_blockFilter hMode p s
  have hExt := hMode.extend_ok (r.preChain p s) tip s newId ch kiOwn
    hInv.2.2.1 hInv.2.2.2.1 hPreFilt hTip hTipLt
  rw [← hBeq] at hExt
  refine ⟨hVProd, hExt.1, hExt.2, ?_⟩
  rw [hBeq]; rfl

end MoltPetit.Model
