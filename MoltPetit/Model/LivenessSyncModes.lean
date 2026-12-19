import Spec.Model
import MoltPetit.Model.Soundness
import MoltPetit.Model.KeyStealingCert
import MoltPetit.Model.KeyStealingLockstepCert
import MoltPetit.Model.KeyRotationLiveness

/-!
# MoltPetit — Per-mode extension and exposure-decomposition lemmas (WP2)

Standalone mode lemmas for the `ModeSpec`-parametric synchronous timed liveness
theorem (`NIGHT-PLAN.md` §2.3):

1. Pointwise own-key signing completeness (`SigCorrectOn`, `A14`).
2. Mode 1 (`K`): floor-aware key-monotonicity extension and exposure decomposition.
3. Mode 2 (`Sched`): schedule-pinned extension and exposure decomposition.
4. Mode 3 (`Lock`): roster-generation lockstep extension and exposure decomposition.
-/

namespace MoltPetit.Model

/-! ## 1. Pointwise own-key signing completeness (`A14`) -/

/-- Pointwise own-key signing completeness (`A14`): producer `i`'s secret key
    at generation `j` produces a verifying signature for block `b` whenever `b`
    is at producer `i`'s slot and declares generation `j`. -/
def SigCorrectOn {σ sk pk : Type} (n : Nat) (ops : SigOps σ sk pk) (registry : KeyRegistry pk)
    (skOf : Nat → Nat → sk) (i j : Nat) (b : Block) : Prop :=
  producerForSlot n b.slot = i → b.keyIndex = j →
  ops.verify (registry i j) b (ops.sign (skOf i j) b) = true

/-- Pointwise signing completeness implies `SignedDeclared` for the block. -/
lemma signedDeclared_of_sigCorrectOn {σ sk pk : Type} {n : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk}
    {skOf : Nat → Nat → sk} {i j : Nat} {b : Block}
    (h : SigCorrectOn n ops registry skOf i j b)
    (hProd : producerForSlot n b.slot = i)
    (hKi : b.keyIndex = j) :
    SignedDeclared n ops registry b := by
  refine ⟨ops.sign (skOf i j) b, ?_⟩
  rw [hProd, hKi]
  exact h hProd hKi

/-- Global `SigCorrect` implies pointwise `SigCorrectOn` at every `(i, j, b)`. -/
lemma sigCorrectOn_of_sigCorrect {σ sk pk : Type} {n : Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk}
    {skOf : Nat → Nat → sk}
    (h : SigCorrect n ops registry skOf) (i j : Nat) (b : Block) :
    SigCorrectOn n ops registry skOf i j b :=
  h.verify_sign i j b

/-! ## 2. Mode 1 (`K`) extension & exposure decomposition -/

/-- A singleton genesis chain satisfies `keyMonoOk`. -/
lemma keyMonoOk_genesis (n gid : Nat) :
    keyMonoOk n [genesisBlock gid] = true := rfl

/-- Appending a floor-aware block preserves `keyMonoOk`. -/
lemma keyMonoOk_extend_floorAware {n s newId ch : Nat} {kiOwn : Nat → Nat}
    {c : Chain} {tip : Block}
    (hMono : keyMonoOk n c = true)
    (hTip : c.getLast? = some tip) :
    keyMonoOk n (c ++ [nextBlock s newId ch (max (kiOwn s) (keyFloor n c (producerForSlot n s))) tip]) = true := by
  have _ := hTip
  refine keyMonoOk_append_of_from hMono ?_
  rw [keyMonoFrom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.le_max_right _ _, rfl⟩

/-- Mode 1 exposure predicate: Byzantine, clock-drifted, rented at the same
    producer seat, or key-stolen at or before signing slot `r`. -/
def mode1Exposed (n : Nat) (byz drift : Nat → Prop) (rented : ByzantineSlots)
    (stolen : Nat → Nat → Prop) : Exposure :=
  fun s r =>
    byz (s % n) ∨ drift (s % n) ∨ (rented r ∧ r % n = s % n) ∨
      ∃ θ, stolen (s % n) θ ∧ θ ≤ r

/-- Mode 1 adversarial-bad slot predicate (seat-level Byzantine, drift, or theft). -/
def mode1AdvBad (n : Nat) (byz drift : Nat → Prop)
    (stolen : Nat → Nat → Prop) : ByzantineSlots :=
  fun s => byz (s % n) ∨ drift (s % n) ∨ ∃ θ, stolen (s % n) θ

/-- Mode 1 exposure decomposes into same-seat rental or adversarial-bad slot. -/
lemma mode1_exposed_decomp {n r : Nat} {byz drift : Nat → Prop}
    {rented : ByzantineSlots} {stolen : Nat → Nat → Prop} {B : Block}
    (h : mode1Exposed n byz drift rented stolen B.slot r) :
    (rented r ∧ r % n = B.slot % n) ∨ mode1AdvBad n byz drift stolen B.slot := by
  rcases h with hByz | hDrift | hRent | ⟨θ, hStolen, _⟩
  · exact Or.inr (Or.inl hByz)
  · exact Or.inr (Or.inr (Or.inl hDrift))
  · exact Or.inl hRent
  · exact Or.inr (Or.inr (Or.inr ⟨θ, hStolen⟩))

/-! ## 3. Mode 2 (`Sched`) extension & exposure decomposition -/

/-- A singleton genesis chain satisfies `schedPinned` whenever `schedule 0 = 0`. -/
lemma schedPinned_genesis {schedule : Nat → Nat} (hG0 : schedule 0 = 0) (gid : Nat) :
    schedPinned schedule [genesisBlock gid] = true := by
  simp [schedPinned, genesisBlock, hG0]

/-- Appending a block declaring `schedule s` preserves `schedPinned`. -/
lemma schedPinned_extend {schedule : Nat → Nat} {c : Chain} {tip : Block}
    {s newId ch : Nat}
    (hP : schedPinned schedule c = true) :
    schedPinned schedule (c ++ [nextBlock s newId ch (schedule s) tip]) = true := by
  rw [schedPinned, List.all_append]
  rw [schedPinned] at hP
  simp [hP, nextBlock]

/-- Mode 2 exposure predicate: Byzantine, clock-drifted, rented at the same
    producer seat, or stolen at a generation `≥ schedule s` at signing slot `r`. -/
def mode2Exposed (n : Nat) (schedule : Nat → Nat) (byz drift : Nat → Prop)
    (rented : ByzantineSlots) (Stolen : Nat → Nat → Nat → Prop) : Exposure :=
  fun s r =>
    byz (s % n) ∨ drift (s % n) ∨ (rented r ∧ r % n = s % n) ∨
      ∃ j, schedule s ≤ j ∧ Stolen (s % n) j r

/-- Mode 2 adversarial-bad slot predicate using `theftSched`. -/
def mode2AdvBad (n : Nat) (schedule : Nat → Nat) (byz drift : Nat → Prop)
    (Stolen : Nat → Nat → Nat → Prop) : ByzantineSlots :=
  fun s =>
    byz (s % n) ∨ drift (s % n) ∨ theftSched n schedule (fun i j => ∃ r, Stolen i j r) s

/-- Mode 2 exposure decomposes into same-seat rental or adversarial-bad slot. -/
lemma mode2_exposed_decomp {n r : Nat} {schedule : Nat → Nat}
    {byz drift : Nat → Prop} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Nat → Prop} {B : Block}
    (h : mode2Exposed n schedule byz drift rented Stolen B.slot r) :
    (rented r ∧ r % n = B.slot % n) ∨ mode2AdvBad n schedule byz drift Stolen B.slot := by
  rcases h with hByz | hDrift | hRent | ⟨j, hLe, hStolen⟩
  · exact Or.inr (Or.inl hByz)
  · exact Or.inr (Or.inr (Or.inl hDrift))
  · exact Or.inl hRent
  · exact Or.inr (Or.inr (Or.inr ⟨j, hLe, r, hStolen⟩))

/-! ## 4. Mode 3 (`Lock`) extension & exposure decomposition -/

/-- A singleton genesis chain satisfies `lockstepOk`. -/
lemma lockstepOk_genesis (n gid : Nat) :
    lockstepOk n [genesisBlock gid] = true := rfl

/-- Appending a block declaring `rosterGen (s / n)` preserves `keyMonoOk`,
    `lockstepOk`, and the `rosterGen` block filter whenever `rosterGen` is
    monotone and `c` is valid with tip strictly before `s`. -/
lemma lockstep_extend_rosterGen {n s newId ch : Nat} {rosterGen : Nat → Nat}
    {c : Chain} {tip : Block}
    (hMono : Monotone rosterGen)
    (hV : validChain n c = true)
    (hK : keyMonoOk n c = true)
    (hL : lockstepOk n c = true)
    (hFilt : ∀ B ∈ c, B.keyIndex = rosterGen (B.slot / n))
    (hTip : c.getLast? = some tip)
    (hLt : tip.slot < s) :
    let b := nextBlock s newId ch (rosterGen (s / n)) tip
    keyMonoOk n (c ++ [b]) = true ∧
    lockstepOk n (c ++ [b]) = true ∧
    b.keyIndex = rosterGen (b.slot / n) := by
  intro b
  have hS : StrictSlots c := (validChain_sound hV).2.1
  have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hTip
  have hSlotLt : ∀ a ∈ c, a.slot < s := by
    intro a ha
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem ha
    have hkLen : k < c.length := by
      unfold blockAt? at hk
      exact (List.getElem?_eq_some_iff.mp hk).1
    have haLe : a.slot ≤ tip.slot := by
      by_cases hEq : k = c.length - 1
      · rw [hEq, hTipAt] at hk
        injection hk with hEqB
        rw [hEqB]
      · have hlt : k < c.length - 1 := by omega
        exact Nat.le_of_lt (strictSlots_lt hS hk hTipAt hlt)
    omega
  have hFloor : keyFloor n c (producerForSlot n s) ≤ rosterGen (s / n) := by
    by_cases h0 : 0 < keyFloor n c (producerForSlot n s)
    · obtain ⟨B, hBmem, _, hBk⟩ := exists_keyFloor_witness h0
      have hBLt : B.slot < s := hSlotLt B hBmem
      have hDiv : B.slot / n ≤ s / n := Nat.div_le_div_right (Nat.le_of_lt hBLt)
      rw [← hBk, hFilt B hBmem]
      exact hMono hDiv
    · omega
  have hKeyExt : keyMonoOk n (c ++ [b]) = true := by
    refine keyMonoOk_append_of_from hK ?_
    rw [keyMonoFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hFloor, rfl⟩
  have hLockExt : lockstepOk n (c ++ [b]) = true := by
    rw [lockstepOk_append_iff]
    refine ⟨hL, rfl, ?_⟩
    intro a ha b' hb'
    simp only [List.mem_singleton] at hb'
    subst hb'
    have haLt : a.slot < s := hSlotLt a ha
    have haDiv : a.slot / n ≤ s / n := Nat.div_le_div_right (Nat.le_of_lt haLt)
    have haKi : a.keyIndex = rosterGen (a.slot / n) := hFilt a ha
    refine ⟨fun hEqDiv => ?_, ?_⟩
    · change a.keyIndex = rosterGen (s / n)
      rw [haKi]
      exact congrArg rosterGen hEqDiv
    · change a.keyIndex ≤ rosterGen (s / n)
      rw [haKi]
      exact hMono haDiv
  exact ⟨hKeyExt, hLockExt, rfl⟩

/-- Mode 3 exposure predicate: Byzantine, clock-drifted, rented at the same
    producer seat, or stolen at generation `rosterGen (s / n)` at signing slot `r`. -/
def mode3Exposed (n : Nat) (rosterGen : Nat → Nat) (byz drift : Nat → Prop)
    (rented : ByzantineSlots) (Stolen : Nat → Nat → Nat → Prop) : Exposure :=
  fun s r =>
    byz (s % n) ∨ drift (s % n) ∨ (rented r ∧ r % n = s % n) ∨
      Stolen (s % n) (rosterGen (s / n)) r

/-- Mode 3 adversarial-bad slot predicate. -/
def mode3AdvBad (n : Nat) (rosterGen : Nat → Nat) (byz drift : Nat → Prop)
    (Stolen : Nat → Nat → Nat → Prop) : ByzantineSlots :=
  fun s =>
    byz (s % n) ∨ drift (s % n) ∨ ∃ r, Stolen (s % n) (rosterGen (s / n)) r

/-- Mode 3 exposure decomposes into same-seat rental or adversarial-bad slot. -/
lemma mode3_exposed_decomp {n r : Nat} {rosterGen : Nat → Nat}
    {byz drift : Nat → Prop} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Nat → Prop} {B : Block}
    (h : mode3Exposed n rosterGen byz drift rented Stolen B.slot r) :
    (rented r ∧ r % n = B.slot % n) ∨ mode3AdvBad n rosterGen byz drift Stolen B.slot := by
  rcases h with hByz | hDrift | hRent | hStolen
  · exact Or.inr (Or.inl hByz)
  · exact Or.inr (Or.inr (Or.inl hDrift))
  · exact Or.inl hRent
  · exact Or.inr (Or.inr (Or.inr ⟨r, hStolen⟩))

end MoltPetit.Model
