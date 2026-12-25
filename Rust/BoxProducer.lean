import Rust.CertRunSim
import MoltPetit.Model.LivenessSyncModes
import MoltPetit.Model.LivenessSyncRunCore

/-!
# Rust Producer, Signing Box, and Mode-3 Selection Wrapper

Verified bridge between the extracted Rust production/box/selection functions in
`Spec/Rust.lean` and the synchronous model in `Spec/Model.lean` and `Rust/CertRunSim.lean`:

- **The signing box**: single-step specifications and finite-sequence invariants from
  `SealStore.Empty` for `seal_lookup`, `seal_with`, and `seal_block` (write-once full entries,
  at most one signed block with one signature per slot, provenance from an open-window call
  with a key on a valid own slot, `SigOn` verification, returning the existing entry when full,
  and never storing when `window_open = false`).
- **Block proposal (`key_floor_deployed`, `choose_key_deployed`, `propose_block_deployed`)**:
  across all four `SelectMode`s, for a well-formed pair standing for a valid chain with
  `0 < era`, monotone `rosterGen`, and `u64` bounds, `key_floor_deployed` equals `keyFloor`,
  `choose_key_deployed` equals `chooseKi`, and `propose_block_deployed` succeeds and returns
  a block iff `produceBlock?` does (with identical id, contents, version, and slot).
- **Attaching and box production (`attach_sealed_deployed`, `produce_with_box`,
  `box_slot_entry_eq_produceBlock`)**: attaching any entry sealed for a proposal from `cc` (by
  this run or another run of the same slot from `cc`, even with other contents) succeeds with a
  non-empty suffix standing for the extended chain; exact characterization of all four
  `ProduceOutcome`s of `produce_with_box`; and the honest-slot equivalence between a sealed box
  entry and `produceBlock?`.
- **Mode-3 wrapper (`suffix_on_roster`, `select_node_wire`, `select_node_wire_list`)**: equals
  `select_deployed_wire` / `select_deployed_wire_list` on candidates passing `suffix_on_roster`
  in `.Lock` mode and on all candidates in the other three modes, carrying over
  `select_deployed_wire_foldlM_equiv` from `Rust.CertRunSim`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

/-! ## The Signing Box (`seal_lookup`, `seal_with`, `seal_block`) -/

/-- A single `seal_with` submission `(block, sig)` where the new signature `sig` is an
    input of the step. -/
structure SealWithCall where
  block : Block
  sig : Hash

/-- A single call to `seal_block` on a node's signing box. -/
structure SealBlockCall where
  window_open : Bool
  sk : Option Hash
  block : Block

/-- Execute a finite sequence of `seal_with` calls from `store`, returning the list of
    step results. -/
def runSealWithCalls (store : SealStore) : List SealWithCall → Result (List SealResult)
  | [] => ok []
  | c :: rest => do
    let res ← seal_with store c.block c.sig
    let tail ← runSealWithCalls res.store rest
    ok (res :: tail)

/-- Execute a finite sequence of `seal_block` calls from `store`, returning the list of
    step results. -/
def runSealBlockCalls {C : Type} (I : Crypto C) (n me : U64) (crypto : C)
    (store : SealStore) : List SealBlockCall → Result (List SealResult)
  | [] => ok []
  | c :: rest => do
    let res ← seal_block I n me c.window_open c.sk crypto store c.block
    let tail ← runSealBlockCalls I n me crypto res.store rest
    ok (res :: tail)

/-- Store after executing the first `k` steps of a `SealResult` list starting from `store₀`. -/
def storeAtStep (store₀ : SealStore) (ress : List SealResult) (k : Nat) : SealStore :=
  match k, ress with
  | 0, _ => store₀
  | _ + 1, [] => store₀
  | k + 1, r :: rs => storeAtStep r.store rs k

/-- `clone_signed_block` is the identity in `Result`. -/
theorem clone_signed_block_eq (sb : SignedBlock) :
    clone_signed_block sb = ok sb := by
  rw [clone_signed_block, clone_block]
  simp

/-- `seal_lookup` is total on every store and slot. -/
theorem seal_lookup_total (store : SealStore) (slot : U64) :
    ∃ o : Option SignedBlock, seal_lookup store slot = ok o := by
  induction store with
  | Empty =>
    rw [seal_lookup]
    exact ⟨none, rfl⟩
  | Entry sb rest ih =>
    rw [seal_lookup]
    by_cases h : sb.block.slot = slot
    · simp only [h, ite_true, clone_signed_block_eq, bind_tc_ok]
      exact ⟨some sb, rfl⟩
    · simp only [h, ite_false]
      exact ih

/-- **Single step, `seal_with` on a full slot (`X2`)**: if `slot = block.slot` already
    has an entry `sb` in `store`, `seal_with` leaves the store unchanged and returns `sb`. -/
theorem seal_with_eq_of_some {store : SealStore} {block : Block} {sig : Hash} {sb : SignedBlock}
    (hLook : seal_lookup store block.slot = ok (some sb)) :
    seal_with store block sig = ok { store := store, entry := some sb } := by
  rw [seal_with, hLook]
  simp

/-- **Single step, `seal_with` on an empty slot**: if `block.slot` is empty in `store`,
    `seal_with` prepends `{ block, sig }` and returns it. -/
theorem seal_with_eq_of_none {store : SealStore} {block : Block} {sig : Hash}
    (hLook : seal_lookup store block.slot = ok none) :
    seal_with store block sig =
      ok { store := SealStore.Entry { block, sig } store, entry := some { block, sig } } := by
  rw [seal_with, hLook]
  simp [clone_signed_block_eq]

/-- **Write-once lookup preservation for `seal_with` (`X2`)**: any full slot remains
    unchanged after `seal_with`, other slots are unchanged, and an empty `block.slot` becomes
    `some { block, sig }`. -/
theorem seal_lookup_seal_with {store : SealStore} {block : Block} {sig : Hash} {res : SealResult}
    (hSeal : seal_with store block sig = ok res) :
    (∀ slot sb, seal_lookup store slot = ok (some sb) →
      seal_lookup res.store slot = ok (some sb)) ∧
    (∀ slot, slot ≠ block.slot → seal_lookup res.store slot = seal_lookup store slot) ∧
    (seal_lookup store block.slot = ok none →
      seal_lookup res.store block.slot = ok (some { block, sig })) := by
  obtain ⟨o, ho⟩ := seal_lookup_total store block.slot
  cases o with
  | none =>
    rw [seal_with_eq_of_none ho] at hSeal
    injection hSeal with hRes; subst hRes
    refine ⟨?_, ?_, ?_⟩
    · intro slot sb hLook
      rw [seal_lookup]
      by_cases hEq : block.slot = slot
      · subst hEq
        rw [ho] at hLook; cases hLook
      · simp only [hEq, ite_false]
        exact hLook
    · intro slot hNe
      rw [seal_lookup]
      have hNe' : block.slot ≠ slot := fun h => hNe h.symm
      simp only [hNe', ite_false]
    · intro _
      rw [seal_lookup]
      simp [clone_signed_block_eq]
  | some sb0 =>
    rw [seal_with_eq_of_some ho] at hSeal
    injection hSeal with hRes; subst hRes
    refine ⟨fun _ _ h => h, fun _ _ => rfl, fun h => by rw [ho] at h; cases h⟩

/-- **Single step, `seal_block` on a full slot (`X2`)**: when `block.slot` already holds
    an entry `sb`, `seal_block` returns `{ store, entry := some sb }` without checking the
    window, key, or calling `sign`. -/
theorem seal_block_of_full {C : Type} (I : Crypto C) (n me : U64) (window_open : Bool)
    (sk : Option Hash) (crypto : C) {store : SealStore} {block : Block} {sb : SignedBlock}
    (hLook : seal_lookup store block.slot = ok (some sb)) :
    seal_block I n me window_open sk crypto store block =
      ok { store := store, entry := some sb } := by
  rw [seal_block, hLook]
  simp

/-- **Single step, `seal_block` on an empty slot without signing (`X4`)**: when
    `block.slot` is empty and any guard fails (`n = 0`, `block.slot = 0`, not `me`'s slot,
    `window_open = false`, or `sk = none`), `seal_block` returns `{ store, entry := none }`
    without calling `sign`. -/
theorem seal_block_empty_no_sign {C : Type} (I : Crypto C) (n me : U64) (window_open : Bool)
    (sk : Option Hash) (crypto : C) {store : SealStore} {block : Block}
    (hLook : seal_lookup store block.slot = ok none)
    (hGuard : n = 0#u64 ∨ block.slot = 0#u64 ∨ (1 ≤ n.val ∧ block.slot.val % n.val ≠ me.val) ∨
      window_open = false ∨ sk = none) :
    seal_block I n me window_open sk crypto store block =
      ok { store := store, entry := none } := by
  rw [seal_block, hLook]
  simp only [bind_tc_ok]
  by_cases hn0 : n = 0#u64
  · simp [hn0]
  · simp only [hn0, ite_false]
    by_cases hs0 : block.slot = 0#u64
    · simp [hs0]
    · simp only [hs0, ite_false]
      have hnPos : 0 < n.val := by
        have : n.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := block.slot) (y := n) hnPos
      have hprod : producer_for_slot n block.slot = ok i := by
        rw [producer_for_slot]; exact hi
      rw [hprod]
      simp only [bind_tc_ok]
      by_cases hMe : i = me
      · simp only [hMe, bne_self_eq_false, Bool.false_eq_true, ite_false]
        rcases hGuard with h | h | ⟨_, hne⟩ | h | h
        · exact absurd h hn0
        · exact absurd h hs0
        · exact absurd (by rw [← hiv, hMe]) hne
        · simp [h]
        · by_cases hw : window_open = true <;> simp [hw, h]
      · simp [hMe]

/-- **Single step, `seal_block` signing step (`X4`)**: when `block.slot` is empty,
    `1 ≤ n.val`, `1 ≤ block.slot.val`, `block.slot.val % n.val = me.val`, `window_open = true`,
    `sk = some k`, and the crypto calls for `(k, block, i, block.key_index)` return values,
    `seal_block` stores and returns `{ block, sig }` with `SigOn` when `verify` returns `true`,
    and otherwise leaves `store` unchanged and returns `none`. -/
theorem seal_block_empty_sign_step {C : Type} {I : Crypto C} {n me : U64} {crypto : C}
    {store : SealStore} {block : Block} {k sig pk : Hash} {i : U64} {bv : Bool}
    (hn : 1 ≤ n.val)
    (hSlot : 1 ≤ block.slot.val)
    (hMe : block.slot.val % n.val = me.val)
    (hLook : seal_lookup store block.slot = ok none)
    (hProd : producer_for_slot n block.slot = ok i)
    (hSign : I.sign crypto k block = ok sig)
    (hKey : I.key_for crypto i block.key_index = ok pk)
    (hVer : I.verify crypto pk block sig = ok bv) :
    (bv = true →
      seal_block I n me true (some k) crypto store block =
        ok { store := SealStore.Entry { block, sig } store, entry := some { block, sig } } ∧
      SigOn I crypto n block sig) ∧
    (bv = false →
      seal_block I n me true (some k) crypto store block =
        ok { store := store, entry := none }) := by
  have hn0 : n ≠ 0#u64 := fun h => by
    have : n.val = 0 := congrArg UScalar.val h
    omega
  have hs0 : block.slot ≠ 0#u64 := fun h => by
    have : block.slot.val = 0 := congrArg UScalar.val h
    omega
  obtain ⟨i', hi', hi'v⟩ := u64_rem_tot (x := block.slot) (y := n) (by omega)
  have hprod' : producer_for_slot n block.slot = ok i' := by
    rw [producer_for_slot]; exact hi'
  rw [hProd] at hprod'; injection hprod' with hiEq; subst hiEq
  have hMeU : i = me := UScalar.eq_of_val_eq (by rw [hi'v, hMe])
  have hBne : (i != me) = false := by simp [hMeU]
  have hSealEq : seal_block I n me true (some k) crypto store block =
      if bv then seal_with store block sig else ok { store := store, entry := none } := by
    rw [seal_block, hLook]
    simp only [bind_tc_ok, hn0, ite_false, hs0, hProd, hBne, Bool.false_eq_true,
      ite_true, hSign, hKey, hVer]
  constructor
  · intro hbv
    subst hbv
    refine ⟨?_, ⟨i, pk, hProd, hKey, hVer⟩⟩
    rw [hSealEq, if_pos rfl, seal_with_eq_of_none hLook]
  · intro hbv
    subst hbv
    rw [hSealEq, if_neg (by simp)]

private lemma runSealWithCalls_total (store : SealStore) :
    ∀ calls : List SealWithCall,
      ∃ ress : List SealResult,
        runSealWithCalls store calls = ok ress ∧ ress.length = calls.length
  | [] => ⟨[], by rw [runSealWithCalls], rfl⟩
  | c :: rest => by
    obtain ⟨o, ho⟩ := seal_lookup_total store c.block.slot
    have hStep : ∃ res, seal_with store c.block c.sig = ok res := by
      cases o with
      | none => exact ⟨_, seal_with_eq_of_none ho⟩
      | some sb => exact ⟨_, seal_with_eq_of_some ho⟩
    obtain ⟨res, hRes⟩ := hStep
    obtain ⟨tail, hTail, hLen⟩ := runSealWithCalls_total res.store rest
    refine ⟨res :: tail, ?_, by simp [hLen]⟩
    rw [runSealWithCalls, hRes, bind_tc_ok, hTail, bind_tc_ok]

private lemma seal_with_trace_inv_aux {C : Type} (I : Crypto C) (n : U64) (crypto : C) :
    ∀ (calls : List SealWithCall) (store₀ : SealStore) (ress : List SealResult),
      runSealWithCalls store₀ calls = ok ress →
      ress.length = calls.length ∧
      (∀ i j slot sb, i ≤ j → j ≤ calls.length →
        seal_lookup (storeAtStep store₀ ress i) slot = ok (some sb) →
        seal_lookup (storeAtStep store₀ ress j) slot = ok (some sb)) ∧
      (∀ k slot sb, k ≤ calls.length →
        seal_lookup (storeAtStep store₀ ress k) slot = ok (some sb) →
        seal_lookup store₀ slot = ok (some sb) ∨
        ∃ j < k, ∃ c, calls[j]? = some c ∧ c.block = sb.block ∧ c.sig = sb.sig ∧
          sb.block.slot = slot) ∧
      (∀ k c res, k < calls.length → calls[k]? = some c → ress[k]? = some res →
        (∀ sb, seal_lookup (storeAtStep store₀ ress k) c.block.slot = ok (some sb) →
          res.entry = some sb ∧ res.store = storeAtStep store₀ ress k) ∧
        (seal_lookup (storeAtStep store₀ ress k) c.block.slot = ok none →
          res.entry = some { block := c.block, sig := c.sig })) ∧
      ((∀ slot sb, seal_lookup store₀ slot = ok (some sb) → SigOn I crypto n sb.block sb.sig) →
        (∀ j c, j < calls.length → calls[j]? = some c →
          seal_lookup (storeAtStep store₀ ress j) c.block.slot = ok none →
          SigOn I crypto n c.block c.sig) →
        ∀ k slot sb, k ≤ calls.length →
          seal_lookup (storeAtStep store₀ ress k) slot = ok (some sb) →
          SigOn I crypto n sb.block sb.sig)
  | [], store₀, ress, hRun => by
    rw [runSealWithCalls] at hRun
    injection hRun with hRess; subst hRess
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro i j slot sb hij hj hLook
      have hi0 : i = 0 := by simp at hij hj; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0 hj0; exact hLook
    · intro k slot sb hk hLook
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact Or.inl hLook
    · intro k _ _ hk; simp at hk
    · intro hBase _ k slot sb hk hLook
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact hBase slot sb hLook
  | c :: rest, store₀, ress, hRun => by
    rw [runSealWithCalls] at hRun
    obtain ⟨r₀, hr₀, hRun⟩ := bind_inv hRun
    obtain ⟨tail, hTail, hRess⟩ := bind_inv hRun
    injection hRess with hRess; subst hRess
    have ih := seal_with_trace_inv_aux I n crypto rest r₀.store tail hTail
    obtain ⟨hLen, hMono, hProv, hCall, hSig⟩ := ih
    obtain ⟨hLookPres, hLookOther, hLookNew⟩ := seal_lookup_seal_with hr₀
    refine ⟨by simp [hLen], ?_, ?_, ?_, ?_⟩
    · intro i j slot sb hij hj hLook
      cases i with
      | zero =>
        cases j with
        | zero => exact hLook
        | succ j' =>
          have hj' : j' ≤ rest.length := by simpa using hj
          exact hMono 0 j' slot sb (Nat.zero_le _) hj'
            (by simpa [storeAtStep] using hLookPres slot sb hLook)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact hMono i' j' slot sb (Nat.le_of_succ_le_succ hij) (by simpa using hj) hLook
    · intro k slot sb hk hLook
      cases k with
      | zero => exact Or.inl hLook
      | succ k' =>
        rcases hProv k' slot sb (by simpa using hk) hLook with hInR₀ | ⟨j, hj, c', hc', hb, hs, hsl⟩
        · by_cases hEq : slot = c.block.slot
          · subst hEq
            obtain ⟨o, ho⟩ := seal_lookup_total store₀ c.block.slot
            cases o with
            | none =>
              have hEqNew := hLookNew ho
              rw [hEqNew] at hInR₀
              injection hInR₀ with hSbOpt
              have hSb : { block := c.block, sig := c.sig } = sb := Option.some.inj hSbOpt
              subst hSb
              exact Or.inr ⟨0, Nat.zero_lt_succ k', c, rfl, rfl, rfl, rfl⟩
            | some sb0 =>
              rw [seal_with_eq_of_some ho] at hr₀
              injection hr₀ with hr₀Eq; subst hr₀Eq
              rw [ho] at hInR₀
              injection hInR₀ with hSbOpt
              have hSb : sb0 = sb := Option.some.inj hSbOpt
              subst hSb
              exact Or.inl ho
          · rw [hLookOther slot hEq] at hInR₀
            exact Or.inl hInR₀
        · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, c', by simpa using hc', hb, hs, hsl⟩
    · intro k c' res hk hc' hres
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc' hres
        subst hc' hres
        refine ⟨fun sb hLook => ?_, fun hLook => ?_⟩
        · change seal_lookup store₀ c.block.slot = ok (some sb) at hLook
          rw [seal_with_eq_of_some hLook] at hr₀
          injection hr₀ with hr₀Eq; rw [← hr₀Eq]; exact ⟨rfl, rfl⟩
        · change seal_lookup store₀ c.block.slot = ok none at hLook
          rw [seal_with_eq_of_none hLook] at hr₀
          injection hr₀ with hr₀Eq; rw [← hr₀Eq]
      | succ k' =>
        exact hCall k' c' res (by simpa using hk) (by simpa using hc') (by simpa using hres)
    · intro hBase hInput k slot sb hk hLook
      cases k with
      | zero => exact hBase slot sb hLook
      | succ k' =>
        have hBaseR₀ : ∀ slot' sb', seal_lookup r₀.store slot' = ok (some sb') →
            SigOn I crypto n sb'.block sb'.sig := by
          intro slot' sb' hLook'
          by_cases hEq : slot' = c.block.slot
          · subst hEq
            obtain ⟨o, ho⟩ := seal_lookup_total store₀ c.block.slot
            cases o with
            | none =>
              rw [hLookNew ho] at hLook'
              injection hLook' with hSbOpt
              have hSb : { block := c.block, sig := c.sig } = sb' := Option.some.inj hSbOpt
              subst hSb
              exact hInput 0 c (Nat.zero_lt_succ _) rfl ho
            | some sb0 =>
              rw [seal_with_eq_of_some ho] at hr₀
              injection hr₀ with hr₀Eq; subst hr₀Eq
              rw [ho] at hLook'
              injection hLook' with hSbOpt
              have hSb : sb0 = sb' := Option.some.inj hSbOpt
              subst hSb
              exact hBase _ _ ho
          · rw [hLookOther slot' hEq] at hLook'
            exact hBase _ _ hLook'
        have hInputRest : ∀ j c', j < rest.length → rest[j]? = some c' →
            seal_lookup (storeAtStep r₀.store tail j) c'.block.slot = ok none →
            SigOn I crypto n c'.block c'.sig := by
          intro j c' hj hc' hLook'
          exact hInput (j + 1) c' (Nat.succ_lt_succ hj) (by simpa using hc') hLook'
        exact hSig hBaseR₀ hInputRest k' slot sb (by simpa using hk) hLook

/-- **`seal_with` trace invariants (`X0`–`X3`)**: from `SealStore.Empty` and any finite
    sequence of `seal_with` steps (where each step's signature `c.sig` is an input),
    `runSealWithCalls` always succeeds, full entries never change, each slot has at most one
    signed block with one signature, every stored entry was submitted by some call, a full slot
    returns the existing entry, and—assuming each accepted input signature verifies—every stored
    entry's signature verifies (`SigOn`). -/
theorem seal_with_trace_inv {C : Type} (I : Crypto C) (n : U64) (crypto : C)
    (calls : List SealWithCall) :
    ∃ ress : List SealResult,
      runSealWithCalls SealStore.Empty calls = ok ress ∧
      ress.length = calls.length ∧
      (∀ i j slot sb, i ≤ j → j ≤ calls.length →
        seal_lookup (storeAtStep SealStore.Empty ress i) slot = ok (some sb) →
        seal_lookup (storeAtStep SealStore.Empty ress j) slot = ok (some sb)) ∧
      (∀ i j slot sb₁ sb₂, i ≤ calls.length → j ≤ calls.length →
        seal_lookup (storeAtStep SealStore.Empty ress i) slot = ok (some sb₁) →
        seal_lookup (storeAtStep SealStore.Empty ress j) slot = ok (some sb₂) →
        sb₁ = sb₂) ∧
      (∀ k slot sb, k ≤ calls.length →
        seal_lookup (storeAtStep SealStore.Empty ress k) slot = ok (some sb) →
        ∃ j < k, ∃ c, calls[j]? = some c ∧ c.block = sb.block ∧ c.sig = sb.sig ∧
          sb.block.slot = slot) ∧
      (∀ k c res, k < calls.length → calls[k]? = some c → ress[k]? = some res →
        (∀ sb, seal_lookup (storeAtStep SealStore.Empty ress k) c.block.slot = ok (some sb) →
          res.entry = some sb ∧ res.store = storeAtStep SealStore.Empty ress k) ∧
        (seal_lookup (storeAtStep SealStore.Empty ress k) c.block.slot = ok none →
          res.entry = some { block := c.block, sig := c.sig })) ∧
      ((∀ j c, j < calls.length → calls[j]? = some c →
          seal_lookup (storeAtStep SealStore.Empty ress j) c.block.slot = ok none →
          SigOn I crypto n c.block c.sig) →
        ∀ k slot sb, k ≤ calls.length →
          seal_lookup (storeAtStep SealStore.Empty ress k) slot = ok (some sb) →
          SigOn I crypto n sb.block sb.sig) := by
  obtain ⟨ress, hRun, _⟩ := runSealWithCalls_total SealStore.Empty calls
  obtain ⟨hLen, hMono, hProv, hCall, hSig⟩ :=
    seal_with_trace_inv_aux I n crypto calls SealStore.Empty ress hRun
  refine ⟨ress, hRun, hLen, hMono, ?_, ?_, hCall, ?_⟩
  · intro i j slot sb₁ sb₂ hi hj h1 h2
    rcases Nat.le_total i j with hij | hji
    · have h1' := hMono i j slot sb₁ hij hj h1
      rw [h1'] at h2; injection h2 with hOpt; exact Option.some.inj hOpt
    · have h2' := hMono j i slot sb₂ hji hi h2
      rw [h2'] at h1; injection h1 with hOpt; exact (Option.some.inj hOpt).symm
  · intro k slot sb hk hLook
    rcases hProv k slot sb hk hLook with hEmpty | hEx
    · rw [seal_lookup] at hEmpty; cases hEmpty
    · exact hEx
  · intro hIn
    exact hSig (fun slot sb hEmpty => by rw [seal_lookup] at hEmpty; cases hEmpty) hIn

private lemma seal_block_step_props {C : Type} {I : Crypto C} {n me : U64}
    {window_open : Bool} {sk : Option Hash} {crypto : C}
    {store : SealStore} {block : Block} {res : SealResult}
    (hSeal : seal_block I n me window_open sk crypto store block = ok res) :
    (∀ slot sb, seal_lookup store slot = ok (some sb) →
      seal_lookup res.store slot = ok (some sb)) ∧
    (∀ slot, slot ≠ block.slot → seal_lookup res.store slot = seal_lookup store slot) ∧
    (∀ sb, seal_lookup store block.slot = ok (some sb) →
      res.entry = some sb ∧ res.store = store) ∧
    (seal_lookup store block.slot = ok none →
      window_open = false →
      res.entry = none ∧ res.store = store) ∧
    (res.entry = none → res.store = store) ∧
    (∀ sb, res.entry = some sb →
      sb.block.slot = block.slot ∧
      seal_lookup res.store sb.block.slot = ok (some sb) ∧
      (seal_lookup store block.slot = ok none →
        sb.block = block ∧
        SigOn I crypto n sb.block sb.sig ∧
        window_open = true ∧ sk.isSome = true ∧
        1 ≤ n.val ∧ 1 ≤ block.slot.val ∧ block.slot.val % n.val = me.val)) := by
  obtain ⟨o, ho⟩ := seal_lookup_total store block.slot
  cases o with
  | some sb0 =>
    rw [seal_block_of_full I n me window_open sk crypto ho] at hSeal
    injection hSeal with hRes; subst hRes
    refine ⟨fun _ _ h => h, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro sb hLook
      rw [ho] at hLook
      injection hLook with hOpt
      have hEq : sb0 = sb := Option.some.inj hOpt
      subst hEq; exact ⟨rfl, rfl⟩
    · intro hNone; rw [ho] at hNone; cases hNone
    · intro hNone; cases hNone
    · intro sb hSome
      injection hSome with hEq; subst hEq
      have hSlotEq : sb0.block.slot = block.slot := by
        induction store with
        | Empty => rw [seal_lookup] at ho; cases ho
        | Entry hd rest ih =>
          rw [seal_lookup] at ho
          by_cases hEq : hd.block.slot = block.slot
          · simp only [hEq, ite_true, clone_signed_block_eq, bind_tc_ok] at ho
            injection ho with hOpt
            have hHd : hd = sb0 := Option.some.inj hOpt
            rw [← hHd]; exact hEq
          · simp only [hEq, ite_false] at ho; exact ih ho
      refine ⟨hSlotEq, ?_, fun hNone => by rw [ho] at hNone; cases hNone⟩
      rw [hSlotEq]; exact ho
  | none =>
    rw [seal_block, ho] at hSeal
    simp only [bind_tc_ok] at hSeal
    by_cases hn0 : n = 0#u64
    · simp only [hn0, ite_true, ok.injEq] at hSeal; rw [← hSeal]
      refine ⟨(fun _ _ h => h), (fun _ _ => rfl), (fun _ h => by rw [ho] at h; cases h),
        (fun _ _ => ⟨rfl, rfl⟩), (fun _ => rfl), (fun _ h => by cases h)⟩
    · simp only [hn0, ite_false] at hSeal
      by_cases hs0 : block.slot = 0#u64
      · simp only [hs0, ite_true, ok.injEq] at hSeal; rw [← hSeal]
        refine ⟨(fun _ _ h => h), (fun _ _ => rfl), (fun _ h => by rw [ho] at h; cases h),
          (fun _ _ => ⟨rfl, rfl⟩), (fun _ => rfl), (fun _ h => by cases h)⟩
      · simp only [hs0, ite_false] at hSeal
        obtain ⟨i, hi, hSeal⟩ := bind_inv hSeal
        have hn1 : 1 ≤ n.val := by
          have : n.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq h); omega
        have hs1 : 1 ≤ block.slot.val := by
          have : block.slot.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq h); omega
        by_cases hMe : i != me
        · simp only [hMe, ite_true, ok.injEq] at hSeal; rw [← hSeal]
          refine ⟨(fun _ _ h => h), (fun _ _ => rfl), (fun _ h => by rw [ho] at h; cases h),
            (fun _ _ => ⟨rfl, rfl⟩), (fun _ => rfl), (fun _ h => by cases h)⟩
        · rw [if_neg hMe] at hSeal
          have hMeEq : i = me := by
            by_contra hne
            have : (i != me) = true := bne_iff_ne.mpr hne
            exact hMe this
          have hMod : block.slot.val % n.val = me.val := by
            obtain ⟨i', hi', hi'v⟩ := u64_rem_tot (x := block.slot) (y := n) (by omega)
            have hp : producer_for_slot n block.slot = ok i' := by rw [producer_for_slot]; exact hi'
            rw [hi] at hp; injection hp with hp; subst hp; rw [← hi'v, hMeEq]
          by_cases hw : window_open
          · simp only [hw, ite_true] at hSeal
            cases sk with
            | none =>
              dsimp at hSeal
              simp only [ok.injEq] at hSeal; subst hSeal
              refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => (by rw [ho] at h; cases h),
                fun _ h => (by simp [hw] at h), fun _ => rfl, fun _ h => (by cases h)⟩
            | some k =>
              dsimp at hSeal
              obtain ⟨sig, hSign, hSeal⟩ := bind_inv hSeal
              obtain ⟨pk, hKey, hSeal⟩ := bind_inv hSeal
              obtain ⟨bv, hVer, hSeal⟩ := bind_inv hSeal
              by_cases hbv : bv
              · simp only [hbv, ite_true] at hSeal
                rw [seal_with_eq_of_none ho] at hSeal
                injection hSeal with hRes; subst hRes
                refine ⟨?_, ?_, fun _ h => (by rw [ho] at h; cases h),
                  fun _ h => (by simp [hw] at h), fun h => (by cases h), ?_⟩
                · intro slot sb hLook
                  rw [seal_lookup]
                  by_cases hEq : block.slot = slot
                  · subst hEq; rw [ho] at hLook; cases hLook
                  · simp only [hEq, ite_false]; exact hLook
                · intro slot hNe
                  rw [seal_lookup]
                  have hNe' : block.slot ≠ slot := fun h => hNe h.symm
                  simp only [hNe', ite_false]
                · intro sb hSome
                  injection hSome with hSb; subst hSb
                  refine ⟨rfl, ?_, fun _ =>
                    ⟨rfl, ⟨i, pk, hi, hKey, by simpa [hbv] using hVer⟩, hw, rfl, hn1, hs1, hMod⟩⟩
                  rw [seal_lookup]; simp [clone_signed_block_eq]
              · rw [if_neg hbv] at hSeal; injection hSeal with hRes; subst hRes
                refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => (by rw [ho] at h; cases h),
                  fun _ h => (by simp [hw] at h), fun _ => rfl, fun _ h => (by cases h)⟩
          · rw [if_neg hw] at hSeal; injection hSeal with hRes; subst hRes
            refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => (by rw [ho] at h; cases h),
              fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ h => (by cases h)⟩

private lemma storeAtStep_succ :
    ∀ (t : List SealResult) (s0 : SealStore) (idx : Nat) (ri : SealResult),
      t[idx]? = some ri → storeAtStep s0 t (idx + 1) = ri.store := by
  intro t
  induction t with
  | nil => intro _ _ _ h; simp at h
  | cons hd tl iht =>
    intro s0 idx ri h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp [storeAtStep]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at h
      exact iht hd.store idx' ri h

private lemma seal_block_trace_inv_aux {C : Type} {I : Crypto C} {n me : U64} {crypto : C} :
    ∀ (calls : List SealBlockCall) (store₀ : SealStore) (ress : List SealResult),
      runSealBlockCalls I n me crypto store₀ calls = ok ress →
      ress.length = calls.length ∧
      (∀ i j slot sb, i ≤ j → j ≤ calls.length →
        seal_lookup (storeAtStep store₀ ress i) slot = ok (some sb) →
        seal_lookup (storeAtStep store₀ ress j) slot = ok (some sb)) ∧
      (∀ k slot sb, k ≤ calls.length →
        seal_lookup (storeAtStep store₀ ress k) slot = ok (some sb) →
        seal_lookup store₀ slot = ok (some sb) ∨
        SigOn I crypto n sb.block sb.sig ∧
        ∃ j < k, ∃ c, calls[j]? = some c ∧ c.block = sb.block ∧ sb.block.slot = slot ∧
          c.window_open = true ∧ c.sk.isSome = true ∧
          1 ≤ n.val ∧ 1 ≤ c.block.slot.val ∧ c.block.slot.val % n.val = me.val) ∧
      (∀ k c res, k < calls.length → calls[k]? = some c → ress[k]? = some res →
        (∀ sb, seal_lookup (storeAtStep store₀ ress k) c.block.slot = ok (some sb) →
          res.entry = some sb ∧ res.store = storeAtStep store₀ ress k) ∧
        (seal_lookup (storeAtStep store₀ ress k) c.block.slot = ok none →
          c.window_open = false →
          res.entry = none ∧ res.store = storeAtStep store₀ ress k) ∧
        (res.entry = none → res.store = storeAtStep store₀ ress k) ∧
        (∀ sb, res.entry = some sb →
          sb.block.slot = c.block.slot ∧
          seal_lookup res.store sb.block.slot = ok (some sb) ∧
          (seal_lookup (storeAtStep store₀ ress k) c.block.slot = ok none →
            sb.block = c.block))) ∧
      (∀ k₁ k₂ r₁ r₂ sb₁ sb₂,
        k₁ < calls.length → k₂ < calls.length →
        ress[k₁]? = some r₁ → ress[k₂]? = some r₂ →
        r₁.entry = some sb₁ → r₂.entry = some sb₂ →
        sb₁.block.slot = sb₂.block.slot → sb₁ = sb₂)
  | [], store₀, ress, hRun => by
    rw [runSealBlockCalls] at hRun
    injection hRun with hRess; subst hRess
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro i j slot sb hij hj hLook
      have hi0 : i = 0 := by simp at hij hj; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0 hj0; exact hLook
    · intro k slot sb hk hLook
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact Or.inl hLook
    · intro k _ _ hk; simp at hk
    · intro k₁ _ _ _ _ _ hk₁; simp at hk₁
  | c :: rest, store₀, ress, hRun => by
    rw [runSealBlockCalls] at hRun
    obtain ⟨r₀, hr₀, hRun⟩ := bind_inv hRun
    obtain ⟨tail, hTail, hRess⟩ := bind_inv hRun
    injection hRess with hRess; subst hRess
    have ih := seal_block_trace_inv_aux rest r₀.store tail hTail
    obtain ⟨hLen, hMono, hProv, hCall, hUniq⟩ := ih
    obtain ⟨hPres, hOther, hFull, hClosed, hNone, hSome⟩ := seal_block_step_props hr₀
    refine ⟨by simp [hLen], ?_, ?_, ?_, ?_⟩
    · intro i j slot sb hij hj hLook
      cases i with
      | zero =>
        cases j with
        | zero => exact hLook
        | succ j' =>
          have hj' : j' ≤ rest.length := by simpa using hj
          exact hMono 0 j' slot sb (Nat.zero_le _) hj'
            (by simpa [storeAtStep] using hPres slot sb hLook)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact hMono i' j' slot sb (Nat.le_of_succ_le_succ hij) (by simpa using hj) hLook
    · intro k slot sb hk hLook
      cases k with
      | zero => exact Or.inl hLook
      | succ k' =>
        rcases hProv k' slot sb (by simpa using hk) hLook with
          hInR₀ | ⟨hSig, j, hj, c', hc', hb, hsl, hw, hsk, hn1, hs1, hmod⟩
        · by_cases hEq : slot = c.block.slot
          · subst hEq
            obtain ⟨o, ho⟩ := seal_lookup_total store₀ c.block.slot
            cases o with
            | some sb0 =>
              obtain ⟨_, hStoreEq⟩ := hFull sb0 ho
              rw [hStoreEq] at hInR₀; rw [ho] at hInR₀
              injection hInR₀ with hSbOpt
              have hSb : sb0 = sb := Option.some.inj hSbOpt
              subst hSb
              exact Or.inl ho
            | none =>
              have hNotNone : r₀.entry ≠ none := by
                intro hN
                rw [hNone hN, ho] at hInR₀; cases hInR₀
              cases hEnt : r₀.entry with
              | none => exact absurd hEnt hNotNone
              | some sb0 =>
                obtain ⟨hSlotEq, hLookR₀, hRest⟩ := hSome sb0 hEnt
                have ho0 :
                    seal_lookup (storeAtStep store₀ (r₀ :: tail) 0) c.block.slot = ok none := ho
                obtain ⟨hBlockEq, hSig, hw, hsk, hn1, hs1, hmod⟩ := hRest ho0
                have hLookR₀' : seal_lookup r₀.store c.block.slot = ok (some sb0) := by
                  rw [← hSlotEq]; exact hLookR₀
                rw [hLookR₀'] at hInR₀
                injection hInR₀ with hSbOpt
                have hSb : sb0 = sb := Option.some.inj hSbOpt
                subst hSb
                exact Or.inr ⟨hSig, 0, Nat.zero_lt_succ k', c, rfl, hBlockEq.symm, hSlotEq,
                  hw, hsk, hn1, hs1, hmod⟩
          · rw [hOther slot hEq] at hInR₀
            exact Or.inl hInR₀
        · exact Or.inr ⟨hSig, j + 1, Nat.succ_lt_succ hj, c', by simpa using hc',
            hb, hsl, hw, hsk, hn1, hs1, hmod⟩
    · intro k c' res hk hc' hres
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc' hres
        subst hc' hres
        dsimp [storeAtStep]
        refine ⟨hFull, hClosed, hNone, fun sb hEnt => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hSome sb hEnt
        exact ⟨h1, h2, fun ho => (h3 ho).1⟩
      | succ k' =>
        exact hCall k' c' res (by simpa using hk) (by simpa using hc') (by simpa using hres)
    · intro k₁ k₂ r₁ r₂ sb₁ sb₂ hk₁ hk₂ hr₁ hr₂ he₁ he₂ hSlot
      cases k₁ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr₁; subst hr₁
        have hLook0 := ((seal_block_step_props hr₀).2.2.2.2.2 sb₁ he₁).2.1
        cases k₂ with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr₂; subst hr₂
          have hLook0' := ((seal_block_step_props hr₀).2.2.2.2.2 sb₂ he₂).2.1
          rw [← hSlot] at hLook0'
          rw [hLook0] at hLook0'; injection hLook0' with hOpt; exact Option.some.inj hOpt
        | succ k₂' =>
          simp only [List.getElem?_cons_succ] at hr₂
          have hk₂' : k₂' < rest.length := by simpa using hk₂
          have hCall2 := hCall k₂' rest[k₂'] r₂ hk₂' (List.getElem?_eq_getElem hk₂') hr₂
          have hLook2 := (hCall2.2.2.2 sb₂ he₂).2.1
          rw [← storeAtStep_succ tail r₀.store k₂' r₂ hr₂] at hLook2
          have hPush := hMono 0 (k₂' + 1) sb₁.block.slot sb₁ (Nat.zero_le _) (by omega)
            (by simpa [storeAtStep] using hLook0)
          rw [hSlot] at hPush
          rw [hPush] at hLook2; injection hLook2 with hOpt; exact Option.some.inj hOpt
      | succ k₁' =>
        cases k₂ with
        | zero =>
          simp only [List.getElem?_cons_succ] at hr₁
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr₂; subst hr₂
          have hk₁' : k₁' < rest.length := by simpa using hk₁
          have hCall1 := hCall k₁' rest[k₁'] r₁ hk₁' (List.getElem?_eq_getElem hk₁') hr₁
          have hLook1 := (hCall1.2.2.2 sb₁ he₁).2.1
          have hLook0 := ((seal_block_step_props hr₀).2.2.2.2.2 sb₂ he₂).2.1
          rw [← storeAtStep_succ tail r₀.store k₁' r₁ hr₁] at hLook1
          have hPush := hMono 0 (k₁' + 1) sb₂.block.slot sb₂ (Nat.zero_le _) (by omega)
            (by simpa [storeAtStep] using hLook0)
          rw [← hSlot] at hPush
          rw [hPush] at hLook1; injection hLook1 with hOpt; exact (Option.some.inj hOpt).symm
        | succ k₂' =>
          simp only [List.getElem?_cons_succ] at hr₁ hr₂
          exact hUniq k₁' k₂' r₁ r₂ sb₁ sb₂ (by simpa using hk₁) (by simpa using hk₂)
            hr₁ hr₂ he₁ he₂ hSlot

/-- **`seal_block` trace invariants (`X0`–`X4`)**: from `SealStore.Empty` and any finite
    sequence of `seal_block` calls returning `ress`, full entries never change, each slot has at
    most one signed block with one signature, every stored entry's block was submitted by a call
    with `window_open = true`, `sk.isSome`, `1 ≤ n.val`, `1 ≤ block.slot.val`, and
    `block.slot.val % n.val = me.val`, its signature verifies (`SigOn`), and each call returns
    the entry if full and otherwise stores only if `window_open = true`. -/
theorem seal_block_trace_inv {C : Type} {I : Crypto C} {n me : U64} {crypto : C}
    {calls : List SealBlockCall} {ress : List SealResult}
    (hRun : runSealBlockCalls I n me crypto SealStore.Empty calls = ok ress) :
    ress.length = calls.length ∧
    (∀ i j slot sb, i ≤ j → j ≤ calls.length →
      seal_lookup (storeAtStep SealStore.Empty ress i) slot = ok (some sb) →
      seal_lookup (storeAtStep SealStore.Empty ress j) slot = ok (some sb)) ∧
    (∀ i j slot sb₁ sb₂, i ≤ calls.length → j ≤ calls.length →
      seal_lookup (storeAtStep SealStore.Empty ress i) slot = ok (some sb₁) →
      seal_lookup (storeAtStep SealStore.Empty ress j) slot = ok (some sb₂) →
      sb₁ = sb₂) ∧
    (∀ k slot sb, k ≤ calls.length →
      seal_lookup (storeAtStep SealStore.Empty ress k) slot = ok (some sb) →
      SigOn I crypto n sb.block sb.sig ∧
      ∃ j < k, ∃ c, calls[j]? = some c ∧ c.block = sb.block ∧ sb.block.slot = slot ∧
        c.window_open = true ∧ c.sk.isSome = true ∧
        1 ≤ n.val ∧ 1 ≤ c.block.slot.val ∧ c.block.slot.val % n.val = me.val) ∧
    (∀ k c res, k < calls.length → calls[k]? = some c → ress[k]? = some res →
      (∀ sb, seal_lookup (storeAtStep SealStore.Empty ress k) c.block.slot = ok (some sb) →
        res.entry = some sb ∧ res.store = storeAtStep SealStore.Empty ress k) ∧
      (seal_lookup (storeAtStep SealStore.Empty ress k) c.block.slot = ok none →
        c.window_open = false →
        res.entry = none ∧ res.store = storeAtStep SealStore.Empty ress k) ∧
      (res.entry = none → res.store = storeAtStep SealStore.Empty ress k) ∧
      (∀ sb, res.entry = some sb →
        sb.block.slot = c.block.slot ∧
        seal_lookup res.store sb.block.slot = ok (some sb) ∧
        (seal_lookup (storeAtStep SealStore.Empty ress k) c.block.slot = ok none →
          sb.block = c.block))) ∧
    (∀ k₁ k₂ r₁ r₂ sb₁ sb₂,
      k₁ < calls.length → k₂ < calls.length →
      ress[k₁]? = some r₁ → ress[k₂]? = some r₂ →
      r₁.entry = some sb₁ → r₂.entry = some sb₂ →
      sb₁.block.slot = sb₂.block.slot → sb₁ = sb₂) := by
  obtain ⟨hLen, hMono, hProv, hCall, hUniq⟩ :=
    seal_block_trace_inv_aux calls SealStore.Empty ress hRun
  refine ⟨hLen, hMono, ?_, ?_, hCall, hUniq⟩
  · intro i j slot sb₁ sb₂ hi hj h1 h2
    rcases Nat.le_total i j with hij | hji
    · have h1' := hMono i j slot sb₁ hij hj h1
      rw [h1'] at h2; injection h2 with hOpt; exact Option.some.inj hOpt
    · have h2' := hMono j i slot sb₂ hji hi h2
      rw [h2'] at h1; injection h1 with hOpt; exact (Option.some.inj hOpt).symm
  · intro k slot sb hk hLook
    rcases hProv k slot sb hk hLook with hEmpty | hEx
    · rw [seal_lookup] at hEmpty; cases hEmpty
    · exact hEx

/-! ## Helpers for proposal and box attachment -/

private lemma floors_state_get_eq : ∀ (fl : FloorsG U64) (idx : U64),
    ∃ v : U64, floors_state_get idx fl = ok v ∧ v.val = floorsFun fl idx.val
  | .FNil, idx => ⟨0#u64, by rw [floors_state_get], rfl⟩
  | .FCons f tl, idx => by
    rw [floors_state_get]
    by_cases h0 : idx = 0#u64
    · rw [if_pos h0]
      have hiv : idx.val = 0 := by rw [h0]; rfl
      rw [hiv]
      exact ⟨f, rfl, rfl⟩
    · rw [if_neg h0]
      have hne : idx.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      obtain ⟨i, hi, hiv⟩ := u64_sub_ok (x := idx) (y := 1#u64) (by change 1 ≤ idx.val; omega)
      rw [hi, bind_tc_ok]
      obtain ⟨v, hv, hvv⟩ := floors_state_get_eq tl i
      have h1 : (1#u64 : U64).val = 1 := rfl
      have hk : idx.val = i.val + 1 := by rw [hiv, h1]; omega
      rw [hk]
      exact ⟨v, hv, hvv⟩

private lemma suffix_key_floor_eq (n me : U64) (hn : 1 ≤ n.val) :
    ∀ (suffix : SignedChain) (tl : Chain),
      strip_sigs suffix = ok tl →
      ∀ (pre : MoltPetit.Model.Chain) (acc : U64),
        acc.val = MoltPetit.Model.keyFloor n.val pre me.val →
        ∃ fl : U64,
          suffix_key_floor n me acc suffix = ok fl ∧
          fl.val = MoltPetit.Model.keyFloor n.val (pre ++ toModelChain tl) me.val
  | .SNil, tl, hStr, pre, acc, hAcc => by
    rw [strip_sigs] at hStr
    injection hStr with hTl; subst hTl
    rw [suffix_key_floor]
    exact ⟨acc, rfl, by simpa [toModelChain] using hAcc⟩
  | .SCons b s rest, tl, hStr, pre, acc, hAcc => by
    rw [strip_sigs] at hStr
    obtain ⟨tl', hStr', hTl⟩ := bind_inv hStr
    injection hTl with hTl; subst hTl
    rw [suffix_key_floor]
    obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := b.slot) (y := n) (by omega)
    have hProd : producer_for_slot n b.slot = ok i := by rw [producer_for_slot]; exact hi
    rw [hProd, bind_tc_ok]
    have hProdMod : MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = i.val := by
      simp [MoltPetit.Model.producerForSlot, toModelBlock, hiv]
    let nextAcc : U64 := if i = me then if acc < b.key_index then b.key_index else acc else acc
    have hStep : (if i = me then max_u64 acc b.key_index else ok acc) = ok nextAcc := by
      by_cases hEq : i = me
      · rw [if_pos hEq, max_u64]
        by_cases hLt : acc < b.key_index
        · rw [if_pos hLt]; simp [nextAcc, hEq, hLt]
        · rw [if_neg hLt]; simp [nextAcc, hEq, hLt]
      · rw [if_neg hEq]; simp [nextAcc, hEq]
    rw [hStep, bind_tc_ok]
    have hNextVal :
        nextAcc.val = MoltPetit.Model.keyFloor n.val (pre ++ [toModelBlock b]) me.val := by
      rw [keyFloor_snoc]
      by_cases hMe : i = me
      · have hp : MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = me.val := by
          rw [hProdMod, hMe]
        rw [if_pos hp]
        simp only [nextAcc, if_pos hMe]
        by_cases hLt : acc < b.key_index
        · rw [if_pos hLt]
          have hLtV : acc.val < b.key_index.val := by scalar_tac
          have hFlLt : MoltPetit.Model.keyFloor n.val pre me.val < b.key_index.val := by omega
          exact (Nat.max_eq_right (Nat.le_of_lt hFlLt)).symm
        · rw [if_neg hLt]
          have hLeV : b.key_index.val ≤ acc.val := by scalar_tac
          have hLeFl : b.key_index.val ≤ MoltPetit.Model.keyFloor n.val pre me.val := by omega
          rw [hAcc]
          exact (Nat.max_eq_left hLeFl).symm
      · have hp : MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot ≠ me.val :=
          fun h => hMe (UScalar.eq_of_val_eq (by rw [← hProdMod, h]))
        rw [if_neg hp]
        simp only [nextAcc, if_neg hMe]
        exact hAcc
    obtain ⟨fl, hFl, hFlV⟩ :=
      suffix_key_floor_eq n me hn rest tl' hStr' (pre ++ [toModelBlock b]) nextAcc hNextVal
    refine ⟨fl, hFl, ?_⟩
    simpa [toModelChain_cons, List.append_assoc] using hFlV

private lemma append_block_eq : ∀ (tl : Chain) (b : Block),
    append_block tl b = ok (chain_append tl b)
  | .Nil, b => by rw [append_block, chain_append]
  | .Cons hd tl, b => by
    rw [append_block, append_block_eq tl b, bind_tc_ok, chain_append]

private lemma floors_of_state_spec : ∀ (fg : FloorsG U64) (k n : U64),
    k.val + floorsLen fg = n.val →
    ∃ fl : FloorList,
      floors_of_state k fg = ok fl ∧
      floors_shape_from k n fl = ok true ∧
      ∀ (j : U64), k.val ≤ j.val → j.val < n.val →
        ∃ f : U64, floor_lookup fl j = ok f ∧ f.val = floorsFun fg (j.val - k.val)
  | .FNil, k, n, hk => by
    have hkn : k = n := UScalar.eq_of_val_eq (by simpa [floorsLen] using hk)
    subst hkn
    refine ⟨.FNil, by rw [floors_of_state], by rw [floors_shape_from]; simp,
      fun j h1 h2 => by omega⟩
  | .FCons f tl, k, n, hk => by
    have hklt : k.val < n.val := by simp [floorsLen] at hk; omega
    obtain ⟨k1, hk1, hk1v⟩ := u64_add_ok (x := k) (y := 1#u64) (by
      have hnB := UScalar.hBounds n; change n.val < 2 ^ 64 at hnB
      change k.val + 1 < 2 ^ 64; omega)
    have hk1' : k1.val + floorsLen tl = n.val := by
      simp [floorsLen] at hk; have : (1#u64 : U64).val = 1 := rfl; rw [hk1v, this]; omega
    obtain ⟨fl1, hfl1, hsh1, hden1⟩ := floors_of_state_spec tl k1 n hk1'
    refine ⟨.FCons k f fl1, ?_, ?_, ?_⟩
    · rw [floors_of_state, hk1, bind_tc_ok, hfl1, bind_tc_ok]
    · rw [floors_shape_from]; simp only [ite_true]
      have hklt' : k < n := by scalar_tac
      rw [if_pos hklt', hk1, bind_tc_ok]; exact hsh1
    · intro j hj1 hj2
      rw [floor_lookup]
      by_cases hkj : k = j
      · subst hkj; rw [if_pos rfl, Nat.sub_self]; exact ⟨f, rfl, rfl⟩
      · rw [if_neg hkj]
        have hkltj : k1.val ≤ j.val := by
          have : k.val ≠ j.val := fun h => hkj (UScalar.eq_of_val_eq h)
          have h1 : (1#u64 : U64).val = 1 := rfl
          rw [hk1v, h1]; omega
        obtain ⟨fv, hfv, hfv_eq⟩ := hden1 j hkltj hj2
        have hsub : j.val - k.val = (j.val - k1.val) + 1 := by
          have h1 : (1#u64 : U64).val = 1 := rfl
          rw [hk1v, h1]; omega
        rw [hsub]; exact ⟨fv, hfv, hfv_eq⟩

private lemma foldKOut_floorsLen {n q : U64} (hn : 1 ≤ n.val) :
    ∀ {st fl bs stO out},
      floorsLen fl = n.val →
      FoldKOut n q st fl bs stO out →
      floorsLen out = n.val
  | _, _, [], _, _, hlen, h => by dsimp [FoldKOut] at h; rw [h.2]; exact hlen
  | _, _, _ :: _, _, _, hlen, h => by
    dsimp [FoldKOut] at h
    obtain ⟨_, _, fl', _, hfl', hrest⟩ := h
    have ⟨hlen', _⟩ := cert_next_floors_be_sound hn hlen hfl'
    exact foldKOut_floorsLen hn hlen' hrest

private lemma floor_bump_shape :
    ∀ (fl : FloorList) (k n i v : U64) (bumped : FloorList),
      floors_shape_from k n fl = ok true →
      floor_bump fl i v = ok bumped →
      floors_shape_from k n bumped = ok true
  | .FNil, k, n, _, _, bumped, hsh, hbump => by
    rw [floor_bump] at hbump; injection hbump with hbump; subst hbump
    exact hsh
  | .FCons p f0 tl, k, n, i, v, bumped, hsh, hbump => by
    rw [floors_shape_from] at hsh
    split at hsh
    · rename_i hp_k
      split at hsh
      · rename_i hk_n
        obtain ⟨k1, hk1, hsh_tl⟩ := bind_inv hsh
        rw [floor_bump] at hbump
        obtain ⟨nf, _, hbump⟩ := bind_inv hbump
        obtain ⟨rest, hrest, hbump⟩ := bind_inv hbump
        injection hbump with hbump; subst hbump
        rw [floors_shape_from]
        simp only [hp_k, ite_true, hk_n, hk1, bind_tc_ok]
        by_cases hp : p = i
        · rw [if_pos hp, clone_floors_eq tl] at hrest
          injection hrest with hrest; subst hrest
          exact hsh_tl
        · rw [if_neg hp] at hrest
          exact floor_bump_shape tl k1 n i v rest hsh_tl hrest
      · simp at hsh
    · simp at hsh

private lemma floor_lookup_bump_eq :
    ∀ (fl : FloorList) (k n i me v : U64) (bumped : FloorList),
      floors_shape_from k n fl = ok true →
      k.val ≤ me.val → me.val < n.val →
      floor_bump fl i v = ok bumped →
      ∀ (f : U64), floor_lookup fl me = ok f →
        ∃ f', floor_lookup bumped me = ok f' ∧
          f'.val = (if i = me then max f.val v.val else f.val)
  | .FNil, k, n, _, me, _, _, hsh, hkm, hmn, _, _, _ => by
    rw [floors_shape_from] at hsh; injection hsh with hsh
    have : k.val = n.val := congrArg UScalar.val (of_decide_eq_true hsh)
    omega
  | .FCons p f0 tl, k, n, i, me, v, bumped, hsh, hkm, hmn, hbump, f, hf => by
    rw [floors_shape_from] at hsh
    split at hsh
    · rename_i hp_k
      split at hsh
      · rename_i hk_n
        obtain ⟨k1, hk1, hsh_tl⟩ := bind_inv hsh
        have h1 : (1#u64 : U64).val = 1 := rfl
        have hk1_eq : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#u64
          rw [hk1, h1] at this
          simpa using this.2.1
        rw [floor_bump] at hbump
        obtain ⟨nf, hnf, hbump⟩ := bind_inv hbump
        obtain ⟨rest, hrest, hbump⟩ := bind_inv hbump
        injection hbump with hbump; subst hbump
        rw [floor_lookup] at hf
        by_cases hme : p = me
        · rw [if_pos hme] at hf; injection hf with hf; subst hf
          have hlook : floor_lookup (.FCons p nf rest) me = ok nf := by
            rw [floor_lookup, if_pos hme]
          refine ⟨nf, hlook, ?_⟩
          by_cases hp : p = i
          · have hime : i = me := by subst hp; exact hme
            rw [if_pos hime]
            rw [if_pos hp] at hnf
            by_cases hfv : f0 < v
            · rw [if_pos hfv] at hnf; injection hnf with hnf; subst hnf; scalar_tac
            · rw [if_neg hfv] at hnf; injection hnf with hnf; subst hnf; scalar_tac
          · have hime : i ≠ me := fun h => hp (by subst h; exact hme)
            rw [if_neg hime]
            rw [if_neg hp] at hnf
            injection hnf with hnf; subst hnf; rfl
        · rw [if_neg hme] at hf
          have hk1_me : k1.val ≤ me.val := by
            have hpk : p = k := hp_k
            have hne : k.val ≠ me.val := fun h => hme (by rw [hpk]; exact UScalar.eq_of_val_eq h)
            omega
          have hlook : floor_lookup (.FCons p nf rest) me = floor_lookup rest me := by
            rw [floor_lookup, if_neg hme]
          by_cases hp : p = i
          · have hime : i ≠ me := fun h => hme (by subst h; exact hp)
            rw [if_neg hime]
            rw [if_pos hp, clone_floors_eq tl] at hrest
            injection hrest with hrest; subst hrest
            rw [hlook, hf]
            exact ⟨f, rfl, rfl⟩
          · rw [if_neg hp] at hrest
            obtain ⟨f', hf', heq⟩ :=
              floor_lookup_bump_eq tl k1 n i me v rest hsh_tl hk1_me hmn hrest f hf
            rw [hlook, hf']
            refine ⟨f', rfl, ?_⟩
            by_cases hime : i = me
            · rw [if_pos hime] at heq ⊢; exact heq
            · rw [if_neg hime] at heq ⊢; exact heq
      · simp at hsh
    · simp at hsh

private lemma key_mono_from_complete {n : U64} (hn : 1 ≤ n.val) :
    ∀ (c : Chain) (fl : FloorList) (g : Nat → Nat),
      floors_shape_from 0#u64 n fl = ok true →
      (∀ (j : U64), j.val < n.val → ∃ f, floor_lookup fl j = ok f ∧ f.val = g j.val) →
      MoltPetit.Model.keyMonoFrom n.val g (toModelChain c) = true →
      key_mono_from n fl c = ok true
  | .Nil, _, _, _, _, _ => by rw [key_mono_from]
  | .Cons b tl, fl, g, hsh, hden, hkm => by
    rw [toModelChain_cons, MoltPetit.Model.keyMonoFrom, Bool.and_eq_true, decide_eq_true_eq] at hkm
    obtain ⟨hge, hkm_tl⟩ := hkm
    obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := b.slot) (y := n) (by omega)
    have hprod : producer_for_slot n b.slot = ok i := by rw [producer_for_slot]; exact hi
    have hi_lt : i.val < n.val := by rw [hiv]; exact Nat.mod_lt _ (by omega)
    have hi_eq : MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = i.val := by
      simp [MoltPetit.Model.producerForSlot, toModelBlock, hiv]
    obtain ⟨f, hf, hfv⟩ := hden i hi_lt
    have hle : f ≤ b.key_index := by
      have hle_val : f.val ≤ b.key_index.val := by
        change f.val ≤ (toModelBlock b).keyIndex
        rw [hfv, ← hi_eq]
        exact hge
      scalar_tac
    obtain ⟨bumped, hbump⟩ := floor_bump_total fl i b.key_index
    have hsh_b : floors_shape_from 0#u64 n bumped = ok true :=
      floor_bump_shape fl 0#u64 n i b.key_index bumped hsh hbump
    let g' : Nat → Nat := fun m => if i.val = m then max (g i.val) b.key_index.val else g m
    have hden' : ∀ (j : U64), j.val < n.val →
        ∃ f', floor_lookup bumped j = ok f' ∧ f'.val = g' j.val := by
      intro j hj
      obtain ⟨fj, hfj, hfjv⟩ := hden j hj
      have h0le : (0#u64 : U64).val ≤ j.val := Nat.zero_le _
      obtain ⟨f', hf', hf'eq⟩ :=
        floor_lookup_bump_eq fl 0#u64 n i j b.key_index bumped hsh h0le hj hbump fj hfj
      refine ⟨f', hf', ?_⟩
      dsimp [g']
      by_cases hij : i = j
      · have hijv : i.val = j.val := by rw [hij]
        rw [if_pos hij] at hf'eq; rw [if_pos hijv]
        rw [hf'eq, hfjv, ← hijv]
      · have hijv : i.val ≠ j.val := fun h => hij (UScalar.eq_of_val_eq h)
        rw [if_neg hij] at hf'eq; rw [if_neg hijv]
        rw [hf'eq, hfjv]
    have hkm_tl' : MoltPetit.Model.keyMonoFrom n.val g' (toModelChain tl) = true := by
      have hcongr : ∀ m, m < n.val → g' m =
          (fun x => if MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = x then
            max (g x) (toModelBlock b).keyIndex else g x) m := by
        intro m _
        dsimp [g']
        rw [hi_eq]
        by_cases hm : i.val = m
        · subst hm; simp [toModelBlock]
        · simp [hm]
      rw [MoltPetit.Model.keyMonoFrom_congr_lt hn hcongr (toModelChain tl)]
      exact hkm_tl
    rw [key_mono_from, hprod, bind_tc_ok, hf, bind_tc_ok, hbump, bind_tc_ok, if_pos hle]
    exact key_mono_from_complete hn tl bumped g' hsh_b hden' hkm_tl'

private lemma chain_linksOk_height_le_slot :
    ∀ (b₀ : MoltPetit.Model.Block) (rest : MoltPetit.Model.Chain),
      b₀.height ≤ b₀.slot →
      MoltPetit.Model.linksOk (b₀ :: rest) = true →
      ∀ b ∈ b₀ :: rest, b.height ≤ b.slot
  | b₀, [], hle, _, b, hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hle
  | b₀, b₁ :: tl, hle, hLinks, b, hb => by
    rw [MoltPetit.Model.linksOk, Bool.and_eq_true] at hLinks
    obtain ⟨hChild, hLinksRest⟩ := hLinks
    rw [MoltPetit.Model.childOk, decide_eq_true_eq] at hChild
    have hle1 : b₁.height ≤ b₁.slot := by omega
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hle
    · exact chain_linksOk_height_le_slot b₁ tl hle1 hLinksRest b hb'

private lemma getLast_height_le_slot
    (b₀ : MoltPetit.Model.Block) (rest : MoltPetit.Model.Chain) (tip : MoltPetit.Model.Block)
    (hle : b₀.height ≤ b₀.slot) (hLinks : MoltPetit.Model.linksOk (b₀ :: rest) = true)
    (hLast : (b₀ :: rest).getLast? = some tip) :
    tip.height ≤ tip.slot :=
  chain_linksOk_height_le_slot b₀ rest hle hLinks tip (List.mem_of_getLast? hLast)

private lemma windowCount_tail_filter_eq (c_pref s : List MoltPetit.Model.Block)
    (lo u n : Nat) (hLo : lo ≤ u) :
    MoltPetit.Model.windowCount ((c_pref.filter fun x => decide (lo ≤ x.slot)) ++ s) u n =
      MoltPetit.Model.windowCount (c_pref ++ s) u n := by
  simp only [MoltPetit.Model.windowCount, List.filter_append, List.length_append]
  congr 1
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro b _
  simp only [MoltPetit.Model.blockInWindow]
  by_cases h : u ≤ b.slot ∧ b.slot < u + n
  · simp [h, show lo ≤ b.slot by omega]
  · simp [h]

private lemma signed_tip_slot_from_nil {sfx : SignedChain} {cur tipS : U64}
    (hStr : strip_sigs sfx = ok .Nil) (hTip : signed_tip_slot_from cur sfx = ok tipS) :
    tipS = cur := by
  cases sfx with
  | SNil => rw [signed_tip_slot_from] at hTip; injection hTip with h; exact h.symm
  | SCons b s rest =>
    rw [strip_sigs] at hStr
    obtain ⟨_, _, hEq⟩ := bind_inv hStr
    cases hEq

private lemma validate_suffix_append_equiv
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hValid : MoltPetit.Model.validChain n.val c = true)
    {stO : CertStateG U64} {tl : Chain} {tip : MoltPetit.Model.Block} {cl : CertClaim}
    {nb : Block}
    (hCertSt : I.cert_state crypto cert = ok stO)
    (hStrip : strip_sigs suffix = ok tl)
    (hCl : claim_of_state n stO = ok cl)
    (hTipLast : c.getLast? = some tip)
    (hSlotMax : nb.slot.val + 1 + n.val ≤ U64.max)
    (hTipLt : tip.slot < nb.slot.val)
    (hHeight : nb.height.val = tip.height + 1)
    (hPrev : nb.prev.map hashToNat = some tip.id) :
    validate_suffix n cl (chain_append tl nb) =
      ok (MoltPetit.Model.validChain n.val (c ++ [toModelBlock nb])) := by
  have ⟨cert', sfx', bs, tl0, hcc, hStr0, hWF, hcEq⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sfx'
  rw [hStr0] at hStrip; injection hStrip with htl0; subst tl0
  have ⟨cert', sfx', stO', ts, outOpt, gOpt, hcc2, _, hSt, _, hAtt, hSuf⟩ := hWF
  injection hcc2 with hc1 hc2; subst cert' sfx'
  rw [hCertSt] at hSt; injection hSt with hStEq; cases hStEq.symm
  have hAttCore : AttestsCore I crypto n q G sG bs stO ts := by
    cases mode with
    | Plain => exact hAtt.2.2
    | KeyMono => obtain ⟨_, _, _, _, hK⟩ := hAtt; exact ⟨hK.1, foldKOut_to_coreOut hK.2⟩
    | Sched era => exact ⟨hAtt.2.2.1, foldSchedOut_to_coreOut hAtt.2.2.2⟩
    | Lock => obtain ⟨_, _, _, _, hL⟩ := hAtt; exact ⟨hL.1, foldLockOut_to_coreOut hL.2⟩
  obtain ⟨_, hHist, hView⟩ := attestsCore_history hn hq hG hSigG hAttCore
  have hProps := standsFor_chain_props hn hq (fun _ => 0) hEra hG hSigG hSF
  have hTipEq := standsFor_tip_eq hn hq hEra hG hSigG hSF
  obtain ⟨_, _, _, tipS, tipH, _, _, tip', _, _, _, _, _, _, _, _, hLast', hSlot', hHt', _⟩ :=
    hTipEq
  rw [hLast'] at hTipLast; injection hTipLast with hTipEq'; cases hTipEq'
  have hLinksC : MoltPetit.Model.linksOk c = true := by
    cases hc : c with
    | nil => exact absurd hc hProps.1
    | cons g rest =>
      have hv := hValid
      rw [hc, MoltPetit.Model.validChain, Bool.and_eq_true, Bool.and_eq_true] at hv
      exact hv.1.2
  have hcHtLe : ∀ b ∈ c, b.height ≤ b.slot := fun b hb => by
    cases hc : c with
    | nil => exact absurd hc hProps.1
    | cons g rest =>
      have hHead := hProps.2.2.2.1; rw [hc] at hHead
      simp only [List.head?_cons, Option.some.injEq] at hHead
      subst hHead
      have hGLe : (toModelBlock G).height ≤ (toModelBlock G).slot := by
        have hv := hValid
        rw [hc, MoltPetit.Model.validChain, Bool.and_eq_true, Bool.and_eq_true] at hv
        have hg := hv.1.1; simp [MoltPetit.Model.genesisOk, decide_eq_true_eq] at hg
        omega
      exact chain_linksOk_height_le_slot (toModelBlock G) rest hGLe (hc ▸ hLinksC) b (hc ▸ hb)
  have hLeTip : tip.height ≤ tip.slot := hcHtLe tip (List.mem_of_getLast? hLast')
  obtain ⟨sfx_ext, hApp⟩ := append_signed_total suffix nb ts
  have hStrExt : strip_sigs sfx_ext = ok (chain_append tl nb) :=
    strip_sigs_append_signed_eq suffix nb ts tl sfx_ext hStr0 hApp
  obtain ⟨c_ext, hc_ext, hStripModel⟩ := strip_sigs_eq sfx_ext
  rw [hStrExt] at hc_ext; injection hc_ext with hce; subst c_ext
  have hClSound := claim_of_state_sound hCl
  let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
  have hCv : MoltPetit.Model.claimView (toModelClaim cl) = MoltPetit.Model.claimView cl₀ := by
    rw [hClSound, hView]
  have hClSlot : (toModelClaim cl).tipSlot = cl₀.tipSlot := congrArg (fun v => v.2.1) hCv
  have hClHeight : (toModelClaim cl).tipHeight = cl₀.tipHeight := congrArg (fun v => v.2.2.1) hCv
  have hClId : (toModelClaim cl).tipId = cl₀.tipId := congrArg (fun v => v.1) hCv
  have hClTail : (toModelClaim cl).tail.map (·.slot) = cl₀.tail.map (·.slot) :=
    congrArg (fun v => v.2.2.2) hCv
  let c_pref := (G :: bs.map Prod.fst).map toModelBlock
  have hPrefTip : ∃ t, c_pref.getLast? = some t ∧
      t.id = cl₀.tipId ∧ t.slot = cl₀.tipSlot ∧ t.height = cl₀.tipHeight := hHist.tip
  obtain ⟨t₀, ht₀Last, ht₀Id, ht₀Slot, ht₀Ht⟩ := hPrefTip
  have htl0_spec : ∀ b ∈ toModelChain tl, b ∈ c := fun b hb => by
    rw [hcEq, fullChain, List.mem_append]; exact Or.inr hb
  have hStrict : MoltPetit.Model.StrictSlots c := (MoltPetit.Model.validChain_sound hValid).2.1
  have hcSlotLe : ∀ b ∈ c, b.slot ≤ tip.slot := fun b hb => by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hb
    have hLastIdx : c.length - 1 < c.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hProps.1) Nat.one_pos
    have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
      unfold MoltPetit.Model.blockAt?; rw [List.getLast?_eq_getElem?] at hLast'
      simpa [hProps.1] using hLast'
    have hAt : MoltPetit.Model.blockAt? c idx = some b := by
      unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
    by_cases heq : idx = c.length - 1
    · rw [heq, hLastAt] at hAt; injection hAt with hb; subst hb; exact le_rfl
    · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
  have ht₀Mem : t₀ ∈ c := by
    rw [hcEq, fullChain, List.mem_append]
    exact Or.inl (List.mem_of_getLast? ht₀Last)
  have ht₀Le : cl₀.tipSlot ≤ tip.slot := by rw [← ht₀Slot]; exact hcSlotLe t₀ ht₀Mem
  have hOv : SuffixNoOverflow n (toModelClaim cl) (toModelSignedChain sfx_ext) := by
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    have hn1 : 1 ≤ n.val := hn
    have hcLenLe : c.length ≤ tip.slot + 1 := by omega
    have hsfxLen : (toModelSignedChain sfx_ext).length = (toModelChain tl).length + 1 := by
      have h1 : (MoltPetit.Model.stripSigs (toModelSignedChain sfx_ext)).length =
          (toModelSignedChain sfx_ext).length := by
        clear hApp hStrExt hStripModel
        induction sfx_ext with
        | SNil => rfl
        | SCons _ _ _ _ => simp [MoltPetit.Model.stripSigs]
      rw [← h1, ← hStripModel, toModelChain_chain_append, List.length_append, List.length_singleton]
    have hTailLen : (toModelClaim cl).tail.length = cl₀.tail.length := by
      simpa using congrArg List.length hClTail
    have hClTailSub : cl₀.tail.length ≤ c_pref.length := by
      rw [hHist.tail_eq]; exact List.length_filter_le _ _
    have hChainLen : c.length = c_pref.length + (toModelChain tl).length := by
      rw [hcEq, fullChain, List.length_append]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hTailLen, hsfxLen]; omega
    · rw [hClSlot]; omega
    · rw [hClHeight, ← ht₀Ht]
      have := hcHtLe t₀ ht₀Mem
      omega
    · intro b hb
      have hbm : b.slot ∈ (toModelClaim cl).tail.map (·.slot) := List.mem_map_of_mem hb
      rw [hClTail, List.mem_map] at hbm
      obtain ⟨b₀, hb₀, hb₀s⟩ := hbm
      rw [hHist.tail_eq, List.mem_filter] at hb₀
      have hb₀c : b₀ ∈ c := by rw [hcEq, fullChain, List.mem_append]; exact Or.inl hb₀.1
      have := hcSlotLe b₀ hb₀c
      omega
    · intro sb hsb
      have hbs : sb.block ∈ MoltPetit.Model.stripSigs (toModelSignedChain sfx_ext) := by
        unfold MoltPetit.Model.stripSigs
        exact List.mem_map.mpr ⟨sb, hsb, rfl⟩
      rw [← hStripModel, toModelChain_chain_append, List.mem_append, List.mem_singleton] at hbs
      rcases hbs with hb_tl | hb_nb
      · have hbc := htl0_spec sb.block hb_tl
        have hsle := hcSlotLe sb.block hbc
        have hhle := hcHtLe sb.block hbc
        omega
      · rw [hb_nb]
        have : (toModelBlock nb).slot = nb.slot.val := rfl
        have : (toModelBlock nb).height = nb.height.val := rfl
        omega
  rw [validate_suffix_eq hn hnMax hStripModel hOv]
  rw [← hStripModel, toModelChain_chain_append]
  have hNonEmpty : toModelChain tl ++ [toModelBlock nb] ≠ [] := by simp
  obtain ⟨first, rest, hCons⟩ :
      ∃ first rest, toModelChain tl ++ [toModelBlock nb] = first :: rest := by
    cases hEq : toModelChain tl ++ [toModelBlock nb] with
    | nil => exact absurd hEq hNonEmpty
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hCons]
  have hChild : MoltPetit.Model.childOk tip (toModelBlock nb) = true := by
    rw [MoltPetit.Model.childOk, decide_eq_true_eq]
    exact ⟨hHeight, hTipLt, hPrev⟩
  have hLinkHead : (first.height = (toModelClaim cl).tipHeight + 1 ∧
      (toModelClaim cl).tipSlot < first.slot ∧
      first.prev = some (toModelClaim cl).tipId) := by
    rw [hClHeight, hClSlot, hClId]
    cases tl with
    | Nil =>
      simp only [toModelChain, List.nil_append, List.cons.injEq] at hCons
      obtain ⟨rfl, _⟩ := hCons
      have hTipC : c = c_pref := by rw [hcEq, fullChain, toModelChain, List.append_nil]
      rw [hTipC, ht₀Last] at hLast'
      injection hLast' with hTt; subst hTt
      rw [← ht₀Ht, ← ht₀Slot, ← ht₀Id]
      exact ⟨hHeight, hTipLt, hPrev⟩
    | Cons s1 tl' =>
      obtain ⟨tl0', hStr0', _, _, hOr, _⟩ := hSuf
      rw [hStr0] at hStr0'; injection hStr0' with hte; subst hte
      rcases hOr with hNil | ⟨s1', tl'', sTip, hEqTl, _, hH1, hS1, hP1, _, _⟩
      · cases hNil
      · injection hEqTl with hs1 htl''; subst hs1 tl''
        simp only [toModelChain_cons, List.cons_append, List.cons.injEq] at hCons
        obtain ⟨rfl, _⟩ := hCons
        have hviewS : stO.tip_slot.val = cl₀.tipSlot ∧
            stO.tip_height.val = cl₀.tipHeight ∧
            hashGToNat stO.tip_id = cl₀.tipId := by
          dsimp [stateView, MoltPetit.Model.claimView] at hView
          exact ⟨congrArg (fun v => v.2.1) hView,
            congrArg (fun v => v.2.2.1) hView,
            congrArg (fun v => v.1) hView⟩
        rw [← hviewS.2.1, ← hviewS.1, ← hviewS.2.2]
        exact ⟨hH1, hS1, hP1⟩
  have hLinksAll : MoltPetit.Model.linksOk (first :: rest) = true := by
    rw [← hCons]
    cases tl with
    | Nil => simp [toModelChain, MoltPetit.Model.linksOk]
    | Cons s1 tl' =>
      obtain ⟨tl0', hStr0', _, _, hOr, _⟩ := hSuf
      rw [hStr0] at hStr0'; injection hStr0' with hte; subst hte
      rcases hOr with hNil | ⟨s1', tl'', sTip, hEqTl, hLast'', _, _, _, hLinksS, _⟩
      · cases hNil
      · injection hEqTl with hs1 htl''; subst hs1 tl''
        have hTlLast : (toModelBlock s1 :: toModelChain tl').getLast? = some tip := by
          have hcLast : c.getLast? = (toModelBlock s1 :: toModelChain tl').getLast? := by
            rw [hcEq, fullChain, toModelChain_cons]
            exact List.getLast?_append_of_ne_nil c_pref (by simp)
          rw [← hcLast]; exact hLast'
        clear hCons hLinkHead first rest
        let xs := toModelBlock s1 :: toModelChain tl'
        change MoltPetit.Model.linksOk (xs ++ [toModelBlock nb]) = true
        have : ∀ (l : List MoltPetit.Model.Block),
            l ≠ [] → l.getLast? = some tip →
            MoltPetit.Model.linksOk l = true →
            MoltPetit.Model.linksOk (l ++ [toModelBlock nb]) = true := by
          intro l hl hlast hlok
          induction l with
          | nil => exact absurd rfl hl
          | cons a tl_l iha =>
            cases tl_l with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              subst hlast
              simp [MoltPetit.Model.linksOk, hChild]
            | cons b bs =>
              have hEq : MoltPetit.Model.linksOk (a :: (b :: bs ++ [toModelBlock nb])) =
                  (MoltPetit.Model.childOk a b &&
                    MoltPetit.Model.linksOk ((b :: bs) ++ [toModelBlock nb])) := rfl
              have hEqL : MoltPetit.Model.linksOk (a :: b :: bs) =
                  (MoltPetit.Model.childOk a b && MoltPetit.Model.linksOk (b :: bs)) := rfl
              rw [List.cons_append, hEq, Bool.and_eq_true]
              rw [hEqL, Bool.and_eq_true] at hlok
              refine ⟨hlok.1, iha (by simp) (by simpa using hlast) hlok.2⟩
        exact this xs (by simp [xs]) hTlLast hLinksS
  have hLastExt : (first :: rest).getLast? = some (toModelBlock nb) := by
    rw [← hCons, List.getLast?_concat]
  dsimp only
  rw [decide_eq_true hLinkHead, Bool.true_and, hLinksAll, Bool.true_and, hLastExt]
  congr 1
  dsimp only
  rw [hClSlot, ← hCons]
  have hMat : ∀ u : Nat, u + n.val ≤ tip.slot + 1 →
      MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount c u n.val := by
    have hm := (MoltPetit.Model.validChain_sound hValid).2.2.2
    intro u hu
    have hAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
      unfold MoltPetit.Model.blockAt?; rw [List.getLast?_eq_getElem?] at hLast'
      simpa [hProps.1] using hLast'
    exact hm hAt u hu
  have hWcMono : ∀ u, MoltPetit.Model.windowCount c u n.val ≤
      MoltPetit.Model.windowCount (c ++ [toModelBlock nb]) u n.val := by
    intro u; simp [MoltPetit.Model.windowCount, List.filter_append]
  have hWcTail : ∀ u, cl₀.tipSlot + 2 - n.val ≤ u →
      MoltPetit.Model.windowCount
        ((toModelClaim cl).tail ++ (toModelChain tl ++ [toModelBlock nb])) u n.val =
      MoltPetit.Model.windowCount (c ++ [toModelBlock nb]) u n.val := by
    intro u hu
    rw [windowCount_append_eq_of_tail_map_slot hClTail, hHist.tail_eq, ← List.append_assoc]
    have hEq := windowCount_tail_filter_eq c_pref (toModelChain tl ++ [toModelBlock nb])
      (cl₀.tipSlot + 2 - n.val) u n.val hu
    simp only [List.append_assoc] at hEq ⊢
    rw [hEq, hcEq, fullChain, List.append_assoc]
  have hNbSlot : (toModelBlock nb).slot = nb.slot.val := rfl
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hAll
    rw [List.all_eq_true] at hAll
    refine MoltPetit.Model.validChain_append_one hValid hLast' hChild ?_
    intro u hu
    rw [MoltPetit.Model.windowDense, decide_eq_true_eq]
    rw [hNbSlot] at hu
    by_cases hOld : u + n.val ≤ tip.slot + 1
    · exact Nat.le_trans (hMat u hOld) (hWcMono u)
    · have hLoLe : cl₀.tipSlot + 2 - n.val ≤ u := by omega
      have hHiLt : u - (cl₀.tipSlot + 2 - n.val) <
          (toModelBlock nb).slot + 2 - n.val - (cl₀.tipSlot + 2 - n.val) := by
        rw [hNbSlot]; omega
      have hMem := List.mem_range.mpr hHiLt
      have hDenseU := hAll (u - (cl₀.tipSlot + 2 - n.val)) hMem
      have hEqU : cl₀.tipSlot + 2 - n.val + (u - (cl₀.tipSlot + 2 - n.val)) = u := by omega
      rw [hEqU] at hDenseU
      rw [MoltPetit.Model.windowDense, decide_eq_true_eq] at hDenseU
      rw [← hWcTail u hLoLe]
      exact hDenseU
  · intro hValExt
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hMatExt := (MoltPetit.Model.validChain_sound hValExt).2.2.2
    have hLastAtExt : MoltPetit.Model.blockAt? (c ++ [toModelBlock nb])
        ((c ++ [toModelBlock nb]).length - 1) = some (toModelBlock nb) := by
      have hNe : c ++ [toModelBlock nb] ≠ [] := by simp
      have hGl : (c ++ [toModelBlock nb]).getLast? = some (toModelBlock nb) := by simp
      rw [List.getLast?_eq_getElem?] at hGl
      unfold MoltPetit.Model.blockAt?
      simp
    have hLeExt : cl₀.tipSlot + 2 - n.val + d + n.val ≤ (toModelBlock nb).slot + 1 := by
      rw [hNbSlot] at hd ⊢; omega
    have hqExt := hMatExt hLastAtExt (cl₀.tipSlot + 2 - n.val + d) hLeExt
    rw [MoltPetit.Model.windowDense, decide_eq_true_eq, hWcTail _ (Nat.le_add_right _ _)]
    exact hqExt

private lemma mode_deployed_ok_append_true
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hValid : MoltPetit.Model.validChain n.val c = true)
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    {stO : CertStateG U64} {tl : Chain} {tip : MoltPetit.Model.Block}
    {nb : Block}
    (hCertSt : I.cert_state crypto cert = ok stO)
    (hStrip : strip_sigs suffix = ok tl)
    (hTipLast : c.getLast? = some tip)
    (hTipLt : tip.slot < nb.slot.val)
    (hKMono : mode = .KeyMono →
      MoltPetit.Model.keyFloor n.val c (MoltPetit.Model.producerForSlot n.val nb.slot.val) ≤
        nb.key_index.val)
    (hKSched : ∀ era, mode = .Sched era → nb.slot.val / era.val ≤ nb.key_index.val)
    (hKLock : mode = .Lock → nb.key_index.val = rosterGen (nb.slot.val / n.val)) :
    mode_deployed_ok I n mode crypto cert stO (chain_append tl nb) = ok true := by
  have ⟨cert', sfx', bs, tl0, hcc, hStr0, hWF, hcEq⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sfx'
  rw [hStr0] at hStrip; injection hStrip with htl0; subst tl0
  have ⟨cert', sfx', stO', ts, outOpt, gOpt, hcc2, _, hSt, _, hAtt, hSuf⟩ := hWF
  injection hcc2 with hc1 hc2; subst cert' sfx'
  rw [hCertSt] at hSt; injection hSt with hStEq; cases hStEq.symm
  have ⟨tl', hStr', _, _, _, hModeSuf⟩ := hSuf
  rw [hStr0] at hStr'; injection hStr' with htl; subst tl'
  cases mode with
  | Plain => rw [mode_deployed_ok]
  | KeyMono =>
    obtain ⟨out, rfl, _, hCertFl, hAttK⟩ := hAtt
    obtain ⟨out', _, hKM⟩ := hModeSuf
    injection (by assumption : some out = some out') with hOutEq; subst out'
    obtain ⟨_, hHist, hHistK, _⟩ := attestsK_history hn hq hG hSigG hAttK
    have hLen : floorsLen out = n.val :=
      foldKOut_floorsLen hn (floorsLen_initFloors n.val G.key_index) hAttK.2
    obtain ⟨fl, hFlState, hShape, hDen⟩ :=
      floors_of_state_spec out 0#u64 n (by simp [hLen])
    have hShapeOk : floors_shape_ok n fl = ok true := by
      rw [floors_shape_ok]; exact hShape
    have hKmTl : key_mono_from n fl tl = ok true :=
      key_mono_from_complete hn tl fl (floorsFun out) hShape
        (fun j hj => by simpa using hDen j (Nat.zero_le _) hj) hKM
    obtain ⟨me, hProdMe, hProdMeV⟩ := u64_rem_tot (x := nb.slot) (y := n) (by omega)
    have hMine : producer_for_slot n nb.slot = ok me := by rw [producer_for_slot]; exact hProdMe
    have hMeVal : me.val = MoltPetit.Model.producerForSlot n.val nb.slot.val := by
      simp [MoltPetit.Model.producerForSlot, hProdMeV]
    have hFlLe : ∀ f, floor_lookup fl me = ok f → f.val ≤ nb.key_index.val := by
      intro f hf
      have hMeLt : me.val < n.val := by rw [hProdMeV]; exact Nat.mod_lt _ (by omega)
      obtain ⟨f', hf', hf'v⟩ := hDen me (Nat.zero_le _) hMeLt
      rw [hf] at hf'; injection hf' with hfEq; subst f'
      have hfFun : floorsFun out me.val =
          MoltPetit.Model.keyFloor n.val ((G :: bs.map Prod.fst).map toModelBlock) me.val :=
        (hHistK.floors me.val).symm
      have hPrefSub : ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock, B ∈ c := fun B hB => by
        rw [hcEq, fullChain, List.mem_append]; exact Or.inl hB
      have hFloorLeC :
          MoltPetit.Model.keyFloor n.val ((G :: bs.map Prod.fst).map toModelBlock) me.val ≤
            MoltPetit.Model.keyFloor n.val c me.val := by
        rw [keyFloor_le_iff]
        intro B hB hProdB
        exact (keyFloor_le_iff n.val c me.val (MoltPetit.Model.keyFloor n.val c me.val)).mp
          le_rfl B (hPrefSub B hB) hProdB
      have hSub0 : me.val - (0#u64 : U64).val = me.val := rfl
      rw [hf'v, hSub0, hfFun]
      exact Nat.le_trans hFloorLeC (by rw [hMeVal]; exact hKMono rfl)
    have hTlLe : ∀ B ∈ toModelChain tl,
        MoltPetit.Model.producerForSlot n.val B.slot = me.val → B.keyIndex ≤ nb.key_index.val := by
      intro B hB hProdB
      have hBC : B ∈ c := by rw [hcEq, fullChain, List.mem_append]; exact Or.inr hB
      have := (keyFloor_le_iff n.val c me.val (MoltPetit.Model.keyFloor n.val c me.val)).mp
        le_rfl B hBC hProdB
      exact Nat.le_trans this (by rw [hMeVal]; exact hKMono rfl)
    rw [mode_deployed_ok, hCertFl, bind_tc_ok, hFlState, bind_tc_ok, hShapeOk,
      bind_tc_ok, if_pos rfl]
    exact key_mono_from_chain_append hn tl fl me nb hMine hKmTl hFlLe hTlLe
  | Sched era =>
    have hEraPos : 0 < era.val := hEra era rfl
    have hTlPin : sched_pin_ok era tl = ok true := by
      rw [sched_pin_ok_iff era hEraPos, hModeSuf.2]
    rw [mode_deployed_ok]
    exact sched_pin_ok_chain_append hEraPos tl nb hTlPin (hKSched era rfl)
  | Lock =>
    obtain ⟨gO, _, rfl, hCertGen, hAttL⟩ := hAtt
    obtain ⟨gO', _, hLockSuf⟩ := hModeSuf
    injection (by assumption : some gO = some gO') with hGeq; subst gO'
    obtain ⟨_, hHistL, hHist, hView⟩ := attestsLock_history hn hq hG hSigG hAttL
    have hTlLock : lockstep_from n stO.tip_slot gO tl = ok true := by
      rw [lockstep_from_iff n (by omega), hLockSuf]
    obtain ⟨t₀, ht₀Last, _, ht₀Slot, _, ht₀Key⟩ := hHistL.tip
    let c_pref := (G :: bs.map Prod.fst).map toModelBlock
    have ht₀C : t₀ ∈ c := by
      rw [hcEq, fullChain, List.mem_append]; exact Or.inl (List.mem_of_getLast? ht₀Last)
    have hMono : Monotone rosterGen := hRosterMono rfl
    have ht₀SlotSt : stO.tip_slot.val = t₀.slot := by
      have : stO.tip_slot.val =
          (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot :=
        congrArg (fun v => v.2.1) hView
      rw [this, ht₀Slot]
    have hProps := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSF
    have hStrict := (MoltPetit.Model.validChain_sound hValid).2.1
    have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
      unfold MoltPetit.Model.blockAt?; rw [List.getLast?_eq_getElem?] at hTipLast
      simpa [hProps.1] using hTipLast
    have ht₀LeTip : stO.tip_slot.val ≤ tip.slot := by
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ht₀C
      have hAt : MoltPetit.Model.blockAt? c idx = some t₀ := by
        unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
      rw [ht₀SlotSt]
      by_cases heq : idx = c.length - 1
      · rw [heq, hLastAt] at hAt; injection hAt with ht; subst ht; exact le_rfl
      · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
    have ht₀Filt : gO.val = rosterGen (stO.tip_slot.val / n.val) := by
      have hF := hBlkFilt t₀ ht₀C
      simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3] at hF
      rw [ht₀SlotSt, ← ht₀Key, hF]
    have hgLe : gO.val ≤ nb.key_index.val := by
      rw [ht₀Filt, hKLock rfl]
      exact hMono (Nat.div_le_div_right (Nat.le_trans ht₀LeTip (Nat.le_of_lt hTipLt)))
    have hgEq : stO.tip_slot.val / n.val = nb.slot.val / n.val → gO = nb.key_index := by
      intro hDiv
      apply UScalar.eq_of_val_eq
      rw [ht₀Filt, hDiv, hKLock rfl]
    have hTlBind : ∀ B ∈ toModelChain tl, B.keyIndex ≤ nb.key_index.val ∧
        (B.slot / n.val = nb.slot.val / n.val → B.keyIndex = nb.key_index.val) := by
      intro B hB
      have hBC : B ∈ c := by rw [hcEq, fullChain, List.mem_append]; exact Or.inr hB
      have hF := hBlkFilt B hBC
      simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3] at hF
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hBC
      have hAt : MoltPetit.Model.blockAt? c idx = some B := by
        unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
      have hBLeTip : B.slot ≤ tip.slot := by
        by_cases heq : idx = c.length - 1
        · rw [heq, hLastAt] at hAt; injection hAt with hB'; subst hB'; exact le_rfl
        · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
      refine ⟨?_, fun hDiv => ?_⟩
      · rw [hF, hKLock rfl]
        exact hMono (Nat.div_le_div_right (Nat.le_trans hBLeTip (Nat.le_of_lt hTipLt)))
      · rw [hF, hDiv, hKLock rfl]
    rw [mode_deployed_ok, hCertGen, bind_tc_ok]
    exact lockstep_from_chain_append hn tl stO.tip_slot gO nb hTlLock hgLe hgEq hTlBind

/-! ## Key selection and block proposal (`key_floor_deployed`, `choose_key_deployed`,
    `propose_block_deployed`) -/

/-- **`key_floor_deployed = keyFloor`**: for a well-formed mode-1 pair standing for `c`
    and any participant index `me`, `key_floor_deployed` returns `keyFloor n.val c me.val`. -/
theorem key_floor_deployed_eq
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q .KeyMono G sG (.CC cert suffix) c)
    {floors : FloorsG U64}
    (hFloors : I.cert_floors_state crypto cert = ok floors)
    (me : U64) :
    ∃ fl : U64,
      key_floor_deployed n me floors suffix = ok fl ∧
      fl.val = MoltPetit.Model.keyFloor n.val c me.val := by
  obtain ⟨cert', sfx', bs, tl, hcc, hStrip, hWF, hcEq⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sfx'
  obtain ⟨cert', sfx', stO, ts, outOpt, gOpt, hcc2, _, _, _, hAtt, _⟩ := hWF
  injection hcc2 with hc1 hc2; subst cert' sfx'
  obtain ⟨out, rfl, _, hCertFl, hAttK⟩ := hAtt
  rw [hFloors] at hCertFl; injection hCertFl with hOutEq; subst out
  obtain ⟨_, _, hHistK, _⟩ := attestsK_history hn hq hG hSigG hAttK
  obtain ⟨certFloor, hGet, hGetV⟩ := floors_state_get_eq floors me
  have hFloor0 : certFloor.val =
      MoltPetit.Model.keyFloor n.val ((G :: bs.map Prod.fst).map toModelBlock) me.val := by
    rw [hGetV]; exact (hHistK.floors me.val).symm
  obtain ⟨fl, hSufFl, hFlV⟩ :=
    suffix_key_floor_eq n me hn suffix tl hStrip
      ((G :: bs.map Prod.fst).map toModelBlock) certFloor hFloor0
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  refine ⟨fl, ?_, ?_⟩
  · rw [key_floor_deployed, if_neg hn0, hGet, bind_tc_ok]; exact hSufFl
  · rw [hFlV, hcEq, fullChain]

/-- **`choose_key_deployed = chooseKi`**: across all four modes, for a well-formed pair
    standing for `c`, `choose_key_deployed` returns `(toModelMode n.val rosterGen mode).chooseKi`
    at `at_slot` on `c`. -/
theorem choose_key_deployed_eq
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot own_ki : U64}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    {floors : FloorsG U64}
    (hFloors : mode = .KeyMono → I.cert_floors_state crypto cert = ok floors)
    {kiOwn : Nat → Nat}
    (hOwnKi : (mode = .Plain ∨ mode = .KeyMono) → own_ki.val = kiOwn at_slot.val)
    -- `N4`: in mode 3 (`.Lock`), the version input of a run is `rosterGen (at_slot / n)`.
    (hN4 : mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val)) :
    ∃ k : U64,
      choose_key_deployed n at_slot mode own_ki floors suffix = ok (some k) ∧
      k.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c := by
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  rw [molt_petit.choose_key_deployed.eq_def, if_neg hn0]
  cases mode with
  | Plain =>
    exact ⟨own_ki, rfl, by
      simpa [toModelMode, MoltPetit.Model.ModeSpec.plain] using hOwnKi (Or.inl rfl)⟩
  | KeyMono =>
    obtain ⟨me, hRem, hRemV⟩ := u64_rem_tot (x := at_slot) (y := n) (by omega)
    have hProd : producer_for_slot n at_slot = ok me := by rw [producer_for_slot]; exact hRem
    obtain ⟨fl, hFl, hFlV⟩ := key_floor_deployed_eq hn hq hG hSigG hSF (hFloors rfl) me
    let k : U64 := if own_ki < fl then fl else own_ki
    have hMax : max_u64 own_ki fl = ok k := by
      rw [max_u64]; by_cases hLt : own_ki < fl <;> [rw [if_pos hLt]; rw [if_neg hLt]] <;>
        simp [k, hLt]
    refine ⟨k, ?_, ?_⟩
    · simp only [hProd, bind_tc_ok, hFl, hMax]
    · have hOwn := hOwnKi (Or.inr rfl)
      have hMe : me.val = MoltPetit.Model.producerForSlot n.val at_slot.val := by
        simp [MoltPetit.Model.producerForSlot, hRemV]
      have hKv : k.val = max own_ki.val fl.val := by
        dsimp [k]; by_cases hLt : own_ki < fl
        · rw [if_pos hLt]; exact (Nat.max_eq_right (Nat.le_of_lt (by scalar_tac))).symm
        · rw [if_neg hLt]; exact (Nat.max_eq_left (by scalar_tac)).symm
      rw [hKv, hOwn, hFlV, hMe]
      rfl
  | Sched era =>
    have hEraPos : 0 < era.val := hEra era rfl
    have hEra0 : era ≠ 0#u64 := by
      intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hEraPos; omega
    obtain ⟨i, hDiv, hDivV⟩ := u64_div_tot (x := at_slot) (y := era) hEraPos
    refine ⟨i, ?_, ?_⟩
    · simp only [if_neg hEra0, hDiv, bind_tc_ok]
    · simpa [toModelMode, MoltPetit.Model.ModeSpec.mode2] using hDivV
  | Lock =>
    exact ⟨own_ki, rfl, by
      simpa [toModelMode, MoltPetit.Model.ModeSpec.mode3] using hN4 rfl⟩

private def proposeBody {C : Type} (I : CryptoD C) (n at_slot : U64) (mode : SelectMode)
    (own_ki : U64) (contents_hash : Hash) (crypto : C) (cert : Hash) (suffix : SignedChain)
    (stO : CertStateG U64) (floorsArg : FloorsG U64) : Result (Option Block) := do
  let o ← choose_key_deployed n at_slot mode own_ki floorsArg suffix
  match o with
  | none => ok none
  | some k =>
    if stO.tip_slot > 18446744073709551613#u64 then ok none
    else if stO.tip_height = 18446744073709551615#u64 then ok none
    else
      let tip_h ← signed_tip_height_from stO.tip_height suffix
      if tip_h = 18446744073709551615#u64 then ok none
      else
        let tip_i ← signed_tip_id_from
          { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
          suffix
        let h ← I.cert_tip_sig crypto cert
        let parent_sig ← signed_tip_sig_from h suffix
        let i3 ← tip_h + 1#u64
        let id ← I.block_id crypto at_slot i3 (some tip_i) (some parent_sig) contents_hash k
        let c_tl ← strip_sigs suffix
        let b₀ : Block :=
          { slot := at_slot, height := i3, prev := some tip_i, id := id,
            contents_hash := contents_hash, key_index := k }
        let b ← clone_block b₀
        let extended ← append_block c_tl b
        let b1 ← suffix_and_mode_ok I n mode crypto cert stO extended
        if b1 then ok (some b₀) else ok none

/-- **`propose_block_deployed` ↔ `produceBlock?`**: across all four modes, for a
    well-formed pair `cc = .CC cert suffix` standing for `c` with the chain invariants (valid,
    mode rule, block rule), `0 < era`, monotone `rosterGen`, and the `u64` bounds,
    `propose_block_deployed` succeeds and returns a block iff `produceBlock?` does on `c` with
    the mode's key version, and both yield the same block (id, contents, version, slot, height,
    and prev). -/
theorem propose_block_deployed_equiv
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `u64` bound on `n` (`n ≤ 2^63 - 2`).
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `STAY`: `u64` bound on `at_slot` (`at_slot + 1 + n ≤ U64.max`).
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `STAY`: `rosterGen` is monotone in mode 3.
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    -- Well-formed pair standing for `c`.
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    -- `c` is structurally valid.
    (hValid : MoltPetit.Model.validChain n.val c = true)
    -- `c` satisfies the mode's chain check.
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    -- every block in `c` satisfies the mode's block filter.
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    {kiOwn : Nat → Nat}
    -- Agreement between `own_ki` and `kiOwn at_slot` in plain and mode 1.
    (hOwnKi : (mode = .Plain ∨ mode = .KeyMono) → own_ki.val = kiOwn at_slot.val)
    -- `N4`: in mode 3 (`.Lock`), the version input of a run is `rosterGen (at_slot / n)`.
    (hN4 : mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val))
    -- `N2`: hashing the new block does not fail when the pre-hashing guards pass.
    (hN2 : ∀ stO ts tipSig tipH tipId tipH1 k,
      I.cert_state crypto cert = ok stO →
      I.cert_tip_sig crypto cert = ok ts →
      signed_tip_sig_from ts suffix = ok tipSig →
      signed_tip_height_from stO.tip_height suffix = ok tipH →
      signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
      tipH1.val = tipH.val + 1 →
      k.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c →
      MoltPetit.Model.producerForSlot n.val at_slot.val = me.val →
      MoltPetit.Model.tipSlotD c < at_slot.val →
      ∃ id : Hash, I.block_id crypto at_slot tipH1 (some tipId) (some tipSig)
        contents_hash k = ok id)
    (newId : Nat) :
    ∃ optB : Option Block,
      propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
        ok optB ∧
      ((∃ b, optB = some b) ↔
        ∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm) ∧
      (∀ b, optB = some b →
        b.slot = at_slot ∧
        b.contents_hash = contents_hash ∧
        b.key_index.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c ∧
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat b.id)
          (hashToNat contents_hash) b.key_index.val c = some (toModelBlock b) ∧
        ∀ stO ts tipSig tipH tipId tipH1,
          I.cert_state crypto cert = ok stO →
          I.cert_tip_sig crypto cert = ok ts →
          signed_tip_sig_from ts suffix = ok tipSig →
          signed_tip_height_from stO.tip_height suffix = ok tipH →
          signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
          tipH1.val = tipH.val + 1 →
          I.block_id crypto at_slot tipH1 (some tipId) (some tipSig)
            contents_hash b.key_index = ok b.id) := by
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  have hNMax9 : ¬ n > 9223372036854775806#u64 := by
    have hVal : (9223372036854775806#u64 : U64).val = 9223372036854775806 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    scalar_tac
  have hTipEq := standsFor_tip_eq hn hq hEra hG hSigG hSF
  obtain ⟨stO, ts, tipSig, tipS, tipH, tipId, _, tip, hCertSt, hCertTs, hTipSig, hTipS,
    hTipH, hTipId, _, _, hLast, hTipSD, hTipSlot, hLen, hTipHt, hTipIdEq⟩ := hTipEq
  have hProps := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSF
  have hLinksFalse : ∀ (c' : MoltPetit.Model.Chain) (tp b' : MoltPetit.Model.Block),
      c' ≠ [] → c'.getLast? = some tp → ¬ tp.slot < b'.slot →
      MoltPetit.Model.linksOk (c' ++ [b']) = false := by
    intro c' tp b' hNe hGl hNot
    induction c' with
    | nil => exact absurd rfl hNe
    | cons x xs ih =>
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hGl; subst hGl
        simp [MoltPetit.Model.linksOk.eq_def, MoltPetit.Model.childOk, hNot]
      | cons y ys =>
        have hSub := ih (by simp) (by simpa [List.getLast?_cons_cons] using hGl)
        have hEq : MoltPetit.Model.linksOk ((x :: y :: ys) ++ [b']) =
            (MoltPetit.Model.childOk x y && MoltPetit.Model.linksOk (y :: ys ++ [b'])) := rfl
        rw [hEq, hSub, Bool.and_false]
  have hModelNone : ∀ (hBad : MoltPetit.Model.producerForSlot n.val at_slot.val ≠ me.val ∨
      ¬ tip.slot < at_slot.val),
      MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId (hashToNat contents_hash)
        ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = none := by
    intro hBad
    rw [MoltPetit.Model.produceBlock?]
    rcases hBad with hProd | hSlot
    · rw [if_neg hProd]
    · split_ifs with hProd
      · rw [hLast]; dsimp
        have hValF : MoltPetit.Model.validChain n.val
            (c ++ [MoltPetit.Model.nextBlock at_slot.val newId (hashToNat contents_hash)
              ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) tip]) =
            false := by
          cases hc0 : c with
          | nil => exact absurd hc0 hProps.1
          | cons g rest =>
            rw [List.cons_append, MoltPetit.Model.validChain]
            have hLF := hLinksFalse (g :: rest) tip
              (MoltPetit.Model.nextBlock at_slot.val newId (hashToNat contents_hash)
                ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) tip)
              (by simp) (hc0 ▸ hLast) hSlot
            simp only [hc0, List.cons_append] at hLF
            simp [hLF]
        rw [if_neg (by simp [hValF])]
      · rfl
  rw [propose_block_deployed, if_neg hn0, if_neg hNMax9]
  by_cases hSlot0 : at_slot = 0#u64
  · rw [if_pos hSlot0]
    refine ⟨none, rfl, ?_, fun _ h => by cases h⟩
    have hSlotZero : at_slot.val = 0 := by rw [hSlot0]; rfl
    have hBad : ¬ tip.slot < at_slot.val := by omega
    simp [hModelNone (Or.inr hBad)]
  · rw [if_neg hSlot0]
    have hSlotNotMax : at_slot ≠ 18446744073709551615#u64 := by
      have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
      have hMax : U64.max = 18446744073709551615 := U64.max_eq
      intro h; have : at_slot.val = U64.max := by rw [h, hV, hMax]
      omega
    rw [if_neg hSlotNotMax]
    obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
      (by change 1 ≤ 18446744073709551615; omega)
    have hi0' : i0.val = U64.max - 1 := by
      have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
      have hMax : U64.max = 18446744073709551615 := U64.max_eq
      have h2 : (1#u64 : U64).val = 1 := rfl
      rw [hi0v, h1, h2, hMax]
    obtain ⟨i1, hi1, hi1v⟩ := u64_sub_ok (x := i0) (y := at_slot) (by omega)
    have hNotGt : ¬ n > i1 := by
      have : i1.val = U64.max - 1 - at_slot.val := by rw [hi1v, hi0']
      scalar_tac
    obtain ⟨i2, hRem2, hRem2V⟩ := u64_rem_tot (x := at_slot) (y := n) (by omega)
    have hProd2 : producer_for_slot n at_slot = ok i2 := by rw [producer_for_slot]; exact hRem2
    have hi2Eq : MoltPetit.Model.producerForSlot n.val at_slot.val = i2.val := by
      simp [MoltPetit.Model.producerForSlot, hRem2V]
    rw [hi0, bind_tc_ok, hi1, bind_tc_ok, if_neg hNotGt, hProd2, bind_tc_ok]
    by_cases hMeNe : (i2 != me) = true
    · rw [if_pos hMeNe]
      refine ⟨none, rfl, ?_, fun _ h => by cases h⟩
      have hNe : i2 ≠ me := bne_iff_ne.mp hMeNe
      have hProdNe : MoltPetit.Model.producerForSlot n.val at_slot.val ≠ me.val := by
        rw [hi2Eq]; exact fun h => hNe (UScalar.eq_of_val_eq h)
      simp [hModelNone (Or.inl hProdNe)]
    · rw [if_neg hMeNe]
      have hMeEq : i2 = me := by
        by_contra hne; exact hMeNe (bne_iff_ne.mpr hne)
      have hProdMe : MoltPetit.Model.producerForSlot n.val at_slot.val = me.val := by
        rw [hi2Eq, hMeEq]
      rw [hCertSt, bind_tc_ok, hTipS, bind_tc_ok]
      by_cases hAtLe : at_slot ≤ tipS
      · rw [if_pos hAtLe]
        refine ⟨none, rfl, ?_, fun _ h => by cases h⟩
        have hNotLt : ¬ tip.slot < at_slot.val := by rw [hTipSlot]; scalar_tac
        simp [hModelNone (Or.inr hNotLt)]
      · rw [if_neg hAtLe]
        have hTipLt : tip.slot < at_slot.val := by rw [hTipSlot]; scalar_tac
        have hTipSD_lt : MoltPetit.Model.tipSlotD c < at_slot.val := by rw [← hTipSD]; scalar_tac
        have ⟨cert', sfx', bs, tl, hcc, hStrip, hWF, hcEq⟩ := hSF
        injection hcc with hc1 hc2; subst cert' sfx'
        have ⟨cert', sfx', stO', ts', outOpt, gOpt, hcc2, _, hSt', hTs', hAtt, hSuf⟩ := hWF
        injection hcc2 with hc1 hc2; subst cert' sfx'
        rw [hCertSt] at hSt'; injection hSt' with hStEq; subst stO'
        rw [hCertTs] at hTs'; injection hTs' with hTsEq; subst ts'
        have hAttCore : AttestsCore I crypto n q G sG bs stO ts := by
          cases mode with
          | Plain => exact hAtt.2.2
          | KeyMono => obtain ⟨_, _, _, _, hK⟩ := hAtt; exact ⟨hK.1, foldKOut_to_coreOut hK.2⟩
          | Sched era => exact ⟨hAtt.2.2.1, foldSchedOut_to_coreOut hAtt.2.2.2⟩
          | Lock => obtain ⟨_, _, _, _, hL⟩ := hAtt; exact ⟨hL.1, foldLockOut_to_coreOut hL.2⟩
        obtain ⟨_, hHist, hView⟩ := attestsCore_history hn hq hG hSigG hAttCore
        obtain ⟨hGenG, _⟩ := cert_genesis_ok_be_sound hG
        have hLinksC : MoltPetit.Model.linksOk c = true := by
          cases hc0 : c with
          | nil => exact absurd hc0 hProps.1
          | cons g rest =>
            have hv := hValid
            rw [hc0, MoltPetit.Model.validChain, Bool.and_eq_true, Bool.and_eq_true] at hv
            exact hv.1.2
        have hcHtLe : ∀ b ∈ c, b.height ≤ b.slot := fun b hb => by
          cases hc0 : c with
          | nil => exact absurd hc0 hProps.1
          | cons g rest =>
            have hh := hProps.2.2.2.1; rw [hc0] at hh
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            have hGLe : (toModelBlock G).height ≤ (toModelBlock G).slot := by
              simp [MoltPetit.Model.genesisOk, decide_eq_true_eq] at hGenG
              change (toModelBlock G).height ≤ (toModelBlock G).slot
              omega
            exact chain_linksOk_height_le_slot (toModelBlock G) rest hGLe
              (hc0 ▸ hLinksC) b (hc0 ▸ hb)
        have hLeTip : tip.height ≤ tip.slot := hcHtLe tip (List.mem_of_getLast? hLast)
        have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
          unfold MoltPetit.Model.blockAt?; rw [List.getLast?_eq_getElem?] at hLast
          simpa [hProps.1] using hLast
        have hStrict := (MoltPetit.Model.validChain_sound hValid).2.1
        have hStSlotLe : stO.tip_slot.val ≤ tipS.val := by
          obtain ⟨tl', hStr', _, _, hOr, _⟩ := hSuf
          rw [hStrip] at hStr'; injection hStr' with htl; subst tl'
          rcases hOr with rfl | ⟨s1, tl'', sTip, hTlEq, _, _, hS1, _, _, _⟩
          · have hEq := signed_tip_slot_from_nil hStrip hTipS
            rw [hEq]
          · have hS1Mem : toModelBlock s1 ∈ c := by
              rw [hcEq, fullChain, hTlEq, toModelChain_cons, List.mem_append]
              exact Or.inr List.mem_cons_self
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hS1Mem
            have hAt : MoltPetit.Model.blockAt? c idx = some (toModelBlock s1) := by
              unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
            have hS1Le : (toModelBlock s1).slot ≤ tip.slot := by
              by_cases heq : idx = c.length - 1
              · rw [heq, hLastAt] at hAt; injection hAt with hB'; rw [hB']
              · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
            rw [← hTipSlot]; exact Nat.le_trans (Nat.le_of_lt hS1) hS1Le
        have hStSlotMax : ¬ stO.tip_slot > 18446744073709551613#u64 := by
          have : (18446744073709551613#u64 : U64).val = 18446744073709551613 := rfl
          have hMax : U64.max = 18446744073709551615 := U64.max_eq
          scalar_tac
        have hStHtLe : stO.tip_height.val ≤ stO.tip_slot.val := by
          obtain ⟨t₀, ht₀Last, _, ht₀Slot, ht₀Ht⟩ := hHist.tip
          have ht₀Mem : t₀ ∈ c := by
            rw [hcEq, fullChain, List.mem_append]
            exact Or.inl (List.mem_of_getLast? ht₀Last)
          have hLe0 := hcHtLe t₀ ht₀Mem
          have hv1 : stO.tip_height.val = t₀.height := by
            rw [ht₀Ht]; exact congrArg (fun v => v.2.2.1) hView
          have hv2 : stO.tip_slot.val = t₀.slot := by
            rw [ht₀Slot]; exact congrArg (fun v => v.2.1) hView
          rw [hv1, hv2]; exact hLe0
        have hStHtNotMax : stO.tip_height ≠ 18446744073709551615#u64 := by
          have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
          have hMax : U64.max = 18446744073709551615 := U64.max_eq
          intro h; have : stO.tip_height.val = U64.max := by rw [h, hV, hMax]
          omega
        have hTipHNotMax : tipH ≠ 18446744073709551615#u64 := by
          have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
          have hMax : U64.max = 18446744073709551615 := U64.max_eq
          intro h; have : tipH.val = U64.max := by rw [h, hV, hMax]
          omega
        obtain ⟨tipH1, hTipH1, hTipH1V⟩ := u64_add_ok (x := tipH) (y := 1#u64) (by
          have : (1#u64 : U64).val = 1 := rfl
          have hMax : U64.max = 18446744073709551615 := U64.max_eq
          change tipH.val + 1 < 2 ^ 64; omega)
        have hTipH1Val : tipH1.val = tipH.val + 1 := by
          have : (1#u64 : U64).val = 1 := rfl; rw [hTipH1V, this]
        have hTipId' : signed_tip_id_from
            { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
            suffix = ok tipId := hTipId
        have hCommon : ∀ (floorsArg : FloorsG U64)
            (hFl : mode = .KeyMono → I.cert_floors_state crypto cert = ok floorsArg),
            ∃ optB : Option Block,
              proposeBody I n at_slot mode own_ki contents_hash crypto cert suffix stO floorsArg =
                ok optB ∧
              ((∃ b, optB = some b) ↔
                ∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
                  (hashToNat contents_hash)
                  ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm) ∧
              (∀ b, optB = some b →
                b.slot = at_slot ∧
                b.contents_hash = contents_hash ∧
                b.key_index.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c ∧
                MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat b.id)
                  (hashToNat contents_hash) b.key_index.val c = some (toModelBlock b) ∧
                ∀ stO' ts' tipSig' tipH' tipId' tipH1',
                  I.cert_state crypto cert = ok stO' →
                  I.cert_tip_sig crypto cert = ok ts' →
                  signed_tip_sig_from ts' suffix = ok tipSig' →
                  signed_tip_height_from stO'.tip_height suffix = ok tipH' →
                  signed_tip_id_from (tipHashOfState stO') suffix = ok tipId' →
                  tipH1'.val = tipH'.val + 1 →
                  I.block_id crypto at_slot tipH1' (some tipId') (some tipSig')
                    contents_hash b.key_index = ok b.id) := by
          intro floorsArg hFl
          obtain ⟨k, hk, hkV⟩ :=
            choose_key_deployed_eq hn hq hEra hG hSigG hSF hFl hOwnKi hN4
          obtain ⟨bid, hBid⟩ := hN2 stO ts tipSig tipH tipId tipH1 k
            hCertSt hCertTs hTipSig hTipH hTipId hTipH1Val hkV hProdMe hTipSD_lt
          let nb : Block :=
            { slot := at_slot, height := tipH1, prev := some tipId, id := bid,
              contents_hash := contents_hash, key_index := k }
          have hClone : clone_block nb = ok nb := rfl
          have hApp : append_block tl nb = ok (chain_append tl nb) := append_block_eq tl nb
          obtain ⟨cl, hCl⟩ := claim_of_state_total n stO (by
            have hMax : U64.max = 18446744073709551615 := U64.max_eq; omega)
          have hNbHt : nb.height.val = tip.height + 1 := by
            change tipH1.val = tip.height + 1; rw [hTipH1Val, hTipHt]
          have hNbPrev : nb.prev.map hashToNat = some tip.id := by
            change (some tipId).map hashToNat = some tip.id; simp [hTipIdEq]
          have hValSuf := validate_suffix_append_equiv hn hnMax hq hEra hG hSigG hSF hValid
            hCertSt hStrip hCl hLast hSlotMax hTipLt hNbHt hNbPrev
          have hKMono : mode = .KeyMono →
              MoltPetit.Model.keyFloor n.val c (MoltPetit.Model.producerForSlot n.val nb.slot.val) ≤
                nb.key_index.val := by
            intro hm; subst hm
            change
              MoltPetit.Model.keyFloor n.val c (MoltPetit.Model.producerForSlot n.val at_slot.val) ≤
                k.val
            rw [hkV]; simp only [toModelMode, MoltPetit.Model.ModeSpec.mode1]
            exact Nat.le_max_right _ _
          have hKSched : ∀ era, mode = .Sched era → nb.slot.val / era.val ≤ nb.key_index.val := by
            intro era hm; subst hm
            change at_slot.val / era.val ≤ k.val
            rw [hkV]; simp only [toModelMode, MoltPetit.Model.ModeSpec.mode2]; exact le_rfl
          have hKLock : mode = .Lock → nb.key_index.val = rosterGen (nb.slot.val / n.val) := by
            intro hm; subst hm
            change k.val = rosterGen (at_slot.val / n.val); rw [hkV]; rfl
          have hModeOk := mode_deployed_ok_append_true hn hq hEra hRosterMono hG hSigG hSF
            hValid hModeChk hBlkFilt hCertSt hStrip hLast hTipLt hKMono hKSched hKLock
          have hSufMode :
              suffix_and_mode_ok I n mode crypto cert stO (chain_append tl nb) =
                ok (MoltPetit.Model.validChain n.val (c ++ [toModelBlock nb])) := by
            rw [suffix_and_mode_ok, hCl, bind_tc_ok, hValSuf, bind_tc_ok]
            by_cases hv : MoltPetit.Model.validChain n.val (c ++ [toModelBlock nb]) = true
            · rw [hv, if_pos rfl]; exact hModeOk
            · have hvf : MoltPetit.Model.validChain n.val (c ++ [toModelBlock nb]) = false :=
                Bool.eq_false_iff.mpr hv
              rw [hvf, if_neg (by simp)]
          have hEval :
              proposeBody I n at_slot mode own_ki contents_hash crypto cert suffix stO floorsArg =
              ok (if MoltPetit.Model.validChain n.val (c ++ [toModelBlock nb])
                then some nb else none) := by
            rw [proposeBody]
            simp only [hk, bind_tc_ok, if_neg hStSlotMax, if_neg hStHtNotMax, hTipH,
              if_neg hTipHNotMax, hTipId', hCertTs, hTipSig, hTipH1, hBid, hStrip]
            rw [show clone_block nb = ok nb from hClone, bind_tc_ok, hApp, bind_tc_ok, hSufMode,
              bind_tc_ok]
            split_ifs <;> rfl
          have hToModelNb : toModelBlock nb =
              MoltPetit.Model.nextBlock at_slot.val (hashToNat nb.id) (hashToNat contents_hash)
                nb.key_index.val tip := by
            simp [toModelBlock, MoltPetit.Model.nextBlock, nb, hTipH1Val, hTipHt, hTipIdEq]
          refine ⟨_, hEval, ?_, ?_⟩
          · constructor
            · rintro ⟨b, hb⟩
              split_ifs at hb with hVC
              injection hb with hbEq; subst b
              have hProdOk : MoltPetit.Model.produceBlock? n.val me.val at_slot.val
                  (hashToNat nb.id) (hashToNat contents_hash) nb.key_index.val c =
                  some (toModelBlock nb) := by
                rw [MoltPetit.Model.produceBlock?, if_pos hProdMe, hLast]
                dsimp; rw [← hToModelNb, if_pos hVC]
              obtain ⟨bm, hBm, _, _⟩ :=
                MoltPetit.Model.produceBlock_indep (newId2 := newId)
                  (ch2 := hashToNat contents_hash)
                  (ki2 := (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) hProdOk
              exact ⟨bm, hBm⟩
            · rintro ⟨bm, hBm⟩
              obtain ⟨bm', hBm', _, _⟩ :=
                MoltPetit.Model.produceBlock_indep (newId2 := hashToNat nb.id)
                  (ch2 := hashToNat contents_hash) (ki2 := nb.key_index.val) hBm
              rw [MoltPetit.Model.produceBlock?, if_pos hProdMe, hLast] at hBm'
              dsimp at hBm'; rw [← hToModelNb] at hBm'
              split_ifs at hBm' with hVC
              exact ⟨nb, if_pos hVC⟩
          · intro b hb
            split_ifs at hb with hVC
            injection hb with hbEq; subst b
            refine ⟨rfl, rfl, hkV, ?_, ?_⟩
            · rw [MoltPetit.Model.produceBlock?, if_pos hProdMe, hLast]
              dsimp; rw [← hToModelNb, if_pos hVC]
            · intro stO' ts' tipSig' tipH' tipId' tipH1' h1 h2 h3 h4 h5 h6
              rw [hCertSt] at h1; injection h1 with h1'; subst stO'
              rw [hCertTs] at h2; injection h2 with h2'; subst ts'
              rw [hTipSig] at h3; injection h3 with h3'; subst tipSig'
              rw [hTipH] at h4; injection h4 with h4'; subst tipH'
              have h5' : signed_tip_id_from
                  { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
                  suffix = ok tipId' := h5
              rw [hTipId'] at h5'; injection h5' with h5''; subst tipId'
              have hEq1 : tipH1' = tipH1 := UScalar.eq_of_val_eq (by omega)
              subst hEq1; exact hBid
        cases mode with
        | Plain =>
          dsimp only; dsimp only [proposeBody] at hCommon
          simpa [hCertSt] using hCommon .FNil (fun h => by cases h)
        | KeyMono =>
          dsimp only
          obtain ⟨out, _, _, hCertFl, _⟩ := hAtt
          obtain ⟨optB, hEval, hIff, hPropsOut⟩ := hCommon out (fun _ => hCertFl)
          dsimp only [proposeBody] at hEval
          refine ⟨optB, ?_, hIff, ?_⟩
          · rw [hCertFl, bind_tc_ok]; exact hEval
          · simpa [hCertSt] using hPropsOut
        | Sched era =>
          dsimp only; dsimp only [proposeBody] at hCommon
          simpa [hCertSt] using hCommon .FNil (fun h => by cases h)
        | Lock =>
          dsimp only; dsimp only [proposeBody] at hCommon
          simpa [hCertSt] using hCommon .FNil (fun h => by cases h)

private lemma append_signed_ne_nil (sfx : SignedChain) (b : Block) (sig : Hash)
    (new_sfx : SignedChain) (hApp : append_signed sfx b sig = ok new_sfx) :
    new_sfx ≠ .SNil := by
  cases sfx with
  | SNil =>
    rw [append_signed] at hApp
    injection hApp with h; subst new_sfx; intro hNil; cases hNil
  | SCons _ _ _ =>
    rw [append_signed] at hApp
    obtain ⟨_, _, h⟩ := bind_inv hApp
    injection h with h'; subst new_sfx; intro hNil; cases hNil

private lemma propose_block_deployed_some_inv
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me₀ own_ki₀ : U64}
    {ch₀ : Hash} {b₀ : Block}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hProp : propose_block_deployed I n me₀ at_slot mode own_ki₀ ch₀ crypto cert suffix =
      ok (some b₀)) :
    ∃ (stO : CertStateG U64) (ts tipSig : Hash) (tipS tipH : U64) (tipId : Hash)
      (tipH1 : U64) (tl : Chain) (tip : MoltPetit.Model.Block) (floorsArg : FloorsG U64),
      2 * n.val + 2 ≤ U64.max ∧
      at_slot.val + 1 + n.val ≤ U64.max ∧
      at_slot ≠ 0#u64 ∧
      producer_for_slot n at_slot = ok me₀ ∧
      MoltPetit.Model.producerForSlot n.val at_slot.val = me₀.val ∧
      I.cert_state crypto cert = ok stO ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      signed_tip_sig_from ts suffix = ok tipSig ∧
      signed_tip_slot_from stO.tip_slot suffix = ok tipS ∧
      signed_tip_height_from stO.tip_height suffix = ok tipH ∧
      signed_tip_id_from (tipHashOfState stO) suffix = ok tipId ∧
      strip_sigs suffix = ok tl ∧
      c.getLast? = some tip ∧
      tip.slot = tipS.val ∧
      tip.height = tipH.val ∧
      hashToNat tipId = tip.id ∧
      tipS < at_slot ∧
      ¬ stO.tip_slot > 18446744073709551613#u64 ∧
      stO.tip_height ≠ 18446744073709551615#u64 ∧
      tipH ≠ 18446744073709551615#u64 ∧
      tipH + 1#u64 = ok tipH1 ∧
      tipH1.val = tipH.val + 1 ∧
      (mode = .KeyMono → I.cert_floors_state crypto cert = ok floorsArg) ∧
      choose_key_deployed n at_slot mode own_ki₀ floorsArg suffix = ok (some b₀.key_index) ∧
      I.block_id crypto at_slot tipH1 (some tipId) (some tipSig) ch₀ b₀.key_index = ok b₀.id ∧
      b₀.slot = at_slot ∧
      b₀.height = tipH1 ∧
      b₀.prev = some tipId ∧
      b₀.contents_hash = ch₀ ∧
      suffix_and_mode_ok I n mode crypto cert stO (chain_append tl b₀) = ok true := by
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  have hTipEq := standsFor_tip_eq hn hq hEra hG hSigG hSF
  obtain ⟨stO, ts, tipSig, tipS, tipH, tipId, _, tip, hCertSt, hCertTs, hTipSig, hTipS,
    hTipH, hTipId, _, _, hLast, _, hTipSlot, _, hTipHt, hTipIdEq⟩ := hTipEq
  have ⟨_, _, _, tl, hcc, hStrip, _, _⟩ := hSF
  injection hcc with hc1 hc2; subst hc1 hc2
  rw [propose_block_deployed, if_neg hn0] at hProp
  by_cases hNMax : n > 9223372036854775806#u64
  · rw [if_pos hNMax] at hProp; cases hProp
  rw [if_neg hNMax] at hProp
  have hnMax : 2 * n.val + 2 ≤ U64.max := by
    have hVal : (9223372036854775806#u64 : U64).val = 9223372036854775806 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    scalar_tac
  by_cases hSlot0 : at_slot = 0#u64
  · rw [if_pos hSlot0] at hProp; cases hProp
  rw [if_neg hSlot0] at hProp
  by_cases hSlotMaxEq : at_slot = 18446744073709551615#u64
  · rw [if_pos hSlotMaxEq] at hProp; cases hProp
  rw [if_neg hSlotMaxEq] at hProp
  obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
    (by change 1 ≤ 18446744073709551615; omega)
  have hi0' : i0.val = U64.max - 1 := by
    have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have h2 : (1#u64 : U64).val = 1 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    rw [hi0v, h1, h2, hMax]
  have hSlotLeI0 : at_slot.val ≤ i0.val := by
    have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    have hNe : at_slot.val ≠ 18446744073709551615 :=
      fun h => hSlotMaxEq (UScalar.eq_of_val_eq (by rw [h, h1]))
    have := UScalar.hBounds at_slot
    change at_slot.val < 2 ^ 64 at this; omega
  obtain ⟨i1, hi1, hi1v⟩ := u64_sub_ok (x := i0) (y := at_slot) hSlotLeI0
  rw [hi0, bind_tc_ok, hi1, bind_tc_ok] at hProp
  by_cases hNGt : n > i1
  · rw [if_pos hNGt] at hProp; cases hProp
  rw [if_neg hNGt] at hProp
  have hSlotMax : at_slot.val + 1 + n.val ≤ U64.max := by
    have : i1.val = U64.max - 1 - at_slot.val := by rw [hi1v, hi0']
    scalar_tac
  obtain ⟨i2, hRem2, hRem2V⟩ := u64_rem_tot (x := at_slot) (y := n) (by omega)
  have hProd2 : producer_for_slot n at_slot = ok i2 := by rw [producer_for_slot]; exact hRem2
  rw [hProd2, bind_tc_ok] at hProp
  by_cases hMeNe : (i2 != me₀) = true
  · rw [if_pos hMeNe] at hProp; cases hProp
  rw [if_neg hMeNe] at hProp
  have hMeEq : i2 = me₀ := by by_contra hne; exact hMeNe (bne_iff_ne.mpr hne)
  subst i2
  have hProdMe : MoltPetit.Model.producerForSlot n.val at_slot.val = me₀.val := by
    simp [MoltPetit.Model.producerForSlot, hRem2V]
  rw [hCertSt, bind_tc_ok, hTipS, bind_tc_ok] at hProp
  by_cases hAtLe : at_slot ≤ tipS
  · rw [if_pos hAtLe] at hProp; cases hProp
  rw [if_neg hAtLe] at hProp
  have hTipLt : tipS < at_slot := by scalar_tac
  have hBodyInv : ∀ (floorsArg : FloorsG U64)
      (hFl : mode = .KeyMono → I.cert_floors_state crypto cert = ok floorsArg),
      proposeBody I n at_slot mode own_ki₀ ch₀ crypto cert suffix stO floorsArg =
        ok (some b₀) →
      ∃ tipH1 : U64,
        ¬ stO.tip_slot > 18446744073709551613#u64 ∧
        stO.tip_height ≠ 18446744073709551615#u64 ∧
        tipH ≠ 18446744073709551615#u64 ∧
        tipH + 1#u64 = ok tipH1 ∧
        tipH1.val = tipH.val + 1 ∧
        choose_key_deployed n at_slot mode own_ki₀ floorsArg suffix = ok (some b₀.key_index) ∧
        I.block_id crypto at_slot tipH1 (some tipId) (some tipSig) ch₀ b₀.key_index = ok b₀.id ∧
        b₀.slot = at_slot ∧
        b₀.height = tipH1 ∧
        b₀.prev = some tipId ∧
        b₀.contents_hash = ch₀ ∧
        suffix_and_mode_ok I n mode crypto cert stO (chain_append tl b₀) = ok true := by
    intro floorsArg _ hBody
    rw [proposeBody] at hBody
    obtain ⟨o, ho, hBody⟩ := bind_inv hBody
    cases o with
    | none => cases hBody
    | some k =>
      dsimp at hBody
      by_cases hStS : stO.tip_slot > 18446744073709551613#u64
      · rw [if_pos hStS] at hBody; cases hBody
      rw [if_neg hStS] at hBody
      by_cases hStH : stO.tip_height = 18446744073709551615#u64
      · rw [if_pos hStH] at hBody; cases hBody
      rw [if_neg hStH, hTipH, bind_tc_ok] at hBody
      by_cases hTH : tipH = 18446744073709551615#u64
      · rw [if_pos hTH] at hBody; cases hBody
      rw [if_neg hTH] at hBody
      have hTipId' : signed_tip_id_from
          { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
          suffix = ok tipId := hTipId
      rw [hTipId', bind_tc_ok, hCertTs, bind_tc_ok, hTipSig, bind_tc_ok] at hBody
      obtain ⟨tipH1, hTH1, hBody⟩ := bind_inv hBody
      have hTH1Val : tipH1.val = tipH.val + 1 := by
        have h1 : (1#u64 : U64).val = 1 := rfl
        have hV : (18446744073709551615#u64 : U64).val = U64.max := by rw [U64.max_eq]; rfl
        have hB := UScalar.hBounds tipH
        have hNe : tipH.val ≠ U64.max := fun h => hTH (UScalar.eq_of_val_eq (by rw [h, hV]))
        have hU : U64.max = 18446744073709551615 := U64.max_eq
        change tipH.val < 2 ^ 64 at hB
        obtain ⟨z, hz, hzv⟩ := u64_add_ok (x := tipH) (y := 1#u64) (by rw [h1]; omega)
        rw [hz] at hTH1; injection hTH1 with hze; subst z; rw [hzv, h1]
      obtain ⟨bid, hBid, hBody⟩ := bind_inv hBody
      rw [hStrip, bind_tc_ok] at hBody
      let nb0 : Block :=
        { slot := at_slot, height := tipH1, prev := some tipId, id := bid,
          contents_hash := ch₀, key_index := k }
      rw [show clone_block nb0 = ok nb0 from rfl, bind_tc_ok, append_block_eq tl nb0,
        bind_tc_ok] at hBody
      obtain ⟨b1, hSufOk, hBody⟩ := bind_inv hBody
      by_cases hb1t : b1
      · rw [if_pos hb1t, ok.injEq, Option.some.injEq] at hBody
        subst b₀
        exact ⟨tipH1, hStS, hStH, hTH, hTH1, hTH1Val, ho, hBid, rfl, rfl, rfl, rfl,
          hb1t ▸ hSufOk⟩
      · rw [if_neg hb1t] at hBody; cases hBody
  cases mode with
  | Plain =>
    dsimp only at hProp
    obtain ⟨tipH1, hStS, hStH, hTH, hTH1, hTH1Val, ho, hBid, hs, hh, hp, hc, hSuf⟩ :=
      hBodyInv .FNil (fun h => by cases h) hProp
    exact ⟨stO, ts, tipSig, tipS, tipH, tipId, tipH1, tl, tip, .FNil,
      hnMax, hSlotMax, hSlot0, hProd2, hProdMe, hCertSt, hCertTs, hTipSig, hTipS, hTipH,
      hTipId, hStrip, hLast, hTipSlot, hTipHt, hTipIdEq, hTipLt, hStS, hStH, hTH, hTH1,
      hTH1Val, (fun h => by cases h), ho, hBid, hs, hh, hp, hc, hSuf⟩
  | KeyMono =>
    dsimp only at hProp
    obtain ⟨floors_st, hFlSt, hProp⟩ := bind_inv hProp
    obtain ⟨tipH1, hStS, hStH, hTH, hTH1, hTH1Val, ho, hBid, hs, hh, hp, hc, hSuf⟩ :=
      hBodyInv floors_st (fun _ => hFlSt) hProp
    exact ⟨stO, ts, tipSig, tipS, tipH, tipId, tipH1, tl, tip, floors_st,
      hnMax, hSlotMax, hSlot0, hProd2, hProdMe, hCertSt, hCertTs, hTipSig, hTipS, hTipH,
      hTipId, hStrip, hLast, hTipSlot, hTipHt, hTipIdEq, hTipLt, hStS, hStH, hTH, hTH1,
      hTH1Val, (fun _ => hFlSt), ho, hBid, hs, hh, hp, hc, hSuf⟩
  | Sched era =>
    dsimp only at hProp
    obtain ⟨tipH1, hStS, hStH, hTH, hTH1, hTH1Val, ho, hBid, hs, hh, hp, hc, hSuf⟩ :=
      hBodyInv .FNil (fun h => by cases h) hProp
    exact ⟨stO, ts, tipSig, tipS, tipH, tipId, tipH1, tl, tip, .FNil,
      hnMax, hSlotMax, hSlot0, hProd2, hProdMe, hCertSt, hCertTs, hTipSig, hTipS, hTipH,
      hTipId, hStrip, hLast, hTipSlot, hTipHt, hTipIdEq, hTipLt, hStS, hStH, hTH, hTH1,
      hTH1Val, (fun h => by cases h), ho, hBid, hs, hh, hp, hc, hSuf⟩
  | Lock =>
    dsimp only at hProp
    obtain ⟨tipH1, hStS, hStH, hTH, hTH1, hTH1Val, ho, hBid, hs, hh, hp, hc, hSuf⟩ :=
      hBodyInv .FNil (fun h => by cases h) hProp
    exact ⟨stO, ts, tipSig, tipS, tipH, tipId, tipH1, tl, tip, .FNil,
      hnMax, hSlotMax, hSlot0, hProd2, hProdMe, hCertSt, hCertTs, hTipSig, hTipS, hTipH,
      hTipId, hStrip, hLast, hTipSlot, hTipHt, hTipIdEq, hTipLt, hStS, hStH, hTH, hTH1,
      hTH1Val, (fun h => by cases h), ho, hBid, hs, hh, hp, hc, hSuf⟩

private lemma propose_block_deployed_basic
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me₀ own_ki₀ : U64}
    {ch₀ : Hash} {b₀ : Block}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hProp : propose_block_deployed I n me₀ at_slot mode own_ki₀ ch₀ crypto cert suffix =
      ok (some b₀)) :
    at_slot ≠ 0#u64 ∧
    producer_for_slot n at_slot = ok me₀ ∧
    MoltPetit.Model.producerForSlot n.val at_slot.val = me₀.val ∧
    b₀.slot = at_slot := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hInv⟩ :=
    propose_block_deployed_some_inv hn hq hEra hG hSigG hSF hProp
  exact ⟨hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1,
    hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma standsFor_attach_of_checks
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    {sealed : SignedBlock} {cc' : CertifiedChain}
    (hAttach : attach_sealed_deployed I n mode crypto cert suffix sealed = ok (some cc')) :
    ∃ new_suffix : SignedChain,
      append_signed suffix sealed.block sealed.sig = ok new_suffix ∧
      new_suffix ≠ .SNil ∧
      cc' = .CC cert new_suffix ∧
      SigOn I.CryptoInst crypto n sealed.block sealed.sig ∧
      StandsFor I crypto n q mode G sG cc' (c ++ [toModelBlock sealed.block]) := by
  have ⟨cert', sfx', bs, tl, hcc, hStrip, hWF, hcEq⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sfx'
  have ⟨cert', sfx', stO, ts, outOpt, gOpt, hcc2, hCertVer, hCertSt, hCertTs, hAtt, hSuf⟩ := hWF
  injection hcc2 with hc1 hc2; subst cert' sfx'
  have hAttCore : AttestsCore I crypto n q G sG bs stO ts := by
    cases mode with
    | Plain => exact hAtt.2.2
    | KeyMono => obtain ⟨_, _, _, _, hK⟩ := hAtt; exact ⟨hK.1, foldKOut_to_coreOut hK.2⟩
    | Sched era => exact ⟨hAtt.2.2.1, foldSchedOut_to_coreOut hAtt.2.2.2⟩
    | Lock => obtain ⟨_, _, _, _, hL⟩ := hAtt; exact ⟨hL.1, foldLockOut_to_coreOut hL.2⟩
  obtain ⟨_, hHist, hView⟩ := attestsCore_history hn hq hG hSigG hAttCore
  have hTipEq := standsFor_tip_eq hn hq hEra hG hSigG hSF
  obtain ⟨stO', ts', tipSig, tipS, tipH, tipId, _, tip, hCSt, hCTs, hTipSig, hTipS,
    hTipH, hTipId, _, _, _, _, _, _, _, _⟩ := hTipEq
  rw [hCertSt] at hCSt; injection hCSt with hStEq; subst stO'
  rw [hCertTs] at hCTs; injection hCTs with hTsEq; subst ts'
  obtain ⟨tl0, hStr0, hSigs, hIds, _, _⟩ := hSuf
  rw [hStrip] at hStr0; injection hStr0 with htl; subst tl0
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  rw [attach_sealed_deployed, if_neg hn0] at hAttach
  by_cases hNMax : n > 9223372036854775806#u64
  · rw [if_pos hNMax] at hAttach; cases hAttach
  rw [if_neg hNMax] at hAttach
  by_cases hSlotMaxEq : sealed.block.slot = 18446744073709551615#u64
  · rw [if_pos hSlotMaxEq] at hAttach; cases hAttach
  rw [if_neg hSlotMaxEq] at hAttach
  obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
    (by change 1 ≤ 18446744073709551615; omega)
  have hSlotLeI0 : sealed.block.slot.val ≤ i0.val := by
    have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have h2 : (1#u64 : U64).val = 1 := rfl
    have hNe : sealed.block.slot.val ≠ 18446744073709551615 :=
      fun h => hSlotMaxEq (UScalar.eq_of_val_eq (by rw [h, h1]))
    have := UScalar.hBounds sealed.block.slot
    change sealed.block.slot.val < 2 ^ 64 at this
    rw [hi0v, h1, h2]; omega
  obtain ⟨i1, hi1, _⟩ := u64_sub_ok (x := i0) (y := sealed.block.slot) hSlotLeI0
  rw [hi0, bind_tc_ok, hi1, bind_tc_ok] at hAttach
  by_cases hNGt : n > i1
  · rw [if_pos hNGt] at hAttach; cases hAttach
  rw [if_neg hNGt, hCertSt, bind_tc_ok] at hAttach
  by_cases hStS : stO.tip_slot > 18446744073709551613#u64
  · rw [if_pos hStS] at hAttach; cases hAttach
  rw [if_neg hStS] at hAttach
  by_cases hStH : stO.tip_height = 18446744073709551615#u64
  · rw [if_pos hStH] at hAttach; cases hAttach
  rw [if_neg hStH, hTipS, bind_tc_ok] at hAttach
  by_cases hSlotLeTip : sealed.block.slot ≤ tipS
  · rw [if_pos hSlotLeTip] at hAttach; cases hAttach
  rw [if_neg hSlotLeTip, hTipH, bind_tc_ok] at hAttach
  by_cases hHt0 : sealed.block.height = 0#u64
  · rw [if_pos hHt0] at hAttach; cases hAttach
  rw [if_neg hHt0] at hAttach
  have hHtPos : 1 ≤ sealed.block.height.val := by
    have h0 : (0#u64 : U64).val = 0 := rfl
    have hne : sealed.block.height.val ≠ 0 :=
      fun h => hHt0 (UScalar.eq_of_val_eq (by rw [h, h0]))
    omega
  obtain ⟨i2, hi2, _⟩ := u64_sub_ok (x := sealed.block.height) (y := 1#u64) hHtPos
  rw [hi2, bind_tc_ok] at hAttach
  by_cases hHtNe : (i2 != tipH) = true
  · rw [if_pos hHtNe] at hAttach; cases hAttach
  rw [if_neg hHtNe] at hAttach
  have hTipId' : signed_tip_id_from
      { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
      suffix = ok tipId := hTipId
  rw [hTipId', bind_tc_ok] at hAttach
  cases hPrev : sealed.block.prev with
  | none =>
    simp only [hPrev, bind_tc_ok] at hAttach
    cases hAttach
  | some p =>
    simp only [hPrev] at hAttach
    rw [hash_eq_iff p tipId] at hAttach
    by_cases hPrevEq : hashToNat p = hashToNat tipId
    · have hPeq : p = tipId := hashToNat_inj hPrevEq
      have hDecT : decide (hashToNat p = hashToNat tipId) = true := decide_eq_true hPrevEq
      rw [hDecT] at hAttach
      simp only [bind_tc_ok] at hAttach
      dsimp at hAttach
      rw [hCertTs, bind_tc_ok, hTipSig, bind_tc_ok] at hAttach
      have hBlkEta : { sealed.block with prev := some p } = sealed.block := by
        cases hb0 : sealed.block; simp [hb0] at hPrev; simp [hPrev]
      rw [hBlkEta] at hAttach
      obtain ⟨expectedId, hExpId, hAttach⟩ := bind_inv hAttach
      rw [hash_eq_iff sealed.block.id expectedId, bind_tc_ok] at hAttach
      by_cases hIdEq : hashToNat sealed.block.id = hashToNat expectedId
      · have hIdEq' : sealed.block.id = expectedId := hashToNat_inj hIdEq
        have hIdT : decide (hashToNat sealed.block.id = hashToNat expectedId) = true :=
          decide_eq_true hIdEq
        rw [hIdT, if_pos rfl] at hAttach
        obtain ⟨i3, hi3, hAttach⟩ := bind_inv hAttach
        obtain ⟨pk, hPk, hAttach⟩ := bind_inv hAttach
        obtain ⟨b1, hVer, hAttach⟩ := bind_inv hAttach
        by_cases hb1 : b1
        · rw [if_pos hb1] at hAttach
          have hSigNew : SigOn I.CryptoInst crypto n sealed.block sealed.sig :=
            ⟨i3, pk, hi3, hPk, hb1 ▸ hVer⟩
          rw [hStrip, bind_tc_ok, show clone_block sealed.block = ok sealed.block from rfl,
            bind_tc_ok, append_block_eq tl sealed.block, bind_tc_ok] at hAttach
          obtain ⟨b3, hSufMode, hAttach⟩ := bind_inv hAttach
          by_cases hb3 : b3
          · rw [if_pos hb3] at hAttach
            obtain ⟨new_suffix, hApp, hCcEq⟩ := bind_inv hAttach
            have hCcEq' : CertifiedChain.CC cert new_suffix = cc' :=
              Option.some.inj (Result.ok.inj hCcEq)
            subst cc'
            have hNewNe : new_suffix ≠ .SNil :=
              append_signed_ne_nil suffix sealed.block sealed.sig new_suffix hApp
            have hSufOk : suffix_and_mode_ok I n mode crypto cert stO
                (chain_append tl sealed.block) = ok true := hb3 ▸ hSufMode
            rw [suffix_and_mode_ok] at hSufOk
            obtain ⟨cl, hCl, hSufOk⟩ := bind_inv hSufOk
            obtain ⟨bVal, hValSuf, hSufOk⟩ := bind_inv hSufOk
            by_cases hbVal : bVal
            · rw [if_pos hbVal] at hSufOk
              have hValTrue : validate_suffix n cl (chain_append tl sealed.block) = ok true :=
                hbVal ▸ hValSuf
              have hStrExt : strip_sigs new_suffix = ok (chain_append tl sealed.block) :=
                strip_sigs_append_signed_eq suffix sealed.block sealed.sig tl new_suffix
                  hStrip hApp
              have hSigsExt : sigs_ok I.CryptoInst n crypto new_suffix = ok true :=
                sigs_ok_append_signed suffix sealed.block sealed.sig i3 pk new_suffix hApp
                  hi3 hPk (hb1 ▸ hVer) hSigs
              have hBid : I.block_id crypto sealed.block.slot sealed.block.height
                  (some tipId) (some tipSig) sealed.block.contents_hash sealed.block.key_index =
                  ok sealed.block.id := by
                rw [hPeq, ← hIdEq'] at hExpId; exact hExpId
              have hIdsExt : ids_ok I crypto (some ts) new_suffix = ok true :=
                ids_ok_append_signed suffix sealed.block sealed.sig ts tipSig new_suffix hApp
                  hTipSig (by rw [hPrev, hPeq]; exact hBid) hIds
              have ⟨s1', rest', hChainCons⟩ :
                  ∃ s1' rest', chain_append tl sealed.block = .Cons s1' rest' := by
                cases tl with
                | Nil => exact ⟨sealed.block, .Nil, rfl⟩
                | Cons h t => exact ⟨h, chain_append t sealed.block, rfl⟩
              have hLastSfx : (toModelBlock s1' :: toModelChain rest').getLast? =
                  some (toModelBlock sealed.block) := by
                have : toModelBlock s1' :: toModelChain rest' =
                    toModelChain (chain_append tl sealed.block) := by
                  rw [hChainCons, toModelChain_cons]
                rw [this, toModelChain_chain_append, List.getLast?_concat]
              let cl₀ :=
                modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
              have hClSound := claim_of_state_sound hCl
              have hCv : MoltPetit.Model.claimView cl₀ =
                  MoltPetit.Model.claimView (toModelClaim cl) := by
                rw [hClSound, hView]
              have hVS := validate_suffix_sound_view hLastSfx (hChainCons ▸ hValTrue) hCv
              have hViewS : cl₀.tipHeight = stO.tip_height.val ∧
                  cl₀.tipSlot = stO.tip_slot.val ∧
                  cl₀.tipId = hashGToNat stO.tip_id := by
                dsimp [stateView, MoltPetit.Model.claimView] at hView
                exact ⟨(congrArg (fun v => v.2.2.1) hView).symm,
                  (congrArg (fun v => v.2.1) hView).symm,
                  (congrArg (fun v => v.1) hView).symm⟩
              have hSufLinks :
                  (chain_append tl sealed.block = .Nil ∨
                    ∃ s1 tl' sTip,
                      chain_append tl sealed.block = .Cons s1 tl' ∧
                      (toModelBlock s1 :: toModelChain tl').getLast? = some sTip ∧
                      (toModelBlock s1).height = stO.tip_height.val + 1 ∧
                      stO.tip_slot.val < (toModelBlock s1).slot ∧
                      (toModelBlock s1).prev = some (hashGToNat stO.tip_id) ∧
                      MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl') = true ∧
                      ∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n.val ≤ (u : Int) →
                        u + n.val ≤ sTip.slot + 1 →
                        MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount
                          (cl₀.tail ++ toModelBlock s1 :: toModelChain tl') u n.val) := by
                refine Or.inr ⟨s1', rest', toModelBlock sealed.block, hChainCons, hLastSfx,
                  ?_, ?_, ?_, hVS.2.1, hVS.2.2⟩
                · rw [← hViewS.1]; exact hVS.1.1
                · rw [← hViewS.2.1]; exact hVS.1.2.1
                · rw [← hViewS.2.2]; exact hVS.1.2.2
              have hSufNew :
                  SuffixNonClockOk I crypto n mode G bs stO ts outOpt gOpt new_suffix := by
                refine ⟨chain_append tl sealed.block, hStrExt, hSigsExt, hIdsExt, hSufLinks, ?_⟩
                cases mode with
                | Plain => trivial
                | KeyMono =>
                  obtain ⟨out, rfl, _, hCFl, _⟩ := hAtt
                  rw [mode_deployed_ok, hCFl, bind_tc_ok] at hSufOk
                  obtain ⟨fl, hFlSt, hSufOk⟩ := bind_inv hSufOk
                  obtain ⟨bSh, hSh, hSufOk⟩ := bind_inv hSufOk
                  by_cases hbSh : bSh
                  · rw [if_pos hbSh] at hSufOk
                    have hShTrue : floors_shape_ok n fl = ok true := hbSh ▸ hSh
                    rw [floors_shape_ok] at hShTrue
                    have hShTS :
                        MoltPetit.floorsShapeFrom 0 (n.val : Int) (toTSFloors fl) = true := by
                      simpa using floors_shape_from_corr fl 0#u64 n hShTrue
                    have hHas : ∀ j : Nat, j < n.val → MoltPetit.Model.FloorHas (toTSFloors fl) j :=
                      fun j hj => MoltPetit.Model.floorHas_of_shapeFrom (toTSFloors fl) 0 hShTS j
                        (Int.natCast_nonneg j) (by exact_mod_cast hj)
                    have hDen : ∀ j : Nat, j < n.val →
                        MoltPetit.floorLookup (toTSFloors fl) (j : Int) =
                          ((floorsFun out j : Nat) : Int) := by
                      intro j hj
                      have hLook := floorLookup_floors_of_state out 0#u64 fl hFlSt j
                      have h0 : (0#u64 : U64).val = 0 := rfl
                      rw [h0, Nat.zero_add] at hLook; exact hLook
                    have hTs :=
                      key_mono_from_corr (by omega) (chain_append tl sealed.block) fl hSufOk
                    have hIff := MoltPetit.Model.ts_keyMonoFromTs hn
                      (toModelChain (chain_append tl sealed.block)) (toTSFloors fl)
                      (floorsFun out) hHas hDen
                    exact ⟨out, rfl, hIff.mp hTs⟩
                  · rw [if_neg hbSh] at hSufOk; cases hSufOk
                | Sched era =>
                  have hEraPos := hEra era rfl
                  rw [mode_deployed_ok, sched_pin_ok_iff era hEraPos] at hSufOk
                  injection hSufOk with hPin
                  exact ⟨Or.inr hEraPos, hPin⟩
                | Lock =>
                  obtain ⟨gO, _, rfl, hCGen, _⟩ := hAtt
                  rw [mode_deployed_ok, hCGen, bind_tc_ok, lockstep_from_iff n (by omega)] at hSufOk
                  injection hSufOk with hLock
                  exact ⟨gO, rfl, hLock⟩
              have hWFNew : WellFormedWith I crypto n q mode G sG bs (.CC cert new_suffix) :=
                ⟨cert, new_suffix, stO, ts, outOpt, gOpt, rfl, hCertVer, hCertSt, hCertTs, hAtt,
                  hSufNew⟩
              have hFullNew :
                  c ++ [toModelBlock sealed.block] =
                    fullChain G bs (chain_append tl sealed.block) := by
                rw [hcEq, fullChain, fullChain, toModelChain_chain_append, List.append_assoc]
              exact ⟨new_suffix, hApp, hNewNe, rfl, hSigNew,
                ⟨cert, new_suffix, bs, chain_append tl sealed.block, rfl, hStrExt, hWFNew,
                  hFullNew⟩⟩
            · rw [if_neg hbVal] at hSufOk; cases hSufOk
          · rw [if_neg hb3] at hAttach; cases hAttach
        · rw [if_neg hb1] at hAttach; cases hAttach
      · have hIdF : decide (hashToNat sealed.block.id = hashToNat expectedId) = false :=
          decide_eq_false hIdEq
        rw [hIdF, if_neg (by simp)] at hAttach; cases hAttach
    · have hDecF : decide (hashToNat p = hashToNat tipId) = false := decide_eq_false hPrevEq
      rw [hDecF] at hAttach
      simp only [bind_tc_ok] at hAttach
      dsimp at hAttach
      cases hAttach

/-! ## Attaching sealed blocks and box production (`attach_sealed_deployed`, `produce_with_box`) -/

/-- **`attach_sealed_deployed` on a proposal from the same `cc`**: for any block `b₀`
    proposed from `cc = .CC cert suffix` at `at_slot` (by this run or by another run of the
    same slot from the same `cc`, even with different contents or `own_ki`) together with a
    verifying signature `sig₀`, `attach_sealed_deployed` succeeds and the returned pair stands
    for `c ++ [toModelBlock b₀]`. -/
theorem attach_sealed_deployed_of_proposal
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me₀ own_ki₀ : U64}
    {ch₀ sig₀ : Hash} {b₀ : Block}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `u64` bound on `n` (`n ≤ 2^63 - 2`).
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `STAY`: `u64` bound on `at_slot` (`at_slot + 1 + n ≤ U64.max`).
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `STAY`: `rosterGen` is monotone in mode 3.
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    -- Well-formed pair standing for `c`.
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    -- `c` is structurally valid.
    (hValid : MoltPetit.Model.validChain n.val c = true)
    -- `c` satisfies the mode's chain check.
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    -- every block in `c` satisfies the mode's block filter.
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    -- `N4`: in mode 3 (`.Lock`), the version input of the proposing run is
    -- `rosterGen (at_slot / n)`.
    (hN4 : mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val))
    (hProp : propose_block_deployed I n me₀ at_slot mode own_ki₀ ch₀ crypto cert suffix =
      ok (some b₀))
    (hSig : SigOn I.CryptoInst crypto n b₀ sig₀) :
    ∃ new_suffix : SignedChain,
      append_signed suffix b₀ sig₀ = ok new_suffix ∧
      new_suffix ≠ .SNil ∧
      attach_sealed_deployed I n mode crypto cert suffix { block := b₀, sig := sig₀ } =
        ok (some (.CC cert new_suffix)) ∧
      StandsFor I crypto n q mode G sG (.CC cert new_suffix) (c ++ [toModelBlock b₀]) ∧
      MoltPetit.Model.validChain n.val (c ++ [toModelBlock b₀]) = true ∧
      (toModelMode n.val rosterGen mode).chainCheck (c ++ [toModelBlock b₀]) = true ∧
      (∀ B ∈ c ++ [toModelBlock b₀], (toModelMode n.val rosterGen mode).blockFilter B) ∧
      b₀.slot = at_slot ∧
      b₀.contents_hash = ch₀ ∧
      b₀.key_index.val =
        (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
      MoltPetit.Model.produceBlock? n.val me₀.val at_slot.val (hashToNat b₀.id)
        (hashToNat ch₀) b₀.key_index.val c = some (toModelBlock b₀) := by
  have _ := hValid
  obtain ⟨stO, ts, tipSig, tipS, tipH, tipId, tipH1, tl, tip, floorsArg,
    hnMax', hSlotMax', _, hProdMe, _, hCertSt, hCertTs, hTipSig, hTipS, hTipH, hTipId,
    hStrip, hLast, hTipSlot, hTipHt, hTipIdEq, hTipLt, hStS, hStH, hTH, hTH1, hTH1Val,
    hFl, hk, hBid, hbSlot, hbHt, hbPrev, hbCh, hSufOk⟩ :=
    propose_block_deployed_some_inv hn hq hEra hG hSigG hSF hProp
  obtain ⟨k', hk', hk'V⟩ :=
    choose_key_deployed_eq hn hq hEra hG hSigG hSF hFl (kiOwn := fun _ => own_ki₀.val)
      (fun _ => rfl) hN4
  rw [hk] at hk'
  have hKEq : b₀.key_index = k' := Option.some.inj (Result.ok.inj hk')
  subst k'
  obtain ⟨new_suffix, hApp⟩ := append_signed_total suffix b₀ sig₀
  have hNewNe : new_suffix ≠ .SNil := append_signed_ne_nil suffix b₀ sig₀ new_suffix hApp
  have hn0 : n ≠ 0#u64 := by
    intro h; have h0 : (0#u64 : U64).val = 0 := rfl; rw [h, h0] at hn; omega
  have hNMax9 : ¬ n > 9223372036854775806#u64 := by
    have hVal : (9223372036854775806#u64 : U64).val = 9223372036854775806 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    scalar_tac
  have hSlotNotMax : b₀.slot ≠ 18446744073709551615#u64 := by
    have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    intro h; have h1 : b₀.slot.val = U64.max := by rw [h, hV, hMax]
    have h2 : at_slot.val + 1 + n.val ≤ U64.max := hSlotMax
    rw [hbSlot] at h1; omega
  obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
    (by change 1 ≤ 18446744073709551615; omega)
  have hi0' : i0.val = U64.max - 1 := by
    have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have h2 : (1#u64 : U64).val = 1 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    rw [hi0v, h1, h2, hMax]
  obtain ⟨i1, hi1, hi1v⟩ := u64_sub_ok (x := i0) (y := b₀.slot) (by rw [hbSlot]; omega)
  have hNGt : ¬ n > i1 := by
    have : i1.val = U64.max - 1 - at_slot.val := by rw [hi1v, hi0', hbSlot]
    scalar_tac
  have hNotSlotLe : ¬ b₀.slot ≤ tipS := by rw [hbSlot]; scalar_tac
  have hHtNot0 : b₀.height ≠ 0#u64 := by
    have h0 : (0#u64 : U64).val = 0 := rfl
    intro h; have : b₀.height.val = 0 := by rw [h, h0]
    rw [hbHt, hTH1Val] at this; omega
  obtain ⟨i2, hi2, hi2v⟩ := u64_sub_ok (x := b₀.height) (y := 1#u64) (by
    have h1 : (1#u64 : U64).val = 1 := rfl
    rw [hbHt, hTH1Val, h1]; omega)
  have hI2Eq : i2 = tipH := UScalar.eq_of_val_eq (by
    have h1 : (1#u64 : U64).val = 1 := rfl
    rw [hi2v, h1, hbHt, hTH1Val]; omega)
  have hI2Ne : (i2 != tipH) = false := by
    have : ¬ (i2 != tipH) = true := by intro h; exact (bne_iff_ne.mp h) hI2Eq
    exact Bool.eq_false_iff.mpr this
  obtain ⟨meSig, pkSig, hProdSig, hKeySig, hVerSig⟩ := hSig
  have hBlkEta : { b₀ with prev := some tipId } = b₀ := by
    cases hb : b₀; simp [hb] at hbPrev; simp [hbPrev]
  have hAttEq :
      attach_sealed_deployed I n mode crypto cert suffix { block := b₀, sig := sig₀ } =
        ok (some (.CC cert new_suffix)) := by
    rw [attach_sealed_deployed, if_neg hn0, if_neg hNMax9, if_neg hSlotNotMax]
    rw [hi0, bind_tc_ok, hi1, bind_tc_ok, if_neg hNGt, hCertSt, bind_tc_ok, if_neg hStS,
      if_neg hStH, hTipS, bind_tc_ok, if_neg hNotSlotLe, hTipH, bind_tc_ok, if_neg hHtNot0,
      hi2, bind_tc_ok, if_neg (by simp [hI2Ne])]
    have hTipId' : signed_tip_id_from
        { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d }
        suffix = ok tipId := hTipId
    rw [hTipId', bind_tc_ok]
    simp only [hbPrev, bind_tc_ok, hash_eq_self]
    dsimp
    rw [hCertTs, bind_tc_ok, hTipSig, bind_tc_ok]
    rw [hBlkEta, hbSlot, hbHt, hbCh, hBid, bind_tc_ok, hash_eq_self, bind_tc_ok, if_pos rfl]
    rw [← hbSlot, hProdSig, bind_tc_ok, hKeySig, bind_tc_ok, hVerSig, bind_tc_ok, if_pos rfl]
    rw [hStrip, bind_tc_ok, show clone_block b₀ = ok b₀ from rfl, bind_tc_ok,
      append_block_eq tl b₀, bind_tc_ok, hSufOk, bind_tc_ok, if_pos rfl, hApp, bind_tc_ok]
  obtain ⟨ns', hApp', _, hCcEq, _, hSFNew⟩ :=
    standsFor_attach_of_checks hn hq hEra hG hSigG hSF hAttEq
  injection hCcEq with _ hNsEq; subst ns'
  have hPropsNew := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSFNew
  have hBlkFiltNew : ∀ B ∈ c ++ [toModelBlock b₀],
      (toModelMode n.val rosterGen mode).blockFilter B := by
    intro B hB
    rw [List.mem_append, List.mem_singleton] at hB
    rcases hB with hBC | rfl
    · exact hBlkFilt B hBC
    · cases mode with
      | Plain => trivial
      | KeyMono => trivial
      | Sched era => trivial
      | Lock =>
        change b₀.key_index.val = rosterGen (b₀.slot.val / n.val)
        rw [hk'V, hbSlot]
        rfl
  have hValExt : MoltPetit.Model.validChain n.val (c ++ [toModelBlock b₀]) = true :=
    hPropsNew.2.2.1
  have hProdModel : MoltPetit.Model.produceBlock? n.val me₀.val at_slot.val (hashToNat b₀.id)
      (hashToNat ch₀) b₀.key_index.val c = some (toModelBlock b₀) := by
    have hProdMeM : MoltPetit.Model.producerForSlot n.val at_slot.val = me₀.val := by
      have := producer_for_slot_corr n at_slot (by omega)
      rw [hProdMe] at this; exact this.symm
    have hToModel : toModelBlock b₀ =
        MoltPetit.Model.nextBlock at_slot.val (hashToNat b₀.id) (hashToNat ch₀)
          b₀.key_index.val tip := by
      simp only [toModelBlock, MoltPetit.Model.nextBlock, hbSlot, hbHt, hTH1Val, hTipHt,
        hbPrev, hbCh, Option.map_some, hTipIdEq]
    rw [MoltPetit.Model.produceBlock?, if_pos hProdMeM, hLast]
    dsimp; rw [← hToModel, if_pos hValExt]
  exact ⟨new_suffix, hApp, hNewNe, hAttEq, hSFNew, hValExt, hPropsNew.2.2.2.2.2.1, hBlkFiltNew,
    hbSlot, hbCh, hk'V, hProdModel⟩

/-- Box-slot compatibility for `at_slot` with `cc = .CC cert suffix`: if `store` already
    contains an entry at `at_slot`, that entry's block was proposed at `at_slot` from the
    same `cc` (possibly by another run with other contents) and its signature verifies. -/
def BoxSlotCompatible {C : Type} (I : CryptoD C) (crypto : C) (n at_slot : U64)
    (mode : SelectMode) (rosterGen : Nat → Nat) (cert : Hash) (suffix : SignedChain)
    (store : SealStore) : Prop :=
  ∀ sb : SignedBlock,
    seal_lookup store at_slot = ok (some sb) →
    ∃ me₀ own_ki₀ ch₀,
      (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
      propose_block_deployed I n me₀ at_slot mode own_ki₀ ch₀ crypto cert suffix =
        ok (some sb.block) ∧
      SigOn I.CryptoInst crypto n sb.block sb.sig

/-- **`seal_block` + `attach_sealed_deployed`**: when `propose_block_deployed` yields `b`
    from `cc`, `seal_block` returns `some entry` (either newly sealed for `b`, or an existing
    entry written by another run of `at_slot` from the same `cc`, even with other contents),
    and `attach_sealed_deployed` succeeds on `entry` and returns a pair standing for
    `c ++ [toModelBlock entry.block]`. -/
theorem attach_sealed_deployed_of_seal_block
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore} {sealedRes : SealResult} {entry : SignedBlock}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `u64` bound on `n` (`n ≤ 2^63 - 2`).
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `STAY`: `u64` bound on `at_slot` (`at_slot + 1 + n ≤ U64.max`).
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `STAY`: `rosterGen` is monotone in mode 3.
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    -- Well-formed pair standing for `c`.
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    -- `c` is structurally valid.
    (hValid : MoltPetit.Model.validChain n.val c = true)
    -- `c` satisfies the mode's chain check.
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    -- every block in `c` satisfies the mode's block filter.
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    -- `N4`: in mode 3 (`.Lock`), the version input of a run is `rosterGen (at_slot / n)`.
    (hN4 : mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val))
    {b : Block}
    (hProp : propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
      ok (some b))
    -- Box provenance + `N6`: any existing entry at `at_slot` in `store` came from a proposal on `cc` at
    -- `at_slot` and verifies.
    (hBox : BoxSlotCompatible I crypto n at_slot mode rosterGen cert suffix store)
    (hSeal : seal_block I.CryptoInst n me window_open sk crypto store b = ok sealedRes)
    (hEntry : sealedRes.entry = some entry) :
    ∃ new_suffix : SignedChain,
      append_signed suffix entry.block entry.sig = ok new_suffix ∧
      new_suffix ≠ .SNil ∧
      attach_sealed_deployed I n mode crypto cert suffix entry =
        ok (some (.CC cert new_suffix)) ∧
      StandsFor I crypto n q mode G sG (.CC cert new_suffix) (c ++ [toModelBlock entry.block]) ∧
      MoltPetit.Model.validChain n.val (c ++ [toModelBlock entry.block]) = true ∧
      (toModelMode n.val rosterGen mode).chainCheck (c ++ [toModelBlock entry.block]) = true ∧
      (∀ B ∈ c ++ [toModelBlock entry.block],
        (toModelMode n.val rosterGen mode).blockFilter B) ∧
      seal_lookup sealedRes.store at_slot = ok (some entry) ∧
      entry.block.slot = at_slot ∧
      SigOn I.CryptoInst crypto n entry.block entry.sig ∧
      (seal_lookup store at_slot = ok none → entry.block = b) ∧
      (∀ sb, seal_lookup store at_slot = ok (some sb) →
        entry = sb ∧ sealedRes.store = store) := by
  obtain ⟨_, _, _, hbSlot⟩ := propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp
  obtain ⟨hPres, hOther, hFull, hClosed, hNone, hSome⟩ := seal_block_step_props hSeal
  obtain ⟨o, ho⟩ := seal_lookup_total store at_slot
  cases o with
  | some sb0 =>
    obtain ⟨hEntryEq, hStoreEq⟩ := hFull sb0 (hbSlot.symm ▸ ho)
    rw [hEntryEq] at hEntry; injection hEntry with hSbEq; subst entry
    obtain ⟨me₀, own_ki₀, ch₀, hN4₀, hProp₀, hSig₀⟩ := hBox sb0 ho
    obtain ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hModeNew, hFiltNew,
      hSlotEq, _, _, _⟩ :=
      attach_sealed_deployed_of_proposal hn hnMax hq hSlotMax hEra hRosterMono hG hSigG
        hSF hValid hModeChk hBlkFilt hN4₀ hProp₀ hSig₀
    refine ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hModeNew, hFiltNew,
      hStoreEq ▸ ho, hSlotEq, hSig₀, (fun hNone' => by rw [ho] at hNone'; cases hNone'),
      fun sb hLook => ?_⟩
    rw [ho] at hLook; injection hLook with hOpt
    exact ⟨Option.some.inj hOpt, hStoreEq⟩
  | none =>
    obtain ⟨hSlotEq, hLookRes, hRest⟩ := hSome entry hEntry
    obtain ⟨hBlockEq, hSigEntry, _, _, _, _, _⟩ := hRest (hbSlot.symm ▸ ho)
    have hEntrySlot : entry.block.slot = at_slot := by rw [hBlockEq, hbSlot]
    have hPropE : propose_block_deployed I n me at_slot mode own_ki contents_hash
        crypto cert suffix = ok (some entry.block) := by rw [hBlockEq]; exact hProp
    obtain ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hModeNew, hFiltNew,
      _, _, _, _⟩ :=
      attach_sealed_deployed_of_proposal hn hnMax hq hSlotMax hEra hRosterMono hG hSigG
        hSF hValid hModeChk hBlkFilt hN4 hPropE hSigEntry
    refine ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hModeNew, hFiltNew,
      hEntrySlot ▸ hLookRes, hEntrySlot, hSigEntry, (fun _ => hBlockEq),
      fun sb hLook => by rw [ho] at hLook; cases hLook⟩

/-- **`produce_with_box` outcomes on any store**: exact characterization of each
    `ProduceOutcome` whenever `produce_with_box` returns `ok res`. -/
theorem produce_with_box_outcomes
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore} {cert : Hash} {suffix : SignedChain}
    {c : MoltPetit.Model.Chain} {res : ProduceBoxResult}
    (hn : 1 ≤ n.val)
    (hq : quorum n = ok q)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hProd : produce_with_box I n me at_slot mode own_ki contents_hash
      window_open sk crypto store cert suffix = ok res) :
    (res.outcome = .Rejected ↔
      propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
        ok none) ∧
    (res.outcome = .Rejected → res.store = store) ∧
    (res.outcome = .NotSealed ↔
      ∃ b,
        propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
          ok (some b) ∧
        seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := res.store, entry := none } ∧
        seal_lookup store at_slot = ok none) ∧
    (res.outcome = .NotSealed → res.store = store) ∧
    (res.outcome = .AttachFailed ↔
      ∃ b entry,
        propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
          ok (some b) ∧
        seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := res.store, entry := some entry } ∧
        attach_sealed_deployed I n mode crypto cert suffix entry = ok none) ∧
    (∀ cc', res.outcome = .Done cc' ↔
      ∃ b entry,
        propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
          ok (some b) ∧
        seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := res.store, entry := some entry } ∧
        attach_sealed_deployed I n mode crypto cert suffix entry = ok (some cc')) ∧
    (∀ cc', res.outcome = .Done cc' →
      ∃ b entry new_suffix,
        propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
          ok (some b) ∧
        seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := res.store, entry := some entry } ∧
        append_signed suffix entry.block entry.sig = ok new_suffix ∧
        new_suffix ≠ .SNil ∧
        cc' = .CC cert new_suffix ∧
        attach_sealed_deployed I n mode crypto cert suffix entry = ok (some cc') ∧
        seal_lookup res.store at_slot = ok (some entry) ∧
        entry.block.slot = at_slot ∧
        SigOn I.CryptoInst crypto n entry.block entry.sig ∧
        StandsFor I crypto n q mode G sG cc' (c ++ [toModelBlock entry.block])) := by
  rw [produce_with_box] at hProd
  obtain ⟨o, hProp, hProd⟩ := bind_inv hProd
  cases o with
  | none =>
    simp only [ok.injEq] at hProd
    subst res
    refine ⟨⟨(fun _ => hProp), (fun _ => rfl)⟩,
      (fun _ => rfl),
      ⟨(fun h => by cases h), fun ⟨_, hP, _⟩ => by rw [hProp] at hP; cases hP⟩,
      (fun h => by cases h),
      ⟨(fun h => by cases h), fun ⟨_, _, hP, _⟩ => by rw [hProp] at hP; cases hP⟩,
      fun cc' => ⟨(fun h => by cases h), fun ⟨_, _, hP, _⟩ => by rw [hProp] at hP; cases hP⟩,
      fun cc' h => by cases h⟩
  | some b =>
    obtain ⟨sealed, hSeal, hProd⟩ := bind_inv hProd
    obtain ⟨hPres, hOther, hFull, hClosed, hNone, hSome⟩ := seal_block_step_props hSeal
    obtain ⟨_, _, _, hbSlot⟩ := propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp
    cases hEnt : sealed.entry with
    | none =>
      simp only [hEnt, ok.injEq] at hProd
      subst res
      have hLookNone : seal_lookup store at_slot = ok none := by
        obtain ⟨l, hl⟩ := seal_lookup_total store at_slot
        cases l with
        | none => exact hl
        | some sb =>
          have hEntSb := (hFull sb (hbSlot.symm ▸ hl)).1
          rw [hEnt] at hEntSb; cases hEntSb
      have hSealEq : seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := sealed.store, entry := none } := by
        rcases sealed with ⟨ss, se⟩; dsimp only at hEnt; subst hEnt; exact hSeal
      refine ⟨⟨(fun h => by cases h), fun hP => by rw [hProp] at hP; cases hP⟩,
        (fun h => by cases h),
        ⟨(fun _ => ⟨b, hProp, hSealEq, hLookNone⟩), (fun _ => rfl)⟩,
        (fun _ => hNone hEnt),
        ⟨(fun h => by cases h), fun ⟨b', entry', hP', hS', _⟩ => by
          have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
          rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt; cases hEnt⟩,
        fun cc' => ⟨(fun h => by cases h), fun ⟨b', entry', hP', hS', _⟩ => by
          have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
          rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt; cases hEnt⟩,
        fun cc' h => by cases h⟩
    | some entry =>
      simp only [hEnt] at hProd
      obtain ⟨o1, hAtt, hProd⟩ := bind_inv hProd
      have hSealEq : seal_block I.CryptoInst n me window_open sk crypto store b =
          ok { store := sealed.store, entry := some entry } := by
        rcases sealed with ⟨ss, se⟩; dsimp only at hEnt; subst hEnt; exact hSeal
      cases o1 with
      | none =>
        simp only [ok.injEq] at hProd
        subst res
        refine ⟨⟨(fun h => by cases h), fun hP => by rw [hProp] at hP; cases hP⟩,
          (fun h => by cases h),
          ⟨(fun h => by cases h), fun ⟨b', hP', hS', _⟩ => by
            have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
            rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt; cases hEnt⟩,
          (fun h => by cases h),
          ⟨(fun _ => ⟨b, entry, hProp, hSealEq, hAtt⟩), (fun _ => rfl)⟩,
          fun cc' => ⟨(fun h => by cases h), fun ⟨b', entry', hP', hS', hA'⟩ => by
            have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
            rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt
            injection hEnt with hE'; subst entry'
            rw [hAtt] at hA'; cases hA'⟩,
          fun cc' h => by cases h⟩
      | some cc =>
        simp only [ok.injEq] at hProd
        subst res
        obtain ⟨new_suffix, hApp, hNewNe, hCcEq, hSigEntry, hSFNew⟩ :=
          standsFor_attach_of_checks hn hq hEra hG hSigG hSF hAtt
        obtain ⟨hSlotEq, hLookRes, _⟩ := hSome entry hEnt
        have hEntrySlot : entry.block.slot = at_slot := by rw [hSlotEq, hbSlot]
        have hLookAt : seal_lookup sealed.store at_slot = ok (some entry) := by
          rw [← hEntrySlot]; exact hLookRes
        refine ⟨⟨(fun h => by cases h), fun hP => by rw [hProp] at hP; cases hP⟩,
          (fun h => by cases h),
          ⟨(fun h => by cases h), fun ⟨b', hP', hS', _⟩ => by
            have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
            rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt; cases hEnt⟩,
          (fun h => by cases h),
          ⟨(fun h => by cases h), fun ⟨b', entry', hP', hS', hA'⟩ => by
            have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
            rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt
            injection hEnt with hE'; subst entry'
            rw [hAtt] at hA'; cases hA'⟩,
          fun cc' => ⟨fun h => by
              injection h with hCc; subst cc'
              exact ⟨b, entry, hProp, hSealEq, hAtt⟩,
            fun ⟨b', entry', hP', hS', hA'⟩ => by
              have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
              rw [hSeal] at hS'; injection hS' with hS''; rw [hS''] at hEnt
              injection hEnt with hE'; subst entry'
              have hOpt : cc = cc' := Option.some.inj (Result.ok.inj (hAtt.symm.trans hA'))
              rw [hOpt]⟩,
          fun cc' h => by
            injection h with hCc; subst cc'
            exact ⟨b, entry, new_suffix, hProp, hSealEq, hApp, hNewNe, hCcEq, hAtt, hLookAt,
              hEntrySlot, hSigEntry, hSFNew⟩⟩

private lemma seal_block_box_cases
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore} {mode : SelectMode} {G : Block} {sG cert : Hash}
    {suffix : SignedChain} {c : MoltPetit.Model.Chain} {b : Block}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hProp : propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
      ok (some b))
    (hSealCrypto : ∀ b' k,
      propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
        ok (some b') →
      seal_lookup store at_slot = ok none →
      window_open = true →
      sk = some k →
      ∃ sig pk bv,
        I.CryptoInst.sign crypto k b' = ok sig ∧
        I.CryptoInst.key_for crypto me b'.key_index = ok pk ∧
        I.CryptoInst.verify crypto pk b' sig = ok bv) :
    ∃ sealedRes : SealResult,
      seal_block I.CryptoInst n me window_open sk crypto store b = ok sealedRes ∧
      (∀ sb, seal_lookup store at_slot = ok (some sb) →
        sealedRes = { store := store, entry := some sb }) ∧
      (seal_lookup store at_slot = ok none →
        (window_open = false ∨ sk = none) →
        sealedRes = { store := store, entry := none }) ∧
      (∀ k, seal_lookup store at_slot = ok none → window_open = true → sk = some k →
        ∃ sig pk bv,
          I.CryptoInst.sign crypto k b = ok sig ∧
          I.CryptoInst.key_for crypto me b.key_index = ok pk ∧
          I.CryptoInst.verify crypto pk b sig = ok bv ∧
          (bv = false → sealedRes = { store := store, entry := none }) ∧
          (bv = true → sealedRes =
            { store := SealStore.Entry { block := b, sig := sig } store,
              entry := some { block := b, sig := sig } })) := by
  obtain ⟨hs0_at, hProdMe, hProdMod, hbSlot⟩ :=
    propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp
  obtain ⟨o, ho⟩ := seal_lookup_total store at_slot
  cases o with
  | some sb =>
    refine ⟨{ store := store, entry := some sb }, ?_, fun sb' hs' => ?_,
      (fun hn' _ => by rw [ho] at hn'; cases hn'),
      fun _ hn' _ _ => by rw [ho] at hn'; cases hn'⟩
    · rw [seal_block_of_full I.CryptoInst n me window_open sk crypto (hbSlot.symm ▸ ho)]
    · rw [ho] at hs'; injection hs' with hOpt; rw [Option.some.inj hOpt]
  | none =>
    have hoB : seal_lookup store b.slot = ok none := hbSlot.symm ▸ ho
    by_cases hClosed : window_open = false ∨ sk = none
    · refine ⟨{ store := store, entry := none }, ?_,
        (fun _ hs' => by rw [ho] at hs'; cases hs'),
        (fun _ _ => rfl),
        fun _ _ hw hsk => by
          rcases hClosed with hW | hK <;> [rw [hw] at hW; rw [hsk] at hK] <;> cases ‹_›⟩
      exact seal_block_empty_no_sign I.CryptoInst n me window_open sk crypto hoB
        (Or.inr (Or.inr (Or.inr hClosed)))
    · push Not at hClosed
      have hwT : window_open = true := Bool.eq_true_of_not_eq_false hClosed.1
      cases hSk : sk with
      | none => exact absurd hSk hClosed.2
      | some k =>
        obtain ⟨sig, pk, bv, hSign, hKey, hVer⟩ := hSealCrypto b k hProp ho hwT hSk
        have hSlotPos : 1 ≤ b.slot.val := by
          have h0 : (0#u64 : U64).val = 0 := rfl
          have hne : b.slot.val ≠ 0 :=
            fun h => hs0_at (by rw [← hbSlot]; exact UScalar.eq_of_val_eq (by rw [h, h0]))
          omega
        have hStep := seal_block_empty_sign_step hn hSlotPos
          (by rw [hbSlot]; exact hProdMod) hoB (hbSlot.symm ▸ hProdMe) hSign hKey hVer
        cases bv with
        | false =>
          refine ⟨{ store := store, entry := none }, ?_,
            (fun _ hs' => by rw [ho] at hs'; cases hs'),
            (fun _ hC => hC.elim (fun hW => Bool.noConfusion (hwT.symm.trans hW))
              (fun hK => False.elim (Option.some_ne_none k hK))),
            fun k' _ _ hSk' => ?_⟩
          · rw [hwT]; exact hStep.2 rfl
          · injection hSk' with hKeq; subst k'
            exact ⟨sig, pk, false, hSign, hKey, hVer, (fun _ => rfl), (fun h => by cases h)⟩
        | true =>
          refine ⟨{ store := SealStore.Entry { block := b, sig := sig } store,
                    entry := some { block := b, sig := sig } }, ?_,
            (fun _ hs' => by rw [ho] at hs'; cases hs'),
            (fun _ hC => hC.elim (fun hW => Bool.noConfusion (hwT.symm.trans hW))
              (fun hK => False.elim (Option.some_ne_none k hK))),
            fun k' _ _ hSk' => ?_⟩
          · rw [hwT]; exact (hStep.1 rfl).1
          · injection hSk' with hKeq; subst k'
            exact ⟨sig, pk, true, hSign, hKey, hVer, (fun h => by cases h), (fun _ => rfl)⟩

private lemma produce_with_box_done
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore} {mode : SelectMode} {rosterGen : Nat → Nat}
    {G : Block} {sG cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    {kiOwn : Nat → Nat} {newId : Nat}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hValid : MoltPetit.Model.validChain n.val c = true)
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    (hN4 : mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val))
    (hBox : BoxSlotCompatible I crypto n at_slot mode rosterGen cert suffix store)
    {b : Block}
    (hProp : propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
      ok (some b))
    (hModelSome : ∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
      (hashToNat contents_hash)
      ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm)
    {o : Option SignedBlock} (ho : seal_lookup store at_slot = ok o)
    {sealedRes : SealResult}
    (hSeal : seal_block I.CryptoInst n me window_open sk crypto store b = ok sealedRes)
    (hSealClosed : seal_lookup store at_slot = ok none → (window_open = false ∨ sk = none) →
      sealedRes = { store := store, entry := none })
    (hSealOpen : ∀ k, seal_lookup store at_slot = ok none → window_open = true → sk = some k →
      ∃ sig pk bv,
        I.CryptoInst.sign crypto k b = ok sig ∧
        I.CryptoInst.key_for crypto me b.key_index = ok pk ∧
        I.CryptoInst.verify crypto pk b sig = ok bv ∧
        (bv = false → sealedRes = { store := store, entry := none }) ∧
        (bv = true → sealedRes =
          { store := SealStore.Entry { block := b, sig := sig } store,
            entry := some { block := b, sig := sig } }))
    {entry : SignedBlock} (hEnt : sealedRes.entry = some entry) :
    ∃ res : ProduceBoxResult,
      produce_with_box I n me at_slot mode own_ki contents_hash
        window_open sk crypto store cert suffix = ok res ∧
      res.outcome ≠ .AttachFailed ∧
      (res.outcome = .Rejected ↔
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = none) ∧
      (res.outcome = .Rejected → res.store = store) ∧
      (res.outcome = .NotSealed ↔
        (∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm) ∧
        seal_lookup store at_slot = ok none ∧
        (window_open = false ∨ sk = none ∨
          ∃ b' k sig pk,
            propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
              ok (some b') ∧
            sk = some k ∧
            I.CryptoInst.sign crypto k b' = ok sig ∧
            I.CryptoInst.key_for crypto me b'.key_index = ok pk ∧
            I.CryptoInst.verify crypto pk b' sig = ok false)) ∧
      (res.outcome = .NotSealed → res.store = store) ∧
      (∀ cc', res.outcome = .Done cc' →
        ∃ b' entry' new_suffix,
          propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
            ok (some b') ∧
          append_signed suffix entry'.block entry'.sig = ok new_suffix ∧
          new_suffix ≠ .SNil ∧
          cc' = .CC cert new_suffix ∧
          seal_lookup res.store at_slot = ok (some entry') ∧
          entry'.block.slot = at_slot ∧
          SigOn I.CryptoInst crypto n entry'.block entry'.sig ∧
          StandsFor I crypto n q mode G sG cc' (c ++ [toModelBlock entry'.block]) ∧
          MoltPetit.Model.validChain n.val (c ++ [toModelBlock entry'.block]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck (c ++ [toModelBlock entry'.block]) =
            true ∧
          (∀ B ∈ c ++ [toModelBlock entry'.block],
            (toModelMode n.val rosterGen mode).blockFilter B) ∧
          (seal_lookup store at_slot = ok none → entry'.block = b') ∧
          (∀ sb, seal_lookup store at_slot = ok (some sb) →
            entry' = sb ∧ res.store = store) ∧
          (∃ (own_ki₀ : U64) (ch₀ : Hash),
            (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
            entry'.block.contents_hash = ch₀ ∧
            entry'.block.key_index.val =
              (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
            MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat entry'.block.id)
              (hashToNat ch₀) entry'.block.key_index.val c =
                some (toModelBlock entry'.block))) := by
  obtain ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hModeNew, hFiltNew,
    hLookRes, hEntrySlot, hSigEntry, hEmptyB, hFullEq⟩ :=
    attach_sealed_deployed_of_seal_block hn hnMax hq hSlotMax hEra hRosterMono hG hSigG
      hSF hValid hModeChk hBlkFilt hN4 hProp hBox hSeal hEnt
  have hRun : produce_with_box I n me at_slot mode own_ki contents_hash
      window_open sk crypto store cert suffix =
      ok { store := sealedRes.store, outcome := .Done (.CC cert new_suffix) } := by
    simp only [produce_with_box, hProp, bind_tc_ok, hSeal, hEnt, hAttach]
  refine ⟨{ store := sealedRes.store, outcome := .Done (.CC cert new_suffix) },
    hRun, (fun h => by cases h),
    ⟨(fun h => by cases h), fun hNone => by
      obtain ⟨bm, hBm⟩ := hModelSome; rw [hNone] at hBm; cases hBm⟩,
    (fun h => by cases h),
    ⟨(fun h => by cases h), fun ⟨_, hLookNone, hW⟩ => ?_⟩,
    (fun h => by cases h), fun cc' hDone => ?_⟩
  · rcases hW with hW | hK | ⟨b', k', sig', pk', hP', hSk', hSign', hKey', hVer'⟩
    · cases o with
      | some sb => rw [ho] at hLookNone; cases hLookNone
      | none =>
        have := hSealClosed ho (Or.inl hW); rw [this] at hEnt; cases hEnt
    · cases o with
      | some sb => rw [ho] at hLookNone; cases hLookNone
      | none =>
        have := hSealClosed ho (Or.inr hK); rw [this] at hEnt; cases hEnt
    · cases o with
      | some sb => rw [ho] at hLookNone; cases hLookNone
      | none =>
        have hb' : b = b' := Option.some.inj (Result.ok.inj (hProp.symm.trans hP')); subst b'
        obtain ⟨sig, pk, bv, hSign, hKey, hVer, hFalse, _⟩ :=
          hSealOpen k' hLookNone
            (by
              by_contra hw
              have := hSealClosed ho (Or.inl (Bool.eq_false_iff.mpr hw))
              rw [this] at hEnt; cases hEnt)
            hSk'
        rw [hSign] at hSign'; injection hSign' with hsig; subst sig'
        rw [hKey] at hKey'; injection hKey' with hpk; subst pk'
        rw [hVer] at hVer'; injection hVer' with hbv
        have hNoneRes := hFalse hbv
        rw [hNoneRes] at hEnt; cases hEnt
  · injection hDone with hCc; subst cc'
    have hProv : ∃ (own_ki₀ : U64) (ch₀ : Hash),
        (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
        entry.block.contents_hash = ch₀ ∧
        entry.block.key_index.val =
          (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat entry.block.id)
          (hashToNat ch₀) entry.block.key_index.val c = some (toModelBlock entry.block) := by
      cases o with
      | some sb =>
        obtain ⟨hEqSb, _⟩ := hFullEq sb ho
        obtain ⟨me₀, own_ki₀, ch₀, hN4₀, hProp₀, _⟩ := hBox sb ho
        obtain ⟨_, hProdMe₀, _, _⟩ :=
          propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp₀
        obtain ⟨_, hProdMe, _, _⟩ :=
          propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp
        have hMeEq : me₀ = me := by
          rw [hProdMe] at hProdMe₀; exact (Result.ok.inj hProdMe₀).symm
        obtain ⟨_, _, _, _, _, _, _, _, _, hCh₀', hKi₀', hProdMod₀⟩ :=
          attach_sealed_deployed_of_proposal hn hnMax hq hSlotMax hEra hRosterMono hG hSigG
            hSF hValid hModeChk hBlkFilt hN4₀ hProp₀ (hEqSb ▸ hSigEntry)
        rw [hMeEq, ← hEqSb] at hProdMod₀
        rw [← hEqSb] at hCh₀' hKi₀'
        exact ⟨own_ki₀, ch₀, hN4₀, hCh₀', hKi₀', hProdMod₀⟩
      | none =>
        have hEb : entry.block = b := hEmptyB ho
        obtain ⟨_, _, _, _, _, _, _, _, _, hChB, hKiB, hProdModB⟩ :=
          attach_sealed_deployed_of_proposal hn hnMax hq hSlotMax hEra hRosterMono hG hSigG
            hSF hValid hModeChk hBlkFilt hN4 hProp (hEb ▸ hSigEntry)
        rw [← hEb] at hChB hKiB hProdModB
        exact ⟨own_ki, contents_hash, hN4, hChB, hKiB, hProdModB⟩
    exact ⟨b, entry, new_suffix, hProp, hApp, hNewNe, rfl, hLookRes, hEntrySlot, hSigEntry,
      hSFNew, hValNew, hModeNew, hFiltNew, hEmptyB, hFullEq, hProv⟩

private lemma produce_with_box_not_sealed
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore} {mode : SelectMode} {rosterGen : Nat → Nat}
    {G : Block} {sG cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    {kiOwn : Nat → Nat} {newId : Nat}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    {b : Block}
    (hProp : propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
      ok (some b))
    (hModelSome : ∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
      (hashToNat contents_hash)
      ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm)
    {sealedRes : SealResult}
    (hSeal : seal_block I.CryptoInst n me window_open sk crypto store b = ok sealedRes)
    (hSealOpen : ∀ k, seal_lookup store at_slot = ok none → window_open = true → sk = some k →
      ∃ sig pk bv,
        I.CryptoInst.sign crypto k b = ok sig ∧
        I.CryptoInst.key_for crypto me b.key_index = ok pk ∧
        I.CryptoInst.verify crypto pk b sig = ok bv ∧
        (bv = false → sealedRes = { store := store, entry := none }) ∧
        (bv = true → sealedRes =
          { store := SealStore.Entry { block := b, sig := sig } store,
            entry := some { block := b, sig := sig } }))
    (hEnt : sealedRes.entry = none) :
    ∃ res : ProduceBoxResult,
      produce_with_box I n me at_slot mode own_ki contents_hash
        window_open sk crypto store cert suffix = ok res ∧
      res.outcome ≠ .AttachFailed ∧
      (res.outcome = .Rejected ↔
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = none) ∧
      (res.outcome = .Rejected → res.store = store) ∧
      (res.outcome = .NotSealed ↔
        (∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm) ∧
        seal_lookup store at_slot = ok none ∧
        (window_open = false ∨ sk = none ∨
          ∃ b' k sig pk,
            propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
              ok (some b') ∧
            sk = some k ∧
            I.CryptoInst.sign crypto k b' = ok sig ∧
            I.CryptoInst.key_for crypto me b'.key_index = ok pk ∧
            I.CryptoInst.verify crypto pk b' sig = ok false)) ∧
      (res.outcome = .NotSealed → res.store = store) ∧
      (∀ cc', res.outcome = .Done cc' →
        ∃ b' entry' new_suffix,
          propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
            ok (some b') ∧
          append_signed suffix entry'.block entry'.sig = ok new_suffix ∧
          new_suffix ≠ .SNil ∧
          cc' = .CC cert new_suffix ∧
          seal_lookup res.store at_slot = ok (some entry') ∧
          entry'.block.slot = at_slot ∧
          SigOn I.CryptoInst crypto n entry'.block entry'.sig ∧
          StandsFor I crypto n q mode G sG cc' (c ++ [toModelBlock entry'.block]) ∧
          MoltPetit.Model.validChain n.val (c ++ [toModelBlock entry'.block]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck (c ++ [toModelBlock entry'.block]) =
            true ∧
          (∀ B ∈ c ++ [toModelBlock entry'.block],
            (toModelMode n.val rosterGen mode).blockFilter B) ∧
          (seal_lookup store at_slot = ok none → entry'.block = b') ∧
          (∀ sb, seal_lookup store at_slot = ok (some sb) →
            entry' = sb ∧ res.store = store) ∧
          (∃ (own_ki₀ : U64) (ch₀ : Hash),
            (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
            entry'.block.contents_hash = ch₀ ∧
            entry'.block.key_index.val =
              (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
            MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat entry'.block.id)
              (hashToNat ch₀) entry'.block.key_index.val c =
                some (toModelBlock entry'.block))) := by
  have hRun : produce_with_box I n me at_slot mode own_ki contents_hash
      window_open sk crypto store cert suffix =
      ok { store := sealedRes.store, outcome := .NotSealed } := by
    simp only [produce_with_box, hProp, bind_tc_ok, hSeal, hEnt]
  obtain ⟨_, _, hOutNS, hOutNSS, _⟩ := produce_with_box_outcomes hn hq hEra hG hSigG hSF hRun
  obtain ⟨_, _, _, hLookNone⟩ := hOutNS.mp rfl
  have hStoreEq : sealedRes.store = store := hOutNSS rfl
  have hFailCond : window_open = false ∨ sk = none ∨
      ∃ (b' : Block) (k : Hash) (sig pk : Hash),
        propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
          ok (some b') ∧
        sk = some k ∧
        I.CryptoInst.sign crypto k b' = ok sig ∧
        I.CryptoInst.key_for crypto me b'.key_index = ok pk ∧
        I.CryptoInst.verify crypto pk b' sig = ok false := by
    by_cases hw : window_open = true
    · cases hSk : sk with
      | none => exact Or.inr (Or.inl rfl)
      | some k =>
        obtain ⟨sig, pk, bv, hSign, hKey, hVer, _, hTrue⟩ :=
          hSealOpen k hLookNone hw hSk
        cases bv with
        | false => exact Or.inr (Or.inr ⟨b, k, sig, pk, hProp, rfl, hSign, hKey, hVer⟩)
        | true => have := hTrue rfl; rw [this] at hEnt; cases hEnt
    · exact Or.inl (Bool.eq_false_iff.mpr hw)
  exact ⟨{ store := sealedRes.store, outcome := .NotSealed }, hRun, (fun h => by cases h),
    ⟨(fun h => by cases h), fun hNone => by
      obtain ⟨bm, hBm⟩ := hModelSome; rw [hNone] at hBm; cases hBm⟩,
    (fun h => by cases h),
    ⟨(fun _ => ⟨hModelSome, hLookNone, hFailCond⟩), (fun _ => rfl)⟩,
    (fun _ => hStoreEq), (fun _ h => by cases h)⟩

/-- **`produce_with_box` full specification**: under the proposal hypotheses,
    `BoxSlotCompatible` (from box provenance and `N6`), and crypto totality on `seal_block`
    only when the box slot is empty and the window and key are open, `produce_with_box` succeeds,
    never returns `.AttachFailed`, returns `.Rejected` iff `produceBlock?` returns `none`,
    returns `.NotSealed` iff `produceBlock?` succeeds and the box fails to seal on an empty slot,
    and returns `.Done cc'` standing for `c ++ [toModelBlock entry.block]` otherwise (with
    `entry.block = b` if the slot started empty, or the existing entry if written by another run
    of `at_slot` from `cc`). -/
theorem produce_with_box_spec
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot me own_ki : U64}
    {contents_hash : Hash} {window_open : Bool} {sk : Option Hash}
    {store : SealStore}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `u64` bound on `n` (`n ≤ 2^63 - 2`).
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `STAY`: `u64` bound on `at_slot` (`at_slot + 1 + n ≤ U64.max`).
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `STAY`: `rosterGen` is monotone in mode 3.
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    -- Well-formed pair standing for `c`.
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    -- `c` is structurally valid.
    (hValid : MoltPetit.Model.validChain n.val c = true)
    -- `c` satisfies the mode's chain check.
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    -- every block in `c` satisfies the mode's block filter.
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    {kiOwn : Nat → Nat}
    -- Agreement between `own_ki` and `kiOwn at_slot` in plain and mode 1.
    (hOwnKi : (mode = .Plain ∨ mode = .KeyMono) → own_ki.val = kiOwn at_slot.val)
    -- `N4`: in mode 3 (`.Lock`), the version input of a run is `rosterGen (at_slot / n)`.
    (hN4 : mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val))
    -- `N2`: hashing the new block does not fail when the pre-hashing guards pass.
    (hN2 : ∀ stO ts tipSig tipH tipId tipH1 k,
      I.cert_state crypto cert = ok stO →
      I.cert_tip_sig crypto cert = ok ts →
      signed_tip_sig_from ts suffix = ok tipSig →
      signed_tip_height_from stO.tip_height suffix = ok tipH →
      signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
      tipH1.val = tipH.val + 1 →
      k.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c →
      MoltPetit.Model.producerForSlot n.val at_slot.val = me.val →
      MoltPetit.Model.tipSlotD c < at_slot.val →
      ∃ id : Hash, I.block_id crypto at_slot tipH1 (some tipId) (some tipSig)
        contents_hash k = ok id)
    -- Box provenance + `N6`: any existing entry at `at_slot` in `store` came from a proposal on `cc` at
    -- `at_slot` and verifies.
    (hBox : BoxSlotCompatible I crypto n at_slot mode rosterGen cert suffix store)
    -- Crypto totality for `seal_block` only on the proposed block when `store` is empty at
    -- `at_slot`, `window_open = true`, and `sk = some k`.
    (hSealCrypto : ∀ b k,
      propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
        ok (some b) →
      seal_lookup store at_slot = ok none →
      window_open = true →
      sk = some k →
      ∃ sig pk bv,
        I.CryptoInst.sign crypto k b = ok sig ∧
        I.CryptoInst.key_for crypto me b.key_index = ok pk ∧
        I.CryptoInst.verify crypto pk b sig = ok bv)
    (newId : Nat) :
    ∃ res : ProduceBoxResult,
      produce_with_box I n me at_slot mode own_ki contents_hash
        window_open sk crypto store cert suffix = ok res ∧
      res.outcome ≠ .AttachFailed ∧
      (res.outcome = .Rejected ↔
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = none) ∧
      (res.outcome = .Rejected → res.store = store) ∧
      (res.outcome = .NotSealed ↔
        (∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm) ∧
        seal_lookup store at_slot = ok none ∧
        (window_open = false ∨ sk = none ∨
          ∃ b k sig pk,
            propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
              ok (some b) ∧
            sk = some k ∧
            I.CryptoInst.sign crypto k b = ok sig ∧
            I.CryptoInst.key_for crypto me b.key_index = ok pk ∧
            I.CryptoInst.verify crypto pk b sig = ok false)) ∧
      (res.outcome = .NotSealed → res.store = store) ∧
      (∀ cc', res.outcome = .Done cc' →
        ∃ b entry new_suffix,
          propose_block_deployed I n me at_slot mode own_ki contents_hash crypto cert suffix =
            ok (some b) ∧
          append_signed suffix entry.block entry.sig = ok new_suffix ∧
          new_suffix ≠ .SNil ∧
          cc' = .CC cert new_suffix ∧
          seal_lookup res.store at_slot = ok (some entry) ∧
          entry.block.slot = at_slot ∧
          SigOn I.CryptoInst crypto n entry.block entry.sig ∧
          StandsFor I crypto n q mode G sG cc' (c ++ [toModelBlock entry.block]) ∧
          MoltPetit.Model.validChain n.val (c ++ [toModelBlock entry.block]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck (c ++ [toModelBlock entry.block]) = true ∧
          (∀ B ∈ c ++ [toModelBlock entry.block],
            (toModelMode n.val rosterGen mode).blockFilter B) ∧
          (seal_lookup store at_slot = ok none → entry.block = b) ∧
          (∀ sb, seal_lookup store at_slot = ok (some sb) →
            entry = sb ∧ res.store = store) ∧
          (∃ (own_ki₀ : U64) (ch₀ : Hash),
            (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
            entry.block.contents_hash = ch₀ ∧
            entry.block.key_index.val =
              (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
            MoltPetit.Model.produceBlock? n.val me.val at_slot.val (hashToNat entry.block.id)
              (hashToNat ch₀) entry.block.key_index.val c = some (toModelBlock entry.block))) := by
  obtain ⟨optB, hProp, hIffProp, _⟩ :=
    propose_block_deployed_equiv hn hnMax hq hSlotMax hEra hRosterMono hG hSigG hSF
      hValid hModeChk hBlkFilt hOwnKi hN4 hN2 newId
  cases optB with
  | none =>
    have hRun : produce_with_box I n me at_slot mode own_ki contents_hash
        window_open sk crypto store cert suffix =
        ok { store := store, outcome := .Rejected } := by
      rw [produce_with_box, hProp]; rfl
    refine ⟨{ store := store, outcome := .Rejected }, hRun, (fun h => by cases h), ?_,
      (fun _ => rfl), ?_, (fun _ => rfl), (fun _ h => by cases h)⟩
    · simp only [true_iff]
      by_contra hSome
      have hEx : ∃ bm, MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
          (hashToNat contents_hash)
          ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c = some bm := by
        cases hP : MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId
            (hashToNat contents_hash)
            ((toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) c with
        | none => exact absurd hP hSome
        | some bm => exact ⟨bm, rfl⟩
      obtain ⟨_, hc⟩ := hIffProp.mpr hEx
      cases hc
    · refine ⟨(fun h => by cases h), fun ⟨⟨bm, hBm⟩, _⟩ => ?_⟩
      obtain ⟨_, hc⟩ := hIffProp.mpr ⟨bm, hBm⟩
      cases hc
  | some b =>
    obtain ⟨o, ho⟩ := seal_lookup_total store at_slot
    obtain ⟨sealedRes, hSeal, _, hSealClosed, hSealOpen⟩ :=
      seal_block_box_cases hn hq hEra hG hSigG hSF hProp hSealCrypto
    cases hEnt : sealedRes.entry with
    | none =>
      exact produce_with_box_not_sealed hn hq hEra hG hSigG hSF hProp (hIffProp.mp ⟨b, rfl⟩)
        hSeal hSealOpen hEnt
    | some entry =>
      exact produce_with_box_done hn hnMax hq hSlotMax hEra hRosterMono hG hSigG hSF hValid
        hModeChk hBlkFilt hN4 hBox hProp (hIffProp.mp ⟨b, rfl⟩) ho hSeal hSealClosed hSealOpen
        hEnt

/-- **Honest-slot entry ↔ `produceBlock?` as options**: for a slot `at_slot` with
    `cc = .CC cert suffix` standing for `c` and a `BoxSlotCompatible` final store `store`:
    - if `store` holds `entry` at `at_slot` (SEALED), `entry.block` is the `produceBlock?`
      output for the writing run's `(id, ch₀, own_ki₀)` with the mode's key version, satisfies
      `DSigned` and `blockFilter`, and attaches to `cc` with a non-empty suffix;
    - if `store` is empty at `at_slot` and any run was rejected (REJECTED), `produceBlock?`
      is `none` for every `(newId, ch, ki)`. -/
theorem box_slot_entry_eq_produceBlock
    {C : Type} {I : CryptoD C} {crypto : C} {n q at_slot : U64}
    (hn : 1 ≤ n.val)
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    (hq : quorum n = ok q)
    (hSlotMax : at_slot.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hRosterMono : mode = .Lock → Monotone rosterGen)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hValid : MoltPetit.Model.validChain n.val c = true)
    (hModeChk : (toModelMode n.val rosterGen mode).chainCheck c = true)
    (hBlkFilt : ∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B)
    {store : SealStore}
    (hBox : BoxSlotCompatible I crypto n at_slot mode rosterGen cert suffix store) :
    (∀ entry, seal_lookup store at_slot = ok (some entry) →
      ∃ (me₀ own_ki₀ : U64) (ch₀ : Hash) (new_suffix : SignedChain),
        me₀.val = MoltPetit.Model.producerForSlot n.val at_slot.val ∧
        (mode = .Lock → own_ki₀.val = rosterGen (at_slot.val / n.val)) ∧
        entry.block.slot = at_slot ∧
        entry.block.contents_hash = ch₀ ∧
        entry.block.key_index.val =
          (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki₀.val) at_slot.val c ∧
        MoltPetit.Model.produceBlock? n.val me₀.val at_slot.val (hashToNat entry.block.id)
          (hashToNat ch₀) entry.block.key_index.val c = some (toModelBlock entry.block) ∧
        DSigned I crypto n G (toModelBlock entry.block) ∧
        (toModelMode n.val rosterGen mode).blockFilter (toModelBlock entry.block) ∧
        append_signed suffix entry.block entry.sig = ok new_suffix ∧
        new_suffix ≠ .SNil ∧
        attach_sealed_deployed I n mode crypto cert suffix entry =
          ok (some (.CC cert new_suffix)) ∧
        StandsFor I crypto n q mode G sG (.CC cert new_suffix)
          (c ++ [toModelBlock entry.block])) ∧
    (∀ me own_ki ch kiOwn,
      ((mode = .Plain ∨ mode = .KeyMono) → own_ki.val = kiOwn at_slot.val) →
      (mode = .Lock → own_ki.val = rosterGen (at_slot.val / n.val)) →
      (∀ stO ts tipSig tipH tipId tipH1 k,
        I.cert_state crypto cert = ok stO →
        I.cert_tip_sig crypto cert = ok ts →
        signed_tip_sig_from ts suffix = ok tipSig →
        signed_tip_height_from stO.tip_height suffix = ok tipH →
        signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
        tipH1.val = tipH.val + 1 →
        k.val = (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c →
        MoltPetit.Model.producerForSlot n.val at_slot.val = me.val →
        MoltPetit.Model.tipSlotD c < at_slot.val →
        ∃ id : Hash, I.block_id crypto at_slot tipH1 (some tipId) (some tipSig) ch k = ok id) →
      propose_block_deployed I n me at_slot mode own_ki ch crypto cert suffix = ok none →
      ∀ newId ch' ki',
        MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId ch' ki' c = none) := by
  constructor
  · intro entry hLook
    obtain ⟨me₀, own_ki₀, ch₀, hN4₀, hProp₀, hSig₀⟩ := hBox entry hLook
    obtain ⟨_, _, hProdMod₀, _⟩ := propose_block_deployed_basic hn hq hEra hG hSigG hSF hProp₀
    obtain ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, _, _, hFiltNew, hSlotEq, hChEq, hKiEq,
      hModelEq⟩ :=
      attach_sealed_deployed_of_proposal hn hnMax hq hSlotMax hEra hRosterMono hG hSigG hSF
        hValid hModeChk hBlkFilt hN4₀ hProp₀ hSig₀
    have hPropsNew := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSFNew
    have hDs : DSigned I crypto n G (toModelBlock entry.block) :=
      hPropsNew.2.2.2.2.2.2 (toModelBlock entry.block) (by simp)
    have hBf : (toModelMode n.val rosterGen mode).blockFilter (toModelBlock entry.block) :=
      hFiltNew (toModelBlock entry.block) (by simp)
    exact ⟨me₀, own_ki₀, ch₀, new_suffix, hProdMod₀.symm, hN4₀, hSlotEq, hChEq, hKiEq, hModelEq,
      hDs, hBf, hApp, hNewNe, hAttach, hSFNew⟩
  · intro me own_ki ch kiOwn hOwnKi hN4 hN2 hPropNone newId ch' ki'
    obtain ⟨optB, hPropEq, hIffProp, _⟩ :=
      propose_block_deployed_equiv hn hnMax hq hSlotMax hEra hRosterMono hG hSigG hSF
        hValid hModeChk hBlkFilt hOwnKi hN4 hN2 0
    rw [hPropNone] at hPropEq; injection hPropEq with hOpt; subst optB
    by_contra hNotNone
    cases hP : MoltPetit.Model.produceBlock? n.val me.val at_slot.val newId ch' ki' c with
    | none => exact hNotNone hP
    | some bm =>
      obtain ⟨bm', hBm', _, _⟩ := MoltPetit.Model.produceBlock_indep (newId2 := 0)
        (ch2 := hashToNat ch)
        (ki2 := (toModelMode n.val rosterGen mode).chooseKi kiOwn at_slot.val c) hP
      obtain ⟨_, hc⟩ := hIffProp.mpr ⟨bm', hBm'⟩
      cases hc

/-! ## Mode-3 Wrapper (`suffix_on_roster`, `select_node_wire`, `select_node_wire_list`) -/

/-- Convert a `WireCertifiedChainList` to a `List WireCertifiedChain`. -/
def wireCertListToList : WireCertifiedChainList → List WireCertifiedChain
  | .WCCNil => []
  | .WCCCons cand rest => cand :: wireCertListToList rest

/-- Convert a `List WireCertifiedChain` to a `WireCertifiedChainList`. -/
def toWireCertList : List WireCertifiedChain → WireCertifiedChainList
  | [] => .WCCNil
  | cand :: rest => .WCCCons cand (toWireCertList rest)

/-- `roster : RosterList` agrees with `rosterGen : Nat → Nat` on every grid window `j ≤ now / n`
    (`N2`: `rosterGen (s / n)` fits in `U64` for `s ≤ H`, where `now ≤ H`). -/
def RosterMatches (n now : U64) (roster : RosterList) (rosterGen : Nat → Nat) : Prop :=
  ∀ j : U64, j.val ≤ now.val / n.val →
    ∃ rv : U64, roster_lookup roster j = ok (some rv) ∧ rv.val = rosterGen j.val

/-- Predicate satisfied by a candidate passing `suffix_on_roster` in mode 3 (`CandPassesRoster`):
    non-`WInvalid`, every suffix block has `slot ≤ now`, and `key_index = rosterGen (slot / n)`. -/
def CandPassesRoster (n now : U64) (rosterGen : Nat → Nat) : WireCertifiedChain → Prop
  | .WInvalid => False
  | .WCC _ wsfx =>
      ∀ wb ∈ wireBlocks wsfx,
        wb.slot.val ≤ now.val ∧ wb.key_index.val = rosterGen (wb.slot.val / n.val)

/-- Filter a candidate list in `.Lock` mode to those passing `CandPassesRoster`; identity in
    the other three modes. -/
noncomputable def filterRosterCands (n now : U64) (mode : SelectMode) (rosterGen : Nat → Nat)
    (cands : List WireCertifiedChain) : List WireCertifiedChain :=
  open Classical in
  match mode with
  | .Lock => cands.filter (fun cand => decide (CandPassesRoster n now rosterGen cand))
  | _ => cands

/-- Equivalence of `suffix_on_roster` with `CandPassesRoster` under `1 ≤ n` and `RosterMatches`. -/
theorem suffix_on_roster_iff {n now : U64} {roster : RosterList} {rosterGen : Nat → Nat}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    (hRoster : RosterMatches n now roster rosterGen)
    (wsfx : WireSignedChain) :
    ∃ b : Bool,
      suffix_on_roster n now roster wsfx = ok b ∧
      (b = true ↔
        ∀ wb ∈ wireBlocks wsfx,
          wb.slot.val ≤ now.val ∧ wb.key_index.val = rosterGen (wb.slot.val / n.val)) := by
  have hn0 : n ≠ 0#u64 := fun h => by
    have : n.val = 0 := congrArg UScalar.val h
    omega
  induction wsfx with
  | WNil =>
    refine ⟨true, ?_, by simp [wireBlocks]⟩
    rw [suffix_on_roster]
    simp [hn0]
  | WCons wb sig tl ih =>
    rw [suffix_on_roster]
    simp only [hn0, ite_false]
    by_cases hGt : wb.slot > now
    · refine ⟨false, by simp [hGt], ?_⟩
      constructor
      · intro h; cases h
      · intro hall
        have h1 := hall wb (by simp [wireBlocks])
        have hgt : now.val < wb.slot.val := by scalar_tac
        omega
    · have hLe : wb.slot.val ≤ now.val := by scalar_tac
      obtain ⟨win, hwin, hwinv⟩ := u64_div_tot (x := wb.slot) (y := n) (by omega)
      have hWinLe : win.val ≤ now.val / n.val := by
        rw [hwinv]; exact Nat.div_le_div_right hLe
      obtain ⟨rv, hrv, hrvv⟩ := hRoster win hWinLe
      simp only [hGt, ite_false, hwin, bind_tc_ok, hrv]
      by_cases hKi : wb.key_index = rv
      · obtain ⟨btl, hbtl, hbtl_iff⟩ := ih
        refine ⟨btl, by simp [hKi, hbtl], ?_⟩
        rw [hbtl_iff]
        constructor
        · intro hTrue wb' hMem
          rw [wireBlocks, List.mem_cons] at hMem
          rcases hMem with rfl | hMemTl
          · refine ⟨hLe, ?_⟩
            rw [← hwinv, ← hrvv, hKi]
          · exact hTrue wb' hMemTl
        · intro hall wb' hMemTl
          exact hall wb' (by simp [wireBlocks, hMemTl])
      · refine ⟨false, by simp [hKi], ?_⟩
        constructor
        · intro h; cases h
        · intro hall
          have h1 := (hall wb (by simp [wireBlocks])).2
          exact absurd (UScalar.eq_of_val_eq (by rw [h1, ← hwinv, ← hrvv])) hKi

/-- `select_deployed_wire_list` equals `List.foldlM` of `select_deployed_wire`. -/
theorem select_deployed_wire_list_eq_foldlM
    {C : Type} (I : CryptoD C) (n delta now : U64) (mode : SelectMode) (crypto : C)
    (cur : CertifiedChain) (cands : WireCertifiedChainList) :
    select_deployed_wire_list I n delta now mode crypto cur cands =
      (wireCertListToList cands).foldlM (select_deployed_wire I n delta now mode crypto) cur := by
  induction cands generalizing cur with
  | WCCNil =>
    rw [select_deployed_wire_list]; rfl
  | WCCCons cand rest ih =>
    rw [select_deployed_wire_list, wireCertListToList, List.foldlM_cons]
    cases hStep : select_deployed_wire I n delta now mode crypto cur cand with
    | fail e => rfl
    | div => rfl
    | ok next => exact ih next

/-- **Mode-3 wrapper (single step)**: in modes `.Plain`, `.KeyMono`, and `.Sched era`,
    `select_node_wire` is equal to `select_deployed_wire`; in mode `.Lock`, it equals
    `select_deployed_wire` on pairs passing `suffix_on_roster` (`CandPassesRoster`) and returns
    `ok cur` otherwise. -/
theorem select_node_wire_eq
    {C : Type} (I : CryptoD C) (n delta now : U64) (mode : SelectMode)
    (roster : RosterList) (crypto : C) (cur : CertifiedChain) (cand : WireCertifiedChain) :
    (mode ≠ .Lock →
      select_node_wire I n delta now mode roster crypto cur cand =
        select_deployed_wire I n delta now mode crypto cur cand) ∧
    (mode = .Lock →
      (cand = .WInvalid →
        select_node_wire I n delta now mode roster crypto cur cand = ok cur) ∧
      (∀ cert wsfx, cand = .WCC cert wsfx →
        (suffix_on_roster n now roster wsfx = ok true →
          select_node_wire I n delta now mode roster crypto cur cand =
            select_deployed_wire I n delta now mode crypto cur cand) ∧
        (suffix_on_roster n now roster wsfx = ok false →
          select_node_wire I n delta now mode roster crypto cur cand = ok cur))) := by
  constructor
  · intro hNe
    cases mode with
    | Plain => rw [select_node_wire]
    | KeyMono => rw [select_node_wire]
    | Sched era => rw [select_node_wire]
    | Lock => exact absurd rfl hNe
  · intro hLock
    subst hLock
    refine ⟨fun hInv => by subst hInv; rw [select_node_wire], ?_⟩
    intro cert wsfx hEq
    subst hEq
    constructor
    · intro hTrue
      rw [select_node_wire, hTrue]; simp
    · intro hFalse
      rw [select_node_wire, hFalse]; simp

private lemma wireCertListToList_toWireCertList :
    ∀ l : List WireCertifiedChain, wireCertListToList (toWireCertList l) = l
  | [] => rfl
  | x :: xs => by simp [toWireCertList, wireCertListToList, wireCertListToList_toWireCertList xs]

/-- **Mode-3 wrapper (list)**: in modes `.Plain`, `.KeyMono`, and `.Sched era`,
    `select_node_wire_list` equals `select_deployed_wire_list`; in mode `.Lock` (with `1 ≤ n`
    and `RosterMatches`), it equals `select_deployed_wire_list` (and `foldlM select_deployed_wire`)
    on the received pairs passing `suffix_on_roster`. -/
theorem select_node_wire_list_eq
    {C : Type} (I : CryptoD C) (n delta now : U64) (mode : SelectMode)
    (roster : RosterList) {rosterGen : Nat → Nat}
    (crypto : C) (cur : CertifiedChain) (cands : WireCertifiedChainList) :
    (mode ≠ .Lock →
      select_node_wire_list I n delta now mode roster crypto cur cands =
        select_deployed_wire_list I n delta now mode crypto cur cands) ∧
    (mode = .Lock → 1 ≤ n.val → RosterMatches n now roster rosterGen →
      select_node_wire_list I n delta now mode roster crypto cur cands =
        select_deployed_wire_list I n delta now mode crypto cur
          (toWireCertList (filterRosterCands n now mode rosterGen (wireCertListToList cands))) ∧
      select_node_wire_list I n delta now mode roster crypto cur cands =
        (filterRosterCands n now mode rosterGen (wireCertListToList cands)).foldlM
          (select_deployed_wire I n delta now mode crypto) cur) := by
  constructor
  · intro hNe
    induction cands generalizing cur with
    | WCCNil => rw [select_node_wire_list, select_deployed_wire_list]
    | WCCCons cand rest ih =>
      rw [select_node_wire_list, select_deployed_wire_list]
      rw [(select_node_wire_eq I n delta now mode roster crypto cur cand).1 hNe]
      cases hStep : select_deployed_wire I n delta now mode crypto cur cand with
      | fail e => simp
      | div => simp
      | ok next => simp only [bind_tc_ok]; exact ih next
  · intro hLock hn hRoster
    subst hLock
    have hFold : ∀ (cs : WireCertifiedChainList) (cur0 : CertifiedChain),
        select_node_wire_list I n delta now .Lock roster crypto cur0 cs =
          (filterRosterCands n now .Lock rosterGen (wireCertListToList cs)).foldlM
            (select_deployed_wire I n delta now .Lock crypto) cur0 := by
      intro cs
      induction cs with
      | WCCNil =>
        intro cur0
        rw [select_node_wire_list]
        simp [wireCertListToList, filterRosterCands]; rfl
      | WCCCons cand rest ih =>
        intro cur0
        rw [select_node_wire_list, wireCertListToList]
        cases cand with
        | WInvalid =>
          have hStep := (select_node_wire_eq I n delta now .Lock roster crypto cur0 .WInvalid).2 rfl
            |>.1 rfl
          rw [hStep, bind_tc_ok]
          have hNotPass : ¬ CandPassesRoster n now rosterGen .WInvalid := by
            simp [CandPassesRoster]
          have hFilt :
              filterRosterCands n now .Lock rosterGen (.WInvalid :: wireCertListToList rest) =
              filterRosterCands n now .Lock rosterGen (wireCertListToList rest) := by
            simp [filterRosterCands, hNotPass]
          rw [hFilt]
          exact ih cur0
        | WCC cert wsfx =>
          obtain ⟨b, hb, hb_iff⟩ := suffix_on_roster_iff hn hRoster wsfx
          have hPassIff : CandPassesRoster n now rosterGen (.WCC cert wsfx) ↔ b = true := by
            rw [CandPassesRoster, hb_iff]
          cases b with
          | true =>
            have hStep :=
              ((select_node_wire_eq I n delta now .Lock roster crypto cur0 (.WCC cert wsfx)).2 rfl
                |>.2 cert wsfx rfl).1 hb
            rw [hStep]
            have hPass : CandPassesRoster n now rosterGen (.WCC cert wsfx) := hPassIff.mpr rfl
            have hFilt : filterRosterCands n now .Lock rosterGen
                  (.WCC cert wsfx :: wireCertListToList rest) =
                .WCC cert wsfx ::
                  filterRosterCands n now .Lock rosterGen (wireCertListToList rest) := by
              simp [filterRosterCands, hPass]
            rw [hFilt, List.foldlM_cons]
            cases select_deployed_wire I n delta now .Lock crypto cur0 (.WCC cert wsfx) with
            | fail e => rfl
            | div => rfl
            | ok next => exact ih next
          | false =>
            have hStep :=
              ((select_node_wire_eq I n delta now .Lock roster crypto cur0 (.WCC cert wsfx)).2 rfl
                |>.2 cert wsfx rfl).2 hb
            rw [hStep, bind_tc_ok]
            have hNotPass : ¬ CandPassesRoster n now rosterGen (.WCC cert wsfx) := by
              intro hp; have := hPassIff.mp hp; cases this
            have hFilt : filterRosterCands n now .Lock rosterGen
                  (.WCC cert wsfx :: wireCertListToList rest) =
                filterRosterCands n now .Lock rosterGen (wireCertListToList rest) := by
              simp [filterRosterCands, hNotPass]
            rw [hFilt]
            exact ih cur0
    have hEqFold := hFold cands cur
    refine ⟨?_, hEqFold⟩
    rw [hEqFold, select_deployed_wire_list_eq_foldlM, wireCertListToList_toWireCertList]

/-- **Mode-3 wrapper (fold simulation)**: across all four modes,
    folding `select_node_wire_list` over `cands` starting from `cur` (standing for `c_cur`)
    succeeds and returns a well-formed pair standing for
    `recv.foldl (MoltPetit.Model.sel ...) c_cur`. In mode 3 (`.Lock`), `CryptoTotalOn`, `N0`,
    and `RecvPairsRel` are only required on the pairs passing `suffix_on_roster`. -/
theorem select_node_wire_list_foldlM_equiv
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    -- `STAY`: `1 ≤ n`.
    (hn : 1 ≤ n.val)
    -- `STAY`: `u64` bound on `n` (`2 * n + 2 ≤ U64.max`).
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    -- `STAY`: `quorum n = ok q`.
    (hq : quorum n = ok q)
    -- `STAY`: `u64` bound on `now` (`now + 1 + n ≤ U64.max`).
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {roster : RosterList} {rosterGen : Nat → Nat}
    -- `STAY`: `0 < era` in mode 2.
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    -- `N2`: `roster` agrees with `rosterGen` up to `now / n` (where `now ≤ H`).
    (hRoster : mode = .Lock → RosterMatches n now roster rosterGen)
    -- `N1`: `G` passes the genesis check.
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    -- `N1`: `G`'s signature `sG` verifies.
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cands : WireCertifiedChainList} {bss : List (Option (List (Block × Hash)))}
    {recv : List MoltPetit.Model.Chain}
    -- `STAY`: crypto totality only on the pairs passing `suffix_on_roster` (all pairs in
    -- non-`Lock` modes).
    (hTot : ∀ cand ∈ filterRosterCands n now mode rosterGen (wireCertListToList cands),
      CryptoTotalOn I crypto n mode cand)
    -- `N0`: certificate soundness only on the pairs passing `suffix_on_roster` (all pairs in
    -- non-`Lock` modes).
    (hN0 : ∀ cert wsfx,
      .WCC cert wsfx ∈ filterRosterCands n now mode rosterGen (wireCertListToList cands) →
      I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs)
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B, B ≠ toModelBlock G → B.slot ≤ now.val → DSigned I crypto n G B → Adm B)
    (hRel : RecvPairsRel I crypto n q mode rosterGen G sG
      (filterRosterCands n now mode rosterGen (wireCertListToList cands)) bss recv)
    -- `N7` (discharged by `CertRunSim.mode3_prefix_roster_of_N7` in the general case and
    -- trivially when only genesis verifies).
    (hPrefixRoster : mode = .Lock →
      ∀ p ∈ (filterRosterCands n now mode rosterGen (wireCertListToList cands)).zip bss,
        ∀ cert wsfx sc bs,
          p = (.WCC cert wsfx, some bs) →
          build_deployed_suffix I crypto cert wsfx = ok sc →
          validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
          WireMode3SuffixOk n .Lock rosterGen (.WCC cert wsfx) →
          Mode3PrefixRosterOk n G bs rosterGen)
    {cur : CertifiedChain} {c_cur : MoltPetit.Model.Chain}
    (hCur : StandsFor I crypto n q mode G sG cur c_cur) :
    ∃ res : CertifiedChain,
      select_node_wire_list I n delta now mode roster crypto cur cands = ok res ∧
      StandsFor I crypto n q mode G sG res
        (recv.foldl (MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock G) Adm) c_cur) := by
  cases mode with
  | Lock =>
    obtain ⟨res, hFold, hRes⟩ :=
      select_deployed_wire_foldlM_equiv hn hnMax hq hNow hEra hG hSigG
        hTot hN0 hAdm hRel hPrefixRoster hCur
    refine ⟨res, ?_, hRes⟩
    rw [(select_node_wire_list_eq I n delta now .Lock roster (rosterGen := rosterGen)
      crypto cur cands).2 rfl hn (hRoster rfl) |>.2]
    exact hFold
  | Plain =>
    dsimp [filterRosterCands] at hTot hN0 hRel hPrefixRoster
    obtain ⟨res, hFold, hRes⟩ :=
      select_deployed_wire_foldlM_equiv hn hnMax hq hNow hEra hG hSigG
        hTot hN0 hAdm hRel hPrefixRoster hCur
    refine ⟨res, ?_, hRes⟩
    rw [(select_node_wire_list_eq I n delta now .Plain roster (rosterGen := rosterGen)
      crypto cur cands).1 (by intro h; cases h), select_deployed_wire_list_eq_foldlM]
    exact hFold
  | KeyMono =>
    dsimp [filterRosterCands] at hTot hN0 hRel hPrefixRoster
    obtain ⟨res, hFold, hRes⟩ :=
      select_deployed_wire_foldlM_equiv hn hnMax hq hNow hEra hG hSigG
        hTot hN0 hAdm hRel hPrefixRoster hCur
    refine ⟨res, ?_, hRes⟩
    rw [(select_node_wire_list_eq I n delta now .KeyMono roster (rosterGen := rosterGen)
      crypto cur cands).1 (by intro h; cases h), select_deployed_wire_list_eq_foldlM]
    exact hFold
  | Sched era =>
    dsimp [filterRosterCands] at hTot hN0 hRel hPrefixRoster
    obtain ⟨res, hFold, hRes⟩ :=
      select_deployed_wire_foldlM_equiv hn hnMax hq hNow hEra hG hSigG
        hTot hN0 hAdm hRel hPrefixRoster hCur
    refine ⟨res, ?_, hRes⟩
    rw [(select_node_wire_list_eq I n delta now (.Sched era) roster (rosterGen := rosterGen)
      crypto cur cands).1 (by intro h; cases h), select_deployed_wire_list_eq_foldlM]
    exact hFold

private lemma build_signed_chain_from_wireBlocks_mem {C : Type} (I : CryptoD C) (crypto : C) :
    ∀ (wsfx : WireSignedChain) (pid psig : Hash) (sc : SignedChain) (tl : Chain),
      build_signed_chain_from I crypto pid psig wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ wb ∈ wireBlocks wsfx, ∃ B ∈ toModelChain tl, B.slot = wb.slot.val
  | .WNil, _, _, sc, tl, _, _, wb, hMem => by
    simp [wireBlocks] at hMem
  | .WCons wb0 sig rest, pid, psig, sc, tl, hBuild, hStrip, wb, hMem => by
    rw [build_signed_chain_from] at hBuild
    obtain ⟨id, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨sc', hBuild', hsc⟩ := bind_inv hBuild
    injection hsc with hsc; subst hsc
    rw [strip_sigs] at hStrip
    obtain ⟨tl', hStrip', htl⟩ := bind_inv hStrip
    injection htl with htl; subst htl
    rw [wireBlocks, List.mem_cons] at hMem
    rcases hMem with hEq | hMemRest
    · subst hEq
      exact ⟨toModelBlock
        { slot := wb.slot, height := wb.height, prev := some pid, id := id,
          contents_hash := wb.contents_hash, key_index := wb.key_index },
        by simp [toModelChain_cons], rfl⟩
    · obtain ⟨B, hBTl, hSlot⟩ :=
        build_signed_chain_from_wireBlocks_mem I crypto rest id sig sc' tl' hBuild' hStrip' wb
          hMemRest
      exact ⟨B, by simp [toModelChain_cons, hBTl], hSlot⟩

/-- **Mode-3 wrapper (`InRecvList` dropped by `filterRosterCands`)**: any candidate passing the
    clock-independent `InRecvList` checks in `.Lock` mode that is dropped by `filterRosterCands`
    contains a suffix block with slot `> now`, so the chain it stands for has
    `now.val < tipSlotD c_cand` and `MoltPetit.Model.sel` at `now` is a no-op on it. -/
theorem inRecvList_dropped_by_filterRosterCands_sel_noop
    {C : Type} {I : CryptoD C} {crypto : C} {n q now : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {rosterGen : Nat → Nat}
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cands : List WireCertifiedChain} {cand : WireCertifiedChain}
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {c_cand : MoltPetit.Model.Chain}
    (hMem : cand ∈ cands)
    (hDrop : cand ∉ filterRosterCands n now .Lock rosterGen cands)
    (hIn : InRecvList I crypto n q .Lock rosterGen G sG cand)
    (hCandEq : cand = .WCC cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hSF : StandsFor I crypto n q .Lock G sG (.CC cert sc) c_cand) :
    now.val < MoltPetit.Model.tipSlotD c_cand ∧
    ∀ (delta : U64) (Adm : MoltPetit.Model.Block → Prop) (c_cur : MoltPetit.Model.Chain),
      MoltPetit.Model.sel n.val delta.val now.val
        (toModelMode n.val rosterGen .Lock) (toModelBlock G) Adm c_cur c_cand = c_cur := by
  have hNotPass : ¬ CandPassesRoster n now rosterGen cand := by
    intro hPass
    apply hDrop
    rw [filterRosterCands]
    simp [List.mem_filter, hMem, hPass]
  subst hCandEq
  rw [CandPassesRoster] at hNotPass
  have hSufRos : ∀ wb ∈ wireBlocks wsfx, wb.key_index.val = rosterGen (wb.slot.val / n.val) :=
    hIn.2
  have hExFut : ∃ wb ∈ wireBlocks wsfx, now.val < wb.slot.val := by
    by_contra hNo
    apply hNotPass
    intro wb hwb
    refine ⟨?_, hSufRos wb hwb⟩
    by_contra hGt
    exact hNo ⟨wb, hwb, by omega⟩
  obtain ⟨wb, hwb, hNowLt⟩ := hExFut
  have ⟨cert', sc', bs, tl, hcc, hStrip, _, hEqC⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sc'
  rw [build_deployed_suffix] at hBuild
  obtain ⟨st, _, hBuild⟩ := bind_inv hBuild
  obtain ⟨ts, _, hBuild⟩ := bind_inv hBuild
  obtain ⟨B, hBTl, hBSlot⟩ :=
    build_signed_chain_from_wireBlocks_mem I crypto wsfx (tipHashOfState st) ts sc tl hBuild
      hStrip wb hwb
  have hBMem : B ∈ c_cand := by
    rw [hEqC, fullChain, List.mem_append]
    exact Or.inr hBTl
  have hProps := standsFor_chain_props hn hq rosterGen (fun _ h => by cases h) hG hSigG hSF
  have hValid := hProps.2.2.1
  have hTipEq := standsFor_tip_eq hn hq (fun _ h => by cases h) hG hSigG hSF
  obtain ⟨_, _, _, tipS, _, _, _, tip, _, _, _, _, _, _, _, _, hTipLast, hTipSlotEq, hTipSVal, _⟩ :=
    hTipEq
  have hStrict : MoltPetit.Model.StrictSlots c_cand := (MoltPetit.Model.validChain_sound hValid).2.1
  have hLeTip : B.slot ≤ tip.slot := by
    obtain ⟨idx, hIdx, hGet⟩ := List.mem_iff_getElem.mp hBMem
    have hLastIdx : c_cand.length - 1 < c_cand.length := by
      have := hProps.1; exact Nat.sub_lt (List.length_pos_of_ne_nil this) Nat.one_pos
    have hTipGet : c_cand[c_cand.length - 1]? = some tip := by
      rw [List.getLast?_eq_getElem?] at hTipLast; exact hTipLast
    by_cases hEqIdx : idx = c_cand.length - 1
    · subst hEqIdx
      have hGetOpt : c_cand[c_cand.length - 1]? = some B := by simp [hIdx, hGet]
      rw [hGetOpt] at hTipGet
      injection hTipGet with hBTip; rw [hBTip]
    · have hLtIdx : idx < c_cand.length - 1 := by omega
      have hGetOpt : c_cand[idx]? = some B := by simp [hIdx, hGet]
      exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hGetOpt hTipGet hLtIdx)
  have hNowLtTip : now.val < MoltPetit.Model.tipSlotD c_cand := by
    rw [← hTipSlotEq, ← hTipSVal]; omega
  refine ⟨hNowLtTip, ?_⟩
  intro delta Adm c_cur
  rw [MoltPetit.Model.sel, if_neg]
  intro hCond
  have hLeNow : MoltPetit.Model.tipSlotD c_cand ≤ now.val := hCond.2.2.2.2.1
  omega

end Rust
