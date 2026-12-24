import Rust.Select
import MoltPetit.Model.LivenessSyncRun

/-!
# TimedSyncRun & TimedSafetyRun Corollaries for Verified Rust Chain Selection

Connects `molt_petit.select_chain_list` and `molt_petit.select_signed_chain`
to `MoltPetit.Model.TimedSyncRun` and `MoltPetit.Model.TimedSafetyRun` over
any finite `u64` operational horizon `H : Nat` (`H + 1 + n.val ≤ U64.max`):

- `rust_select_chain_timed_liveness`: transfers `MoltPetit.Model.liveness_global_timed`
  (valid chains, mode `chainCheck`, honest production, and growth `≥ 1 + honestSlotsIn`)
  for all slots `t ≤ H` to nodes executing `molt_petit.select_chain_list`.
- `rust_select_chain_timed_finality`: transfers `MoltPetit.Model.liveness_finality`
  for all slots `t ≤ t' ≤ H` to nodes executing `molt_petit.select_chain_list`.
- `rust_select_chain_timed_safety_finality`: transfers `MoltPetit.Model.timed_safety_finality`
  for all slots `t ≤ t' ≤ H` directly to `TimedSafetyRun` nodes executing
  `molt_petit.select_chain_list` (without bundling `TimedSyncRun` liveness/delivery
  assumptions).
- `rust_select_signed_chain_timed_liveness`: transfers `MoltPetit.Model.liveness_global_timed`
  for all slots `t ≤ H` to nodes executing `molt_petit.select_signed_chain` when `r.Adm`
  agrees with `RustSigned I crypto n` on `u64`-representable blocks (`toModelBlock b`);
  adversarial wire chains with invalid signatures may appear freely on the wire and are
  rejected at runtime (`selectSignedChainFold_filter_sigsOk`), and the only signature
  assumption is that honestly delivered chains within horizon `H` (including genesis)
  carry verifying signatures so they pass `sigsOk`.
-/

open Aeneas Std Result

namespace Rust

/-! ## Bounded-Horizon Full-Chain `TimedSyncRun` Execution (`select_chain_list`) -/

/-- A Rust-executed node schedule matching a `TimedRunCore` over a finite `u64`
    slot horizon `H`: at each slot `s` with `s + 1 ≤ H` and owner `p`,
    `rustPre p (s + 1)` is obtained by running `molt_petit.select_chain_list`
    with clock `s` on `rustPost p s` and `recvPreRust p (s + 1)`, and
    `rustPost p (s + 1)` by running `molt_petit.select_chain_list` with clock
    `s + 1` on `rustPre p (s + 1)` and `recvPostRust p (s + 1)`. -/
structure RustTimedExecution
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val)
    (g : molt_petit.Block) (H : Nat) where
  hG : r.G = toModelBlock g
  recvPreRust : r.Owner → Nat → molt_petit.ChainList
  recvPostRust : r.Owner → Nat → molt_petit.ChainList
  hRecvPre : ∀ p s, s ≤ H → (toChainList (recvPreRust p s)).map toModelChain = r.recvPre p s
  hRecvPost : ∀ p s, s ≤ H → (toChainList (recvPostRust p s)).map toModelChain = r.recvPost p s
  hPreAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList (recvPreRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B)
  hPostAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList (recvPostRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B)
  rustPre : r.Owner → Nat → molt_petit.Chain
  rustPost : r.Owner → Nat → molt_petit.Chain
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    molt_petit.select_chain_list n delta su64 mode g (rustPost p s) (recvPreRust p (s + 1)) =
      ok (rustPre p (s + 1))
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    molt_petit.select_chain_list n delta sp1 mode g (rustPre p (s + 1)) (recvPostRust p (s + 1)) =
      ok (rustPost p (s + 1))

theorem foldl_sel_len_le
    {n delta now : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    {g : molt_petit.Block} {Adm : MoltPetit.Model.Block → Prop}
    (hNow : now.val + 1 ≤ U64.max) :
    ∀ (l : List MoltPetit.Model.Chain) (acc : MoltPetit.Model.Chain),
      acc.length ≤ U64.max →
      (l.foldl
        (MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) Adm)
        acc).length ≤ U64.max
  | [], acc, hacc => hacc
  | x :: xs, acc, hacc => by
    apply foldl_sel_len_le hNow xs
    rw [MoltPetit.Model.sel]
    split_ifs with hsel
    · exact chain_len_le_of_validChain_tip_le hNow hsel.1 hsel.2.2.2.2.1
    · exact hacc

theorem rust_timed_chains_eq
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val}
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustTimedExecution r g H) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p, MoltPetit.Model.TimedRunCore.preChain, exec.hG]; rfl
    · rw [exec.hInitPost p, MoltPetit.Model.TimedRunCore.postChain, exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hsuVal : su64.val = s := rfl
    have hsp1Val : sp1.val = s + 1 := rfl
    obtain ⟨resPre, hresPre, hresPreM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := su64) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPreRust p (s + 1)) (exec.rustPost p s)
      (Or.inr (by rw [hsuVal]; scalar_tac)) (exec.hPreAdm p (s + 1) hs) hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have := exec.hStepPre p s su64 hs rfl
      rw [hresPre] at this
      exact ok.inj this
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.preChain p (s + 1) := by
      rw [hresPreM, exec.hRecvPre p (s + 1) hs, hPostEq, ← exec.hG]
      rfl
    have hPreLen : (toModelChain (exec.rustPre p (s + 1))).length ≤ U64.max := by
      rw [hresPreM]
      exact foldl_sel_len_le (by rw [hsuVal]; scalar_tac)
        ((toChainList (exec.recvPreRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPost p s)) hPostLen
    obtain ⟨resPost, hresPost, hresPostM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := sp1) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPostRust p (s + 1)) (exec.rustPre p (s + 1))
      (Or.inr (by rw [hsp1Val]; scalar_tac)) (exec.hPostAdm p (s + 1) hs) hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have := exec.hStepPost p s sp1 hs rfl
      rw [hresPost] at this
      exact ok.inj this
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.postChain p (s + 1) := by
      rw [hresPostM, exec.hRecvPost p (s + 1) hs, hPreEq, ← exec.hG]
      rfl
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_len_le (by rw [hsp1Val]; scalar_tac)
        ((toChainList (exec.recvPostRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPre p (s + 1))) hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- **TimedSyncRun liveness corollary for Rust `select_chain_list`:**
    Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`), any node
    executing `molt_petit.select_chain_list` in a `TimedSyncRun` satisfies
    `MoltPetit.Model.liveness_global_timed` at every slot `t ≤ H` (valid chains,
    mode `chainCheck`, honest production, and chain growth `≥ 1 + honestSlotsIn`). -/
theorem rust_select_chain_timed_liveness
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (r : MoltPetit.Model.TimedSyncRun n.val (toModelMode n.val rosterGen mode) delta.val)
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustTimedExecution r.toTimedRunCore g H)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val r.bad) :
    ∀ (t : Nat) (ht : t ≤ H),
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode n.val rosterGen mode).chainCheck (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t → r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥ 1 + MoltPetit.Model.honestSlotsIn r.bad 1 t) := by
  intro t ht
  have hLive := MoltPetit.Model.liveness_global_timed r hn hΔ hBudget t
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨_, p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_timed_chains_eq (by omega) hnMax hEra hH exec t ht p
    refine ⟨p, b, hown, hin, hprod, ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_timed_chains_eq (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

/-- **TimedSyncRun liveness-finality corollary for Rust `select_chain_list`:**
    Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`), any block
    at least `n` below a Rust node's chain tip at slot `t ≤ t' ≤ H` stays at
    the same height on that node's chain at slot `t'`. -/
theorem rust_select_chain_timed_finality
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (r : MoltPetit.Model.TimedSyncRun n.val (toModelMode n.val rosterGen mode) delta.val)
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustTimedExecution r.toTimedRunCore g H)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val r.bad)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (toModelChain (exec.rustPost v t)).length) :
    MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t)) k =
      MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t')) k := by
  obtain ⟨_, hPostT, _⟩ := rust_timed_chains_eq (by omega) hnMax hEra hH exec t (by omega) v
  obtain ⟨_, hPostT', _⟩ := rust_timed_chains_eq (by omega) hnMax hEra hH exec t' ht' v
  rw [hPostT, hPostT']
  rw [hPostT] at hDeep
  exact MoltPetit.Model.liveness_finality r hn hΔ hBudget v ht hDeep

/-! ## Bounded-Horizon `TimedSafetyRun` Finality Corollary (`thm_timed_safety_finality`) -/

/-- A Rust-executed node schedule matching a safety-only `TimedSafetyRun` over a
    finite `u64` slot horizon `H` (does not require `TimedSyncRun` liveness,
    delivery, or coverage fields, and applies directly to `r.toSafetyRun` of a
    `TimedSyncRun` as well as to standalone `TimedSafetyRun`s). -/
structure RustSafetyTimedExecution
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (r : MoltPetit.Model.TimedSafetyRun n.val (toModelMode n.val rosterGen mode) delta.val)
    (g : molt_petit.Block) (H : Nat) where
  hG : r.G = toModelBlock g
  recvPreRust : r.Owner → Nat → molt_petit.ChainList
  recvPostRust : r.Owner → Nat → molt_petit.ChainList
  hRecvPre : ∀ p s, s ≤ H → (toChainList (recvPreRust p s)).map toModelChain = r.recvPre p s
  hRecvPost : ∀ p s, s ≤ H → (toChainList (recvPostRust p s)).map toModelChain = r.recvPost p s
  hPreAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList (recvPreRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B)
  hPostAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList (recvPostRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B)
  rustPre : r.Owner → Nat → molt_petit.Chain
  rustPost : r.Owner → Nat → molt_petit.Chain
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    molt_petit.select_chain_list n delta su64 mode g (rustPost p s) (recvPreRust p (s + 1)) =
      ok (rustPre p (s + 1))
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    molt_petit.select_chain_list n delta sp1 mode g (rustPre p (s + 1)) (recvPostRust p (s + 1)) =
      ok (rustPost p (s + 1))

theorem rust_safety_timed_chains_eq
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {r : MoltPetit.Model.TimedSafetyRun n.val (toModelMode n.val rosterGen mode) delta.val}
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustSafetyTimedExecution r g H) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p, MoltPetit.Model.TimedSafetyRun.preChain,
        MoltPetit.Model.safetyPreChain, exec.hG]; rfl
    · rw [exec.hInitPost p, r.hPostZero p]
      change [toModelBlock g] = [MoltPetit.Model.genesisBlock r.gid]
      rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hsuVal : su64.val = s := rfl
    have hsp1Val : sp1.val = s + 1 := rfl
    obtain ⟨resPre, hresPre, hresPreM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := su64) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPreRust p (s + 1)) (exec.rustPost p s)
      (Or.inr (by rw [hsuVal]; scalar_tac)) (exec.hPreAdm p (s + 1) hs) hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have := exec.hStepPre p s su64 hs rfl
      rw [hresPre] at this
      exact ok.inj this
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.preChain p (s + 1) := by
      rw [hresPreM, exec.hRecvPre p (s + 1) hs, hPostEq, ← exec.hG]
      rfl
    have hPreLen : (toModelChain (exec.rustPre p (s + 1))).length ≤ U64.max := by
      rw [hresPreM]
      exact foldl_sel_len_le (by rw [hsuVal]; scalar_tac)
        ((toChainList (exec.recvPreRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPost p s)) hPostLen
    obtain ⟨resPost, hresPost, hresPostM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := sp1) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPostRust p (s + 1)) (exec.rustPre p (s + 1))
      (Or.inr (by rw [hsp1Val]; scalar_tac)) (exec.hPostAdm p (s + 1) hs) hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have := exec.hStepPost p s sp1 hs rfl
      rw [hresPost] at this
      exact ok.inj this
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.postChain p (s + 1) := by
      rw [r.hPostSucc p s, hresPostM, exec.hRecvPost p (s + 1) hs]
      have hPreEq' : toModelChain (exec.rustPre p (s + 1)) =
          (r.recvPre p (s + 1)).foldl
            (MoltPetit.Model.sel n.val delta.val s
              (toModelMode n.val rosterGen mode) (MoltPetit.Model.genesisBlock r.gid) r.Adm)
            (r.postChain p s) := by
        rw [hPreEq]; rfl
      rw [hPreEq']
      change List.foldl
        (MoltPetit.Model.sel n.val delta.val (s + 1)
          (toModelMode n.val rosterGen mode) (toModelBlock g) r.Adm)
        _ (r.recvPost p (s + 1)) = _
      rw [← exec.hG]; rfl
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_len_le (by rw [hsp1Val]; scalar_tac)
        ((toChainList (exec.recvPostRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPre p (s + 1))) hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- **TimedSafetyRun finality corollary for Rust `select_chain_list`:**
    Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`),
    single-node non-reversion for safety-only `TimedSafetyRun`s under
    `ExposureBounded` transfers to nodes executing `molt_petit.select_chain_list`
    for all `t ≤ t' ≤ H`, without requiring `TimedSyncRun` liveness or delivery
    hypotheses. -/
theorem rust_select_chain_timed_safety_finality
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {ℓ φ : Nat}
    (r : MoltPetit.Model.TimedSafetyRun n.val (toModelMode n.val rosterGen mode) delta.val)
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustSafetyTimedExecution r g H)
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ r.exposed)
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (toModelChain (exec.rustPost v t)).length) :
    MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t)) k =
      MoltPetit.Model.blockAt? (toModelChain (exec.rustPost v t')) k := by
  obtain ⟨_, hPostT, _⟩ := rust_safety_timed_chains_eq hn hnMax hEra hH exec t (by omega) v
  obtain ⟨_, hPostT', _⟩ := rust_safety_timed_chains_eq hn hnMax hEra hH exec t' ht' v
  rw [hPostT, hPostT']
  rw [hPostT] at hDeep
  exact MoltPetit.Model.timed_safety_finality r hn hφ hBudget hL' v ht hDeep

/-! ## Bounded-Horizon Signed-Chain `TimedSyncRun` Corollary -/

/-- Batch fold of `molt_petit.select_signed_chain` over a list of signed chains. -/
def selectSignedChainFold {C : Type} (I : molt_petit.Crypto C) (n delta now : U64)
    (mode : molt_petit.SelectMode) (g : molt_petit.Block) (crypto : C)
    (cur : molt_petit.Chain) : List molt_petit.SignedChain → Result molt_petit.Chain
  | [] => ok cur
  | cand :: rest => do
    let next ← molt_petit.select_signed_chain I n delta now mode g crypto cur cand
    selectSignedChainFold I n delta now mode g crypto next rest

/-- Folding `molt_petit.select_signed_chain` over an unfiltered wire list of
    `SignedChain`s produces the exact same result as folding over its
    `sigsOk`-filtered sublist, because `select_signed_chain` returns `ok cur`
    whenever `sigs_ok` returns `ok false`. Adversarial wire chains with bad
    signatures are therefore rejected at runtime without any wire-signature
    assumption. -/
theorem selectSignedChainFold_filter_sigsOk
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
    {n delta now : U64} (hn : 0 < n.val)
    {mode : molt_petit.SelectMode} {g : molt_petit.Block} :
    ∀ (cands : List molt_petit.SignedChain) (cur : molt_petit.Chain),
      selectSignedChainFold I n delta now mode g crypto cur cands =
        selectSignedChainFold I n delta now mode g crypto cur
          (cands.filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc)))
  | [], cur => rfl
  | cand :: rest, cur => by
    have hSigs := sigs_ok_iff I crypto sigOps registry hSig hn cand
    rw [selectSignedChainFold, List.filter_cons]
    cases hok : MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) with
    | true =>
      simp only [ite_true, selectSignedChainFold]
      cases hstep : molt_petit.select_signed_chain I n delta now mode g crypto cur cand with
      | ok next =>
        simp only [bind_tc_ok]
        exact selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig hn
          (delta := delta) (now := now) (mode := mode) (g := g) rest next
      | fail e => simp only [bind_tc_fail]
      | div => simp only [bind_tc_div]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨stripped, hstrip, _⟩ := strip_sigs_eq cand
      have hsel : molt_petit.select_signed_chain I n delta now mode g crypto cur cand = ok cur := by
        rw [molt_petit.select_signed_chain]
        simp [bind_tc_ok, hstrip, hSigs, hok]
      rw [hsel, bind_tc_ok]
      exact selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig hn
        (delta := delta) (now := now) (mode := mode) (g := g) rest cur

theorem selectSignedChainFold_equiv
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
    {g : molt_petit.Block} :
    ∀ (cands : List molt_petit.SignedChain) (cur : molt_petit.Chain),
      (∀ cand ∈ cands, MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true) →
      (∀ cand ∈ cands, ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
        B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B) →
      ((∀ cand ∈ cands, ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand))) ∨
        now.val + 1 + n.val ≤ U64.max) →
      (toModelChain cur).length ≤ U64.max →
      ∃ res : molt_petit.Chain,
        selectSignedChainFold I n delta now mode g crypto cur cands = ok res ∧
        toModelChain res =
          (cands.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
            (MoltPetit.Model.sel n.val delta.val now.val
              (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I crypto n))
            (toModelChain cur)
  | [], cur, _, _, _, _ => ⟨cur, rfl, rfl⟩
  | cand :: rest, cur, hSigs, hFilt, hOv, hCurLen => by
    have hCandSigs := hSigs cand (by simp)
    have hCandFilt := hFilt cand (by simp)
    have hCandOv : ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) ∨
        now.val + 1 + n.val ≤ U64.max :=
      hOv.elim (fun h => Or.inl (h cand (by simp))) Or.inr
    obtain ⟨next, hnext, hnextM⟩ := select_signed_chain_equiv I crypto sigOps registry hSig
      hn hnMax hEra hCandSigs hCandFilt hCurLen hCandOv
    have hNextLen : (toModelChain next).length ≤ U64.max := by
      rw [hnextM, MoltPetit.Model.sel]
      split_ifs with hsel
      · rcases hCandOv with hOv1 | hNow
        · exact hOv1.1
        · exact chain_len_le_of_validChain_tip_le (by omega) hsel.1 hsel.2.2.2.2.1
      · exact hCurLen
    obtain ⟨res, hres, hresM⟩ := selectSignedChainFold_equiv I crypto sigOps registry hSig
      hn hnMax hEra rest next
      (fun c hc => hSigs c (by simp [hc]))
      (fun c hc => hFilt c (by simp [hc]))
      (hOv.elim (fun h => Or.inl (fun c hc => h c (by simp [hc]))) Or.inr)
      hNextLen
    refine ⟨res, ?_, ?_⟩
    · rw [selectSignedChainFold, hnext, bind_tc_ok]
      exact hres
    · rw [hresM, List.map_cons, List.foldl_cons, hnextM]

/-- Every block in `stripSigs (toModelSignedChain sc)` is the model projection
    `toModelBlock b` of some Rust block `b`. -/
theorem mem_stripSigs_toModelSignedChain :
    ∀ (sc : molt_petit.SignedChain) {B : MoltPetit.Model.Block},
      B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc) →
      ∃ b : molt_petit.Block, toModelBlock b = B
  | .SNil, _, hB => by simp [toModelSignedChain, MoltPetit.Model.stripSigs] at hB
  | .SCons b _ tl, B, hB => by
    simp only [toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact ⟨b, rfl⟩
    · exact mem_stripSigs_toModelSignedChain tl hB

/-- Folding `MoltPetit.Model.sel` depends on `Adm` only on blocks occurring in
    the candidate list `l`. -/
theorem foldl_sel_adm_congr
    {n delta now : Nat} {spec : MoltPetit.Model.ModeSpec n} {G : MoltPetit.Model.Block}
    {Adm₁ Adm₂ : MoltPetit.Model.Block → Prop} :
    ∀ (l : List MoltPetit.Model.Chain) (acc : MoltPetit.Model.Chain),
      (∀ c ∈ l, ∀ B ∈ c, Adm₁ B ↔ Adm₂ B) →
      l.foldl (MoltPetit.Model.sel n delta now spec G Adm₁) acc =
        l.foldl (MoltPetit.Model.sel n delta now spec G Adm₂) acc
  | [], acc, _ => rfl
  | c :: cs, acc, h => by
    have hc : ∀ B ∈ c, Adm₁ B ↔ Adm₂ B := h c (by simp)
    have hcond : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c ↔
        MoltPetit.Model.selCond n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.selCond]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        intro B hB
        rcases h4 B hB with rfl | ⟨ha, hf⟩
        · left; rfl
        · right; exact ⟨(hc B hB).mp ha, hf⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        intro B hB
        rcases h4 B hB with rfl | ⟨ha, hf⟩
        · left; rfl
        · right; exact ⟨(hc B hB).mpr ha, hf⟩
    have hstep : MoltPetit.Model.sel n delta now spec G Adm₁ acc c =
        MoltPetit.Model.sel n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.sel]
      by_cases hc1 : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c
      · have hc2 := hcond.mp hc1
        rw [if_pos hc1, if_pos hc2]
      · have hc2 : ¬ MoltPetit.Model.selCond n delta now spec G Adm₂ acc c :=
          fun h' => hc1 (hcond.mpr h')
        rw [if_neg hc1, if_neg hc2]
    simp only [List.foldl_cons, hstep]
    exact foldl_sel_adm_congr cs _ (fun c' hc' => h c' (by simp [hc']))

/-- Signed-chain Rust execution matching a `TimedRunCore` over a finite `u64`
    slot horizon `H`, where `r.Adm` agrees with `RustSigned I crypto n` on all
    `u64`-representable blocks (`toModelBlock b`).
    Raw wire lists `recvPreSigned`/`recvPostSigned` (quantified only up to `H`)
    may freely contain adversarial chains with invalid signatures (they are
    rejected at runtime by `sigs_ok` and dropped by the `sigsOk` filter). The
    model's `r.recvPre`/`r.recvPost` for `s ≤ H` equal the `sigsOk`-filtered,
    stripped image of `recvPreSigned`/`recvPostSigned`, so the only signature
    assumption is that honestly delivered chains within horizon `H` (including
    genesis, which `sigs_ok` checks) carry verifying `sigsOk` signatures to
    survive into `r.recvPre`/`r.recvPost`. For `Lock` mode, `hPreFilter`/`hPostFilter`
    carry `ModeSpec.mode3.blockFilter` (automatically `True` for `Plain`,
    `KeyMono`, `Sched`). -/
structure RustSignedTimedExecution
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val)
    (g : molt_petit.Block) (H : Nat) where
  hG : r.G = toModelBlock g
  hAdmEq : ∀ b : molt_petit.Block, r.Adm (toModelBlock b) ↔ RustSigned I crypto n (toModelBlock b)
  recvPreSigned : r.Owner → Nat → List molt_petit.SignedChain
  recvPostSigned : r.Owner → Nat → List molt_petit.SignedChain
  hRecvPre : ∀ p s, s ≤ H →
    ((recvPreSigned p s).filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))).map
      (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) = r.recvPre p s
  hRecvPost : ∀ p s, s ≤ H →
    ((recvPostSigned p s).filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))).map
      (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) = r.recvPost p s
  hPreFilter : ∀ p s, s ≤ H → ∀ sc ∈ recvPreSigned p s,
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B
  hPostFilter : ∀ p s, s ≤ H → ∀ sc ∈ recvPostSigned p s,
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B
  rustPre : r.Owner → Nat → molt_petit.Chain
  rustPost : r.Owner → Nat → molt_petit.Chain
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    selectSignedChainFold I n delta su64 mode g crypto (rustPost p s) (recvPreSigned p (s + 1)) =
      ok (rustPre p (s + 1))
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    selectSignedChainFold I n delta sp1 mode g crypto (rustPre p (s + 1)) (recvPostSigned p (s + 1)) =
      ok (rustPost p (s + 1))

/-- Any run whose global admissibility predicate equals `RustSigned I crypto n`
    satisfies the scoped admissibility condition `hAdmEq`. -/
theorem hAdmEq_of_eq
    {C : Type} (I : molt_petit.Crypto C) (crypto : C) {n : U64}
    {Adm : MoltPetit.Model.Block → Prop}
    (h : Adm = RustSigned I crypto n) :
    ∀ b : molt_petit.Block, Adm (toModelBlock b) ↔ RustSigned I crypto n (toModelBlock b) :=
  fun _ => h ▸ Iff.rfl

theorem mode_blockFilter_true {n : Nat} {rosterGen : Nat → Nat}
    {mode : molt_petit.SelectMode} (hNoLock : mode ≠ .Lock) (B : MoltPetit.Model.Block) :
    (toModelMode n rosterGen mode).blockFilter B := by
  cases mode with
  | Plain => trivial
  | KeyMono => trivial
  | Sched _ => trivial
  | Lock => exact absurd rfl hNoLock

theorem foldl_sel_signed_len_le
    {n delta now : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    {g : molt_petit.Block} {Adm : MoltPetit.Model.Block → Prop}
    (hNow : now.val + 1 ≤ U64.max) :
    ∀ (l : List molt_petit.SignedChain) (acc : MoltPetit.Model.Chain),
      acc.length ≤ U64.max →
      ((l.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
        (MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) Adm)
        acc).length ≤ U64.max
  | [], acc, hacc => hacc
  | _ :: xs, acc, hacc => by
    apply foldl_sel_signed_len_le hNow xs
    rw [MoltPetit.Model.sel]
    split_ifs with hsel
    · exact chain_len_le_of_validChain_tip_le hNow hsel.1 hsel.2.2.2.2.1
    · exact hacc

theorem rust_signed_timed_chains_eq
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
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val}
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustSignedTimedExecution I crypto sigOps registry r g H) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p, MoltPetit.Model.TimedRunCore.preChain, exec.hG]; rfl
    · rw [exec.hInitPost p, MoltPetit.Model.TimedRunCore.postChain, exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hsuVal : su64.val = s := rfl
    have hsp1Val : sp1.val = s + 1 := rfl
    let preFilt := (exec.recvPreSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPreFiltSigs : ∀ cand ∈ preFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPreFiltBlock : ∀ cand ∈ preFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      exact exec.hPreFilter p (s + 1) hs cand hm.1 hm.2
    obtain ⟨resPre, hresPre, hresPreM⟩ := selectSignedChainFold_equiv I crypto sigOps registry hSig
      hn hnMax hEra preFilt (exec.rustPost p s)
      hPreFiltSigs hPreFiltBlock (Or.inr (by rw [hsuVal]; scalar_tac)) hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have hstep := exec.hStepPre p s su64 hs rfl
      rw [selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig (by omega)] at hstep
      rw [hresPre] at hstep
      exact ok.inj hstep
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.preChain p (s + 1) := by
      rw [hresPreM, hPostEq, MoltPetit.Model.TimedRunCore.preChain, exec.hG]
      rw [← exec.hRecvPre p (s + 1) hs]
      apply foldl_sel_adm_congr
      intro c hc B hB
      simp only [List.mem_map] at hc
      obtain ⟨sc, _, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := mem_stripSigs_toModelSignedChain sc hB
      exact (exec.hAdmEq b).symm
    have hPreLen : (toModelChain (exec.rustPre p (s + 1))).length ≤ U64.max := by
      rw [hresPreM]
      exact foldl_sel_signed_len_le (by rw [hsuVal]; scalar_tac) preFilt
        (toModelChain (exec.rustPost p s)) hPostLen
    let postFilt := (exec.recvPostSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPostFiltSigs : ∀ cand ∈ postFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPostFiltBlock : ∀ cand ∈ postFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      exact exec.hPostFilter p (s + 1) hs cand hm.1 hm.2
    obtain ⟨resPost, hresPost, hresPostM⟩ := selectSignedChainFold_equiv I crypto sigOps registry hSig
      hn hnMax hEra postFilt (exec.rustPre p (s + 1))
      hPostFiltSigs hPostFiltBlock (Or.inr (by rw [hsp1Val]; scalar_tac)) hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have hstep := exec.hStepPost p s sp1 hs rfl
      rw [selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig (by omega)] at hstep
      rw [hresPost] at hstep
      exact ok.inj hstep
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.postChain p (s + 1) := by
      rw [hresPostM, hsp1Val, hPreEq, MoltPetit.Model.TimedRunCore.postChain,
        MoltPetit.Model.TimedRunCore.preChain, exec.hG]
      rw [← exec.hRecvPost p (s + 1) hs]
      apply foldl_sel_adm_congr
      intro c hc B hB
      simp only [List.mem_map] at hc
      obtain ⟨sc, _, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := mem_stripSigs_toModelSignedChain sc hB
      exact (exec.hAdmEq b).symm
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_signed_len_le (by rw [hsp1Val]; scalar_tac) postFilt
        (toModelChain (exec.rustPre p (s + 1))) hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- **TimedSyncRun liveness corollary for Rust `select_signed_chain`:**
    Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`), when `r.Adm`
    agrees with `RustSigned I crypto n` on `u64`-representable blocks
    (`exec.hAdmEq`), `MoltPetit.Model.liveness_global_timed` transfers to nodes
    executing `molt_petit.select_signed_chain` at every slot `t ≤ H`.
    Adversarial wire chains with invalid signatures may appear freely in
    `recvPreSigned`/`recvPostSigned` (rejected at runtime by `sigs_ok`). The
    only signature assumption is what honest delivery within horizon `H`
    requires: honestly produced chains (including genesis, which `sigs_ok` checks)
    carry verifying signatures so they survive `sigsOk`-filtering into
    `r.recvPre`/`r.recvPost`; for `Lock` mode, `exec.hPreFilter`/`hPostFilter`
    additionally carry `ModeSpec.mode3.blockFilter` (automatically `True` for
    `Plain`, `KeyMono`, and `Sched`). -/
theorem rust_select_signed_chain_timed_liveness
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s))
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (r : MoltPetit.Model.TimedSyncRun n.val (toModelMode n.val rosterGen mode) delta.val)
    {g : molt_petit.Block} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustSignedTimedExecution I crypto sigOps registry r.toTimedRunCore g H)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val r.bad) :
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck
            (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode n.val rosterGen mode).chainCheck (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t →
            r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥
            1 + MoltPetit.Model.honestSlotsIn r.bad 1 t) := by
  intro t ht
  have hLive := MoltPetit.Model.liveness_global_timed r hn hΔ hBudget t
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨_, p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_signed_timed_chains_eq I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht p
    refine ⟨p, b, hown, hin, hprod, ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_signed_timed_chains_eq I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

/-! ## Concrete Non-Vacuity Witness (`H = 1`, `n = 4`, `delta = 0`, `.Plain`) -/

private def witHash0 : molt_petit.Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
private def witHash1 : molt_petit.Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩

private def witG : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := witHash0,
    contents_hash := witHash0, key_index := 0#u64 }

private def witB1 : molt_petit.Block :=
  { slot := 1#u64, height := 1#u64, prev := some witHash0, id := witHash1,
    contents_hash := witHash0, key_index := 0#u64 }

private def witScBad : molt_petit.SignedChain :=
  .SCons witG witHash0 .SNil

private def witScHon1 : molt_petit.SignedChain :=
  .SCons witG witHash1 (.SCons witB1 witHash1 .SNil)

private def witCrypto : molt_petit.Crypto Unit where
  verify := fun _ _ _ s => ok (decide (s.a = 1#u64))
  key_for := fun _ _ _ => ok witHash0
  sign := fun _ _ _ => ok witHash1
  cert_verify := fun _ _ => ok false
  cert_claim := fun _ _ => fail .panic

private def witSigOps : MoltPetit.Model.SigOps molt_petit.Hash Unit Unit where
  sign := fun _ _ => witHash1
  verify := fun _ _ s => decide (s.a = 1#u64)

private def witRegistry : MoltPetit.Model.KeyRegistry Unit := fun _ _ => ()

private lemma wit_hSig :
    ∀ (n' : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n'.val →
      ∃ i key, molt_petit.producer_for_slot n' b.slot = ok i ∧
        witCrypto.key_for () i b.key_index = ok key ∧
        witCrypto.verify () key b s =
          ok (witSigOps.verify
            (witRegistry (MoltPetit.Model.producerForSlot n'.val b.slot.val) b.key_index.val)
            (toModelBlock b) s) := by
  intro n' b s hn'
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := n') hn'
  refine ⟨i, witHash0, ?_, rfl, rfl⟩
  simpa [molt_petit.producer_for_slot] using hi

private def canonBlock (k : Nat) : MoltPetit.Model.Block :=
  { slot := k, height := k, prev := if k = 0 then none else some (k - 1),
    id := k, contentsHash := 0, keyIndex := 0 }

private def canonChain : Nat → MoltPetit.Model.Chain
  | 0 => [canonBlock 0]
  | k + 1 => canonChain k ++ [canonBlock (k + 1)]

private lemma canonChain_ne_nil (k : Nat) : canonChain k ≠ [] := by
  cases k <;> simp [canonChain]

private lemma canonChain_getLast? (k : Nat) :
    (canonChain k).getLast? = some (canonBlock k) := by
  cases k with
  | zero => rfl
  | succ k => simp [canonChain, List.getLast?_append_of_ne_nil]

private lemma canonChain_head? :
    ∀ k : Nat, (canonChain k).head? = some (canonBlock 0)
  | 0 => rfl
  | k + 1 => by
    simp only [canonChain]
    rw [List.head?_append_of_ne_nil _ (canonChain_ne_nil k)]
    exact canonChain_head? k

private lemma canonChain_length : ∀ k : Nat, (canonChain k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [canonChain, canonChain_length k]

private lemma canonChain_tipSlotD (k : Nat) :
    MoltPetit.Model.tipSlotD (canonChain k) = k := by
  simp [MoltPetit.Model.tipSlotD, canonChain_getLast?, canonBlock]

private lemma mem_canonChain :
    ∀ {k : Nat} {B : MoltPetit.Model.Block}, B ∈ canonChain k → ∃ j ≤ k, B = canonBlock j
  | 0, B, hB => by
    simp only [canonChain, List.mem_singleton] at hB
    exact ⟨0, Nat.le_refl 0, hB⟩
  | k + 1, B, hB => by
    simp only [canonChain, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · obtain ⟨j, hj, rfl⟩ := mem_canonChain hB
      exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    · exact ⟨k + 1, Nat.le_refl _, rfl⟩

private lemma linksOk_append_block :
    ∀ (c : MoltPetit.Model.Chain) (tip b : MoltPetit.Model.Block),
      MoltPetit.Model.linksOk c = true →
      c.getLast? = some tip →
      MoltPetit.Model.childOk tip b = true →
      MoltPetit.Model.linksOk (c ++ [b]) = true
  | [], _, _, _, hlast, _ => by simp at hlast
  | [a], tip, b, _, hlast, hchild => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simpa [MoltPetit.Model.linksOk] using hchild
  | a :: b' :: rest, tip, b, hlinks, hlast, hchild => by
    simp only [MoltPetit.Model.linksOk, Bool.and_eq_true] at hlinks
    have hrec := linksOk_append_block (b' :: rest) tip b hlinks.2
      (by simpa [List.getLast?_cons] using hlast) hchild
    simpa [List.cons_append, MoltPetit.Model.linksOk, Bool.and_eq_true] using ⟨hlinks.1, hrec⟩

private lemma canonChain_linksOk : ∀ k : Nat, MoltPetit.Model.linksOk (canonChain k) = true
  | 0 => rfl
  | k + 1 => by
    apply linksOk_append_block (canonChain k) (canonBlock k) (canonBlock (k + 1))
      (canonChain_linksOk k) (canonChain_getLast? k)
    simp [MoltPetit.Model.childOk, canonBlock]

private lemma canon_windowCount_append (c : MoltPetit.Model.Chain) (b : MoltPetit.Model.Block)
    (u len : Nat) :
    MoltPetit.Model.windowCount (c ++ [b]) u len =
      MoltPetit.Model.windowCount c u len +
        (if MoltPetit.Model.blockInWindow u len b then 1 else 0) := by
  induction c with
  | nil =>
    by_cases h : u ≤ b.slot ∧ b.slot < u + len <;>
      simp [MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow, h]
  | cons a tl ih =>
    simp only [List.cons_append]
    rw [model_windowCount_cons, model_windowCount_cons, ih]
    omega

private lemma canonChain_windowCount (k u : Nat) :
    MoltPetit.Model.windowCount (canonChain k) u 4 = min (k + 1) (u + 4) - min (k + 1) u := by
  induction k with
  | zero =>
    by_cases hu : u = 0
    · simp [canonChain, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        canonBlock, hu]
    · simp [canonChain, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        canonBlock, hu]
      omega
  | succ k ih =>
    rw [canonChain, canon_windowCount_append, ih]
    simp only [MoltPetit.Model.blockInWindow, canonBlock]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h; omega
    · simp only [decide_eq_true_eq] at h; omega

private lemma canonChain_valid (k : Nat) :
    MoltPetit.Model.validChain 4 (canonChain k) = true := by
  have hhd := canonChain_head? k
  cases hcc : canonChain k with
  | nil => rw [hcc] at hhd; simp at hhd
  | cons hd tl =>
    rw [hcc, List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [MoltPetit.Model.validChain, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [MoltPetit.Model.genesisOk, canonBlock]
    · rw [← hcc]; exact canonChain_linksOk k
    · have hlast : (canonBlock 0 :: tl).getLast? = some (canonBlock k) := by
        rw [← hcc]; exact canonChain_getLast? k
      rw [hlast]
      dsimp only
      have htip : (canonBlock k).slot = k := rfl
      rw [htip]
      simp only [MoltPetit.Model.maturedWindowsDense, List.all_eq_true, List.mem_range]
      intro u hu
      simp only [MoltPetit.Model.windowDense, MoltPetit.Model.quorum, decide_eq_true_eq]
      rw [← hcc, canonChain_windowCount]
      omega

private def witLog (r_sig : Nat) : Finset MoltPetit.Model.Block :=
  if r_sig = 0 then ∅ else {canonBlock r_sig}

private def witRecvPre (_ : Fin 4) (_ : Nat) : List MoltPetit.Model.Chain := []

private def witRecvPost (_ : Fin 4) (s : Nat) : List MoltPetit.Model.Chain :=
  (List.range s).map (fun j => canonChain (j + 1))

private def witCore : MoltPetit.Model.TimedRunCore 4 (MoltPetit.Model.ModeSpec.plain 4) 0 where
  Owner := Fin 4
  ownerOf := fun i => some ⟨i % 4, Nat.mod_lt i (by decide)⟩
  inNet := fun _ _ => True
  honestNonempty := ⟨0⟩
  gid := 0
  Adm := fun _ => True
  exposed := fun _ _ => False
  rented := fun _ => False
  advBad := fun _ => False
  offline := fun _ => False
  outOfT := fun _ => False
  honest_mapped := fun s _ _ =>
    ⟨⟨MoltPetit.Model.producerForSlot 4 s % 4, Nat.mod_lt _ (by decide)⟩,
      rfl, trivial, fun _ => trivial⟩
  log := witLog
  K := 1
  σ_t := 0
  δ_t := 0
  d_net := 0
  pre := fun _ s => s
  post := fun _ s => s
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := witRecvPre
  recvPost := witRecvPost

private lemma wit_foldl_prefix (s : Nat) :
    ∀ m ≤ s,
      ((List.range m).map (fun j => canonChain (j + 1))).foldl
        (MoltPetit.Model.sel 4 0 (s + 1) (MoltPetit.Model.ModeSpec.plain 4) witCore.G witCore.Adm)
        (canonChain s) = canonChain s := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [MoltPetit.Model.sel]
    rw [if_neg]
    intro hcond
    rcases hcond.2.2.2.2.2.2.2 with hlen | ⟨hlen, htip⟩
    · rw [canonChain_length, canonChain_length] at hlen; omega
    · rw [canonChain_tipSlotD, canonChain_tipSlotD] at htip; omega

private lemma witCore_postChain (p : Fin 4) :
    ∀ s : Nat, witCore.postChain p s = canonChain s
  | 0 => rfl
  | s + 1 => by
    rw [MoltPetit.Model.TimedRunCore.postChain, witCore_postChain p s]
    change (witRecvPost p (s + 1)).foldl
      (MoltPetit.Model.sel 4 0 (s + 1) (MoltPetit.Model.ModeSpec.plain 4) witCore.G witCore.Adm)
      (canonChain s) = canonChain (s + 1)
    rw [witRecvPost, List.range_succ, List.map_append, List.foldl_append,
      wit_foldl_prefix s s (Nat.le_refl s)]
    simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [MoltPetit.Model.sel]
    rw [if_pos]
    refine ⟨canonChain_valid (s + 1), rfl, canonChain_head? (s + 1),
      fun _ _ => Or.inr ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_⟩
    · rw [canonChain_tipSlotD]
    · rw [canonChain_tipSlotD]
    · intro h; omega
    · left; rw [canonChain_length, canonChain_length]; omega

private lemma witCore_preChain (p : Fin 4) :
    ∀ s : Nat, witCore.preChain p s = canonChain (s - 1)
  | 0 => rfl
  | s + 1 => by
    rw [MoltPetit.Model.TimedRunCore.preChain]
    change ([] : List MoltPetit.Model.Chain).foldl _ (witCore.postChain p s) = canonChain s
    exact witCore_postChain p s

private lemma witCore_produced (p : witCore.Owner) (s : Nat) :
    witCore.produced p s =
      if 1 ≤ s ∧ MoltPetit.Model.producerForSlot 4 s = p.val then
        some (canonBlock s)
      else none := by
  rw [MoltPetit.Model.TimedRunCore.produced]
  by_cases hs : 1 ≤ s
  · by_cases hp : MoltPetit.Model.producerForSlot 4 s = p.val
    · have hown : witCore.ownerOf (MoltPetit.Model.producerForSlot 4 s) = some p := by
        change some ⟨MoltPetit.Model.producerForSlot 4 s % 4, _⟩ = some p
        congr 1; apply Fin.ext
        have hlt : MoltPetit.Model.producerForSlot 4 s < 4 := by
          simp only [MoltPetit.Model.producerForSlot]; exact Nat.mod_lt _ (by decide)
        simpa [Nat.mod_eq_of_lt hlt] using hp
      rw [if_pos ⟨hs, fun h => h, hown⟩, if_pos ⟨hs, hp⟩]
      rw [witCore_preChain, MoltPetit.Model.produceBlock?, if_pos rfl, canonChain_getLast?]
      dsimp only [MoltPetit.Model.ModeSpec.plain, witCore]
      have hnext : MoltPetit.Model.nextBlock s s 0 0 (canonBlock (s - 1)) = canonBlock s := by
        cases s with
        | zero => omega
        | succ k => simp [MoltPetit.Model.nextBlock, canonBlock]
      have hcat : canonChain (s - 1) ++ [canonBlock s] = canonChain s := by
        cases s with
        | zero => omega
        | succ k => rfl
      simp only [hnext, hcat, canonChain_valid, ↓reduceIte]
    · rw [if_neg, if_neg]
      · intro h; exact hp h.2
      · intro ⟨_, _, hown⟩
        change some ⟨MoltPetit.Model.producerForSlot 4 s % 4, _⟩ = some p at hown
        have hlt : MoltPetit.Model.producerForSlot 4 s < 4 := by
          simp only [MoltPetit.Model.producerForSlot]; exact Nat.mod_lt _ (by decide)
        have heq : MoltPetit.Model.producerForSlot 4 s % 4 = p.val :=
          congrArg Fin.val (Option.some.inj hown)
        rw [Nat.mod_eq_of_lt hlt] at heq
        exact hp heq
  · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.1)]

private lemma wit_available_canonBlock {j R : Nat} (hj : j ≤ R) :
    MoltPetit.Model.AvailableAt witLog (MoltPetit.Model.genesisBlock 0) (canonBlock j) R := by
  cases j with
  | zero => left; rfl
  | succ k =>
    right
    refine ⟨k + 1, hj, ?_⟩
    simp [witLog]

private def witSyncRun :
    MoltPetit.Model.TimedSyncRun 4 (toModelMode 4 (fun _ => 0) .Plain) 0 where
  toTimedRunCore := witCore
  hMode := MoltPetit.Model.ModeSpec.plain_ok 4
  hIdInj := by
    intro B B' hB hB' _ _ hid
    have hcanon : ∀ X : MoltPetit.Model.Block,
        MoltPetit.Model.SignedEver witLog (MoltPetit.Model.genesisBlock 0) X →
        X = canonBlock X.id := by
      intro X hX
      rcases hX with rfl | ⟨r, hr⟩
      · rfl
      · simp only [witLog] at hr
        split_ifs at hr with hr0
        · simp at hr
        · simp only [Finset.mem_singleton] at hr
          subst hr; rfl
    rw [hcanon B hB, hcanon B' hB', hid]
  hChainOrder := by
    intro r B C hB _ hC _ hprev
    change B ∈ witLog r at hB
    simp only [witLog] at hB
    split_ifs at hB with hr0
    · simp at hB
    · simp only [Finset.mem_singleton] at hB
      subst hB
      have hCcanon : C = canonBlock C.id := by
        rcases hC with rfl | ⟨u, hu⟩
        · rfl
        · change C ∈ witLog u at hu
          simp only [witLog] at hu
          split_ifs at hu with hu0
          · simp at hu
          · simp only [Finset.mem_singleton] at hu
            subst hu; rfl
      simp only [canonBlock, hr0, ↓reduceIte, Option.some.injEq] at hprev
      rw [hCcanon, ← hprev]
      exact wit_available_canonBlock (by omega)
  hT := by decide
  hPreLo := fun _ _ _ => by dsimp [witCore]; omega
  hPreHi := fun _ _ _ => by dsimp [witCore]; omega
  hPostLo := fun _ _ _ => by dsimp [witCore]; omega
  hPostHi := fun _ _ _ => by dsimp [witCore]; omega
  hRecvPreAvail := fun _ _ _ _ hc => by simp [witCore, witRecvPre] at hc
  hRecvPostAvail := by
    intro p s c _ hc B hB
    simp only [witCore, witRecvPost, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    obtain ⟨m, hm, rfl⟩ := mem_canonChain hB
    dsimp [witCore]
    rw [Nat.div_one]
    exact wit_available_canonBlock (by omega)
  hHonAdm := fun _ _ _ _ => trivial
  hUnforge := by
    intro r_sig B hB _ _ hne _
    change B ∈ witLog r_sig at hB
    simp only [witLog] at hB
    split_ifs at hB with hr0
    · simp at hB
    · simp only [Finset.mem_singleton] at hB
      subst hB
      refine ⟨⟨MoltPetit.Model.producerForSlot 4 r_sig % 4, Nat.mod_lt _ (by decide)⟩,
        r_sig, r_sig, ?_, Nat.le_refl _, by dsimp [witCore]; omega,
        by dsimp [witCore]; exact Nat.div_one r_sig⟩
      change witCore.produced
        ⟨MoltPetit.Model.producerForSlot 4 r_sig % 4, Nat.mod_lt _ (by decide)⟩ r_sig =
        some (canonBlock r_sig)
      rw [witCore_produced, if_pos]
      refine ⟨by omega, ?_⟩
      have hlt : MoltPetit.Model.producerForSlot 4 r_sig < 4 := by
        simp only [MoltPetit.Model.producerForSlot]; exact Nat.mod_lt _ (by decide)
      change MoltPetit.Model.producerForSlot 4 r_sig = MoltPetit.Model.producerForSlot 4 r_sig % 4
      exact (Nat.mod_eq_of_lt hlt).symm
  hExpDecomp := fun _ _ _ _ _ hexp => False.elim hexp
  hNet := by
    intro p s b hs _ hprod v s' _ hdel
    change witCore.produced p s = some b at hprod
    rw [witCore_produced] at hprod
    split_ifs at hprod with hcond
    · injection hprod with hprod
      subst hprod
      change witCore.preChain p s ++ [canonBlock s] ∈ witCore.recvPost v s'
      rw [witCore_preChain]
      have hcat : canonChain (s - 1) ++ [canonBlock s] = canonChain s := by
        cases s with
        | zero => omega
        | succ k => rfl
      rw [hcat]
      dsimp [witCore] at hdel
      change canonChain s ∈ witRecvPost v s'
      simp only [witRecvPost, List.mem_map, List.mem_range]
      exact ⟨s - 1, by omega, by congr 1; omega⟩

private lemma sigsOk_witScBad :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain witScBad) = false := by
  simp [MoltPetit.Model.sigsOk, MoltPetit.Model.sigOk, witScBad, toModelSignedChain,
    witSigOps, witHash0]

private lemma sigsOk_witScHon1 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain witScHon1) = true := by
  simp [MoltPetit.Model.sigsOk, MoltPetit.Model.sigOk, witScHon1, toModelSignedChain,
    witSigOps, witHash1]

private def witExec :
    RustSignedTimedExecution (n := 4#u64) (delta := 0#u64)
      (mode := .Plain) (rosterGen := fun _ => 0)
      witCrypto () witSigOps witRegistry witSyncRun.toTimedRunCore witG 1 where
  hG := rfl
  hAdmEq := by
    intro b
    constructor
    · intro _
      obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := 4#u64) (by decide)
      refine ⟨b, i, witHash0, witHash1, rfl, ?_, rfl, rfl⟩
      simpa [molt_petit.producer_for_slot] using hi
    · intro _; trivial
  recvPreSigned := fun _ _ => [witScBad]
  recvPostSigned := fun _ s => if s = 1 then [witScBad, witScHon1] else [witScBad]
  hRecvPre := fun _ _ _ => by
    simp [sigsOk_witScBad, witSyncRun, witCore, witRecvPre]
  hRecvPost := fun p s hs => by
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · simp [sigsOk_witScBad, witSyncRun, witCore, witRecvPost]
    · simp only [↓reduceIte]
      have hfilt : List.filter
          (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain sc))
          [witScBad, witScHon1] = [witScHon1] := by
        rw [show (4#u64).val = 4 from rfl]
        simp [sigsOk_witScBad, sigsOk_witScHon1]
      change (List.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))
        (List.filter (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry
          (toModelSignedChain sc)) [witScBad, witScHon1])) = witRecvPost p 1
      rw [hfilt]
      simp [witRecvPost, witScHon1, MoltPetit.Model.stripSigs, toModelSignedChain,
        toModelBlock, hashToNat, witG, witB1, witHash0, witHash1, canonChain, canonBlock]
  hPreFilter := fun _ _ _ _ _ _ _ _ => Or.inr trivial
  hPostFilter := fun _ _ _ _ _ _ _ _ => Or.inr trivial
  rustPre := fun _ _ => .Cons witG .Nil
  rustPost := fun _ s => if s = 1 then .Cons witG (.Cons witB1 .Nil) else .Cons witG .Nil
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun p s su64 hs hsu => by
    have hs0 : s = 0 := by omega
    subst hs0
    rw [selectSignedChainFold_filter_sigsOk witCrypto () witSigOps witRegistry wit_hSig (by decide)]
    have hfilt : List.filter
        (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain sc))
        [witScBad] = [] := by
      simp [sigsOk_witScBad]
    rw [hfilt]
    rfl
  hStepPost := fun p s sp1 hs hsp1 => by
    have hs0 : s = 0 := by omega
    subst hs0
    have hsp1Val : sp1.val = 1 := by omega
    simp only [Nat.zero_add, ↓reduceIte]
    rw [selectSignedChainFold_filter_sigsOk witCrypto () witSigOps witRegistry wit_hSig (by decide)]
    have hfilt : List.filter
        (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain sc))
        [witScBad, witScHon1] = [witScHon1] := by
      simp [sigsOk_witScBad, sigsOk_witScHon1]
    rw [hfilt]
    dsimp [selectSignedChainFold]
    have hHonSigs : MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry
        (toModelSignedChain witScHon1) = true := sigsOk_witScHon1
    have hCurLen : (toModelChain (.Cons witG .Nil)).length ≤ U64.max := by
      simp [toModelChain]; scalar_tac
    obtain ⟨res, hres, hresM⟩ := select_signed_chain_equiv witCrypto () witSigOps witRegistry
      wit_hSig (n := 4#u64) (delta := 0#u64) (now := sp1) (mode := .Plain)
      (rosterGen := fun _ => 0) (by decide) (by scalar_tac) (fun _ h => nomatch h)
      (g := witG) (cur := .Cons witG .Nil) (cand := witScHon1)
      hHonSigs (fun _ _ => Or.inr trivial) hCurLen (Or.inr (by scalar_tac))
    have hres_eq : res = .Cons witG (.Cons witB1 .Nil) := by
      rcases select_signed_chain_sound hres with rfl | ⟨stripped, hstrip, rfl, _, _⟩
      · have hlen := congrArg List.length hresM
        have hgEq : toModelBlock witG = canonBlock 0 := by
          simp [toModelBlock, hashToNat, witG, witHash0, canonBlock]
        have hcurM : toModelChain (.Cons witG .Nil) = [canonBlock 0] := by
          simp [toModelChain, hgEq]
        have h1 : MoltPetit.Model.stripSigs (toModelSignedChain witScHon1) = canonChain 1 := by
          simp [witScHon1, toModelSignedChain, MoltPetit.Model.stripSigs, toModelBlock,
            hashToNat, witG, witB1, witHash0, witHash1, canonChain, canonBlock]
        have hsel : (MoltPetit.Model.sel 4 0 1 (toModelMode 4 (fun _ => 0) .Plain)
            (canonBlock 0) (RustSigned witCrypto () 4#u64) [canonBlock 0]
            (canonChain 1)).length = 2 := by
          rw [MoltPetit.Model.sel, if_pos]
          · rfl
          · refine ⟨canonChain_valid 1, rfl, canonChain_head? 1, ?_, ?_, ?_, ?_, ?_⟩
            · intro B hB
              right
              refine ⟨?_, trivial⟩
              obtain ⟨j, hj, rfl⟩ := mem_canonChain hB
              have hj01 : j = 0 ∨ j = 1 := by omega
              rcases hj01 with rfl | rfl
              · obtain ⟨i, hi, _⟩ := u64_rem_tot (x := witG.slot) (y := 4#u64) (by decide)
                exact ⟨witG, i, witHash0, witHash1, rfl,
                  by simpa [molt_petit.producer_for_slot] using hi, rfl, rfl⟩
              · obtain ⟨i, hi, _⟩ := u64_rem_tot (x := witB1.slot) (y := 4#u64) (by decide)
                exact ⟨witB1, i, witHash0, witHash1, rfl,
                  by simpa [molt_petit.producer_for_slot] using hi, rfl, rfl⟩
            · rw [canonChain_tipSlotD]
            · rw [canonChain_tipSlotD]
            · intro h; omega
            · left; decide
        rw [hcurM, hgEq, h1, hsp1Val, show (4#u64).val = 4 from rfl,
          show (0#u64).val = 0 from rfl] at hlen
        rw [hsel] at hlen
        simp at hlen
      · have hst : molt_petit.strip_sigs witScHon1 = ok (.Cons witG (.Cons witB1 .Nil)) := by
          simp [witScHon1, molt_petit.strip_sigs]
        rw [hst] at hstrip
        exact (ok.inj hstrip).symm
    rw [hres, hres_eq]
    rfl

/-- Concrete non-vacuity witness for `rust_select_signed_chain_timed_liveness`
    (`H = 1`, `n = 4`, `delta = 0`, `.Plain`), including an adversarial wire
    chain whose `sigsOk` check returns `false` inside `recvPreSigned`. Decidable
    without `native_decide`. -/
theorem rust_signed_timed_nonvacuous :
    ∃ (C : Type) (I : molt_petit.Crypto C) (crypto : C)
      (pk sk : Type) (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
      (registry : MoltPetit.Model.KeyRegistry pk)
      (n delta : U64) (mode : molt_petit.SelectMode) (rosterGen : Nat → Nat)
      (r : MoltPetit.Model.TimedSyncRun n.val (toModelMode n.val rosterGen mode) delta.val)
      (g : molt_petit.Block) (H : Nat)
      (exec : RustSignedTimedExecution I crypto sigOps registry r.toTimedRunCore g H),
      (∀ (n' : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
        0 < n'.val →
        ∃ i key, molt_petit.producer_for_slot n' b.slot = ok i ∧
          I.key_for crypto i b.key_index = ok key ∧
          I.verify crypto key b s =
            ok (sigOps.verify
              (registry (MoltPetit.Model.producerForSlot n'.val b.slot.val) b.key_index.val)
              (toModelBlock b) s)) ∧
      4 ≤ n.val ∧
      2 * n.val + 2 ≤ U64.max ∧
      (∀ era, mode = .Sched era → 0 < era.val) ∧
      H + 1 + n.val ≤ U64.max ∧
      delta.val + 1 ≤ MoltPetit.Model.c_max n.val ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val r.bad ∧
      (∃ (p : r.Owner) (s : Nat) (sc : molt_petit.SignedChain),
        s ≤ H ∧ sc ∈ exec.recvPreSigned p s ∧
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = false) := by
  refine ⟨Unit, witCrypto, (), Unit, Unit, witSigOps, witRegistry,
    4#u64, 0#u64, .Plain, fun _ => 0, witSyncRun, witG, 1, witExec, ?_⟩
  refine ⟨wit_hSig, by decide, by scalar_tac, (fun _ h => nomatch h), by scalar_tac, ?_, ?_, ?_⟩
  · rw [show (4#u64).val = 4 from rfl, show (0#u64).val = 0 from rfl, MoltPetit.Model.c_max]
    decide
  · intro u
    simp [MoltPetit.Model.badSlotsIn,
      MoltPetit.Model.TimedRunCore.bad, MoltPetit.Model.TimedRunCore.extra,
      witSyncRun, witCore]
  · refine ⟨(0 : Fin 4), 0, witScBad, by omega, by simp [witExec], sigsOk_witScBad⟩

/-! ## Joint Timed Witness: Candidate Breaking Old `hPreOv` Covered Without Overflow Premise -/

private def stOvHash0 : molt_petit.Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
private def stOvHash1 : molt_petit.Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
private def stOvG : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := stOvHash0, contents_hash := stOvHash0, key_index := 0#u64 }
private def stOvBMaxSlot : molt_petit.Block :=
  { slot := ⟨U64.max, by scalar_tac⟩, height := 1#u64, prev := some stOvHash0,
    id := stOvHash1, contents_hash := stOvHash0, key_index := 0#u64 }
private def stOvCandMaxSlot : molt_petit.Chain := .Cons stOvG (.Cons stOvBMaxSlot .Nil)

private lemma stOvBMaxSlot_id_ne_zero : (toModelBlock stOvBMaxSlot).id ≠ 0 := by
  intro h
  have : hashToNat stOvHash1 = 0 := h
  have h1 : hashToNat stOvHash1 = 1 := by simp [stOvHash1, hashToNat]
  omega

private lemma stOv_rej (s : Nat) (hs : s ≤ 1) :
    MoltPetit.Model.sel 4 2 s (toModelMode 4 (fun _ => 0) .Plain) (toModelBlock stOvG)
      (fun _ => True) [toModelBlock stOvG] (toModelChain stOvCandMaxSlot) =
    [toModelBlock stOvG] := by
  rw [MoltPetit.Model.sel, if_neg]
  intro h
  have ht := h.2.2.2.2.1
  have htip : MoltPetit.Model.tipSlotD (toModelChain stOvCandMaxSlot) = U64.max := rfl
  rw [htip] at ht
  have : U64.max ≤ s := ht
  scalar_tac

private def stOvLog : MoltPetit.Model.TimedLog :=
  fun r => if r = 0 then { toModelBlock stOvBMaxSlot } else ∅

private def stOvSafetyRun :
    MoltPetit.Model.TimedSafetyRun 4 (toModelMode 4 (fun _ => 0) .Plain) 2 where
  Owner := Unit
  ownerOf := fun _ => some ()
  gid := 0
  Adm := fun _ => True
  exposed := fun _ _ => True
  offline := fun _ => False
  log := stOvLog
  K := 1
  σ_t := 0
  δ_t := 0
  d_net := 0
  pre := fun _ s => s
  post := fun _ s => s
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := fun _ s => if s ≤ 1 then [toModelChain stOvCandMaxSlot] else []
  recvPost := fun _ _ => []
  postChain := fun _ _ => [toModelBlock stOvG]
  hPostZero := fun _ => rfl
  hPostSucc := fun _ s => by
    have h0 : (MoltPetit.Model.genesisBlock 0) = toModelBlock stOvG := rfl
    rw [h0]
    by_cases hs : s + 1 ≤ 1
    · simp only [hs, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      rw [stOv_rej s (by omega)]
    · simp only [hs, ↓reduceIte, List.foldl_nil]
  hIdInj := by
    intro B B' hB hB' _ _ hid
    have hmem : ∀ X : MoltPetit.Model.Block,
        MoltPetit.Model.SignedEver stOvLog (MoltPetit.Model.genesisBlock 0) X →
        X = MoltPetit.Model.genesisBlock 0 ∨ X = toModelBlock stOvBMaxSlot := by
      intro X hX
      rcases hX with rfl | ⟨r, hr⟩
      · exact Or.inl rfl
      · change X ∈ stOvLog r at hr
        simp only [stOvLog] at hr
        split_ifs at hr with hr0
        · exact Or.inr (Finset.mem_singleton.mp hr)
        · simp at hr
    rcases hmem B hB with rfl | rfl <;> rcases hmem B' hB' with rfl | rfl
    · rfl
    · exact absurd hid.symm stOvBMaxSlot_id_ne_zero
    · exact absurd hid stOvBMaxSlot_id_ne_zero
    · rfl
  hChainOrder := by
    intro r B C hB _ hC _ hprev
    change B ∈ stOvLog r at hB
    simp only [stOvLog] at hB
    split_ifs at hB with hr0
    · subst hr0
      have hBeq : B = toModelBlock stOvBMaxSlot := Finset.mem_singleton.mp hB
      subst hBeq
      have hCmem : C = MoltPetit.Model.genesisBlock 0 ∨ C = toModelBlock stOvBMaxSlot := by
        rcases hC with rfl | ⟨u, hu⟩
        · exact Or.inl rfl
        · change C ∈ stOvLog u at hu
          simp only [stOvLog] at hu
          split_ifs at hu with hu0
          · exact Or.inr (Finset.mem_singleton.mp hu)
          · simp at hu
      rcases hCmem with rfl | rfl
      · left; rfl
      · exfalso
        have hp : (toModelBlock stOvBMaxSlot).prev = some 0 := by
          simp [stOvBMaxSlot, stOvHash0, toModelBlock, hashToNat]
        rw [hp, Option.some.injEq] at hprev
        exact stOvBMaxSlot_id_ne_zero hprev.symm
    · simp at hB
  hT := by decide
  hPreLo := fun _ _ _ => by omega
  hPreHi := fun _ _ _ => by omega
  hPostHi := fun _ _ _ => by omega
  hRecvPreAvail := by
    intro p s c _ hc B hB
    split_ifs at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      simp only [stOvCandMaxSlot, toModelChain, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · left; rfl
      · right; refine ⟨0, Nat.zero_le _, ?_⟩; simp [stOvLog]
    · simp at hc
  hRecvPostAvail := fun _ _ _ _ hc => by simp at hc
  hUnforge := fun _ _ _ _ _ _ hex => absurd trivial hex

private def stOvSafetyExec :
    RustSafetyTimedExecution (n := 4#u64) (delta := 2#u64) (mode := .Plain) (rosterGen := fun _ => 0)
      stOvSafetyRun stOvG 1 where
  hG := rfl
  recvPreRust := fun _ s => if s ≤ 1 then .CCons stOvCandMaxSlot .CNil else .CNil
  recvPostRust := fun _ _ => .CNil
  hRecvPre := fun _ s _ => by
    by_cases hle : s ≤ 1 <;> simp [stOvSafetyRun, toChainList, hle]
  hRecvPost := fun _ _ _ => rfl
  hPreAdm := fun _ _ _ _ _ _ _ => Or.inr ⟨trivial, trivial⟩
  hPostAdm := fun _ _ _ c hc => by simp [toChainList] at hc
  rustPre := fun _ _ => .Cons stOvG .Nil
  rustPost := fun _ _ => .Cons stOvG .Nil
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 hs hsu => by
    have hs1 : s + 1 ≤ 1 := hs
    simp only [hs1, ↓reduceIte]
    rw [molt_petit.select_chain_list, molt_petit.select_chain, molt_petit.should_select_chain]
    have htip1 : molt_petit.tip_slot_from 0#u64 stOvCandMaxSlot = ok stOvBMaxSlot.slot := by
      simp [stOvCandMaxSlot, molt_petit.tip_slot_from]
    have htip2 : molt_petit.tip_slot_from 0#u64 (.Cons stOvG .Nil) = ok 0#u64 := by
      simp [stOvG, molt_petit.tip_slot_from]
    have hnot : ¬ (stOvBMaxSlot.slot.val ≤ su64.val) := by
      have hmax : U64.max ≤ 1 → False := by intro h; scalar_tac
      have hs1' : su64.val ≤ 1 := by rw [hsu]; omega
      have hsv : stOvBMaxSlot.slot.val = U64.max := rfl
      intro hle; rw [hsv] at hle; exact hmax (Nat.le_trans hle hs1')
    simp [htip1, htip2, hnot, molt_petit.select_chain_list]
  hStepPost := fun _ _ _ _ _ => by rw [molt_petit.select_chain_list]

/-- Joint timed witness for `rust_safety_timed_chains_eq`:
`stOvCandMaxSlot` (`slot = U64.max`) breaks the old `hPreOv` premise (`¬ ChainNoOverflow`)
and is now covered and cleanly rejected in `RustSafetyTimedExecution`. -/
theorem rust_safety_timed_overflow_cand_witness :
    ¬ ChainNoOverflow 4#u64 (toModelChain stOvCandMaxSlot) ∧
    stOvCandMaxSlot ∈ toChainList (stOvSafetyExec.recvPreRust () 1) ∧
    toModelChain (stOvSafetyExec.rustPost () 1) = stOvSafetyRun.postChain () 1 := by
  have hNotOv : ¬ ChainNoOverflow 4#u64 (toModelChain stOvCandMaxSlot) := by
    intro h
    have hb := (h.2 (toModelBlock stOvBMaxSlot) (by simp [stOvCandMaxSlot, toModelChain])).1
    have hs : (toModelBlock stOvBMaxSlot).slot = U64.max := rfl
    omega
  have hMem : stOvCandMaxSlot ∈ toChainList (stOvSafetyExec.recvPreRust () 1) := by
    simp [stOvSafetyExec, toChainList]
  have hEq := (rust_safety_timed_chains_eq (n := 4#u64) (delta := 2#u64) (by decide)
    (by scalar_tac) (mode := .Plain) (rosterGen := fun _ => 0) (fun _ h => nomatch h)
    (r := stOvSafetyRun) (g := stOvG) (H := 1) (by scalar_tac) stOvSafetyExec 1 (by omega) ()).2.1
  exact ⟨hNotOv, hMem, hEq⟩

end Rust
