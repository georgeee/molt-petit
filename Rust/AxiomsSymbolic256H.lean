import Spec.SymbolicCrypto256H
import Rust.SymbolicSelectTimedH
import Rust.SymbolicWitness256H

/-!
# Pinned Statements and Axiom Audit for Horizon-Bounded 256-bit Symbolic Live-Run Theorems

Each `example` fixes the exact signature of the three finite-horizon 256-bit
symbolic live-run theorems, and `#guard_msgs in #print axioms` fails the build
if any proof is incomplete or uses any non-classical axiom.
-/

open Aeneas Std Result MoltPetit.Model Rust in
example
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustTimedExecution r g)
    (hΔ : delta.val + 1 ≤ c_max n.val)
    (hBudget : ByzantineBoundedG (livenessBudget n.val) n.val (badUpTo r.bad H)) :
    ∀ (t : Nat) (ht : t ≤ H),
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode256 n.val rosterGen mode).chainCheck
            (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode256 n.val rosterGen mode).chainCheck
          (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥ 1 + honestSlotsIn r.bad 1 t) :=
  symbolic_rust_select_chain_timed_liveness hn hnMax hEra r hH exec hΔ hBudget

open Aeneas Std Result MoltPetit.Model Rust in
example
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustTimedExecution r g)
    (hΔ : delta.val + 1 ≤ c_max n.val)
    (hBudget : ByzantineBoundedG (livenessBudget n.val) n.val (badUpTo r.bad H))
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (toModelChain (exec.rustPost v t)).length) :
    blockAt? (toModelChain (exec.rustPost v t)) k =
      blockAt? (toModelChain (exec.rustPost v t')) k :=
  symbolic_rust_select_chain_timed_finality hn hnMax hEra r hH exec hΔ hBudget v ht ht' hDeep

open Aeneas Std Result MoltPetit.Model Rust in
example
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : SigOps molt_petit.Hash sk pk)
    (registry : KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify (registry (producerForSlot n.val b.slot.val) b.key_index.val)
                            (toModelBlock b) s))
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustSignedTimedExecution I crypto sigOps registry r g)
    (hΔ : delta.val + 1 ≤ c_max n.val)
    (hBudget : ByzantineBoundedG (livenessBudget n.val) n.val (badUpTo r.bad H)) :
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode256 n.val rosterGen mode).chainCheck
            (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode256 n.val rosterGen mode).chainCheck
          (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥ 1 + honestSlotsIn r.bad 1 t) :=
  symbolic_rust_select_signed_chain_timed_liveness I crypto sigOps registry hSig
    hn hnMax hEra r hH exec hΔ hBudget

/-- info: 'Rust.symbolic_rust_select_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_select_chain_timed_liveness

/-- info: 'Rust.symbolic_rust_select_chain_timed_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_select_chain_timed_finality

/-- info: 'Rust.symbolic_rust_select_signed_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_select_signed_chain_timed_liveness

/-- info: 'Rust.symbolic_rust_timed_liveness_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_timed_liveness_witness

/-- info: 'Rust.symbolic_rust_timed_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_timed_finality_witness

/-- info: 'Rust.symbolic_rust_signed_timed_liveness_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_signed_timed_liveness_witness
