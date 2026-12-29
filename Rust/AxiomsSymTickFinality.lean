import Rust.SymTickFinality
import Rust.SymRentHistoryExample

/-!
# Axiom audit for Theorem 4 on the symbolic run of Theorem 5

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.symbolic_tick_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_tick_finality

/-- info: 'Rust.symbolic_tick_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_tick_finality_cross

/-- info: 'Rust.symbolic_tick_chain_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_tick_chain_exists_unique

/-- info: 'Rust.symbolic_tick_finality_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_tick_finality_joint_example

/-- info: 'Rust.symbolic_history_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_history_joint_example
