import Rust.SymbolicNodeRun256
import Rust.SymbolicNodeRunExample256

/-!
# Axiom audit for Theorem 4 with symbolic signatures and hashes

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.symbolic_certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_certified_finality

/-- info: 'Rust.symbolic_certified_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_certified_finality_cross

/-- info: 'Rust.symbolic_node_chain_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_node_chain_exists_unique

/-- info: 'Rust.certHistoryKnownInTime_of_only_genCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certHistoryKnownInTime_of_only_genCert

/-- info: 'Rust.symbolic_node_run_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_node_run_joint_example
