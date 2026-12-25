import Rust.NodeRun
import Rust.NodeRunExample

/-!
# Axiom Audit for NodeRun Proofs

Each `#guard_msgs in #print axioms` fails the build if any proof is incomplete
or uses any non-classical axiom beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.certified_finality_of_N7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_finality_of_N7

/-- info: 'Rust.certified_finality_cross_of_N7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_finality_cross_of_N7

/-- info: 'Rust.certified_liveness_of_N7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_liveness_of_N7

/-- info: 'Rust.certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_finality

/-- info: 'Rust.certified_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_finality_cross

/-- info: 'Rust.certified_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_liveness

/-- info: 'Rust.CertifiedNodeRun.node_chain_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.CertifiedNodeRun.node_chain_exists_unique

/-- info: 'Rust.CertifiedNodeRun.propose_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.CertifiedNodeRun.propose_returns

/-- info: 'Rust.full_chains_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.full_chains_liveness

/-- info: 'Rust.full_chains_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.full_chains_finality

/-- info: 'Rust.full_chains_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.full_chains_finality_cross

/-- info: 'Rust.L7b_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.L7b_joint_example

/-- info: 'Rust.L8_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.L8_joint_example

/-- info: 'Rust.node_chain_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.node_chain_joint_example
