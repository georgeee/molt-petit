import Rust.SymRentNodeRunExample

/-!
# Axiom audit for liveness with rentals, symbolic form

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.symbolic_certified_rent_liveness_of_N7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_certified_rent_liveness_of_N7

/-- info: 'Rust.symExCert1_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symExCert1_premises

/-- info: 'Rust.symbolic_rent_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rent_joint_example
