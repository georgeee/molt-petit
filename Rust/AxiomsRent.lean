import Rust.RentNodeRunExample

/-!
# Axiom audit for liveness with rentals (node run)

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.certified_rent_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_rent_liveness

/-- info: 'Rust.certified_rent_liveness_of_N7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.certified_rent_liveness_of_N7

/-- info: 'Rust.rent_joint_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rent_joint_example
