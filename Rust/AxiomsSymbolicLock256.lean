import Rust.SymbolicLock256
import Rust.SymbolicLockWitness256
import Rust.SymbolicLockWitnessN4

/-!
# Axiom audit for Lemmas 2 and 3 with symbolic signatures and hashes

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.symbolic_rust_deployed_lock_agreement_dy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_agreement_dy

/-- info: 'Rust.symbolic_rust_deployed_lock_lifetime_agreement_dy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_lifetime_agreement_dy

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_agreement_dy_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_agreement_dy_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_agreement_dy_witness_n4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_agreement_dy_witness_n4

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness_n4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness_n4
