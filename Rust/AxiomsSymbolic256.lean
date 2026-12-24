import Rust.SymbolicCrypto256
import Rust.SymbolicDeployed
import Rust.SymbolicSelectTimed
import Rust.SymbolicWitness256
import Rust.SymbolicCrossTimeWitness

/-!
# Axiom audit — 256-bit Symbolic Crypto Layer (WP5)

Each `#guard_msgs`-wrapped `#print axioms` fails the build if any of the 256-bit
symbolic bridge lemmas, 17 headline corollaries, or 17 joint non-vacuity witnesses
(plus `symbolic_safety_run256_nonvacuous`) depends on anything beyond `propext`,
`Classical.choice`, `Quot.sound`.
-/

/-- info: 'MoltPetit.Model.sym256_id_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym256_id_inj

/-- info: 'MoltPetit.Model.sym256_chainOrderOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym256_chainOrderOn

/-- info: 'MoltPetit.Model.sym256_hbridge_nonGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym256_hbridge_nonGen

/-- info: 'MoltPetit.Model.sym256_availableAt_of_signedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym256_availableAt_of_signedAt

/-- info: 'MoltPetit.Model.sym256_chainsIdInjective_of_hashed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym256_chainsIdInjective_of_hashed

/-- info: 'Rust.lock_chainsIdInjective_of_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.lock_chainsIdInjective_of_256

/-- info: 'Rust.symbolic_rust_timed_certified_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_timed_certified_agreement

/-- info: 'Rust.symbolic_rust_deployed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_agreement

/-- info: 'Rust.symbolic_rust_deployed_k_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_k_agreement

/-- info: 'Rust.symbolic_rust_deployed_sched_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_sched_agreement

/-- info: 'Rust.symbolic_rust_deployed_sched_loss_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_sched_loss_agreement

/-- info: 'Rust.symbolic_rust_deployed_lock_loss_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_loss_agreement

/-- info: 'Rust.symbolic_rust_deployed_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_finality

/-- info: 'Rust.symbolic_rust_deployed_k_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_k_finality

/-- info: 'Rust.symbolic_rust_deployed_sched_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_sched_finality

/-- info: 'Rust.symbolic_rust_deployed_sched_loss_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_sched_loss_finality

/-- info: 'Rust.symbolic_rust_deployed_lock_loss_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_loss_finality

/-- info: 'Rust.symbolic_rust_deployed_no_early_signing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_no_early_signing

/-- info: 'Rust.symbolic_rust_select_chain_timed_safety_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_select_chain_timed_safety_finality

/-- info: 'Rust.symbolic_ts_deployed_state_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_ts_deployed_state_agreement

/-- info: 'Rust.symbolic_rust_deployed_lock_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_agreement

/-- info: 'Rust.symbolic_rust_deployed_lock_timed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_timed_agreement

/-- info: 'Rust.symbolic_rust_deployed_lock_lifetime_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_deployed_lock_lifetime_agreement

/-- info: 'Rust.symbolic_safety_run256_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_safety_run256_nonvacuous

/-- info: 'Rust.thm_symbolic_rust_timed_certified_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_timed_certified_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_k_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_k_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_sched_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_sched_agreement_witness

/--
info: 'Rust.thm_symbolic_rust_deployed_sched_loss_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_sched_loss_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_loss_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_loss_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_no_early_signing_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_no_early_signing_witness

/--
info: 'Rust.thm_symbolic_rust_select_chain_timed_safety_finality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_select_chain_timed_safety_finality_witness

/-- info: 'Rust.thm_symbolic_ts_deployed_state_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_ts_deployed_state_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_agreement_witness

/--
info: 'Rust.thm_symbolic_rust_deployed_lock_timed_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_timed_agreement_witness

/--
info: 'Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_lifetime_agreement_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_finality_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_k_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_k_finality_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_sched_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_sched_finality_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_sched_loss_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_sched_loss_finality_witness

/-- info: 'Rust.thm_symbolic_rust_deployed_lock_loss_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_deployed_lock_loss_finality_witness
