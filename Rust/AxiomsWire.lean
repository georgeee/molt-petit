import Rust.Wire
import MoltPetit.TS.Wire
import Rust.SelectWireTimed
import Rust.SymbolicWire
import Rust.SymbolicSelectWireTimedH
import Rust.SymbolicWireWitness256H
import Rust.WireTimedWitness

/-!
# Axiom Audit for Wire-Format Proofs

Each `#guard_msgs in #print axioms` fails the build if any proof is incomplete
or uses any non-classical axiom beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'Rust.build_signed_chain_from_ids_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.build_signed_chain_from_ids_ok

/-- info: 'Rust.build_full_signed_chain_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.build_full_signed_chain_formed

/-- info: 'Rust.build_signed_chain_from_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.build_signed_chain_from_exists

/-- info: 'Rust.build_full_signed_chain_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.build_full_signed_chain_exists

/-- info: 'Rust.build_deployed_suffix_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.build_deployed_suffix_exists

/-- info: 'Rust.validate_deployed_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.validate_deployed_wire_sound

/-- info: 'Rust.validate_deployed_k_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.validate_deployed_k_wire_sound

/-- info: 'Rust.validate_deployed_sched_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.validate_deployed_sched_wire_sound

/-- info: 'Rust.validate_deployed_lock_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.validate_deployed_lock_wire_sound

/-- info: 'Rust.select_deployed_wire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_deployed_wire_sound

/-- info: 'Rust.select_wire_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_wire_chain_sound

/-- info: 'Rust.select_wire_chain_accepted_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_wire_chain_accepted_formed

/-- info: 'Rust.select_wire_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_wire_chain_equiv

/-- info: 'Rust.select_wire_chain_list_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_wire_chain_list_sound

/-- info: 'MoltPetit.Model.ts_buildSignedChainFrom_idsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_buildSignedChainFrom_idsOk

/-- info: 'MoltPetit.Model.ts_validateDeployedWire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_validateDeployedWire_sound

/-- info: 'MoltPetit.Model.ts_validateDeployedStateWire_eq_deployed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_validateDeployedStateWire_eq_deployed

/-- info: 'MoltPetit.Model.ts_validateDeployedStateWire_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_validateDeployedStateWire_sound

/-- info: 'Rust.rust_wire_signed_timed_chains_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_wire_signed_timed_chains_eq

/-- info: 'Rust.rust_select_wire_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_wire_chain_timed_liveness

/-- info: 'Rust.rust_wire_timed_chains_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_wire_timed_chains_formed

/-- info: 'Rust.wire_sigs_ok_symSigned256H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wire_sigs_ok_symSigned256H

/-- info: 'Rust.rust_wire_signed_timed_chains_eqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_wire_signed_timed_chains_eqH

/-- info: 'Rust.thm_symbolic_rust_select_wire_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.thm_symbolic_rust_select_wire_chain_timed_liveness

/-- info: 'Rust.symbolic_rust_select_wire_chain_timed_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_select_wire_chain_timed_finality

/-- info: 'Rust.wit_wire_accepted_changes_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wit_wire_accepted_changes_chain

/-- info: 'Rust.wit_wire_rejected_bad_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wit_wire_rejected_bad_sig

/-- info: 'Rust.symbolic_rust_wire_timed_liveness_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_wire_timed_liveness_witness

/-- info: 'Rust.symbolic_rust_wire_timed_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.symbolic_rust_wire_timed_finality_witness

/-- info: 'Rust.wit_adm_eq_dsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wit_adm_eq_dsigned

/-- info: 'Rust.wire_timed_accepted_changes_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wire_timed_accepted_changes_chain

/-- info: 'Rust.wire_timed_rejected_bad_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wire_timed_rejected_bad_sig

/-- info: 'Rust.wire_timed_recv_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.wire_timed_recv_nonempty

/-- info: 'Rust.WireTimed.wit_adm_eq_dsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.WireTimed.wit_adm_eq_dsigned

/-- info: 'Rust.rust_select_wire_chain_timed_liveness_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_wire_chain_timed_liveness_witness

/-- info: 'Rust.select_wire_overflow_cand_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_wire_overflow_cand_witness
