import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.SymbolicRotationBridge
import MoltPetit.TS.SymbolicTSBridge
import MoltPetit.Model.SymbolicWitnessExt
import MoltPetit.Model.SymbolicWitnessJoint
import MoltPetit.Model.SymbolicCrossTimeWitness

/-!
# Axiom audit — Extended Symbolic Crypto Corollaries (WP1–WP3) and Witnesses

Each `#guard_msgs`-wrapped `#print axioms` fails the build if any of the 31
extended symbolic corollaries (or their witnesses) depends on anything beyond
`propext`, `Classical.choice`, `Quot.sound`.
-/

-- TypeScript symbolic corollaries (I2a)
/-- info: 'MoltPetit.Model.symbolic_ts_timed_certified_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_ts_timed_certified_agreement
/-- info: 'MoltPetit.Model.symbolic_ts_deployed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_ts_deployed_agreement

-- Key-rotation symbolic corollaries (I3)
/-- info: 'MoltPetit.Model.symbolic_keyrot_loss_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_keyrot_loss_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstep_loss_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_loss_agreement
/-- info: 'MoltPetit.Model.symbolic_sched_loss_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_loss_agreement
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_agreement
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_certified_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_certified_agreement
/-- info: 'MoltPetit.Model.symbolic_keyrot_loss_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_keyrot_loss_finality
/-- info: 'MoltPetit.Model.symbolic_lockstep_loss_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_loss_finality
/-- info: 'MoltPetit.Model.symbolic_sched_loss_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_loss_finality
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_finality
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_certified_finality

-- Mode-3 theft / lockstep symbolic corollaries (I4/I5a)
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_suffix_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_certified_suffix_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_certified_suffix_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_certified_suffix_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_certified_history_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_certified_history_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_two_readings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_two_readings
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_tip_ancestor_mem
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_genesis_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_genesis_agreement
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_tip_ancestor_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_tip_ancestor_mem
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_shared_prefix_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_shared_prefix_sharp
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_shared_prefix_symmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_shared_prefix_symmetric
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety_gen
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety_timed

-- I6 symbolic corollaries (finality, per-mode timed liveness, ever-on / no-lookback safety)
/-- info: 'MoltPetit.Model.symbolic_timed_safety_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_safety_finality_cross
/-- info: 'MoltPetit.Model.symbolic_liveness_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_finality
/-- info: 'MoltPetit.Model.symbolic_liveness_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_finality_cross
/-- info: 'MoltPetit.Model.symbolic_timed_run_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_run_finality
/-- info: 'MoltPetit.Model.symbolic_timed_run_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_run_finality_cross
/-- info: 'MoltPetit.Model.symbolic_liveness_global_timed_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_global_timed_k
/-- info: 'MoltPetit.Model.symbolic_liveness_global_timed_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_global_timed_sched
/-- info: 'MoltPetit.Model.symbolic_liveness_global_timed_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_global_timed_lock
/-- info: 'MoltPetit.Model.symbolic_exposure_agreement_ever_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_agreement_ever_on
/-- info: 'MoltPetit.Model.symbolic_exposure_certified_agreement_ever_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_certified_agreement_ever_on
/-- info: 'MoltPetit.Model.symbolic_exposure_no_early_signing_ever_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_no_early_signing_ever_on

-- Extended non-vacuity witnesses (`MoltPetit.Model.SymbolicWitnessExt`)
/-- info: 'MoltPetit.Model.symWitnessMode1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode1
/-- info: 'MoltPetit.Model.symWitnessMode2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode2
/-- info: 'MoltPetit.Model.symWitnessMode3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode3
/-- info: 'MoltPetit.Model.symWitnessMode1_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode1_nonvacuous
/-- info: 'MoltPetit.Model.symWitnessMode2_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode2_nonvacuous
/-- info: 'MoltPetit.Model.symWitnessMode3_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessMode3_nonvacuous
/-- info: 'MoltPetit.Model.twoSc_validK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoSc_validK
/-- info: 'MoltPetit.Model.twoSc_validSched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoSc_validSched
/-- info: 'MoltPetit.Model.twoSc_validLock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoSc_validLock
/-- info: 'MoltPetit.Model.twoSc_signedAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoSc_signedAt
/-- info: 'MoltPetit.Model.symRot_witness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symRot_witness_nonvacuous
/-- info: 'MoltPetit.Model.twoTsSc_sigsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoTsSc_sigsOk
/-- info: 'MoltPetit.Model.twoTsSc_idsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoTsSc_idsOk
/-- info: 'MoltPetit.Model.twoTsB1_tsFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoTsB1_tsFormed
/-- info: 'MoltPetit.Model.twoTsB2_tsFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoTsB2_tsFormed
/-- info: 'MoltPetit.Model.twoTsSc_signedAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.twoTsSc_signedAt
/-- info: 'MoltPetit.Model.symTS_witness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symTS_witness_nonvacuous
/-- info: 'MoltPetit.Model.lockForkBlk_hashed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockForkBlk_hashed
/-- info: 'MoltPetit.Model.lockForkBlk_not_symFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockForkBlk_not_symFormed
/-- info: 'MoltPetit.Model.lockForkChain_hashed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockForkChain_hashed
/-- info: 'MoltPetit.Model.symTwoBlockSchedExec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symTwoBlockSchedExec
/-- info: 'MoltPetit.Model.schedCert_groundedHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.schedCert_groundedHistory
/-- info: 'MoltPetit.Model.symSchedExposureCert_witness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symSchedExposureCert_witness_nonvacuous

-- Joint non-vacuity witnesses (`MoltPetit.Model.SymbolicWitnessJoint`)
/-- info: 'MoltPetit.Model.symbolic_ts_timed_certified_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_ts_timed_certified_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_ts_deployed_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_ts_deployed_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_keyrot_loss_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_keyrot_loss_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_loss_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_loss_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_sched_loss_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_loss_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_agreement_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_suffix_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_certified_suffix_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_certified_suffix_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_certified_suffix_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_certified_history_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_certified_history_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_two_readings_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_two_readings_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_recent_tip_ancestor_mem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_recent_tip_ancestor_mem_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_genesis_agreement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_genesis_agreement_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_recent_tip_ancestor_mem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_recent_tip_ancestor_mem_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_shared_prefix_sharp_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_shared_prefix_sharp_witness
/-- info: 'MoltPetit.Model.symbolic_lockstepGen_shared_prefix_symmetric_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstepGen_shared_prefix_symmetric_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety_gen_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety_gen_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_client_safety_timed_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_client_safety_timed_witness
/-- info: 'MoltPetit.Model.symbolic_timed_safety_finality_cross_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_safety_finality_cross_witness
/-- info: 'MoltPetit.Model.symbolic_liveness_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_finality_witness
/-- info: 'MoltPetit.Model.symbolic_liveness_finality_cross_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_finality_cross_witness
/-- info: 'MoltPetit.Model.symbolic_timed_run_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_run_finality_witness
/-- info: 'MoltPetit.Model.symbolic_timed_run_finality_cross_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_run_finality_cross_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_agreement_ever_on_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_agreement_ever_on_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_certified_agreement_ever_on_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_certified_agreement_ever_on_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_no_early_signing_ever_on_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_no_early_signing_ever_on_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_certified_agreement_on_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_certified_agreement_on_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_agreement_on_h1_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_agreement_on_h1_witness
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_certified_agreement_h1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_certified_agreement_h1_witness
/-- info: 'MoltPetit.Model.symbolic_timed_safety_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_safety_finality_witness
/-- info: 'MoltPetit.Model.lockstep_cert_gen_pinned_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_cert_gen_pinned_witness
/-- info: 'MoltPetit.Model.lockstep_declares_rosterGen_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_declares_rosterGen_witness
/-- info: 'MoltPetit.Model.lockstep_window_declares_rosterGen_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_window_declares_rosterGen_witness
/-- info: 'MoltPetit.Model.symbolic_exposure_agreement_theft_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_agreement_theft_witness
/-- info: 'MoltPetit.Model.symbolic_timed_light_client_finality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_light_client_finality_witness
/-- info: 'MoltPetit.Model.symbolic_keyrot_loss_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_keyrot_loss_finality_witness
/-- info: 'MoltPetit.Model.symbolic_lockstep_loss_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_lockstep_loss_finality_witness
/-- info: 'MoltPetit.Model.symbolic_sched_loss_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_loss_finality_witness
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_finality_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_finality_witness
/-- info: 'MoltPetit.Model.symbolic_sched_exposure_certified_finality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sched_exposure_certified_finality_witness
