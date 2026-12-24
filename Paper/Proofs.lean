import MoltPetit.Model.Pass28
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.LivenessTightCorollaries
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.SymbolicWitness
import MoltPetit.Model.SymbolicWitnessExt
import MoltPetit.Model.SymbolicWitnessJoint
import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.SymbolicRotationBridge
import MoltPetit.TS.SymbolicTSBridge
import MoltPetit.TS.AttestsBridge
import Spec.Statements
import Spec.SymbolicCrypto256H
import Spec.SymbolicWire256H
import Molt
import Rust
import Rust.SymbolicSelectTimedH
import Rust.SymbolicSelectWireTimedH

/-!
# The paper's results, proved

Each result `xxx` that `paper/molt.tex` cites is the theorem
`MoltPaper.xxx : MoltPaper.thm_xxx` below, proved by the development's own
theorem. `tools/paper-check.sh` checks that every theorem the paper cites
appears here and depends on no axiom beyond `propext`, `Classical.choice`
and `Quot.sound`.
-/

namespace MoltPaper

theorem badSched_single_key_safe_not_enough : thm_badSched_single_key_safe_not_enough :=
  @MoltPetit.Model.badSched_single_key_safe_not_enough
theorem exposure_agreement_ever_on : thm_exposure_agreement_ever_on :=
  @MoltPetit.Model.exposure_agreement_ever_on
theorem exposure_agreement_on : thm_exposure_agreement_on :=
  @MoltPetit.Model.exposure_agreement_on
theorem exposure_certified_agreement_on : thm_exposure_certified_agreement_on :=
  @MoltPetit.Model.exposure_certified_agreement_on
theorem exposure_no_early_signing_ever_on : thm_exposure_no_early_signing_ever_on :=
  @MoltPetit.Model.exposure_no_early_signing_ever_on
theorem exposure_no_early_signing_on : thm_exposure_no_early_signing_on :=
  @MoltPetit.Model.exposure_no_early_signing_on
theorem global_liveness : thm_global_liveness :=
  @MoltPetit.Model.liveness_global
theorem global_liveness_sync : thm_global_liveness_sync :=
  @MoltPetit.Model.liveness_global_sync
theorem groundedCertLock_gen_of_tail : thm_groundedCertLock_gen_of_tail :=
  @MoltPetit.Model.groundedCertLock_gen_of_tail
theorem groundedCertLock_gen_unique : thm_groundedCertLock_gen_unique :=
  @MoltPetit.Model.groundedCertLock_gen_unique
theorem groundedCertK_history : thm_groundedCertK_history :=
  @MoltPetit.Model.groundedCertK_history
theorem groundedCertLock_history : thm_groundedCertLock_history :=
  @MoltPetit.Model.groundedCertLock_history
theorem groundedCertSched_history : thm_groundedCertSched_history :=
  @MoltPetit.Model.groundedCertSched_history
theorem groundedCert_history : thm_groundedCert_history :=
  @MoltPetit.Model.groundedCert_history
theorem keyrot_loss_agreement : thm_keyrot_loss_agreement :=
  @MoltPetit.Model.keyrot_loss_agreement
theorem keyrot_loss_finality : thm_keyrot_loss_finality :=
  @MoltPetit.Model.keyrot_loss_finality
theorem keyrot_loss_cross_agreement : thm_keyrot_loss_cross_agreement :=
  @MoltPetit.Model.keyrot_loss_cross_agreement
theorem keyrot_loss_finality_slot : thm_keyrot_loss_finality_slot :=
  @MoltPetit.Model.keyrot_loss_finality_slot
theorem liveness_produce_blockK : thm_liveness_produce_blockK :=
  @MoltPetit.Model.liveness_produce_blockK
theorem liveness_produce_blockK_sync : thm_liveness_produce_blockK_sync :=
  @MoltPetit.Model.liveness_produce_blockK_sync
theorem lockstepGen_recent_certified_history_agreement :
    thm_lockstepGen_recent_certified_history_agreement :=
  @MoltPetit.Model.lockstepGen_recent_certified_history_agreement
theorem lockstepGen_recent_certified_suffix_agreement : thm_lockstepGen_recent_certified_suffix_agreement :=
  @MoltPetit.Model.lockstepGen_recent_certified_suffix_agreement
theorem lockstep_cert_gen_pinned : thm_lockstep_cert_gen_pinned :=
  @MoltPetit.Model.lockstep_cert_gen_pinned
theorem lockstep_declares_rosterGen : thm_lockstep_declares_rosterGen :=
  @MoltPetit.Model.lockstep_declares_rosterGen
theorem lockstep_liveness_produce_block : thm_lockstep_liveness_produce_block :=
  @MoltPetit.Model.lockstep_liveness_produce_block
theorem lockstep_liveness_produce_block_sync : thm_lockstep_liveness_produce_block_sync :=
  @MoltPetit.Model.lockstep_liveness_produce_block_sync
theorem lockstep_loss_agreement : thm_lockstep_loss_agreement :=
  @MoltPetit.Model.lockstep_loss_agreement
theorem lockstep_loss_finality : thm_lockstep_loss_finality :=
  @MoltPetit.Model.lockstep_loss_finality
theorem lockstep_loss_cross_agreement : thm_lockstep_loss_cross_agreement :=
  @MoltPetit.Model.lockstep_loss_cross_agreement
theorem lockstep_loss_finality_slot : thm_lockstep_loss_finality_slot :=
  @MoltPetit.Model.lockstep_loss_finality_slot
theorem lockstep_recent_certified_history_agreement :
    thm_lockstep_recent_certified_history_agreement :=
  @MoltPetit.Model.lockstep_recent_certified_history_agreement
theorem lockstep_recent_certified_suffix_agreement : thm_lockstep_recent_certified_suffix_agreement :=
  @MoltPetit.Model.lockstep_recent_certified_suffix_agreement
theorem lockstep_recent_tip_ancestor_mem : thm_lockstep_recent_tip_ancestor_mem :=
  @MoltPetit.Model.lockstep_recent_tip_ancestor_mem
theorem no_early_signing : thm_no_early_signing :=
  @MoltPetit.Model.exposure_no_early_signing_on
theorem production_liveness : thm_production_liveness :=
  @MoltPetit.Model.liveness_produce_block
theorem production_liveness_sync : thm_production_liveness_sync :=
  @MoltPetit.Model.production_liveness_sync
theorem same_block_same_prefix : thm_same_block_same_prefix :=
  @MoltPetit.Model.same_block_same_prefix
theorem sched_exposure_agreement : thm_sched_exposure_agreement :=
  @MoltPetit.Model.sched_exposure_agreement
theorem sched_exposure_finality : thm_sched_exposure_finality :=
  @MoltPetit.Model.sched_exposure_finality
theorem sched_exposure_cross_agreement : thm_sched_exposure_cross_agreement :=
  @MoltPetit.Model.sched_exposure_cross_agreement
theorem sched_exposure_finality_slot : thm_sched_exposure_finality_slot :=
  @MoltPetit.Model.sched_exposure_finality_slot
theorem sched_exposure_certified_agreement : thm_sched_exposure_certified_agreement :=
  @MoltPetit.Model.sched_exposure_certified_agreement
theorem sched_exposure_certified_finality : thm_sched_exposure_certified_finality :=
  @MoltPetit.Model.sched_exposure_certified_finality
theorem sched_exposure_certified_cross_agreement : thm_sched_exposure_certified_cross_agreement :=
  @MoltPetit.Model.sched_exposure_certified_cross_agreement
theorem sched_exposure_certified_finality_slot : thm_sched_exposure_certified_finality_slot :=
  @MoltPetit.Model.sched_exposure_certified_finality_slot
theorem sched_liveness_produce_block : thm_sched_liveness_produce_block :=
  @MoltPetit.Model.sched_liveness_produce_block
theorem sched_liveness_produce_block_sync : thm_sched_liveness_produce_block_sync :=
  @MoltPetit.Model.sched_liveness_produce_block_sync
theorem sched_loss_agreement : thm_sched_loss_agreement :=
  @MoltPetit.Model.sched_loss_agreement
theorem sched_loss_finality : thm_sched_loss_finality :=
  @MoltPetit.Model.sched_loss_finality
theorem sched_loss_cross_agreement : thm_sched_loss_cross_agreement :=
  @MoltPetit.Model.sched_loss_cross_agreement
theorem sched_loss_finality_slot : thm_sched_loss_finality_slot :=
  @MoltPetit.Model.sched_loss_finality_slot
theorem sched_oldkey_fork_stale : thm_sched_oldkey_fork_stale :=
  @MoltPetit.Model.sched_oldkey_fork_stale
theorem ts_timed_certified_agreement : thm_ts_timed_certified_agreement :=
  @MoltPetit.Model.ts_timed_certified_agreement
theorem ts_timed_certified_finality : thm_ts_timed_certified_finality :=
  @MoltPetit.Model.ts_timed_certified_finality
theorem ts_timed_certified_cross_agreement : thm_ts_timed_certified_cross_agreement :=
  @MoltPetit.Model.ts_timed_certified_cross_agreement
theorem ts_timed_certified_finality_slot : thm_ts_timed_certified_finality_slot :=
  @MoltPetit.Model.ts_timed_certified_finality_slot
theorem ts_validateSuffixK_sound : thm_ts_validateSuffixK_sound :=
  @MoltPetit.Model.ts_validateSuffixK_sound
theorem window_shared_prefix : thm_window_shared_prefix :=
  @MoltPetit.Model.window_shared_prefix
theorem LockstepPackage.toGen : LockstepPackage.thm_toGen :=
  @MoltPetit.Model.LockstepPackage.toGen
theorem LockstepPackageTimed.toGen : LockstepPackageTimed.thm_toGen :=
  @MoltPetit.Model.LockstepPackageTimed.toGen'
theorem LockstepPackage.toGen_of_low : LockstepPackage.thm_toGen_of_low :=
  @MoltPetit.Model.LockstepPackage.toGen_of_low
theorem genBound_of_preRetirementBound : thm_genBound_of_preRetirementBound :=
  @MoltPetit.Model.genBound_of_preRetirementBound
theorem lockstepGen_recent_genesis_agreement : thm_lockstepGen_recent_genesis_agreement :=
  @MoltPetit.Model.lockstepGen_recent_genesis_agreement
theorem lockstepGen_recent_tip_ancestor_mem : thm_lockstepGen_recent_tip_ancestor_mem :=
  @MoltPetit.Model.lockstepGen_recent_tip_ancestor_mem
theorem lockstepGen_shared_prefix_sharp : thm_lockstepGen_shared_prefix_sharp :=
  @MoltPetit.Model.lockstepGen_shared_prefix_sharp
theorem lockstepGen_shared_prefix_symmetric : thm_lockstepGen_shared_prefix_symmetric :=
  @MoltPetit.Model.lockstepGen_shared_prefix_symmetric
theorem lockstep_window_declares_rosterGen : thm_lockstep_window_declares_rosterGen :=
  @MoltPetit.Model.lockstep_window_declares_rosterGen
theorem slot_time_necessary : thm_slot_time_necessary :=
  @MoltPetit.Model.ProverTiming.recommended_slot_necessary
theorem slot_time_sufficient : thm_slot_time_sufficient :=
  @MoltPetit.Model.ProverTiming.recommended_slot_sufficient
theorem badSched_lossOnly : thm_badSched_lossOnly :=
  @Molt.badSched_lossOnly
theorem lockstep_client_safety : thm_lockstep_client_safety := by
  simpa only [Molt.validSignedChainLock_eq_core, Molt.stripSigs_eq_core, Molt.blockAt?_eq_core] using @Molt.lockstep_client_safety
theorem lockstep_client_safety_gen : thm_lockstep_client_safety_gen := by
  simpa only [Molt.validSignedChainLock_eq_core, Molt.stripSigs_eq_core, Molt.blockAt?_eq_core] using @Molt.lockstep_client_safety_gen
theorem lockstep_client_safety_timed : thm_lockstep_client_safety_timed := by
  simpa only [Molt.validSignedChainLock_eq_core, Molt.stripSigs_eq_core, Molt.blockAt?_eq_core] using @Molt.lockstep_client_safety_timed
theorem timed_light_client_safety : thm_timed_light_client_safety :=
  @MoltPetit.Model.exposure_certified_agreement_on
theorem timed_light_client_finality : thm_timed_light_client_finality :=
  @MoltPetit.Model.exposure_certified_finality_on
theorem timed_light_client_cross_agreement : thm_timed_light_client_cross_agreement :=
  @MoltPetit.Model.exposure_certified_cross_agreement_on
theorem timed_light_client_finality_slot : thm_timed_light_client_finality_slot :=
  @MoltPetit.Model.exposure_certified_finality_slot_on
theorem rust_timed_certified_agreement : thm_rust_timed_certified_agreement :=
  @Rust.rust_timed_certified_agreement
theorem rust_timed_certified_finality : thm_rust_timed_certified_finality :=
  @Rust.rust_timed_certified_finality
theorem rust_timed_certified_cross_agreement : thm_rust_timed_certified_cross_agreement :=
  @Rust.rust_timed_certified_cross_agreement
theorem rust_timed_certified_finality_slot : thm_rust_timed_certified_finality_slot :=
  @Rust.rust_timed_certified_finality_slot
theorem rust_valid_chain_k_sound : thm_rust_valid_chain_k_sound :=
  @Rust.rust_valid_chain_k_sound
theorem rust_valid_chain_sound : thm_rust_valid_chain_sound :=
  @Rust.rust_valid_chain_sound
theorem valid_chain_be_validChain : thm_valid_chain_be_validChain :=
  @Rust.valid_chain_be_validChain
theorem validate_suffix_k_sound : thm_validate_suffix_k_sound :=
  @Rust.validate_suffix_k_sound
theorem cert_fold_k_sound : thm_cert_fold_k_sound :=
  @Rust.cert_fold_k_sound
theorem cert_fold_sched_sound : thm_cert_fold_sched_sound :=
  @Rust.cert_fold_sched_sound
theorem cert_fold_lock_sound : thm_cert_fold_lock_sound :=
  @Rust.cert_fold_lock_sound
theorem cert_fold_k_client : thm_cert_fold_k_client :=
  @Rust.cert_fold_k_client
theorem cert_fold_sched_client : thm_cert_fold_sched_client :=
  @Rust.cert_fold_sched_client
theorem cert_fold_lock_client : thm_cert_fold_lock_client :=
  @Rust.cert_fold_lock_client


theorem validChain_snoc : thm_validChain_snoc :=
  @MoltPetit.Model.validChain_snoc
theorem exposure_certified_agreement_ever_on : thm_exposure_certified_agreement_ever_on :=
  @MoltPetit.Model.exposure_certified_agreement_ever_on

theorem lockstepGen_recent_certified_history_agreement_two_readings :
    thm_lockstepGen_recent_certified_history_agreement_two_readings :=
  @MoltPetit.Model.lockstepGen_recent_certified_history_agreement_two_readings


theorem valid_chain_be_complete : thm_valid_chain_be_complete :=
  @Rust.valid_chain_be_complete
theorem cert_fold_k_complete : thm_cert_fold_k_complete :=
  @Rust.cert_fold_k_complete
theorem cert_fold_sched_complete : thm_cert_fold_sched_complete :=
  @Rust.cert_fold_sched_complete
theorem cert_fold_lock_complete : thm_cert_fold_lock_complete :=
  @Rust.cert_fold_lock_complete
theorem rust_deployed_agreement : thm_rust_deployed_agreement :=
  @Rust.rust_deployed_agreement
theorem rust_deployed_finality : thm_rust_deployed_finality :=
  @Rust.rust_deployed_finality
theorem rust_deployed_cross_agreement : thm_rust_deployed_cross_agreement :=
  @Rust.rust_deployed_cross_agreement
theorem rust_deployed_finality_slot : thm_rust_deployed_finality_slot :=
  @Rust.rust_deployed_finality_slot
theorem rust_deployed_k_agreement : thm_rust_deployed_k_agreement :=
  @Rust.rust_deployed_k_agreement
theorem rust_deployed_k_finality : thm_rust_deployed_k_finality :=
  @Rust.rust_deployed_k_finality
theorem rust_deployed_k_cross_agreement : thm_rust_deployed_k_cross_agreement :=
  @Rust.rust_deployed_k_cross_agreement
theorem rust_deployed_k_finality_slot : thm_rust_deployed_k_finality_slot :=
  @Rust.rust_deployed_k_finality_slot
theorem rust_deployed_sched_agreement : thm_rust_deployed_sched_agreement :=
  @Rust.rust_deployed_sched_agreement
theorem rust_deployed_sched_finality : thm_rust_deployed_sched_finality :=
  @Rust.rust_deployed_sched_finality
theorem rust_deployed_sched_cross_agreement : thm_rust_deployed_sched_cross_agreement :=
  @Rust.rust_deployed_sched_cross_agreement
theorem rust_deployed_sched_finality_slot : thm_rust_deployed_sched_finality_slot :=
  @Rust.rust_deployed_sched_finality_slot
theorem rust_deployed_lock_agreement : thm_rust_deployed_lock_agreement :=
  @Rust.rust_deployed_lock_agreement
theorem rust_deployed_lock_timed_agreement : thm_rust_deployed_lock_timed_agreement :=
  @Rust.rust_deployed_lock_timed_agreement
theorem rust_deployed_lock_lifetime_agreement : thm_rust_deployed_lock_lifetime_agreement :=
  @Rust.rust_deployed_lock_lifetime_agreement
theorem rust_deployed_sched_loss_agreement : thm_rust_deployed_sched_loss_agreement :=
  @Rust.rust_deployed_sched_loss_agreement
theorem rust_deployed_sched_loss_finality : thm_rust_deployed_sched_loss_finality :=
  @Rust.rust_deployed_sched_loss_finality
theorem rust_deployed_sched_loss_cross_agreement : thm_rust_deployed_sched_loss_cross_agreement :=
  @Rust.rust_deployed_sched_loss_cross_agreement
theorem rust_deployed_sched_loss_finality_slot : thm_rust_deployed_sched_loss_finality_slot :=
  @Rust.rust_deployed_sched_loss_finality_slot
theorem rust_deployed_lock_loss_agreement : thm_rust_deployed_lock_loss_agreement :=
  @Rust.rust_deployed_lock_loss_agreement
theorem rust_deployed_lock_loss_finality : thm_rust_deployed_lock_loss_finality :=
  @Rust.rust_deployed_lock_loss_finality
theorem rust_deployed_lock_loss_cross_agreement : thm_rust_deployed_lock_loss_cross_agreement :=
  @Rust.rust_deployed_lock_loss_cross_agreement
theorem rust_deployed_lock_loss_finality_slot : thm_rust_deployed_lock_loss_finality_slot :=
  @Rust.rust_deployed_lock_loss_finality_slot
theorem rust_deployed_no_early_signing : thm_rust_deployed_no_early_signing :=
  @Rust.rust_deployed_no_early_signing
theorem attestsK_core : thm_attestsK_core :=
  @Rust.attestsK_core
theorem attestsSched_core : thm_attestsSched_core :=
  @Rust.attestsSched_core
theorem attestsLock_core : thm_attestsLock_core :=
  @Rust.attestsLock_core
theorem rust_deployed_core_ks : thm_rust_deployed_core_ks :=
  @Rust.rust_deployed_core_ks
theorem rust_deployed_ks : thm_rust_deployed_ks :=
  @Rust.rust_deployed_ks
theorem rust_deployed_sched_ks : thm_rust_deployed_sched_ks :=
  @Rust.rust_deployed_sched_ks
theorem rust_deployed_lock_ks : thm_rust_deployed_lock_ks :=
  @Rust.rust_deployed_lock_ks
theorem rust_produce_block_deployed_live : thm_rust_produce_block_deployed_live :=
  @Rust.rust_produce_block_deployed_live
theorem ts_deployed_agreement : thm_ts_deployed_agreement :=
  @MoltPetit.Model.ts_deployed_agreement
theorem ts_deployed_finality : thm_ts_deployed_finality :=
  @MoltPetit.Model.ts_deployed_finality
theorem ts_deployed_cross_agreement : thm_ts_deployed_cross_agreement :=
  @MoltPetit.Model.ts_deployed_cross_agreement
theorem ts_deployed_finality_slot : thm_ts_deployed_finality_slot :=
  @MoltPetit.Model.ts_deployed_finality_slot
theorem ts_deployed_state_agreement : thm_ts_deployed_state_agreement :=
  @MoltPetit.Model.ts_deployed_attests_agreement
theorem ts_deployed_state_finality : thm_ts_deployed_state_finality :=
  @MoltPetit.Model.ts_deployed_attests_finality
theorem ts_deployed_state_cross_agreement : thm_ts_deployed_state_cross_agreement :=
  @MoltPetit.Model.ts_deployed_attests_cross_agreement
theorem ts_deployed_state_finality_slot : thm_ts_deployed_state_finality_slot :=
  @MoltPetit.Model.ts_deployed_attests_finality_slot

theorem liveness_produce_signed_block : thm_liveness_produce_signed_block :=
  @MoltPetit.Model.liveness_produce_signed_block
theorem liveness_produce_signed_block_sync : thm_liveness_produce_signed_block_sync :=
  @MoltPetit.Model.liveness_produce_signed_block_sync
theorem liveness_produce_signed_blockK : thm_liveness_produce_signed_blockK :=
  @MoltPetit.Model.liveness_produce_signed_blockK
theorem liveness_produce_signed_blockK_sync : thm_liveness_produce_signed_blockK_sync :=
  @MoltPetit.Model.liveness_produce_signed_blockK_sync
theorem sched_liveness_produce_signed_block : thm_sched_liveness_produce_signed_block :=
  @MoltPetit.Model.sched_liveness_produce_signed_block
theorem sched_liveness_produce_signed_block_sync : thm_sched_liveness_produce_signed_block_sync :=
  @MoltPetit.Model.sched_liveness_produce_signed_block_sync
theorem lockstep_liveness_produce_signed_block : thm_lockstep_liveness_produce_signed_block :=
  @MoltPetit.Model.lockstep_liveness_produce_signed_block
theorem lockstep_liveness_produce_signed_block_sync : thm_lockstep_liveness_produce_signed_block_sync :=
  @MoltPetit.Model.lockstep_liveness_produce_signed_block_sync
theorem rust_produce_block_deployed_live_budget : thm_rust_produce_block_deployed_live_budget :=
  @Rust.rust_produce_block_deployed_live_budget
theorem rust_produce_block_deployed_sched_live : thm_rust_produce_block_deployed_sched_live :=
  @Rust.rust_produce_block_deployed_sched_live
theorem rust_produce_block_deployed_lock_live : thm_rust_produce_block_deployed_lock_live :=
  @Rust.rust_produce_block_deployed_lock_live
theorem rust_produce_block_deployed_k_live : thm_rust_produce_block_deployed_k_live :=
  @Rust.rust_produce_block_deployed_k_live

theorem liveness_global_timed : thm_liveness_global_timed :=
  fun r hn hΔ hBudget t =>
    let ⟨hProd, hPost⟩ := MoltPetit.Model.liveness_global_timed r hn hΔ hBudget t
    ⟨fun ht hb => (hProd ht hb).2, hPost⟩

theorem liveness_global_timed_k : thm_liveness_global_timed_k :=
  fun r hn hΔ hBudget t =>
    let ⟨hProd, hPost⟩ := MoltPetit.Model.liveness_global_timed_k r hn hΔ hBudget t
    ⟨fun ht hb => (hProd ht hb).2, hPost⟩

theorem liveness_global_timed_sched : thm_liveness_global_timed_sched :=
  fun _ r hn hΔ hBudget t =>
    let ⟨hProd, hPost⟩ := MoltPetit.Model.liveness_global_timed_sched r hn hΔ hBudget t
    ⟨fun ht hb => (hProd ht hb).2, hPost⟩

theorem liveness_global_timed_lock : thm_liveness_global_timed_lock :=
  fun _ _ r hn hΔ hBudget t =>
    let ⟨hProd, hPost⟩ := MoltPetit.Model.liveness_global_timed_lock r hn hΔ hBudget t
    ⟨fun ht hb => (hProd ht hb).2, hPost⟩

theorem liveness_finality : thm_liveness_finality :=
  @MoltPetit.Model.liveness_finality

theorem liveness_finality_cross : thm_liveness_finality_cross :=
  @MoltPetit.Model.liveness_finality_cross

theorem timed_safety_finality : thm_timed_safety_finality :=
  @MoltPetit.Model.timed_safety_finality

theorem timed_safety_finality_cross : thm_timed_safety_finality_cross :=
  @MoltPetit.Model.timed_safety_finality_cross

theorem timed_run_finality : thm_timed_run_finality :=
  @MoltPetit.Model.timed_run_finality

theorem timed_run_finality_cross : thm_timed_run_finality_cross :=
  @MoltPetit.Model.timed_run_finality_cross

theorem not_liveness_global_timed_over_budget : thm_not_liveness_global_timed_over_budget :=
  @MoltPetit.Model.LivenessTight.not_liveness_global_timed_over_budget

theorem liveness_budget_tight : thm_liveness_budget_tight :=
  @MoltPetit.Model.LivenessTight.liveness_budget_tight

theorem liveness_budget_tight_inside_safety : thm_liveness_budget_tight_inside_safety :=
  @MoltPetit.Model.LivenessTight.liveness_budget_tight_inside_safety

theorem liveness_budget_tight_n7 : thm_liveness_budget_tight_n7 :=
  @MoltPetit.Model.LivenessTight.liveness_budget_tight_n7

theorem symbolic_liveness_global_timed : thm_symbolic_liveness_global_timed :=
  @MoltPetit.Model.symbolic_liveness_global_timed

theorem symbolic_timed_safety_finality : thm_symbolic_timed_safety_finality :=
  @MoltPetit.Model.symbolic_timed_safety_finality

theorem symbolic_exposure_agreement_on : thm_symbolic_exposure_agreement_on :=
  @MoltPetit.Model.symbolic_exposure_agreement_on

theorem symbolic_no_early_signing : thm_symbolic_no_early_signing :=
  @MoltPetit.Model.symbolic_no_early_signing

theorem symbolic_exposure_certified_agreement_on : thm_symbolic_exposure_certified_agreement_on :=
  @MoltPetit.Model.symbolic_exposure_certified_agreement_on

theorem symbolic_timed_light_client_finality : thm_symbolic_timed_light_client_finality :=
  @MoltPetit.Model.symbolic_timed_light_client_finality

theorem symbolic_sync_run_nonvacuous : thm_symbolic_sync_run_nonvacuous :=
  @MoltPetit.Model.symbolic_sync_run_nonvacuous

theorem symbolic_ts_timed_certified_agreement : thm_symbolic_ts_timed_certified_agreement :=
  @MoltPetit.Model.symbolic_ts_timed_certified_agreement

theorem symbolic_ts_deployed_agreement : thm_symbolic_ts_deployed_agreement :=
  @MoltPetit.Model.symbolic_ts_deployed_agreement

theorem symbolic_keyrot_loss_agreement : thm_symbolic_keyrot_loss_agreement :=
  @MoltPetit.Model.symbolic_keyrot_loss_agreement

theorem symbolic_keyrot_loss_finality : thm_symbolic_keyrot_loss_finality :=
  @MoltPetit.Model.symbolic_keyrot_loss_finality

theorem symbolic_lockstep_loss_agreement : thm_symbolic_lockstep_loss_agreement :=
  @MoltPetit.Model.symbolic_lockstep_loss_agreement

theorem symbolic_lockstep_loss_finality : thm_symbolic_lockstep_loss_finality :=
  @MoltPetit.Model.symbolic_lockstep_loss_finality

theorem symbolic_sched_loss_agreement : thm_symbolic_sched_loss_agreement :=
  @MoltPetit.Model.symbolic_sched_loss_agreement

theorem symbolic_sched_loss_finality : thm_symbolic_sched_loss_finality :=
  @MoltPetit.Model.symbolic_sched_loss_finality

theorem symbolic_sched_exposure_agreement : thm_symbolic_sched_exposure_agreement :=
  @MoltPetit.Model.symbolic_sched_exposure_agreement

theorem symbolic_sched_exposure_finality : thm_symbolic_sched_exposure_finality :=
  @MoltPetit.Model.symbolic_sched_exposure_finality

theorem symbolic_sched_exposure_certified_agreement : thm_symbolic_sched_exposure_certified_agreement :=
  @MoltPetit.Model.symbolic_sched_exposure_certified_agreement

theorem symbolic_sched_exposure_certified_finality : thm_symbolic_sched_exposure_certified_finality :=
  @MoltPetit.Model.symbolic_sched_exposure_certified_finality

theorem symbolic_lockstepGen_recent_certified_suffix_agreement : thm_symbolic_lockstepGen_recent_certified_suffix_agreement :=
  @MoltPetit.Model.symbolic_lockstepGen_recent_certified_suffix_agreement

theorem symbolic_lockstep_recent_certified_suffix_agreement : thm_symbolic_lockstep_recent_certified_suffix_agreement :=
  @MoltPetit.Model.symbolic_lockstep_recent_certified_suffix_agreement

theorem symbolic_lockstep_recent_certified_history_agreement : thm_symbolic_lockstep_recent_certified_history_agreement :=
  @MoltPetit.Model.symbolic_lockstep_recent_certified_history_agreement

theorem symbolic_lockstepGen_recent_certified_history_agreement : thm_symbolic_lockstepGen_recent_certified_history_agreement :=
  @MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement

theorem symbolic_lockstepGen_recent_certified_history_agreement_two_readings : thm_symbolic_lockstepGen_recent_certified_history_agreement_two_readings :=
  @MoltPetit.Model.symbolic_lockstepGen_recent_certified_history_agreement_two_readings

theorem symbolic_lockstep_recent_tip_ancestor_mem : thm_symbolic_lockstep_recent_tip_ancestor_mem :=
  @MoltPetit.Model.symbolic_lockstep_recent_tip_ancestor_mem

theorem symbolic_lockstepGen_recent_genesis_agreement : thm_symbolic_lockstepGen_recent_genesis_agreement :=
  @MoltPetit.Model.symbolic_lockstepGen_recent_genesis_agreement

theorem symbolic_lockstepGen_recent_tip_ancestor_mem : thm_symbolic_lockstepGen_recent_tip_ancestor_mem :=
  @MoltPetit.Model.symbolic_lockstepGen_recent_tip_ancestor_mem

theorem symbolic_lockstepGen_shared_prefix_sharp : thm_symbolic_lockstepGen_shared_prefix_sharp :=
  @MoltPetit.Model.symbolic_lockstepGen_shared_prefix_sharp

theorem symbolic_lockstepGen_shared_prefix_symmetric : thm_symbolic_lockstepGen_shared_prefix_symmetric :=
  @MoltPetit.Model.symbolic_lockstepGen_shared_prefix_symmetric

theorem symbolic_lockstep_client_safety : thm_symbolic_lockstep_client_safety :=
  @MoltPetit.Model.symbolic_lockstep_client_safety

theorem symbolic_lockstep_client_safety_gen : thm_symbolic_lockstep_client_safety_gen :=
  @MoltPetit.Model.symbolic_lockstep_client_safety_gen

theorem symbolic_lockstep_client_safety_timed : thm_symbolic_lockstep_client_safety_timed :=
  @MoltPetit.Model.symbolic_lockstep_client_safety_timed

theorem symbolic_timed_safety_finality_cross : thm_symbolic_timed_safety_finality_cross :=
  @MoltPetit.Model.symbolic_timed_safety_finality_cross

theorem symbolic_liveness_finality : thm_symbolic_liveness_finality :=
  @MoltPetit.Model.symbolic_liveness_finality

theorem symbolic_liveness_finality_cross : thm_symbolic_liveness_finality_cross :=
  @MoltPetit.Model.symbolic_liveness_finality_cross

theorem symbolic_timed_run_finality : thm_symbolic_timed_run_finality :=
  @MoltPetit.Model.symbolic_timed_run_finality

theorem symbolic_timed_run_finality_cross : thm_symbolic_timed_run_finality_cross :=
  @MoltPetit.Model.symbolic_timed_run_finality_cross

theorem symbolic_liveness_global_timed_k : thm_symbolic_liveness_global_timed_k :=
  @MoltPetit.Model.symbolic_liveness_global_timed_k

theorem symbolic_liveness_global_timed_sched : thm_symbolic_liveness_global_timed_sched :=
  @MoltPetit.Model.symbolic_liveness_global_timed_sched

theorem symbolic_liveness_global_timed_lock : thm_symbolic_liveness_global_timed_lock :=
  @MoltPetit.Model.symbolic_liveness_global_timed_lock

theorem symbolic_exposure_agreement_ever_on : thm_symbolic_exposure_agreement_ever_on :=
  @MoltPetit.Model.symbolic_exposure_agreement_ever_on

theorem symbolic_exposure_certified_agreement_ever_on : thm_symbolic_exposure_certified_agreement_ever_on :=
  @MoltPetit.Model.symbolic_exposure_certified_agreement_ever_on

theorem symbolic_exposure_no_early_signing_ever_on : thm_symbolic_exposure_no_early_signing_ever_on :=
  @MoltPetit.Model.symbolic_exposure_no_early_signing_ever_on

-- BEGIN SYMBOLIC-256 (WP5)
theorem symbolic_rust_timed_certified_agreement : thm_symbolic_rust_timed_certified_agreement :=
  @Rust.symbolic_rust_timed_certified_agreement

theorem symbolic_rust_deployed_agreement : thm_symbolic_rust_deployed_agreement :=
  @Rust.symbolic_rust_deployed_agreement

theorem symbolic_rust_deployed_finality : thm_symbolic_rust_deployed_finality :=
  @Rust.symbolic_rust_deployed_finality

theorem symbolic_rust_deployed_k_agreement : thm_symbolic_rust_deployed_k_agreement :=
  @Rust.symbolic_rust_deployed_k_agreement

theorem symbolic_rust_deployed_k_finality : thm_symbolic_rust_deployed_k_finality :=
  @Rust.symbolic_rust_deployed_k_finality

theorem symbolic_rust_deployed_sched_agreement : thm_symbolic_rust_deployed_sched_agreement :=
  @Rust.symbolic_rust_deployed_sched_agreement

theorem symbolic_rust_deployed_sched_finality : thm_symbolic_rust_deployed_sched_finality :=
  @Rust.symbolic_rust_deployed_sched_finality

theorem symbolic_rust_deployed_sched_loss_agreement : thm_symbolic_rust_deployed_sched_loss_agreement :=
  @Rust.symbolic_rust_deployed_sched_loss_agreement

theorem symbolic_rust_deployed_sched_loss_finality : thm_symbolic_rust_deployed_sched_loss_finality :=
  @Rust.symbolic_rust_deployed_sched_loss_finality

theorem symbolic_rust_deployed_lock_loss_agreement : thm_symbolic_rust_deployed_lock_loss_agreement :=
  @Rust.symbolic_rust_deployed_lock_loss_agreement

theorem symbolic_rust_deployed_lock_loss_finality : thm_symbolic_rust_deployed_lock_loss_finality :=
  @Rust.symbolic_rust_deployed_lock_loss_finality

theorem symbolic_rust_deployed_no_early_signing : thm_symbolic_rust_deployed_no_early_signing :=
  @Rust.symbolic_rust_deployed_no_early_signing

theorem symbolic_rust_select_chain_timed_safety_finality :
    thm_symbolic_rust_select_chain_timed_safety_finality :=
  @Rust.symbolic_rust_select_chain_timed_safety_finality

theorem symbolic_ts_deployed_state_agreement : thm_symbolic_ts_deployed_state_agreement :=
  @Rust.symbolic_ts_deployed_state_agreement

theorem symbolic_rust_deployed_lock_agreement : thm_symbolic_rust_deployed_lock_agreement :=
  @Rust.symbolic_rust_deployed_lock_agreement

theorem symbolic_rust_deployed_lock_timed_agreement : thm_symbolic_rust_deployed_lock_timed_agreement :=
  @Rust.symbolic_rust_deployed_lock_timed_agreement

theorem symbolic_rust_deployed_lock_lifetime_agreement :
    thm_symbolic_rust_deployed_lock_lifetime_agreement :=
  @Rust.symbolic_rust_deployed_lock_lifetime_agreement
-- END SYMBOLIC-256 (WP5)

-- BEGIN SYMBOLIC-256H (SYM2G)
theorem symbolic_rust_select_chain_timed_liveness :
    thm_symbolic_rust_select_chain_timed_liveness :=
  @Rust.symbolic_rust_select_chain_timed_liveness

theorem symbolic_rust_select_chain_timed_finality :
    thm_symbolic_rust_select_chain_timed_finality :=
  @Rust.symbolic_rust_select_chain_timed_finality

theorem symbolic_rust_select_signed_chain_timed_liveness :
    thm_symbolic_rust_select_signed_chain_timed_liveness :=
  @Rust.symbolic_rust_select_signed_chain_timed_liveness
-- END SYMBOLIC-256H (SYM2G)

-- BEGIN SYMBOLIC-WIRE-256H
theorem symbolic_rust_select_wire_chain_timed_liveness :
    thm_symbolic_rust_select_wire_chain_timed_liveness :=
  @Rust.thm_symbolic_rust_select_wire_chain_timed_liveness

theorem symbolic_rust_select_wire_chain_timed_finality :
    thm_symbolic_rust_select_wire_chain_timed_finality :=
  @Rust.symbolic_rust_select_wire_chain_timed_finality
-- END SYMBOLIC-WIRE-256H

-- BEGIN LOCKSTEP-THEFT
theorem lockstep_theft_finality : thm_lockstep_theft_finality :=
  @MoltPetit.Model.lockstep_theft_finality

theorem lockstep_theft_certified_finality : thm_lockstep_theft_certified_finality :=
  @MoltPetit.Model.lockstep_theft_certified_finality

theorem rust_deployed_lock_theft_finality : thm_rust_deployed_lock_theft_finality :=
  @Rust.rust_deployed_lock_theft_finality

/-- info: 'MoltPaper.lockstep_theft_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPaper.lockstep_theft_finality

/-- info: 'MoltPaper.lockstep_theft_certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPaper.lockstep_theft_certified_finality

/-- info: 'MoltPaper.rust_deployed_lock_theft_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPaper.rust_deployed_lock_theft_finality
-- END LOCKSTEP-THEFT

end MoltPaper
