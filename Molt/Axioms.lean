import Molt.Results
import Molt.Rotation
import Molt.ClientRule
import Molt.MaxSync
import Molt.Liveness
import Molt.LockstepGen
import Molt.LockstepCert
import Molt.CertClientRule
import Molt.SyncInduction
import Molt.KeyStealingTimedScope

/-!
# Axiom audit for the `Molt` headline theorems

Same discipline as `MoltPetit/Results/Axioms.lean`: a guarded
`#print axioms` per headline theorem, so `lake build Molt` fails if any
theorem ever picks up an axiom beyond the three classical ones. Extend
this file with every new headline theorem.
-/

-- Light-client safety (`thm:lc`).
/-- info: 'Molt.timed_light_client_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.timed_light_client_safety

-- Cross-time light-client finality by tip height (`thm:lc`).
/-- info: 'Molt.timed_light_client_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.timed_light_client_finality

-- Forged chains cannot run ahead of real time (`lem:forge`).
/-- info: 'Molt.no_early_signing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.no_early_signing

/-- info: 'Molt.exposure_agreement_ever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.exposure_agreement_ever

/-- info: 'Molt.exposure_no_early_signing_ever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.exposure_no_early_signing_ever

/-- info: 'Molt.ts_timed_certified_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.ts_timed_certified_agreement


-- Loss-only collapse, mode-2/3 census.
/-- info: 'Molt.badSched_lossOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Molt.badSched_lossOnly

-- Loss-only collapse, mode-3 exposure census.
/-- info: 'Molt.exposedSched_lossOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.exposedSched_lossOnly

-- Mode 1: the client refresh rule (not in the paper).
/-- info: 'Molt.client_refresh_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.client_refresh_rule

-- The deep anchor is nearby (mode 1).
/-- info: 'Molt.deep_block_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.deep_block_span

-- Mode 1 single-constant form: sync every n slots.
/-- info: 'Molt.stay_recent_client_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.stay_recent_client_safe

-- Mode 1 sync rule: confirmation depth fixed at n.
/-- info: 'Molt.sync_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sync_rule

-- Mode 1 sync rule, membership form: unequal tip heights.
/-- info: 'Molt.sync_rule_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sync_rule_mem

-- The pinning theorem, the mode-3 route (paper §6.3).
/-- info: 'Molt.lockstep_declares_rosterGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_declares_rosterGen

-- Retired-generation staleness (paper §6.3, mode 2).
/-- info: 'Molt.sched_oldkey_fork_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sched_oldkey_fork_stale

-- The maximum sync period, parametric in F (paper §6.3, mode 1).
/-- info: 'Molt.max_sync_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.max_sync_period

-- Seat-slot construction used by the census lemmas (paper §6.3, mode 1).
/-- info: 'Molt.producer_slot_in_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Molt.producer_slot_in_window

-- Floors never fall as the viewpoint advances (paper §6.3, mode 1).
/-- info: 'Molt.inForce_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Molt.inForce_mono

-- The census accumulates: healing never subtracts (paper §6.3, mode 1).
/-- info: 'Molt.census_accumulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.census_accumulates

-- A theft at-or-after a window charges the window (paper §6.3, mode 1).
/-- info: 'Molt.census_accumulates_later_thefts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.census_accumulates_later_thefts

-- Beyond the bound there is no budget to instantiate (paper §6.3, mode 1).
/-- info: 'Molt.no_budget_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.no_budget_beyond

-- Certificate-level forms, modes 1-2.
/-- info: 'Molt.keyrot_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.keyrot_recent_certified_suffix_agreement

/-- info: 'Molt.sched_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sched_recent_certified_suffix_agreement

-- Mode 2 membership form and chaining lemma.
/-- info: 'Molt.sched_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sched_recent_tip_ancestor_mem

/-- info: 'Molt.lockstep_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_recent_tip_ancestor_mem

/-- info: 'Molt.same_block_same_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Molt.same_block_same_prefix

-- Scheduled safety (mode 2; the paper's `thm:sched` cites `sched_exposure_agreement`).
/-- info: 'Molt.scheduled_client_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.scheduled_client_safety

-- Lockstep safety (`thm:lock`, mode 3).
/-- info: 'Molt.lockstep_client_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_client_safety



-- Liveness (`thm:live`).
/-- info: 'Molt.production_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.production_liveness

/-- info: 'Molt.global_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.global_liveness

-- Lockstep safety, per-generation census (`thm:lock-gen`, mode 3).
/-- info: 'Molt.lockstep_client_safety_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_client_safety_gen

-- Lockstep safety, timed form with credited erasure (paper §6.3, mode 3).
/-- info: 'Molt.lockstep_client_safety_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_client_safety_timed

-- Mode 3 certificate presentation & pinned counter (paper §6.3, mode 3).
/-- info: 'Molt.lockstep_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_recent_certified_suffix_agreement

/-- info: 'Molt.lockstep_cert_gen_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.lockstep_cert_gen_pinned

-- Mode 1 anchored certificate sync rule (paper §6.3, mode 1).
/-- info: 'Molt.cert_sync_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.cert_sync_rule

/-- info: 'Molt.keyrot_certified_suffix_agreement_anchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.keyrot_certified_suffix_agreement_anchored

-- Mode 1 sync induction over full chain (paper §6.3, mode 1).
/-- info: 'Molt.sync_induction_full_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Molt.sync_induction_full_chain

-- Obstruction witnesses for timed signature surfaces (`ass:rotation-honest`).
/-- info: 'Molt.badSched_single_key_safe_not_enough' does not depend on any axioms -/
#guard_msgs in
#print axioms Molt.badSched_single_key_safe_not_enough

