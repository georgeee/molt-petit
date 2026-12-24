import MoltPetit.Results.Results
import MoltPetit.TS.Results
import MoltPetit.Model.Liveness
import MoltPetit.Model.Safety
import MoltPetit.Model.KeyIndex
import MoltPetit.Model.KeyRotation
import MoltPetit.Model.KeyStealing
import MoltPetit.Model.KeyStealingSafety
import MoltPetit.Model.KeyStealingUnique
import MoltPetit.Results.KeyStealingResults
import MoltPetit.Model.KeyStealingCert
import MoltPetit.Model.KeyRotationLiveness
import MoltPetit.Model.KeyStealingBudget
import MoltPetit.Model.KeyStealingLongRange
import MoltPetit.TS.BridgeK
import MoltPetit.Model.KeyStealingSchedule
import MoltPetit.Results.KeyStealingScheduleResults
import MoltPetit.Model.KeyStealingLockstep
import MoltPetit.Model.KeyStealingHorizonCore
import MoltPetit.Model.KeyStealingHorizon
import MoltPetit.Model.KeyStealingScheduleCert
import MoltPetit.Model.KeyStealingScheduleBudget
import MoltPetit.Model.KeyStealingScheduleHorizon
import MoltPetit.Model.KeyStealingScheduleTimed
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.LivenessTightCorollaries
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.SymbolicWitness

/-!
# Axiom audit — model and TypeScript results

Most headline theorems are checked here against Lean's axioms (additional
results are audited in `MoltPetit/Results/AxiomsLockstepGen.lean`,
`MoltPetit/Results/AxiomsKeyStealingTimedScope.lean`, and `Molt/Axioms*.lean`).
Each `#guard_msgs`-wrapped `#print axioms` makes the build **fail** if the
theorem ever comes to depend on anything beyond the three classical axioms
`propext`, `Classical.choice`, `Quot.sound` — in particular it would catch a
stray `native_decide` (`Lean.ofReduceBool`) or a `Float`/`sorry` leak (the
Aeneas runtime model carries `sorry`s in unrelated `Std` lemmas; the guards
confirm none reach our results). This is the machine-checked form of the paper's
axiom-hygiene claim. The Rust path is audited in `Rust/Axioms.lean`.
-/

-- Safety core
/-- info: 'MoltPetit.Model.no_deep_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.no_deep_fork
/-- info: 'MoltPetit.Model.deep_block_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.deep_block_agreement

-- Light-client safety — TypeScript corollaries (`thm:lc` untimed)
/-- info: 'MoltPetit.Model.ts_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.ts_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_recent_tip_ancestor_mem
/-- info: 'MoltPetit.Model.ts_recent_produced_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_recent_produced_tip_ancestor_agreement


-- Liveness — production succeeds (`thm:live`)
/-- info: 'MoltPetit.Model.liveness_produce_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_produce_block
/-- info: 'MoltPetit.Model.liveness_produce_signed_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_produce_signed_block

-- Global liveness (`thm:live`)
/-- info: 'MoltPetit.Model.liveness_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_global

-- Recommended slot time (`thm:live` / slot-time bound)
/-- info: 'MoltPetit.Model.ProverTiming.recommended_slot_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ProverTiming.recommended_slot_sufficient
/-- info: 'MoltPetit.Model.ProverTiming.recommended_slot_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ProverTiming.recommended_slot_necessary
/-- info: 'MoltPetit.Model.ProverTiming.backlog_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ProverTiming.backlog_diverges

-- Key-index extension (in-band consensus-maintained key rotation)
-- (A) no disagreement on the index of a finalized block
/-- info: 'MoltPetit.Model.deep_block_keyIndex_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.deep_block_keyIndex_agreement
-- (A) the in-band monotone-index rule is sound (no rollback within a chain)
/-- info: 'MoltPetit.Model.keyMonoOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyMonoOk_sound
-- (A) the per-producer floor never decreases as the chain grows (no rollback)
/-- info: 'MoltPetit.Model.keyFloor_le_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyFloor_le_extend
/-- info: 'MoltPetit.Model.block_keyIndex_le_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.block_keyIndex_le_floor
-- (B) the indexed validator is sound for the original ValidChain (safety transports)
/-- info: 'MoltPetit.Model.validChainK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.validChainK_sound
-- (B) per-settled-state reduction to the static index-blind registry
/-- info: 'MoltPetit.Model.indexed_reduces_to_static' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.indexed_reduces_to_static
/-- info: 'MoltPetit.Model.sigsOk_reduces_to_static' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.sigsOk_reduces_to_static

-- Mode 1 key rotation: the in-force index pin is a discharged validator
-- rule, and the pinned validator is still sound for `ValidChain`.
/-- info: 'MoltPetit.Model.validChainK'_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.validChainK'_sound
/-- info: 'MoltPetit.Model.validChainK'_pinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.validChainK'_pinned
-- the in-force-agreement core: keyFloor depends only on the producer's block-set,
-- so confirmed-prefix agreement pins the in-force index
/-- info: 'MoltPetit.Model.keyFloor_eq_of_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyFloor_eq_of_mem_iff
/-- info: 'MoltPetit.Model.inForce_agreement_of_confirmed_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.inForce_agreement_of_confirmed_eq
-- Confirmed-prefix agreement discharges the in-force agreement hypothesis:
-- `deep_block_shared` strengthens `deep_block_agreement` to membership;
-- `inForce_agreement` is then unconditional, so `badKeyrot` is a chain-independent slot predicate.
/-- info: 'MoltPetit.Model.deep_block_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.deep_block_shared
/-- info: 'MoltPetit.Model.confirmed_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.confirmed_mem_iff
/-- info: 'MoltPetit.Model.inForce_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.inForce_agreement
-- Signed layer: a rotated-out key is dead. An accepted index-pinned signed
-- chain verifies each block under its declared registry entry, whose version is never
-- below the in-force one (the ≤-pin); a block keyed to a rotated-out version is
-- rejected.
/-- info: 'MoltPetit.Model.rotated_key_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.rotated_key_dead
/-- info: 'MoltPetit.Model.rotated_index_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.rotated_index_rejected
-- Bounded safety core: `no_deep_fork`/`deep_block_shared` weakened to require
-- honest-slot uniqueness only up to the witness slot, plus `confirmed_mem_iff_le`:
-- with Δconf ≥ 2n and both chains carrying a block at the coexistence slot σ,
-- confirmed-prefix membership agrees using uniqueness only below σ
-- (minimal depth witnesses in the matured window), breaking the
-- finality↔uniqueness cycle by strong slot induction.
/-- info: 'MoltPetit.Model.strictSlots_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.strictSlots_unique
/-- info: 'MoltPetit.Model.block_in_minimal_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.block_in_minimal_window
/-- info: 'MoltPetit.Model.no_deep_fork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.no_deep_fork_le
/-- info: 'MoltPetit.Model.deep_block_shared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.deep_block_shared_le
/-- info: 'MoltPetit.Model.confirmed_mem_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.confirmed_mem_iff_le
-- Cross-chain honest-slot uniqueness derivation: the record of the two chains
-- under test, its id-injectivity from collision resistance, and
-- `honestSlotsUnique_keyrot`, given `VersionedUnforgeable`.
/-- info: 'MoltPetit.Model.chainInRecord_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.chainInRecord_left
/-- info: 'MoltPetit.Model.chainInRecord_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.chainInRecord_right
/-- info: 'MoltPetit.Model.idInjective_keyrot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.idInjective_keyrot
/-- info: 'MoltPetit.Model.honestSlotsUnique_keyrot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.honestSlotsUnique_keyrot
-- The index pin made load-bearing: VersionedUnforgeable is DERIVED from the primitive,
-- transparent registry-level EUF-CMA (KeyStealingEUFCMA) using the proven validator pin
-- rotated_key_dead — so the headline theorems rest on the minimal faithful crypto
-- assumption, with the pin genuinely used rather than silently assumed.
/-- info: 'MoltPetit.Model.versionedUnforgeable_of_keyStealingEUFCMA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.versionedUnforgeable_of_keyStealingEUFCMA
-- Mode 1 light-client deep-block agreement under key stealing:
-- combines the induced budget, `honestSlotsUnique_keyrot_horizon` (with `n ≤ Δconf`),
-- and `idInjective_keyrot` via `deep_block_agreement_of_height_depth` over `validSignedChainK'`.
/-- info: 'MoltPetit.Model.keyrot_deep_block_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_deep_block_agreement
-- verifier-facing form: the n-deep witnesses are discharged from chain length
/-- info: 'MoltPetit.Model.keyrot_deep_block_agreement_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_deep_block_agreement_of_length
-- Mode 1 tip-ancestor agreement under key stealing with `n ≤ Δconf`.
-- Two validSignedChainK' chains with recent equal-
-- height tips agree on the n-confirmed ancestor below each tip. Keyrot analogue of
-- ts_recent_tip_ancestor_agreement, stated over the signed pinned validator.
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_agreement
-- consistency form (unequal tip heights): the n-confirmed ancestor of the lower chain
-- is a member of the other chain too — keyrot analogue of ts_recent_tip_ancestor_mem.
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_mem
-- the loss-only adversary (Stolen := fun _ _ => False): losing a key grants no signing
-- power, so badKeyrotOn collapses to plain rent (badKeyrotOn_lossOnly) and carries no
-- chain argument. Prophylactic and loss-driven rotation are therefore anchor-free: a
-- plain rent budget, no H-IND, no key-leak horizon, no update mechanism.
/-- info: 'MoltPetit.Model.badKeyrotOn_lossOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.badKeyrotOn_lossOnly
/-- info: 'MoltPetit.Model.keyrot_lossonly_recent_tip_ancestor_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_lossonly_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.keyrot_lossonly_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_lossonly_recent_tip_ancestor_mem
-- genesis-or-signed coverage is not a free assumption: every block of an accepted
-- index-pinned signed chain carries a verifying signature (KeyStealingSigned), so the
-- final theorems discharge hSig/hSig' from the validator rather than assuming them.
/-- info: 'MoltPetit.Model.keyStealingSigned_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyStealingSigned_of_mem
-- The certificate wrapper (the constant-blocks light-client form under key theft +
-- n≤Δconf-gated rotation): GroundedCertK threads a per-producer floor through the
-- fold and gates each step on the monotone rule; on the reconstructed full chain the
-- ≤-pin is implied (inForcePinned_of_validChainK), sigsOk is rebuilt from blockwise
-- declared signatures, and the headline honours the reserved name — a light client
-- needs O(n) blocks (claim + floor snapshot + suffix) and a clock.
/-- info: 'MoltPetit.Model.inForcePinned_of_validChainK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.inForcePinned_of_validChainK
/-- info: 'MoltPetit.Model.keyMonoOk_append_of_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyMonoOk_append_of_from
/-- info: 'MoltPetit.Model.exists_signedChain_of_covered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MoltPetit.Model.exists_signedChain_of_covered
/-- info: 'MoltPetit.Model.groundedCertK_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.groundedCertK_history
/-- info: 'MoltPetit.Model.groundedCertK_suffix_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.groundedCertK_suffix_history
/-- info: 'MoltPetit.Model.keyrot_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_certified_suffix_agreement
-- The TypeScript validator now enforces the key-index rules at full-chain level:
-- validChainK (structure + density + monotone rule) is bridged to the model, from
-- which the ≤ in-force pin follows (inForcePinned_of_validChainK). The certificate-
-- boundary form (suffix vs claim-carried floor snapshot) awaits the claim-format
-- extension mirroring GroundedCertK.
/-- info: 'MoltPetit.Model.ts_keyMonoOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_keyMonoOk
/-- info: 'MoltPetit.Model.ts_validChainK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_validChainK_sound
-- Rotation liveness under the pinned validator: production succeeds AND the
-- extension passes `validChainK'` iff the declared version clears the producer's
-- chain floor; declaring below the floor is rejected.
/-- info: 'MoltPetit.Model.liveness_produce_blockK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_produce_blockK
/-- info: 'MoltPetit.Model.liveness_produce_signed_blockK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_produce_signed_blockK
/-- info: 'MoltPetit.Model.extension_rejected_below_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.extension_rejected_below_floor
-- Induced budget decomposed: the joint rent∨theft `ByzantineBounded` is derived
-- from a rent budget (R slots/window) + a theft rate (T exposed producers/window)
-- with R + T ≤ ⌊(n-1)/3⌋, via the union bound and per-window producer↔slot injection.
/-- info: 'MoltPetit.Model.badSlotsIn_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.badSlotsIn_union_le
/-- info: 'MoltPetit.Model.theftSlots_card_le_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.theftSlots_card_le_exposed
/-- info: 'MoltPetit.Model.induced_byzantine_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.induced_byzantine_bounded
-- Old-key forks are long-range: the ≤-pin forces a fork that carries a
-- rotated-out-key block Δconf past the announcement to exclude the announcement
-- (it branched strictly before it).
/-- info: 'MoltPetit.Model.oldkey_dead_after_confirmed_announcement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.oldkey_dead_after_confirmed_announcement
/-- info: 'MoltPetit.Model.recent_oldkey_fork_is_longrange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.recent_oldkey_fork_is_longrange
-- The TS certificate-boundary floor check: keyMonoFromTs (wire FloorList folded
-- through the suffix) agrees with the model keyMonoFrom under the snapshot's
-- denotation, and validateSuffixK yields exactly the suffix hypotheses of
-- keyrot_recent_certified_suffix_agreement. The wire contract (attest the pair
-- (claim, floors)) is documented on the model theorem.
/-- info: 'MoltPetit.Model.ts_keyMonoFromTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_keyMonoFromTs
/-- info: 'MoltPetit.Model.ts_validateSuffixK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.ts_validateSuffixK_sound
/-- info: 'MoltPetit.Model.keyMonoFrom_congr_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms MoltPetit.Model.keyMonoFrom_congr_lt
-- The scheduled-rotation variant: position-determined generation `schedule s`
-- replaces the chain-local `inForce`, so `badSched` is chain-independent and
-- honest-slot uniqueness is direct. Both operational packages (`PackageA`, `PackageB`)
-- yield a genesis-only stateless light client, with the budget read retroactively
-- (see `KeyStealingScheduleResults.lean`).
/-- info: 'MoltPetit.Model.rotated_key_dead_sched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.rotated_key_dead_sched
/-- info: 'MoltPetit.Model.honestSlotsUnique_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.honestSlotsUnique_sched
/-- info: 'MoltPetit.Model.sched_deep_block_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_deep_block_agreement
-- The scheduled tip-ancestor forms over `validSignedChainSched`/`badSched`
-- (no Δconf gate, chain-independent budget, no anchor beyond genesis).
/-- info: 'MoltPetit.Model.sched_deep_block_agreement_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_deep_block_agreement_of_length
/-- info: 'MoltPetit.Model.sched_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.sched_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_tip_ancestor_mem
-- The scheduled certificate: no floor snapshot — the fold checks the
-- pin `schedule(slot) ≤ keyIndex` per block, and the budget is one global hypothesis.
-- The safety chain runs directly over `validSignedChainSched` and `SchedUnforgeable`.
/-- info: 'MoltPetit.Model.groundedCertSched_suffix_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.groundedCertSched_suffix_history
/-- info: 'MoltPetit.Model.sched_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_certified_suffix_agreement
-- Any accepted chain whose tip declares a generation whose era ended more than Δ ago
-- fails the recency check (no budget or honesty consumed).
/-- info: 'MoltPetit.Model.sched_oldkey_fork_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_oldkey_fork_stale
-- The scheduled induced budget: derived from a rent budget R + a current-generation
-- theft rate T (R + T ≤ ⌊(n-1)/3⌋), via the union bound and producer↔slot injection.
/-- info: 'MoltPetit.Model.theftSlotsSched_card_le_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.theftSlotsSched_card_le_exposed
/-- info: 'MoltPetit.Model.induced_byzantine_bounded_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.induced_byzantine_bounded_sched
-- The two operational packages as Lean structures,
-- each delivering the anchor-free light-client conclusions in both forms. PackageB
-- extends PackageA (erasure_freeze added), so PackageB.toPackageA records the
-- assumption-set inclusion "B assumes A plus erasure"; the packageB_* proofs are
-- literally the packageA_* theorems through that projection. For full-window
-- schedules the erasure field is redundant (erasure_freeze_of_exposedBound) — the
-- honest weight accounting is in the PackageB docstring.
/-- info: 'MoltPetit.Model.packageA_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.packageA_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.packageA_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.packageA_recent_certified_suffix_agreement
/-- info: 'MoltPetit.Model.packageB_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.packageB_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.packageB_recent_certified_suffix_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.packageB_recent_certified_suffix_agreement
/-- info: 'MoltPetit.Model.erasure_freeze_of_exposedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.erasure_freeze_of_exposedBound
/-- info: 'MoltPetit.Model.schedule_div_full_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.schedule_div_full_window
-- The horizon-scoped budget (the top-window contraction): the
-- pigeonhole runs at the trailing matured window below the lower tip, so the budget
-- is consulted only on windows from a horizon H one window below the tips — the
-- retroactive reading (historical windows charged for later-generation thefts) is
-- gone from the hypothesis; windows from H on still carry badSched's timeless
-- cumulative count, whose temporal confinement is KeyStealingScheduleTimed's
-- business — and shared genesis becomes a conclusion (stated literally by
-- sched_recent_genesis_agreement_horizon), not a hypothesis.
-- byzantineBoundedFrom_of_bounded: the old global budget delivers the new one.
/-- info: 'MoltPetit.Model.horizon_shared_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.horizon_shared_prefix
/-- info: 'MoltPetit.Model.sched_recent_tip_ancestor_agreement_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_tip_ancestor_agreement_horizon
/-- info: 'MoltPetit.Model.sched_recent_tip_ancestor_mem_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_tip_ancestor_mem_horizon
/-- info: 'MoltPetit.Model.byzantineBoundedFrom_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.byzantineBoundedFrom_of_bounded
-- The timed theft layer (`NoPrematureTheft` / `NoPrematureMint` / `ErasureTimed`):
-- backward theft-locality (a window is never charged for thefts more than one period
-- before it), the horizon budget derived from a recent-theft census, and bounded
-- forward-stamping (`sched_backdate_consistent` shows back-dating stays consistent).
-- `PackageATimed` delivers the horizon light-client conclusion end to end; the
-- census is future-inclusive (`KeyStealingScheduleTimed.lean`).
/-- info: 'MoltPetit.Model.theft_is_recent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.theft_is_recent
/-- info: 'MoltPetit.Model.exposedSched_subset_recentTheft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.exposedSched_subset_recentTheft
/-- info: 'MoltPetit.Model.horizon_budget_of_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.horizon_budget_of_timed
/-- info: 'MoltPetit.Model.sched_forwardstamp_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_forwardstamp_bounded
/-- info: 'MoltPetit.Model.sched_recent_block_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_recent_block_fresh
/-- info: 'MoltPetit.Model.theft_during_era_of_erasure' does not depend on any axioms -/
#guard_msgs in
#print axioms MoltPetit.Model.theft_during_era_of_erasure
/-- info: 'MoltPetit.Model.packageATimed_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MoltPetit.Model.packageATimed_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.packageBTimed_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MoltPetit.Model.packageBTimed_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.sched_recent_genesis_agreement_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MoltPetit.Model.sched_recent_genesis_agreement_horizon
/-- info: 'MoltPetit.Model.sched_backdate_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sched_backdate_consistent

-- ---------------------------------------------------------------------------
-- The horizon route for mode 1: the same agreement at `n ≤ Δconf`
-- ---------------------------------------------------------------------------
-- Δconf ≥ 2n is an artifact of running the pigeonhole at the divergence window.
-- Run it at a σ-localized top window [σ-n, σ) — matured in both chains by the
-- coexistence block at σ — and the honest-slot obligation still lands strictly
-- below σ (what the strong induction needs) while only b.slot + n ≤ σ is
-- required of the confirmed block. Hence n ≤ Δconf suffices, and shared genesis
-- drops out. Smaller Δconf grows confirmedPrefix, raises inForce and shrinks
-- badKeyrotOn, so these subsume the 2n forms rather than replacing them.
/-- info: 'MoltPetit.Model.sigma_shared_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sigma_shared_prefix
/-- info: 'MoltPetit.Model.confirmed_mem_iff_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.confirmed_mem_iff_horizon
/-- info: 'MoltPetit.Model.honestSlotsUnique_keyrot_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.honestSlotsUnique_keyrot_horizon
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_horizon
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_horizon_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_horizon_of_valid

-- ---------------------------------------------------------------------------
-- Free-cadence lockstep rotation (mode 3, cumulative budget)
-- ---------------------------------------------------------------------------
-- The lockstep validator carries no schedule; lockstep is a behavioural
-- hypothesis (an execution-level, per-window, monotone rosterGen every honest
-- signature declares). The pinning theorem machine-checks "no-mixing pins any
-- fork to one generation"; the lagged-schedule transport then hands the whole
-- scheduled theorem set to lockstep chains. Assumption-wise the package is
-- PackageA at the lagged schedule plus the behavioural rosterGen fields.
/-- info: 'MoltPetit.Model.lockstep_declares_rosterGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_declares_rosterGen
/-- info: 'MoltPetit.Model.lockstep_validSignedChainSched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_validSignedChainSched
/-- info: 'MoltPetit.Model.lockstep_recent_tip_ancestor_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_recent_tip_ancestor_agreement
/-- info: 'MoltPetit.Model.lockstep_recent_tip_ancestor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_recent_tip_ancestor_mem

-- ---------------------------------------------------------------------------
-- The anchored horizon: trailing-window agreement
-- ---------------------------------------------------------------------------
-- With an anchor block both chains carry, the corruption budget is consulted
-- only on windows ending after the anchor's slot: below the anchor the two
-- chains are literally the same list, so no budget, no retired-key secrecy and
-- no crypto is assumed there. The anchor's age is ARBITRARY -- an older anchor
-- just means more windows must satisfy the budget -- and A := genesis recovers
-- the global-budget theorem.
/-- info: 'MoltPetit.Model.honestSlotsUnique_keyrot_anchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.honestSlotsUnique_keyrot_anchored
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_agreement_anchored
-- anchored membership form (unequal tip heights), same trailing budget
/-- info: 'MoltPetit.Model.keyrot_recent_tip_ancestor_mem_anchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.keyrot_recent_tip_ancestor_mem_anchored

-- ---------------------------------------------------------------------------
-- Timed synchronous liveness and finality
-- ---------------------------------------------------------------------------
/-- info: 'MoltPetit.Model.liveness_global_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_global_timed
/-- info: 'MoltPetit.Model.liveness_global_timed_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_global_timed_k
/-- info: 'MoltPetit.Model.liveness_global_timed_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_global_timed_sched
/-- info: 'MoltPetit.Model.liveness_global_timed_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_global_timed_lock
/-- info: 'MoltPetit.Model.liveness_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_finality
/-- info: 'MoltPetit.Model.liveness_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.liveness_finality_cross
/-- info: 'MoltPetit.Model.timed_safety_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.timed_safety_finality
/-- info: 'MoltPetit.Model.timed_safety_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.timed_safety_finality_cross

-- ---------------------------------------------------------------------------
-- Liveness budget tightness (Attack B counterexample & headline negation)
-- ---------------------------------------------------------------------------
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_all_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_all_n
/--
info: 'MoltPetit.Model.LivenessTight.not_liveness_global_timed_over_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.not_liveness_global_timed_over_budget
/--
info: 'MoltPetit.Model.LivenessTight.not_thm_liveness_global_timed_at_budget_plus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.not_thm_liveness_global_timed_at_budget_plus_one
/--
info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_inside_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_inside_safety
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_n7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_n7
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_plain
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_k
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_sched
/-- info: 'MoltPetit.Model.LivenessTight.liveness_budget_tight_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.LivenessTight.liveness_budget_tight_lock
/-- info: 'MoltPetit.Model.timed_run_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.timed_run_finality
/-- info: 'MoltPetit.Model.timed_run_finality_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.timed_run_finality_cross

-- ---------------------------------------------------------------------------
-- Symbolic (Dolev-Yao) crypto layer & bridged headline theorems
-- ---------------------------------------------------------------------------
/-- info: 'MoltPetit.Model.symbolic_liveness_global_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_liveness_global_timed
/-- info: 'MoltPetit.Model.symbolic_timed_safety_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_safety_finality
/-- info: 'MoltPetit.Model.symbolic_exposure_agreement_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_agreement_on
/-- info: 'MoltPetit.Model.symbolic_no_early_signing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_no_early_signing
/-- info: 'MoltPetit.Model.symbolic_exposure_certified_agreement_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_exposure_certified_agreement_on
/-- info: 'MoltPetit.Model.symbolic_timed_light_client_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_timed_light_client_finality
/-- info: 'MoltPetit.Model.sym_chainOrderOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym_chainOrderOn
/-- info: 'MoltPetit.Model.sym_id_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym_id_inj
/-- info: 'MoltPetit.Model.sym_hbridge_nonGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym_hbridge_nonGen
/-- info: 'MoltPetit.Model.sym_availableAt_of_signedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.sym_availableAt_of_signedAt
/-- info: 'MoltPetit.Model.symTwoBlock_hbridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symTwoBlock_hbridge
/-- info: 'MoltPetit.Model.symTwoBlock_safety_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symTwoBlock_safety_nonvacuous
/-- info: 'MoltPetit.Model.symWitnessPlain_bad_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessPlain_bad_budget
/-- info: 'MoltPetit.Model.symWitnessPlain_liveness_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symWitnessPlain_liveness_nonvacuous
/-- info: 'MoltPetit.Model.symbolic_sync_run_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.symbolic_sync_run_nonvacuous
