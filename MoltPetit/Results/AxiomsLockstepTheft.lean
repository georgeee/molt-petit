import MoltPetit.Model.KeyStealingLockstepTheft
import MoltPetit.Model.KeyStealingLockstepTheftWitness

/-!
# Axiom audit — mode 3 under key theft and timed rentals
-/

/-- info: 'MoltPetit.Model.lockstep_theft_chain_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_theft_chain_finality

/-- info: 'MoltPetit.Model.lockstep_theft_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_theft_finality

/-- info: 'MoltPetit.Model.lockstep_theft_certified_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_theft_certified_finality

/-- info: 'MoltPetit.Model.lockstep_theft_joint_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.lockstep_theft_joint_witness
