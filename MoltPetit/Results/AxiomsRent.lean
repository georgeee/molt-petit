import MoltPetit.Model.RentRunExample

/-!
# Axiom audit for liveness with rentals (model)

Each `#print axioms` output is pinned: the build fails if a proof is incomplete or uses an axiom
beyond `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'MoltPetit.Model.Rent.rent_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.Rent.rent_core

/-- info: 'MoltPetit.Model.RentRun.rent_liveness_upTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.RentRun.rent_liveness_upTo

/-- info: 'MoltPetit.Model.RentRun.rent_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.RentRun.rent_liveness

/-- info: 'MoltPetit.Model.RentExample.run_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MoltPetit.Model.RentExample.run_live
