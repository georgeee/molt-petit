import Rust.SelectTimed

/-!
# Axiom audit — Rust chain selection (`Rust.Select`, `Rust.SelectTimed`)

Each `#guard_msgs`-wrapped `#print axioms` fails the build if any of the new
chain-selection or `TimedSyncRun` transfer theorems depends on anything beyond
`propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'Rust.select_certified_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_certified_chain_equiv

/-- info: 'Rust.select_certified_chain_invalid_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_certified_chain_invalid_cur

/-- info: 'Rust.select_certified_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_certified_chain_sound

/-- info: 'Rust.select_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_chain_equiv

/-- info: 'Rust.select_chain_list_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_chain_list_equiv

/-- info: 'Rust.select_signed_chain_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_signed_chain_equiv

/-- info: 'Rust.select_signed_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_signed_chain_sound

/-- info: 'Rust.select_deployed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_deployed_sound

/-- info: 'Rust.rust_select_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_chain_timed_liveness

/-- info: 'Rust.rust_select_chain_timed_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_chain_timed_finality

/-- info: 'Rust.rust_select_chain_timed_safety_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_chain_timed_safety_finality

/-- info: 'Rust.selectSignedChainFold_filter_sigsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.selectSignedChainFold_filter_sigsOk

/-- info: 'Rust.mem_stripSigs_toModelSignedChain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust.mem_stripSigs_toModelSignedChain

/-- info: 'Rust.foldl_sel_adm_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.foldl_sel_adm_congr

/-- info: 'Rust.hAdmEq_of_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust.hAdmEq_of_eq

/-- info: 'Rust.rust_select_signed_chain_timed_liveness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_select_signed_chain_timed_liveness

/-- info: 'Rust.rust_signed_timed_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_signed_timed_nonvacuous

/-- info: 'Rust.select_overflow_cand_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.select_overflow_cand_witness

/-- info: 'Rust.rust_safety_timed_overflow_cand_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust.rust_safety_timed_overflow_cand_witness
