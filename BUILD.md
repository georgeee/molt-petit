# Building and checking Molt Petit

This file holds the repository layout, build commands and provenance. For what the project is, see [README.md](README.md); for the toolchain pins, see [NIX.md](NIX.md).

## Repository Layout

- `assets/`: The Yak Software wordmark used in the README (light and dark variants).
- `paper/`: The paper source (`molt.tex`, `yak-wordmark.pdf`, `build.sh`).
- `Spec/`, `Spec.lean`: The paper's definitions and statements, and nothing else: no proofs, and no imports beyond `Spec/`, Mathlib and Aeneas. `Spec/TS.lean` (emitted from `moltPetit.ts` by Thales) and `Spec/Rust.lean` (extracted from `rust/src/lib.rs` by Charon + Aeneas) are the generated implementation code; `Spec/Model.lean` and `Spec/RustBridge.lean` hold the model and Rust-to-model definitions; `Spec/Statements.lean` states each result the paper cites as `xxx` as `MoltPaper.thm_xxx`. The rest of the development imports `Spec/`.
- `Paper/`, `Paper.lean`: `Paper/Proofs.lean` proves each `thm_xxx` as `MoltPaper.xxx` by the development's theorem. `tools/paper-check.sh --bundle OUT.tgz` writes `Spec/*.lean` and `paper/molt.tex` as a review bundle.
- `Molt/`, `Molt.lean`: The presentation layer re-exporting and packaging definitions and theorems under the paper's vocabulary, including the headline safety theorem `Molt.timed_light_client_safety`.
- `MoltPetit/`, `MoltPetit.lean`: The formal protocol model, inductive state machine, and proof development.
- Three-way correspondence:
  - **Rust protocol**: `rust/src/lib.rs` (the standalone validator crate), `Spec/Rust.lean` (extracted from `rust/src/lib.rs` via Charon + Aeneas), and the other files in `Rust/` (among them `Deployed.lean`, `FoldStep.lean`, `Bridge.lean`, `BridgeK.lean`, `Wire.lean`, `Select*.lean`, `Symbolic*.lean`, and `Axioms*.lean`) containing the proofs relating them to the model, including headline theorem `rust_deployed_agreement`.
  - **TypeScript protocol**: `moltPetit.ts`, `tools/thales-reemission/`, `Spec/TS.lean` (emitted from `moltPetit.ts` via Thales (vendored with the deviations in `tools/thales-reemission/`)), and the other files in `MoltPetit/TS/` (among them `Bridge.lean`, `BridgeK.lean`, `Wire.lean`, `SymbolicTSBridge.lean`, `Results.lean`, `TimedResults.lean`, `StateBridge.lean`, and `AttestsBridge.lean`) containing the proofs relating them to the model.
- `rust-keyrot/` (`molt_petit_keyrot`): The plonky2 certificate prototype and the source of the paper's measurements (Table `tab:bench`). `src/fold_circuit.rs` runs the verified fold steps `cert_step_*_be` from `rust/` in-circuit (the client's certificate); `src/mp_circuit.rs` runs the verified `valid_chain_be` in-circuit (the older whole-chain demo); `src/bench.rs` is the benchmark (`cargo run --release --bin bench`), `src/main.rs` the whole-chain demo (`cargo run --release --bin keyrot_demo`). Checked by `nix build .#checks.x86_64-linux.keyrot` (builds and tests; proves nothing about circuit soundness).
- `nix/`, `flake.nix`, `flake.lock`, `NIX.md`: Hermetic toolchain pins for Charon, Aeneas, and Thales, and faithfulness checks.

## Prerequisites

`elan` (for Lean `v4.30.0-rc2` via `lean-toolchain`), `python3`, and TeX Live with `latexmk` (or `SKIP_PAPER=1 tools/check.sh` to skip the PDF step); `nix develop` provides all of them.

## Building

All commands run from the repository root unless noted otherwise.

### Full Gate
```bash
tools/check.sh
```
The project's aggregate check: builds every Lean target (including the `#guard_msgs` axiom audits, notably for `Molt.timed_light_client_safety` and `Rust.rust_timed_certified_agreement`), fails on any `sorry` or `axiom` declaration in this repository's sources, runs `tools/paper-check.sh` (`Spec/` holds no proof and imports only `Spec/`, Mathlib and Aeneas; every theorem the paper cites has `thm_xxx` and `xxx`, every cited definition is in `Spec/`, and every proof in `Spec/`, `Molt/`, `MoltPetit/`, `Rust/`, `Paper/` uses only `propext`, `Classical.choice` and `Quot.sound`), and builds the paper.

### Lean Proofs
```bash
lake build
```

### Extraction Packages (Nix)
```bash
nix build .#lean-from-rust   # Aeneas extraction from rust/src/lib.rs
nix build .#lean-from-ts     # Thales emission from moltPetit.ts
```

### Faithfulness Checks (Nix)
```bash
nix flake check              # Verify extraction faithfulness against checked-in Lean
```

For the lightweight check subset and per-check costs (note that `keyrot` builds plonky2 and runs tests, so it is not in the cheap subset), see [NIX.md](NIX.md#checks).

### Proof Soundness Verification (Nix)
```bash
nix run .#verify-lean        # Impure Lake build via elan + Mathlib cache (requires network)
```

### Paper
```bash
cd paper && ./build.sh
```

## Provenance

This repository was created as a history-preserving split from `georgeee/mini-consensus-lean` (branch `feature/key-rotation-sound`) starting at base snapshot `3a22bf11bc3fce950a2dab24aa86c886df0854dc`. All replayed commits preserve original authorship, committer metadata, and timestamps, and carry an `Original-commit: georgeee/mini-consensus-lean@<sha>` trailer.

For a complete lookup table of original commit hashes to new commit hashes, see [docs/ORIGINAL-COMMITS.md](docs/ORIGINAL-COMMITS.md).

`rust-keyrot/` was imported later as a file copy of `georgeee/mini-consensus-lean@5c9afbf` `rust-keyrot/` (its history stays in that repository), adapted to this crate's current API (`Block::key_index`, versioned `key_for`) and with a machine-specific linker override dropped.
