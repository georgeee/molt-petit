# TODO: re-derive the hand-edited generated Lean

Some generated Lean files were edited by hand. The extraction toolchains were not run
for these changes: Charon + Aeneas for the Rust, and Thales for the TypeScript. This
file lists every such site, the checks that stay red because of it, and the procedure
that clears them. Run it after all the upcoming edits.

## Hand-edited generated sites

**`Spec/Rust.lean`** (generated from `rust/src/lib.rs` by Charon + Aeneas):
- `future_ok` (new; mirrors `molt_petit::future_ok`);
- `validate_deployed`: the `lead` parameter and the `future_ok` conjunct;
- `validate_deployed_k`, `validate_deployed_sched`, `validate_deployed_lock`: pass `lead`;
- `produce_block_deployed`: passes `lead`;
- later: `select_chain` (liveness phase), once it exists in `rust/src/lib.rs`.

**`Spec/TS.lean`** (generated from `moltPetit.ts` by Thales, plus vendored deviations):
- vendored deviation 6, recorded in the file header:
  - `futureOk` (new);
  - `validateDeployed`: the `lead` parameter and conjunct;
  - `validateDeployedState`: the `lead` parameter and conjunct.

## Checks that stay red until this is done

These are known red. They are not edited, skipped or re-pinned:
- `rust-extraction`: `Spec/Rust.lean` is no longer the Charon + Aeneas output.
- `ts-emission-golden`: `moltPetit.ts` changed, so a fresh Thales emission no longer equals `tools/thales-reemission/MoltPetit.emitted.lean`.
- `ts-vendored-deviations`:
  - the `Spec/TS.lean` header is 61 lines, but `nix/checks.nix` pins 57;
  - and the body is no longer golden + `vendored-deviations.patch`.
- `ts-deviation-sites`:
  - the same header count;
  - `futureOk` is a top-level name the golden lacks.
- `tsc` (`checks.x86_64-linux.tsc`): not run in P2, because the offline dry run needs 1352 derivations (`out/pts/dry.log`). It is not known to be red. Run it here.

## Procedure

1. Build Charon and Aeneas locally, sizing the closure first. Re-extract `rust/src/lib.rs`.
2. Diff the result against the hand edits in `Spec/Rust.lean`, and fix any divergence in the proofs.
3. Re-emit `moltPetit.ts` with Thales. Re-bless the golden with `nix run .#update-extracted`.
4. Re-apply vendored deviations 1-5 to `Spec/TS.lean` and drop deviation 6, so the header is back to 57 lines. Regenerate `vendored-deviations.patch` with `nix run .#update-deviations-patch`.
5. Run a full Lean build, then `nix flake check`. Every check above must be green.
