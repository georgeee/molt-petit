# `molt_petit_keyrot` — consensus × signed key rotation (plonky2)

A pure-Rust integration that carries **signed key-rotation transitions inside
Molt Petit consensus blocks**, where the **certificate is produced by running
the consensus validator itself as a plonky2 circuit**. It reuses the consensus
protocol from the sibling [`../rust`](../rust) crate (`molt_petit`, the reference
mechanically extracted to Lean) and supplies a concrete cryptographic dictionary
plus a runnable demo.

> **Status: demonstration prototype, not production grade.** The Lean proofs
> cover the consensus step function (`molt_petit`), not this crate's circuits.
> The plonky2 gadgets, the witness wiring and the proof system are outside the
> formal verification, are tested mostly with honestly generated witnesses,
> and have known issues (see *Known issues*). Do not rely on a certificate
> from this crate against a dishonest prover. Parts of this README predate the
> fold certificate (`src/fold_circuit.rs`) and its SPHINCS+/XMSS signatures;
> the paper's Section 7 and *Fold certificate: tests, bounds and trust* below
> describe the current design.

## One validator, two backends (the key idea)

plonky2 is a circuit DSL, not a CPU — it cannot *execute* compiled Rust. So
rather than hand-writing a separate circuit (which could silently drift from the
proven logic), the validator is written **once** over a small arithmetic/boolean
[`Backend`](src/backend.rs) trait and instantiated two ways:

| Backend | `Num` / `Bool` | Effect |
|---|---|---|
| [`Native`](src/backend.rs) | `F` / `bool` | the validator **executes**, returning the validity bit (cross-checked against `molt_petit::valid_chain`) |
| [`Circuit`](src/backend.rs) | plonky2 `Target` (+ traced value) / `BoolTarget` | the **same code emits the plonky2 circuit**, recording the witness as it goes |

Because both run the identical generic [`spec::run`](src/spec.rs), the
circuit's *logic* is the native logic. Whether the circuit enforces it depends
on every `Circuit` gadget matching its native counterpart against a dishonest
prover, which is tested, not verified (see *Known issues*). The
demo proves a valid chain and shows the *same* validator reject a
density-violating chain and a forged-signature chain in **both** backends.

### What the validator checks (`spec::run`, faithful to `molt_petit::valid_chain`)

- `genesis_ok` — block 0 has height 0 and no parent;
- `child_ok` — `height + 1`, strictly increasing slot, `prev == parent id`
  (the last is enforced by *defining* each id as the Poseidon commitment of its
  fields including the parent id);
- **`matured_dense`** — every matured window `[u, u+n)` (base `u = 0` plus the
  anchors `u = slot_i + 1`) has at least `quorum(n)` blocks. **Window density is
  fully in the proof.**
- application layer: each rotation block's content *is* the transition digest of
  a threshold-signed (`q = 5`) `old → new` replacement, and the committed key set
  evolves; signatures use the same generic body as `pq_sig::verify_native`.

The proof's public inputs are `[ tip_slot | tip_height | tip_id(4) |
set_commitment(4) ]`, so the certificate *proves* the tip and committed state;
`cert_claim` reads them straight from the proof.

### The verified validator runs in-circuit (`molt_petit::valid_chain_be`)

The consensus validity check is also available as the **backend-generic
`valid_chain_be` in the verified `molt_petit` crate** — the SAME Rust source that
Lean proves sound (`Rust.valid_chain_be_validChain`: accepting a chain ⟹ the
model `ValidChain`). [`mp_circuit`](src/mp_circuit.rs) implements
`molt_petit::Backend` with a plonky2 circuit (interior-mutable builder), so
`molt_petit::valid_chain_be(&circuit, n, q, chain)` makes the circuit *literally
execute the proven function*. The demo proves it on a valid chain and shows the
verified validator circuit reject a density-violating one. The Lean theorem
covers the function; it does not cover the `mp_circuit` gadgets that implement
the backend, which are unverified.

### Structural carve-out (plainly visible, not crucial)

The proven `validate_certified_chain` calls `crypto.cert_verify(cert)` to trust a
certified *prefix*. Here the chain is validated from genesis in one circuit, so
that call is not invoked. The constant-size *recursive* variant would replace
exactly that one call with plonky2's native `verify_proof` (the recursion does
the predecessor check). Beyond that call, the backend gadgets and the proof
system are assumed, not proved (see the status note above).

## Crypto dictionary (`molt_petit::Crypto`)

| Interface | Concrete primitive |
|---|---|
| block-producer `sign`/`verify`/`key_for` | **no dedicated signature scheme**: a key is `pk = Poseidon(sk)[0]`, and a signature is a plonky2 **proof of knowledge of `sk`** bound to `(pk, msg)` ([`pok`](src/pok.rs)) |
| `cert_verify`/`cert_claim` | re-run the validator-proof verifier; the claim is derived from the proof's public inputs |
| block ids, commitments, `contents_hash` | Poseidon over Goldilocks throughout |

The threshold authorization on a rotation uses the same idea, folded directly
into the certificate: each of `q` distinct members proves knowledge of the
secret behind its public key (`assert Poseidon(sk) == member_pk`), bound to the
transition by the certificate's public inputs. One Poseidon per signer.

Signatures/proofs are wider than the consensus's 256-bit opaque `Hash` handles,
so the handle is a Poseidon commitment and the real object lives in a side table
in [`KeyRotCrypto`](src/crypto.rs).

## Running

`cargo`/`rustc` are not on `PATH` here; use the stable rustup toolchain directly
(build settings — `RUSTC_BOOTSTRAP=1`, `bfd` linker — are in
[`.cargo/config.toml`](.cargo/config.toml)):

```bash
export PATH=~/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin:$PATH
cargo run --release      # the demo (native + circuit, n=7, 3 rotations)
cargo test --release     # native-verify + recursive roundtrip tests
```

## Reproducing the paper's measurements

```bash
rust-keyrot/run-bench.sh            # REPS=3, THREADS=<physical cores>, SKIP_TESTS=1 to skip tests
```

It records the host (commit, CPU, memory, rustc), builds with the repository's
nix devshell (or `cargo` on `PATH`), runs `cargo test --release`, then runs
`bench` (Table 2) and `BENCH_FOLD=1 bench` (fold certificate) `REPS` times each,
logging load averages around every run. `bench-out/<UTC time>/summary.txt` holds
the medians: the Table 2 rows, the unsigned fold step per mode, and the signed
fold step's per-block cost `p = sign + subproof + fold step` (median and max over
all steps) for each signature scheme and mode. Run it on an idle machine.

## Fold certificate: tests, bounds and trust

These details of [`src/fold_circuit.rs`](src/fold_circuit.rs) were moved here
from the paper, which states only that the circuits are outside the formal
verification.

- **Tests.** Tests check circuit state against the native fold at every block,
  and check that a rejected block, forged state, or wrong id, parent signature,
  key version, or signer makes proving fail (`wrong_key_index_fails_proving`
  for a key-version mismatch). Apart from the division regression tests (see
  *Known issues*), they use honestly generated witnesses.
- **Domain bounds.** The circuit's domain is narrower than the Lean theorems'
  `2^62`: it range-checks slots, heights and key versions below `2^40`, and its
  witnessed division (range-checked quotient and remainder) for `n` and the era
  length `E` is designed for divisors below `2^20`. So the circuit accepts a
  valid chain only with slots, heights and key versions below `2^40`, and the
  prover refuses unless `0 < n, E < 2^20`.
- **Compaction limit.** Native validation has no such upper bound: a validator
  can sign a block with a key version of `2^40` or more, which every native
  check accepts and no proof can fold. One such block ends compaction for that
  chain, and its suffix then only grows.
- **What a certificate relies on.** The certificate theorems hold for a
  deployment only if the circuits and the proof system are sound: the gadgets
  (arithmetic, comparison, division, id-hash, cold-root Merkle and signature
  circuits) must match native Rust, witnesses must be routed to the right step
  and public inputs, and the proof system (fold and signature subproofs) must be
  knowledge sound. None of this is proved.

## Known issues

Found in the December 2026 review. None affects the Lean theorems, which assume
the certificate's claims rather than prove the circuit.

- Fixed: `MpCircuit::divmod` (src/mp_circuit.rs) did not range-check the
  remainder, so a dishonest prover could raise a quotient and use a negative
  remainder, skipping the mode-1 floor check and the mode-3 same-generation
  check. Regression tests now feed a dishonest division witness to the fold
  step in modes 1, 2 and 3.
- Fixed: `DelegationCert::decode_from` (src/fold_crypto.rs) previously read the
  producer index and key index without a range check, allowing values at or
  above the field prime to alias honest signature handles in the light client.
  Both indices are now range-checked against the field prime on decode; a
  regression test covers both.
- The demo certificate (`spec::run`, src/spec.rs) does not range-check slots,
  and the whole-chain bench circuits (`build_chaing`, src/mp_circuit.rs) do not
  range-check slots or heights; they are demonstration and cost-only circuits.
- The ES256 bench circuit's point addition is incomplete for equal points, and
  it does not check s < n, R != infinity or that Q is on the curve.
- The demo `MembershipProofCircuit` (src/chain.rs) accepts member = 0 against
  an empty slot.
- Negative tests for the fold circuit (`src/fold_circuit.rs`) are thin: apart
  from the division regression tests, the only
  key-rule rejection test is the mode-3 one; there is none for the mode-1
  floor, the mode-2 pin, density, slot order, parent id or the 2^40 range.

## Notes / where to extend

- Signatures are Lamport-over-Poseidon for now (isolated in
  [`pq_sig`](src/pq_sig.rs)); the in-circuit-friendly upgrade path is WOTS+ over
  Poseidon. `TREE_DEPTH = 3` (8 one-time signatures per key).
- The validator transcription's *equivalence* to the Lean-proven Rust is not
  itself machine-checked — that is the residual trust boundary plonky2 imposes.
  The `Native` instantiation is cross-checked against `molt_petit::valid_chain`
  at runtime to keep them honest.
- Constant-size recursion (one fixed-size proof for unbounded chains) is the
  natural next step: make `spec::run` an IVC step and discharge `cert_verify`
  with plonky2's native `verify_proof`.
- The plonky2 modules (`types`, `keyset`, `chain`, `pq_chain`, `pq_sig`) are
  copied from the `plonky2-playground` prototype.
