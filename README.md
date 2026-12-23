<p align="right">
  <a href="https://yak.finance">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/yak-wordmark-inverse.svg">
      <img src="assets/yak-wordmark.svg" alt="Yak Software" width="120">
    </picture>
  </a>
</p>

# Molt Petit

**A machine-checked, slot-based BFT consensus protocol with recursive certificates.**

📄 **Paper:** [yak.finance/molt-petit](https://yak.finance/molt-petit) · [PDF](https://yak.finance/molt-petit.pdf) · source in [`paper/`](paper/)

Molt Petit is a consensus protocol for a fixed set of validators that take
turns producing blocks in time slots. It is built for clients that are offline
most of the time, such as wallets, embedded devices and bridge contracts, and
still need to act safely on the current state of the chain.

Such a client needs only:

1. the deployment's **genesis block**, the setup's verifier key and *n* cold
   public keys (and, in Mode 2, the public rotation schedule),
2. a **clock**, and
3. a small, **constant-size certificate** plus at least one recent signed block,
   fetched from anyone.

If the certificate verifies, at least one trailing signed block follows it, and
the trailing suffix passes signature, id, link, density, recency, and future-tip
checks, the client can act on every block at least *n* blocks deep (*2n* in one
rotation mode). It replays no history, trusts no service and follows no
committee hand-offs.

## What is special about it

- **No voting.** A chain is valid only if every past window of *n* slots holds
  blocks from at least two thirds of the validators. That *density* rule is the
  whole consensus rule: there are no voting rounds and no view changes, and
  finality comes at a fixed depth, not with a probability.
- **The proofs cover the code that ships.** The main safety theorem is a Lean 4
  theorem about the Rust validator client itself, end to end: from the
  certificate it verifies, through the block ids and recency it checks, to the
  blocks it accepts.
- **Recency defeats stolen keys.** The attacker may steal validators' keys at
  any time and keep them forever. The client's recency check is what makes old
  stolen keys useless, and the proofs depend on it: no valid chain can claim to
  be far ahead of real time.
- **Key rotation is part of consensus.** Every block states which key version
  signed it. All three rotation modes recover from lost keys. Two of them stay
  safe against an attacker who steals keys and keeps them, given a short,
  stated list of operator duties.
- **Post-quantum and cheap to certify.** In the prototype (plonky2 with
  SPHINCS+ or XMSS signatures over Poseidon), the verified consensus rule adds
  under 2% to the cost of producing a certificate.

## How it is verified: real code, imported into Lean

Verified consensus projects such as Verdi and Velisarios write the protocol in
the prover and extract code from it. Molt Petit goes the other way: it starts from ordinary source code
and **imports that code into Lean 4**, so the theorems are about the
implementation people would run.

```
rust/src/lib.rs  ──Charon + Aeneas──▶  Spec/Rust.lean ──┐
                                                        ├──▶  proved to agree with the model  ──▶  safety theorems
moltPetit.ts     ──Thales───────────▶  Spec/TS.lean ────┘
```
- **Rust.** The validator client is one Rust file, [`rust/src/lib.rs`](rust/src/lib.rs).
  Charon and Aeneas translate it into Lean ([`Spec/Rust.lean`](Spec/Rust.lean)),
  and the development proves that translation agrees with the protocol model.
  The safety theorem, in every rotation mode, therefore holds for the code that
  runs (`rust_deployed_agreement`).
- **The same Rust step runs inside the certificate.** The recursive
  certificate's per-block step is the same verified function, run in-circuit by
  the [`rust-keyrot/`](rust-keyrot/) prototype, and it is proved to produce
  exactly the claims the theorems assume. The circuit around it and the proof
  system are outside the formal verification: the prototype demonstrates the
  algorithm and its cost, and is not production grade.
- **TypeScript.** A second, independent client, [`moltPetit.ts`](moltPetit.ts),
  reaches Lean through a different compiler, Thales
  ([`Spec/TS.lean`](Spec/TS.lean)). It has its own, weaker theorems for the base
  rule (`ts_deployed_agreement`, `ts_deployed_state_agreement`), so the
  guarantees do not rest on a single implementation or a single translator.
- **Statements kept apart from proofs.** [`Spec/`](Spec/) holds only the paper's
  definitions and theorem statements; the proofs live elsewhere. An automated
  check confirms that every theorem the paper cites exists in Lean, that no
  proof contains `sorry` or a custom axiom, and that every proof uses only
  Lean's three standard axioms.
- **Reproducible translations.** Both translations come from pinned
  toolchains in a Nix flake, and `nix flake check` re-runs them and compares the
  output with the checked-in Lean.

In numbers: about 2,000 lines of Rust and 1,100 lines of TypeScript (comments
included), checked by about 75,000 lines of Lean with over 1,400 theorems.

## What is trusted

The paper states the trusted base precisely. In short: the Lean kernel; the
pinned translators (including recorded hand corrections to the Thales output);
the proof system and every circuit built on it (sub-circuits for arithmetic,
hashing and signature checks, and how witnesses are wired between them), which
are outside the formal verification; and a short list of named deployment
assumptions, such as bounded clock error and ideal signatures. The paper names
every assumption.

The design has costs too. The roster is fixed and equally weighted, and a
window without enough blocks halts the chain by design. The paper's
*Limitations* section covers these.

## Building

Build, check and reproduction instructions, and the repository layout, are in
[BUILD.md](BUILD.md). The one-command gate is `tools/check.sh`.

## Status

This is active research by [Yak Software](https://yak.ad) (Andorra). The
paper is a draft. The certificate code is a research prototype that
demonstrates the algorithm and its cost: its circuits are unverified and
unaudited, with known issues listed in
[`rust-keyrot/README.md`](rust-keyrot/README.md). It is not a production
system.
