import Spec.SymbolicCrypto256H

/-!
# Finite-Horizon 256-bit Symbolic Execution Structure for Wire Chain Selection

Additive `Spec/` definition of `SymbolicRustWireSignedTimedExecution` (and
`toWireChainList256`), parallel to `SymbolicRustSignedTimedExecution` in
`Spec/SymbolicCrypto256H.lean`, so `Spec/Statements.lean` can state the
symbolic wire liveness and finality theorems without importing `Rust/`.

Definitions only (`tools/paper-check.sh`).
-/

namespace Rust

open Aeneas Std Result MoltPetit.Model

/-- Spec-level conversion from `List molt_petit.WireSignedChain` to
`molt_petit.WireChainList`. -/
def toWireChainList256 : List molt_petit.WireSignedChain → molt_petit.WireChainList
  | [] => .WCNil
  | wc :: rest => .WCCons wc (toWireChainList256 rest)

/-- Wire-input Rust execution matching a `SymbolicSyncRun256H` over a finite `u64`
slot horizon `H` using `molt_petit.select_wire_chain_list`.

Unlike `SymbolicRustSignedTimedExecution`, there are **no** `hPreAdm`/`hPostAdm`
premises on received block ids. Instead, `build_full_signed_chain` recomputes every
`id` and `prev` from `(g, sG)` and received wire fields; under `hSigGT`,
`hBlockId`, `hVerify`, check-time signature holding (`hPreHeld`/`hPostHeld`),
collision-resistance coverage (`hPreSub`/`hPostSub` over `suffixPreimages256`),
and `hAdmOfSym`, Lemma 2 derives `r.Adm` automatically for all `sigsOk`-passing
reconstructed chains. -/
structure SymbolicRustWireSignedTimedExecution
    {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : molt_petit.Hash → Option SymTerm)
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat} {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    (g : molt_petit.Block) (sG : molt_petit.Hash) where
  /-- Model genesis block `r.G` equals `toModelBlock g`. -/
  hG : r.G = toModelBlock g
  /-- Setup signature `sG` decodes under `sigOfHash` to `r.G`'s symbolic signature over `genesisPreimage r.gidSeed r.G`. -/
  hSigGT : sigOfHash sG = Option.some
    (.sig (symKeyOf n.val r.G).1 (symKeyOf n.val r.G).2
      (blockMsg r.G (.hash (genesisPreimage r.gidSeed r.G))))
  /-- Rust `I.block_id` matches `r.h256` on symbolic block preimages. -/
  hBlockId : RustBlockId256 I crypto r.h256 sigOfHash
  /-- Rust `I.CryptoInst.verify` decodes verifying signatures via `sigOfHash` and `r.h256`. -/
  hVerify : RustVerify256 I.CryptoInst crypto n r.h256 sigOfHash
  /-- Symbolic formation plus check-time signing within horizon `H + 1` implies model admissibility `r.Adm`. -/
  hAdmOfSym : ∀ B r_check, r_check ≤ H + 1 →
    SymFormed256 r.h256 (OccPreimages256H r.events H r.gidSeed r.G r.extra)
      (symKeyOf n.val) r.gidSeed r.G B →
    SymSignedAtNonGen256 r.h256 (symKeyOf n.val) r.events r.gidSeed r.G r_check B →
    r.Adm B
  /-- Wire-format chains (without `id` or `prev`) delivered to owner `p` before slot `s` production. -/
  recvPreWire : r.Owner → Nat → List molt_petit.WireSignedChain
  /-- Wire-format chains (without `id` or `prev`) delivered to owner `p` after slot `s` production. -/
  recvPostWire : r.Owner → Nat → List molt_petit.WireSignedChain
  /-- Reconstructing `recvPreWire p s` for `1 ≤ s ≤ H` via `build_full_signed_chain` and filtering by `sigsOk` yields `r.recvPre p s`; every received wire chain is assumed to build, that is, the id computation (`I.block_id`) never fails. -/
  hRecvPre : ∀ p s, 1 ≤ s → s ≤ H →
    ∃ built,
      List.Forall₂
        (fun wc sc => molt_petit.build_full_signed_chain I crypto g sG wc = ok sc)
        (recvPreWire p s) built ∧
      ((built.filter
        (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc))).map
        (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain256 sc))) = r.recvPre p s
  /-- Reconstructing `recvPostWire p s` for `1 ≤ s ≤ H` via `build_full_signed_chain` and filtering by `sigsOk` yields `r.recvPost p s`; every received wire chain is assumed to build, that is, the id computation (`I.block_id`) never fails. -/
  hRecvPost : ∀ p s, 1 ≤ s → s ≤ H →
    ∃ built,
      List.Forall₂
        (fun wc sc => molt_petit.build_full_signed_chain I crypto g sG wc = ok sc)
        (recvPostWire p s) built ∧
      ((built.filter
        (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc))).map
        (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain256 sc))) = r.recvPost p s
  /-- `u64` length, slot, and height bounds for `sigsOk`-passing chains built from `recvPreWire p s`. -/
  hPreOv : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    ChainNoOverflow256 n (MoltPetit.Model.stripSigs (toModelSignedChain256 sc))
  /-- `u64` length, slot, and height bounds for `sigsOk`-passing chains built from `recvPostWire p s`. -/
  hPostOv : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    ChainNoOverflow256 n (MoltPetit.Model.stripSigs (toModelSignedChain256 sc))
  /-- Check-time symbolic signature holding at `r.pre p s / r.K` for `sigsOk`-passing chains built from `recvPreWire p s`. -/
  hPreHeld : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    SymHeldRustChainAt sigOfHash n.val r.events r.gidSeed r.G (r.pre p s / r.K) [] sc
  /-- Check-time symbolic signature holding at `r.post p s / r.K` for `sigsOk`-passing chains built from `recvPostWire p s`. -/
  hPostHeld : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    SymHeldRustChainAt sigOfHash n.val r.events r.gidSeed r.G (r.post p s / r.K) [] sc
  /-- Receiver-recomputed `suffixPreimages256` on `sigsOk`-passing `recvPreWire p s` chains lie in `r`'s collision-resistance domain. -/
  hPreSub : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc_tail,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok (.SCons g sG sc_tail) →
    MoltPetit.Model.sigsOk n.val sigOps registry
      (toModelSignedChain256 (.SCons g sG sc_tail)) = true →
    suffixPreimages256 sigOfHash sG sc_tail ⊆
      OccPreimages256H r.events H r.gidSeed r.G r.extra
  /-- Receiver-recomputed `suffixPreimages256` on `sigsOk`-passing `recvPostWire p s` chains lie in `r`'s collision-resistance domain. -/
  hPostSub : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc_tail,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok (.SCons g sG sc_tail) →
    MoltPetit.Model.sigsOk n.val sigOps registry
      (toModelSignedChain256 (.SCons g sG sc_tail)) = true →
    suffixPreimages256 sigOfHash sG sc_tail ⊆
      OccPreimages256H r.events H r.gidSeed r.G r.extra
  /-- Mode-specific block filter (trivial outside `Lock` mode) for `sigsOk`-passing chains built from `recvPreWire p s`. -/
  hPreFilter : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain256 sc),
      B = toModelBlock g ∨ (toModelMode256 n.val rosterGen mode).blockFilter B
  /-- Mode-specific block filter (trivial outside `Lock` mode) for `sigsOk`-passing chains built from `recvPostWire p s`. -/
  hPostFilter : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc,
    molt_petit.build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain256 sc),
      B = toModelBlock g ∨ (toModelMode256 n.val rosterGen mode).blockFilter B
  /-- Rust node chain held by owner `p` before slot `s` block production. -/
  rustPre : r.Owner → Nat → molt_petit.Chain
  /-- Rust node chain held by owner `p` at the end of slot `s`. -/
  rustPost : r.Owner → Nat → molt_petit.Chain
  /-- Initial pre-slot chain at slot `0` is the singleton genesis chain `[g]`. -/
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  /-- Initial post-slot chain at slot `0` is the singleton genesis chain `[g]`. -/
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  /-- Pre-slot step at `s + 1 ≤ H`: `select_wire_chain_list` on `recvPreWire p (s + 1)` updates `rustPost p s` to `rustPre p (s + 1)`. -/
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    molt_petit.select_wire_chain_list I n delta su64 mode g sG crypto (rustPost p s)
      (toWireChainList256 (recvPreWire p (s + 1))) = ok (rustPre p (s + 1))
  /-- Post-slot step at `s + 1 ≤ H`: `select_wire_chain_list` on `recvPostWire p (s + 1)` updates `rustPre p (s + 1)` to `rustPost p (s + 1)`. -/
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    molt_petit.select_wire_chain_list I n delta sp1 mode g sG crypto (rustPre p (s + 1))
      (toWireChainList256 (recvPostWire p (s + 1))) = ok (rustPost p (s + 1))

end Rust
