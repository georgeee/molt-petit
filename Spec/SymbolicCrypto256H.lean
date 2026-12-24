import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.SymbolicCrypto256
import Spec.RustBridge

/-!
# Finite-Horizon 256-bit Symbolic Model for Live Chain Selection

Additive finite-horizon 256-bit Dolev-Yao synchronous run model (`SymbolicSyncRun256H`)
and Rust execution structures (`SymbolicRustTimedExecution`,
`SymbolicRustSignedTimedExecution`); the headline theorem statements
(`thm_symbolic_rust_select_chain_timed_liveness`,
`thm_symbolic_rust_select_chain_timed_finality`,
`thm_symbolic_rust_select_signed_chain_timed_liveness`) are in `Spec/Statements.lean`.

All slot quantifiers in `SymbolicSyncRun256H` are bounded by `s ≤ H` (and real-slot
quantifiers by `r ≤ H + 1`), and `(C1)` (`id_inj`) rests on `Hash256InjOn` over the
occurring preimages `OccPreimages256H` through real slot `H + 1` (`ass:hash`),
while `(C2)` (`ChainOrderOn` up to `H + 1`) and `(C3)` (`hbridge` / `AvailableAt`
up to `H + 1`) are derived.

Definitions and statements only (`tools/paper-check.sh`).
-/

namespace MoltPetit.Model

/-- Hash inputs that occur through real slot `H + 1` (plus optional `extra`). -/
def OccPreimages256H (events : Nat → List SymEvent) (H : Nat) (gidSeed : Nat) (G : Block)
    (extra : Set SymTerm) : Set SymTerm :=
  { t | t = genesisPreimage gidSeed G ∨
        (∃ r ≤ H + 1, ∃ ev ∈ events r, ev.msg = .hash t) ∨
        t ∈ extra }

/-- Horizon-bounded ROM Preimage Knowledge (`H256` hits for `t ∈ S` up to slot `H + 1`). -/
def Hash256PreimageKnowledgeH (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (events : Nat → List SymEvent) (H : Nat) (keyOf : Block → Nat × Nat)
    (gidSeed gRand : Nat) (G : Block) : Prop :=
  ∀ r ≤ H + 1, ∀ (k : Fin (events r).length) (v : Nat) (t : SymTerm),
    (events r)[k].msg = .nat v →
    t ∈ S →
    v = Rust.hashToNat (h256 t) →
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t)

/-- Fault slots truncated to horizon `H` (unconstrained beyond `H`). -/
def badUpTo (bad : ByzantineSlots) (H : Nat) : ByzantineSlots :=
  fun s => s ≤ H ∧ bad s

/-- Finite-horizon 256-bit symbolic synchronous run up to slot `H` (real slot `H + 1`).
`(C1)` (`id_inj`) rests on `h256Inj : Hash256InjOn h256 (OccPreimages256H ...)` (`ass:hash`),
while `(C2)` (`ChainOrderOn` up to `H + 1`) and `(C3)` (`hbridge` / `AvailableAt`
up to `H + 1`) are derived, and unforgeability is projected from `hCustody` + `hHonestProd`. -/
structure SymbolicSyncRun256H (n : Nat) (spec : ModeSpec n) (Δ H : Nat) where
  Owner           : Type
  ownerOf         : Nat → Option Owner
  inNet           : Owner → Nat → Prop
  honestNonempty  : Nonempty Owner
  gidSeed         : Nat
  gRand           : Nat
  h256            : SymTerm → molt_petit.Hash
  extra           : Set SymTerm
  Adm             : Block → Prop
  exposed         : Exposure
  rented          : ByzantineSlots
  advBad          : ByzantineSlots
  offline         : ByzantineSlots
  outOfT          : ByzantineSlots
  honest_mapped   : ∀ s, 1 ≤ s → s ≤ H →
                      ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                      ∃ p : Owner, ownerOf (producerForSlot n s) = Option.some p ∧ inNet p s ∧
                        (let g := lastHonest (fun u => rented u ∨ advBad u ∨ (offline u ∨ outOfT u)) (s - 1)
                         1 ≤ g → inNet p g)
  events          : Nat → List SymEvent
  K               : Nat
  σ_t             : Nat
  δ_t             : Nat
  d_net           : Nat
  pre             : Owner → Nat → Nat
  post            : Owner → Nat → Nat
  newId           : Owner → Nat → Nat
  ch              : Owner → Nat → Nat
  kiOwn           : Owner → Nat → Nat
  recvPre         : Owner → Nat → List Chain
  recvPost        : Owner → Nat → List Chain
  postChain       : Owner → Nat → Chain
  hPostZero       : ∀ p : Owner, postChain p 0 = [genesisBlock (mkGenesisId256 h256 gidSeed)]
  hPostSucc       : ∀ (p : Owner) (s : Nat), s + 1 ≤ H →
                      postChain p (s + 1) =
                        let preC := (recvPre p (s + 1)).foldl
                          (sel n Δ s spec (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm)
                          (postChain p s)
                        (recvPost p (s + 1)).foldl
                          (sel n Δ (s + 1) spec (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm)
                          preC
  hMode           : ModeSpecOk spec
  hAdmFormed      : ∀ ⦃B : Block⦄, Adm B →
                      SymFormed256 h256
                        (OccPreimages256H events H gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) gidSeed (genesisBlock (mkGenesisId256 h256 gidSeed)) B
  hValidEv        : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
                      SymEventValid events (symKeyOf n) gidSeed gRand
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) r k
  h256Inj         : Hash256InjOn h256
                      (OccPreimages256H events H gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
  h256Pre         : Hash256PreimageKnowledgeH h256
                      (OccPreimages256H events H gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                      events H (symKeyOf n) gidSeed gRand
                      (genesisBlock (mkGenesisId256 h256 gidSeed))
  hT              : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo          : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → s * K ≤ pre p s + σ_t
  hPreHi          : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → pre p s ≤ s * K + δ_t
  hPostLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → (s + 1) * K ≤ post p s + σ_t + 1
  hPostHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreSigned  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H → c ∈ recvPre p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256
                          (OccPreimages256H events H gidSeed
                            (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                          (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (pre p s / K) B
  hRecvPostSigned : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → s ≤ H → c ∈ recvPost p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256
                          (OccPreimages256H events H gidSeed
                            (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                          (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (post p s / K) B
  hHonAdm         : ∀ (p : Owner) (s : Nat) (b : Block), 1 ≤ s → s ≤ H →
                      safetyProduced n Δ spec
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm offline ownerOf
                        newId ch kiOwn recvPre postChain p s = Option.some b → Adm b
  hCustody        : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length) (B : Block),
                      let ev := (events r)[k]
                      EventSignsBlock256 h256
                        (OccPreimages256H events H gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) ev B →
                      B.slot ≤ H →
                      Adm B → spec.blockFilter B →
                      B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      (ev.honest = true ∧ ¬ exposed B.slot r) ∨
                      (ev.honest = false ∧ exposed B.slot r)
  hHonestProd     : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length) (B : Block),
                      let ev := (events r)[k]
                      EventSignsBlock256 h256
                        (OccPreimages256H events H gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) ev B →
                      B.slot ≤ H →
                      Adm B → spec.blockFilter B →
                      B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      ev.honest = true →
                      ∃ (p : Owner) (s τ : Nat), 1 ≤ s ∧ s ≤ H ∧
                        safetyProduced n Δ spec
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm offline ownerOf
                          newId ch kiOwn recvPre postChain p s = Option.some B ∧
                        pre p s ≤ τ ∧ τ ≤ pre p s + d_net ∧ τ / K = r
  hExpDecomp      : ∀ (r_sig : Nat) (B : Block), r_sig ≤ H + 1 → B.slot ≤ H →
                      Adm B → spec.blockFilter B →
                      B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      exposed B.slot r_sig →
                      (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  hNet            : ∀ (p : Owner) (s : Nat) (b : Block),
                      1 ≤ s → s ≤ H → ¬ outOfT s →
                      safetyProduced n Δ spec
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm offline ownerOf
                        newId ch kiOwn recvPre postChain p s = Option.some b →
                      ∀ (v : Owner) (s' : Nat), s' ≤ H → inNet v s' →
                        pre p s + d_net ≤ post v s' →
                        safetyPreChain n Δ spec
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm
                          recvPre postChain p s ++ [b] ∈ recvPost v s'

/-- Genesis block of a `SymbolicSyncRun256H`. -/
def SymbolicSyncRun256H.G {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) : Block :=
  genesisBlock (mkGenesisId256 r.h256 r.gidSeed)

/-- Combined fault slots of a `SymbolicSyncRun256H`. -/
def SymbolicSyncRun256H.bad {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ (r.offline s ∨ r.outOfT s)

/-- Derived `TimedLog` of a `SymbolicSyncRun256H`. -/
noncomputable def SymbolicSyncRun256H.log {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) : TimedLog :=
  traceLog256 r.h256 (OccPreimages256H r.events H r.gidSeed r.G r.extra) (symKeyOf n) r.events

/-- Pre-slot chain of a `SymbolicSyncRun256H`. -/
noncomputable def SymbolicSyncRun256H.preChain {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) (p : r.Owner) : Nat → Chain :=
  safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p

/-- Honest block production of a `SymbolicSyncRun256H`. -/
noncomputable def SymbolicSyncRun256H.produced {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) (p : r.Owner) (s : Nat) : Option Block :=
  safetyProduced n Δ spec r.G r.Adm r.offline r.ownerOf
    r.newId r.ch r.kiOwn r.recvPre r.postChain p s

end MoltPetit.Model

namespace Rust

open Aeneas Std Result MoltPetit.Model

/-- Spec-level copy of `Rust.toModelSignedChain` for `Spec/SymbolicCrypto256H.lean`. -/
def toModelSignedChain256 : molt_petit.SignedChain → MoltPetit.Model.SignedChain molt_petit.Hash
  | .SNil => []
  | .SCons b sig tl => { block := toModelBlock b, sig := sig } :: toModelSignedChain256 tl

/-- Spec-level copy of `Rust.selectSignedChainFold` for `Spec/SymbolicCrypto256H.lean`. -/
def selectSignedChainFold256 {C : Type} (I : molt_petit.Crypto C) (n delta now : U64)
    (mode : molt_petit.SelectMode) (g : molt_petit.Block) (crypto : C)
    (cur : molt_petit.Chain) : List molt_petit.SignedChain → Result molt_petit.Chain
  | [] => ok cur
  | cand :: rest => do
    let next ← molt_petit.select_signed_chain I n delta now mode g crypto cur cand
    selectSignedChainFold256 I n delta now mode g crypto next rest

/-- Rust-executed node schedule matching a `SymbolicSyncRun256H` over a finite `u64`
slot horizon `H` using `molt_petit.select_chain_list`. -/
structure SymbolicRustTimedExecution
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat} {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    (g : molt_petit.Block) where
  hG           : r.G = toModelBlock g
  recvPreRust  : r.Owner → Nat → molt_petit.ChainList
  recvPostRust : r.Owner → Nat → molt_petit.ChainList
  hRecvPre     : ∀ p s, s ≤ H → (toChainList256 (recvPreRust p s)).map toModelChain = r.recvPre p s
  hRecvPost    : ∀ p s, s ≤ H → (toChainList256 (recvPostRust p s)).map toModelChain = r.recvPost p s
  hPreAdm      : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPreRust p s), ∀ B ∈ toModelChain c,
                   B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  hPostAdm     : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPostRust p s), ∀ B ∈ toModelChain c,
                   B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  rustPre      : r.Owner → Nat → molt_petit.Chain
  rustPost     : r.Owner → Nat → molt_petit.Chain
  hInitPre     : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost    : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre     : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
                   molt_petit.select_chain_list n delta su64 mode g (rustPost p s) (recvPreRust p (s + 1)) =
                     ok (rustPre p (s + 1))
  hStepPost    : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
                   molt_petit.select_chain_list n delta sp1 mode g (rustPre p (s + 1)) (recvPostRust p (s + 1)) =
                     ok (rustPost p (s + 1))

/-- Signed-chain Rust execution matching a `SymbolicSyncRun256H` over a finite `u64`
slot horizon `H` using `molt_petit.select_signed_chain`.
`hPreAdm`/`hPostAdm` is a one-way condition only on received wire chains within `s ≤ H`
that pass the signature check (`sigsOk = true`), letting adversarial wire chains with
invalid signatures appear freely and be rejected at runtime. It replaces the global iff
`hAdmEq`, which fails for any signature scheme that also verifies signatures on blocks
whose `id` is not the hash of their fields (though not for every conceivable `Crypto`).
Consequently, the caller must make sure that received chains passing the signature check
have correctly hashed ids (`r.Adm` / `SymFormed256`), because `molt_petit.select_signed_chain`
does not recompute block ids. -/
structure SymbolicRustSignedTimedExecution
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat} {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    (g : molt_petit.Block) where
  hG             : r.G = toModelBlock g
  recvPreSigned  : r.Owner → Nat → List molt_petit.SignedChain
  recvPostSigned : r.Owner → Nat → List molt_petit.SignedChain
  hRecvPre       : ∀ p s, s ≤ H →
                     ((recvPreSigned p s).filter
                       (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc))).map
                       (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain256 sc)) = r.recvPre p s
  hRecvPost      : ∀ p s, s ≤ H →
                     ((recvPostSigned p s).filter
                       (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc))).map
                       (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain256 sc)) = r.recvPost p s
  hPreAdm        : ∀ p s, s ≤ H → ∀ sc ∈ recvPreSigned p s,
                     MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
                     ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain256 sc),
                       B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  hPostAdm       : ∀ p s, s ≤ H → ∀ sc ∈ recvPostSigned p s,
                     MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 sc) = true →
                     ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain256 sc),
                       B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  rustPre        : r.Owner → Nat → molt_petit.Chain
  rustPost       : r.Owner → Nat → molt_petit.Chain
  hInitPre       : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost      : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre       : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
                     selectSignedChainFold256 I n delta su64 mode g crypto
                       (rustPost p s) (recvPreSigned p (s + 1)) = ok (rustPre p (s + 1))
  hStepPost      : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
                     selectSignedChainFold256 I n delta sp1 mode g crypto
                       (rustPre p (s + 1)) (recvPostSigned p (s + 1)) = ok (rustPost p (s + 1))

end Rust
