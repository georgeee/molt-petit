import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.RustBridge

/-!
# 256-bit Symbolic (Dolev-Yao) Cryptographic Model for Rust

Additive 256-bit Dolev-Yao layer reusing `SymTerm`, `Derivable`, `genesisPreimage`,
`blockPreimage`, `blockMsg`, `symKeyOf`, `publishedBefore`, `publishedBy`, and
`traceLog` from `Spec/SymbolicCrypto.lean`, parameterized by `h256 : SymTerm → molt_petit.Hash`
and `sigOfHash : molt_petit.Hash → Option SymTerm`.

Unlike an unbounded `termToNat` embedding, collision-resistance `(C1)`
of a 256-bit hash cannot hold on all of `SymTerm` (pigeonhole), so `(C1)` rests
explicitly on `ass:hash` (`Hash256InjOn h256 S`) over `S = OccPreimages256 events gidSeed G extra`
(or `LockOccPreimages256` in Mode 3). The theorems accept any `events : Nat → List SymEvent`
and `extra : Set SymTerm` (they do not require `events` to end at the check time);
`Hash256InjOn` quantifies over `genesisPreimage gidSeed G`, all formed events across all
`r : Nat` in `events`, and `extra`. Callers modelling a finite check-time prefix may pass
an `events` log that is empty after the check time (with `extra = ∅`), while `(C2)`
(`ChainOrderOn`) and `(C3)` (`hbridge` / `AvailableAt`) are derived from `Derivable` +
`SymEventValid256` + check-time signature holding.

Definitions only (`tools/paper-check.sh`).
-/

namespace MoltPetit.Model

/-- Collision-resistance (`ass:hash`) of a 256-bit hash `h256` on a set `S`
of occurring symbolic preimages. -/
def Hash256InjOn (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm) : Prop :=
  ∀ ⦃t₁ t₂ : SymTerm⦄, t₁ ∈ S → t₂ ∈ S → h256 t₁ = h256 t₂ → t₁ = t₂

/-- Occurring-input preimage set for 256-bit ROM injectivity:
the genesis preimage, every formed event's `blockPreimage` across all `r : Nat`
in `events`, and any `extra` preimages. The statements do not require `events` to
stop at the check time (nor `extra` to be finite); `Hash256InjOn` applies to every
preimage in this set, and callers may pass an `events` log empty after the check
time (with `extra = ∅`) so the domain stays finite. -/
def OccPreimages256 (events : Nat → List SymEvent) (gidSeed : Nat) (G : Block)
    (extra : Set SymTerm) : Set SymTerm :=
  { t | t = genesisPreimage gidSeed G ∨
        (∃ r : Nat, ∃ ev ∈ events r, ev.formed = true ∧ t = blockPreimage ev.block ev.parentSig) ∨
        t ∈ extra }

/-- Inductive 256-bit symbolic formation of block `B` rooted at `G`, with every
hashed preimage belonging to the ROM domain `S`. -/
inductive SymFormedTerm256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G : Block) :
    Block → SymTerm → Prop
  | genesis :
      genesisPreimage gidSeed G ∈ S →
      G.prev = Option.none →
      G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)) →
      SymFormedTerm256 h256 S keyOf gidSeed G G (SymTerm.hash (genesisPreimage gidSeed G))
  | step {P B : Block} {pIdT : SymTerm} :
      SymFormedTerm256 h256 S keyOf gidSeed G P pIdT →
      blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)) ∈ S →
      B.prev = Option.some P.id →
      B.id = Rust.hashToNat (h256 (blockPreimage B
        (SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)))) →
      SymFormedTerm256 h256 S keyOf gidSeed G B
        (SymTerm.hash (blockPreimage B
          (SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT))))

/-- Existential wrapper: `B` has a 256-bit formed symbolic id chain rooted at `G` in `S`. -/
def SymFormed256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G B : Block) : Prop :=
  ∃ idT, SymFormedTerm256 h256 S keyOf gidSeed G B idT

/-- Causal validity of event `k` in real slot `r` under 256-bit `h256` and ROM domain `S`.
Formed events derive their symbolic id term from strictly earlier published terms and
record `hashToNat (h256 (blockPreimage ...))` as `ev.block.id`; unformed events cannot
guess the 256-bit `h256` output of any `t ∈ S` before `.hash t` is published. -/
def SymEventValid256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (events : Nat → List SymEvent) (keyOf : Block → Nat × Nat)
    (gidSeed : Nat) (G : Block) (r : Nat) (k : Fin (events r).length) : Prop :=
  let ev := (events r)[k]
  let pub := publishedBefore events keyOf gidSeed G r k.val
  if ev.formed then
    blockPreimage ev.block ev.parentSig ∈ S ∧
    ev.block.id = Rust.hashToNat (h256 (blockPreimage ev.block ev.parentSig)) ∧
    Derivable pub ev.idTerm
  else
    ∀ t ∈ S, ev.block.id = Rust.hashToNat (h256 t) → .hash t ∈ pub

/-- Verifier-at-`R` signature predicate in the 256-bit symbolic layer:
verifier at real slot `R` holds a verifying signature term for `B` derivable
from `publishedBy ... R` (for `B ≠ G`), where `B.id = Rust.hashToNat (h256 pre)`. -/
def SymSignedAtNonGen256 (h256 : SymTerm → molt_petit.Hash)
    (keyOf : Block → Nat × Nat) (events : Nat → List SymEvent)
    (gidSeed : Nat) (G : Block) (R : Nat) (B : Block) : Prop :=
  B ≠ G ∧
  ∃ pre s : SymTerm,
    B.id = Rust.hashToNat (h256 pre) ∧
    Derivable (publishedBy events keyOf gidSeed G R) s ∧
    s = .sig (keyOf B).1 (keyOf B).2 (blockMsg B (.hash pre))

/-- 256-bit symbolic execution replacing `SigningExecutionOn`.
`(C1)` (`id_inj`) rests on `h256Inj : Hash256InjOn h256 (OccPreimages256 ...)` (`ass:hash`),
while `(C2)` (`ChainOrderOn`) and `(C3)` (`hbridge`) are derived. -/
structure SymbolicExecution256 (Adm : Block → Prop) (exposed : Exposure) (G : Block) where
  gidSeed  : Nat
  h256     : SymTerm → molt_petit.Hash
  extra    : Set SymTerm
  keyOf    : Block → Nat × Nat
  events   : Nat → List SymEvent
  hGFormed : G.prev = Option.none ∧
             G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G))
  hAdm     : ∀ ⦃B : Block⦄, Adm B →
             SymFormed256 h256 (OccPreimages256 events gidSeed G extra) keyOf gidSeed G B
  hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
             SymEventValid256 h256 (OccPreimages256 events gidSeed G extra)
               events keyOf gidSeed G r k
  h256Inj  : Hash256InjOn h256 (OccPreimages256 events gidSeed G extra)
  hCustody : ∀ (r : Nat) (k : Fin (events r).length),
             let ev := (events r)[k]
             Adm ev.block →
             (ev.honest = true ∧ ¬ exposed ev.block.slot r) ∨
             (ev.honest = false ∧ exposed ev.block.slot r)
  hHonOnce : ∀ (r r' : Nat) (k : Fin (events r).length) (k' : Fin (events r').length),
             let e₁ := (events r)[k]
             let e₂ := (events r')[k']
             Adm e₁.block → Adm e₂.block →
             e₁.honest = true → e₂.honest = true →
             e₁.block.slot = e₂.block.slot →
             e₁.block = e₂.block

/-- 256-bit symbolic genesis identifier for `genesisBlock 0`. -/
def mkGenesisId256 (h256 : SymTerm → molt_petit.Hash) (gidSeed : Nat) : Nat :=
  Rust.hashToNat (h256 (genesisPreimage gidSeed (genesisBlock 0)))

/-- 256-bit symbolic safety-only timed run.
`(C1)` (`hIdInj`) rests on `h256Inj : Hash256InjOn h256 (OccPreimages256 ...)` (`ass:hash`);
`(C2)` (`hChainOrder`) and `(C3)` (`hRecvPreAvail` / `hRecvPostAvail`) are derived,
and `hUnforge` is projected from `hCustody` + `hHonestProd`. -/
structure SymbolicSafetyRun256 (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  Owner           : Type
  ownerOf         : Nat → Option Owner
  gidSeed         : Nat
  h256            : SymTerm → molt_petit.Hash
  extra           : Set SymTerm
  Adm             : Block → Prop
  exposed         : Exposure
  offline         : ByzantineSlots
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
  hPostSucc       : ∀ (p : Owner) (s : Nat),
                      postChain p (s + 1) =
                        let preC := (recvPre p (s + 1)).foldl
                          (sel n Δ s spec (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm)
                          (postChain p s)
                        (recvPost p (s + 1)).foldl
                          (sel n Δ (s + 1) spec (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm)
                          preC
  hAdmFormed      : ∀ ⦃B : Block⦄, Adm B →
                      SymFormed256 h256
                        (OccPreimages256 events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) gidSeed (genesisBlock (mkGenesisId256 h256 gidSeed)) B
  hValidEv        : ∀ (r : Nat) (k : Fin (events r).length),
                      SymEventValid256 h256
                        (OccPreimages256 events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        events (symKeyOf n) gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) r k
  h256Inj         : Hash256InjOn h256
                      (OccPreimages256 events gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
  hT              : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo          : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi          : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreSigned  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256 (symKeyOf n) events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (pre p s / K) B
  hRecvPostSigned : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256 (symKeyOf n) events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (post p s / K) B
  hCustody        : ∀ (r : Nat) (k : Fin (events r).length),
                      let ev := (events r)[k]
                      Adm ev.block → spec.blockFilter ev.block →
                      ev.block ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      (ev.honest = true ∧ ¬ exposed ev.block.slot r) ∨
                      (ev.honest = false ∧ exposed ev.block.slot r)
  hHonestProd     : ∀ (r : Nat) (k : Fin (events r).length),
                      let ev := (events r)[k]
                      Adm ev.block → spec.blockFilter ev.block →
                      ev.block ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      ev.honest = true →
                      ∃ (p : Owner) (s τ : Nat),
                        safetyProduced n Δ spec
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm offline ownerOf
                          newId ch kiOwn recvPre postChain p s = Option.some ev.block ∧
                        pre p s ≤ τ ∧ τ ≤ pre p s + d_net ∧ τ / K = r

/-- Genesis block of a `SymbolicSafetyRun256`. -/
def SymbolicSafetyRun256.G {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) : Block :=
  genesisBlock (mkGenesisId256 r.h256 r.gidSeed)

/-- Derived `TimedLog` of a `SymbolicSafetyRun256`. -/
noncomputable def SymbolicSafetyRun256.log {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) : TimedLog :=
  traceLog r.events

/-- Pre-slot chain of a `SymbolicSafetyRun256`. -/
noncomputable def SymbolicSafetyRun256.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) (p : r.Owner) : Nat → Chain :=
  safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p

/-- Honest block production of a `SymbolicSafetyRun256`. -/
noncomputable def SymbolicSafetyRun256.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  safetyProduced n Δ spec r.G r.Adm r.offline r.ownerOf
    r.newId r.ch r.kiOwn r.recvPre r.postChain p s

/-- Unchained 256-bit symbolic genesis-hash predicate (Mode 3 theft). -/
def SymGenesisHashed256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (gidSeed : Nat) (B : Block) : Prop :=
  genesisPreimage gidSeed B ∈ S ∧
  B.prev = Option.none ∧
  B.id = Rust.hashToNat (h256 (genesisPreimage gidSeed B))

/-- Unchained 256-bit symbolic non-genesis block-hash predicate (Mode 3 theft). -/
def SymBlockHashed256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (B : Block) : Prop :=
  ∃ p : SymTerm, blockPreimage B p ∈ S ∧ B.id = Rust.hashToNat (h256 (blockPreimage B p))

/-- Decode a nonnegative `< 2^256` integer into a 4-limb `molt_petit.Hash`. -/
def natToHash256 (v : Nat) : molt_petit.Hash :=
  { a := ⟨v % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩
    b := ⟨(v / 2 ^ 64) % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩
    c := ⟨(v / 2 ^ 128) % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩
    d := ⟨(v / 2 ^ 192) % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64)⟩ }

/-- `MoltPetit.SigOps` instantiation for 256-bit symbolic TypeScript verification,
decoding signature handles solely via `sigOfHash` (no total `sig256` injection). -/
def tsSymSigOps256 (h256 : SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option SymTerm) : MoltPetit.SigOps where
  sign _ _ _ _ _ := -1
  keyFor i j :=
    if 0 ≤ i ∧ 0 ≤ j then Int.ofNat (Nat.pair i.toNat j.toNat) else -1
  blockId slot height prev ps ch ki :=
    if 0 ≤ slot ∧ 0 ≤ height ∧ 0 ≤ ch ∧ 0 ≤ ki ∧ 0 ≤ ps ∧ ps.toNat < 2 ^ 256 ∧
        prev.all (fun p => decide (0 ≤ p)) then
      match sigOfHash (natToHash256 ps.toNat) with
      | Option.some psT =>
        let b : Block :=
          { slot := slot.toNat, height := height.toNat,
            prev := prev.map Int.toNat, id := 0,
            contentsHash := ch.toNat, keyIndex := ki.toNat }
        Int.ofNat (Rust.hashToNat (h256 (blockPreimage b psT)))
      | Option.none => -1
    else -1
  verify pk slot height prev id sig :=
    if 0 ≤ pk ∧ 0 ≤ slot ∧ 0 ≤ height ∧ 0 ≤ id ∧ 0 ≤ sig ∧
        sig.toNat < 2 ^ 256 ∧ prev.all (fun p => decide (0 ≤ p)) then
      let k := pk.toNat.unpair
      match sigOfHash (natToHash256 sig.toNat) with
      | Option.some (.sig i j (.pair (.nat s) (.pair (.nat ht) (.pair p (.pair (.hash pre) (.pair (.nat ch) (.nat ki))))))) =>
        decide (i = k.1 ∧ j = k.2 ∧ j = ki ∧ s = slot.toNat ∧ ht = height.toNat ∧
          p = optNatTerm (prev.map Int.toNat) ∧
          id = Int.ofNat (Rust.hashToNat (h256 pre)))
      | _ => false
    else false

end MoltPetit.Model

namespace Rust

open Aeneas Std Result MoltPetit.Model

/-- `I.verify` specification against `(h256, sigOfHash)`: every Rust-verifying
signature `s` on `b` decodes via `sigOfHash` to a symbolic signature over
`blockMsg (toModelBlock b) (.hash pre)` with `(toModelBlock b).id = hashToNat (h256 pre)`. -/
def RustVerify256 {C : Type} (I : molt_petit.Crypto C) (crypto : C) (n : Std.U64)
    (h256 : SymTerm → molt_petit.Hash) (sigOfHash : molt_petit.Hash → Option SymTerm) : Prop :=
  ∀ (b : molt_petit.Block) (s : molt_petit.Hash),
    SigOn I crypto n b s →
    ∃ (pre sT : SymTerm),
      (toModelBlock b).id = hashToNat (h256 pre) ∧
      sigOfHash s = Option.some sT ∧
      sT = .sig (symKeyOf n.val (toModelBlock b)).1
                (symKeyOf n.val (toModelBlock b)).2
                (blockMsg (toModelBlock b) (.hash pre))

/-- `I.block_id` specification against `(h256, sigOfHash)`. -/
def RustBlockId256 {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    (h256 : SymTerm → molt_petit.Hash) (sigOfHash : molt_petit.Hash → Option SymTerm) : Prop :=
  ∀ (b : molt_petit.Block) (ps bid : molt_petit.Hash) (pSig : SymTerm),
    sigOfHash ps = Option.some pSig →
    I.block_id crypto b.slot b.height b.prev (Option.some ps) b.contents_hash b.key_index =
      ok bid →
    bid = h256 (blockPreimage (toModelBlock b) pSig)

/-- Bundled 256-bit symbolic deployment configuration for Rust (`CryptoD`). -/
structure RustDeploySym256 {C : Type} (I : molt_petit.CryptoD C) (crypto : C)
    (n : Std.U64) (G : molt_petit.Block) where
  gidSeed     : Nat
  h256        : SymTerm → molt_petit.Hash
  sigOfHash   : molt_petit.Hash → Option SymTerm
  extra       : Set SymTerm
  events      : Nat → List SymEvent
  Adm         : MoltPetit.Model.Block → Prop
  exposed     : MoltPetit.Model.Exposure
  hG256       : G.prev = Option.none ∧
                G.id = h256 (genesisPreimage gidSeed (toModelBlock G))
  hVerify256  : RustVerify256 I.CryptoInst crypto n h256 sigOfHash
  hAdmFormed  : ∀ ⦃B : MoltPetit.Model.Block⦄, Adm B →
                SymFormed256 h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  (symKeyOf n.val) gidSeed (toModelBlock G) B
  hValidEv    : ∀ (r : Nat) (k : Fin (events r).length),
                SymEventValid256 h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  events (symKeyOf n.val) gidSeed (toModelBlock G) r k
  hCustody    : ∀ (r : Nat) (k : Fin (events r).length),
                let ev := (events r)[k]
                Adm ev.block →
                (ev.honest = true ∧ ¬ exposed ev.block.slot r) ∨
                (ev.honest = false ∧ exposed ev.block.slot r)
  hHonOnce    : ∀ (r r' : Nat) (k : Fin (events r).length) (k' : Fin (events r').length),
                let e₁ := (events r)[k]
                let e₂ := (events r')[k']
                Adm e₁.block → Adm e₂.block →
                e₁.honest = true → e₂.honest = true →
                e₁.block.slot = e₂.block.slot →
                e₁.block = e₂.block
  h256InjOn   : Hash256InjOn h256 (OccPreimages256 events gidSeed (toModelBlock G) extra)

/-- Check-time signature holding on a Rust `SignedChain` suffix. -/
def SymHeldRustSuffixAt (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed : Nat)
    (G : MoltPetit.Model.Block) (R : Nat) : molt_petit.SignedChain → Prop
  | .SNil => True
  | .SCons b s tl =>
      (toModelBlock b ≠ G →
        ∃ sT : SymTerm, sigOfHash s = Option.some sT ∧
          Derivable (publishedBy events (symKeyOf n) gidSeed G R) sT) ∧
      SymHeldRustSuffixAt sigOfHash n events gidSeed G R tl

/-- Check-time signature holding on a Rust deployed history `bs` and suffix `suffix`. -/
def SymHeldRustChainAt (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed : Nat)
    (G : MoltPetit.Model.Block) (R : Nat) (bs : List (molt_petit.Block × molt_petit.Hash))
    (suffix : molt_petit.SignedChain) : Prop :=
  (∀ p ∈ bs, toModelBlock p.1 ≠ G →
    ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed G R) sT) ∧
  SymHeldRustSuffixAt sigOfHash n events gidSeed G R suffix

/-- Check-time signature holding on a TS `SignedChain` with `< 2^256` integer
signature handles decoded via `sigOfHash`. -/
def SymHeldTSChainAt256 (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed : Nat)
    (G : MoltPetit.Model.Block) (R : Nat)
    (sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature) : Prop :=
  ∀ sb ∈ sc, sb.block ≠ G →
    ∃ sT : SymTerm,
      0 ≤ sb.sig ∧ sb.sig.toNat < 2 ^ 256 ∧
      sigOfHash (natToHash256 sb.sig.toNat) = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed G R) sT

/-- Preimages hashed along a deployed history `bs`. -/
def histPreimages256 (sigOfHash : molt_petit.Hash → Option SymTerm) :
    molt_petit.Hash → List (molt_petit.Block × molt_petit.Hash) → Set SymTerm
  | _, [] => ∅
  | ps, (b, s) :: rest =>
      { t | ∃ pSig : SymTerm, sigOfHash ps = Option.some pSig ∧
            t = blockPreimage (toModelBlock b) pSig } ∪
      histPreimages256 sigOfHash s rest

/-- Preimages hashed along a signed Rust suffix `sc`. -/
def suffixPreimages256 (sigOfHash : molt_petit.Hash → Option SymTerm) :
    molt_petit.Hash → molt_petit.SignedChain → Set SymTerm
  | _, .SNil => ∅
  | ps, .SCons b s tl =>
      { t | ∃ pSig : SymTerm, sigOfHash ps = Option.some pSig ∧
            t = blockPreimage (toModelBlock b) pSig } ∪
      suffixPreimages256 sigOfHash s tl

/-- Exact finite set of occurring preimages for two Mode-3 deployed chains. -/
def LockOccPreimages256 (sigOfHash : molt_petit.Hash → Option SymTerm)
    (gidSeed : Nat) (G : molt_petit.Block) (sG : molt_petit.Hash)
    (bs : List (molt_petit.Block × molt_petit.Hash)) (ts : molt_petit.Hash)
    (suffix : molt_petit.SignedChain)
    (bs' : List (molt_petit.Block × molt_petit.Hash)) (ts' : molt_petit.Hash)
    (suffix' : molt_petit.SignedChain) : Set SymTerm :=
  { t | t = genesisPreimage gidSeed (toModelBlock G) } ∪
  histPreimages256 sigOfHash sG bs ∪
  suffixPreimages256 sigOfHash ts suffix ∪
  histPreimages256 sigOfHash sG bs' ∪
  suffixPreimages256 sigOfHash ts' suffix'

/-- Every signature in a Rust `SignedChain` decodes via `sigOfHash`. -/
def SymSignedChainDecoded (sigOfHash : molt_petit.Hash → Option SymTerm) :
    molt_petit.SignedChain → Prop
  | .SNil => True
  | .SCons _ s tl =>
      (∃ sT : SymTerm, sigOfHash s = Option.some sT) ∧
      SymSignedChainDecoded sigOfHash tl

/-- Every signature in `(sG, bs, suffix)` decodes via `sigOfHash`. -/
def SymLockSigsDecoded (sigOfHash : molt_petit.Hash → Option SymTerm)
    (sG : molt_petit.Hash) (bs : List (molt_petit.Block × molt_petit.Hash))
    (suffix : molt_petit.SignedChain) : Prop :=
  (∃ sT : SymTerm, sigOfHash sG = Option.some sT) ∧
  (∀ p ∈ bs, ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT) ∧
  SymSignedChainDecoded sigOfHash suffix

/-- Spec-level copy of `Rust.toModelMode` for `Spec/Statements.lean` signatures. -/
def toModelMode256 (n : Nat) (rosterGen : Nat → Nat) :
    molt_petit.SelectMode → MoltPetit.Model.ModeSpec n
  | .Plain => MoltPetit.Model.ModeSpec.plain n
  | .KeyMono => MoltPetit.Model.ModeSpec.mode1 n
  | .Sched era => MoltPetit.Model.ModeSpec.mode2 n (fun s => s / era.val)
  | .Lock => MoltPetit.Model.ModeSpec.mode3 n rosterGen

/-- Spec-level copy of `Rust.toChainList` for `Spec/Statements.lean` signatures. -/
def toChainList256 : molt_petit.ChainList → List molt_petit.Chain
  | .CNil => []
  | .CCons c rest => c :: toChainList256 rest

/-- Spec-level copy of `Rust.ChainNoOverflow` for `Spec/Statements.lean` signatures. -/
def ChainNoOverflow256 (n : U64) (c : MoltPetit.Model.Chain) : Prop :=
  c.length ≤ U64.max ∧
  ∀ b ∈ c, b.slot + 1 + n.val ≤ U64.max ∧ b.height + 1 ≤ U64.max

/-- Rust-executed node schedule matching a `SymbolicSafetyRun256` over a finite `u64`
slot horizon `H`. -/
structure SymbolicRustSafetyTimedExecution
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (r : SymbolicSafetyRun256 n.val (toModelMode256 n.val rosterGen mode) delta.val)
    (g : molt_petit.Block) (H : Nat) where
  hG : r.G = toModelBlock g
  recvPreRust : r.Owner → Nat → molt_petit.ChainList
  recvPostRust : r.Owner → Nat → molt_petit.ChainList
  hRecvPre : ∀ p s, s ≤ H → (toChainList256 (recvPreRust p s)).map toModelChain = r.recvPre p s
  hRecvPost : ∀ p s, s ≤ H → (toChainList256 (recvPostRust p s)).map toModelChain = r.recvPost p s
  hPreOv : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPreRust p s),
    ChainNoOverflow256 n (toModelChain c)
  hPostOv : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPostRust p s),
    ChainNoOverflow256 n (toModelChain c)
  hPreAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPreRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  hPostAdm : ∀ p s, s ≤ H → ∀ c ∈ toChainList256 (recvPostRust p s), ∀ B ∈ toModelChain c,
    B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode256 n.val rosterGen mode).blockFilter B)
  rustPre : r.Owner → Nat → molt_petit.Chain
  rustPost : r.Owner → Nat → molt_petit.Chain
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    molt_petit.select_chain_list n delta su64 mode g (rustPost p s) (recvPreRust p (s + 1)) =
      ok (rustPre p (s + 1))
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    molt_petit.select_chain_list n delta sp1 mode g (rustPre p (s + 1)) (recvPostRust p (s + 1)) =
      ok (rustPost p (s + 1))

end Rust
