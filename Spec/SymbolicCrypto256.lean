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

/-- Concrete 256-bit digest represented by a symbolic signed message `m`. -/
def msgDigest256 (h256 : SymTerm → molt_petit.Hash) : SymTerm → Option Nat
  | .hash t => Option.some (Rust.hashToNat (h256 t))
  | .nat v  => Option.some v
  | _       => Option.none

/-- Collision-resistance (`ass:hash`) of a 256-bit hash `h256` on a set `S`
of occurring symbolic preimages. -/
def Hash256InjOn (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm) : Prop :=
  ∀ ⦃t₁ t₂ : SymTerm⦄, t₁ ∈ S → t₂ ∈ S → h256 t₁ = h256 t₂ → t₁ = t₂

/-- Occurring-input preimage set for 256-bit ROM injectivity:
the genesis preimage, every event's hashed message `.hash t` across all `r : Nat`
in `events`, and any `extra` preimages. -/
def OccPreimages256 (events : Nat → List SymEvent) (gidSeed : Nat) (G : Block)
    (extra : Set SymTerm) : Set SymTerm :=
  { t | t = genesisPreimage gidSeed G ∨
        (∃ r : Nat, ∃ ev ∈ events r, ev.msg = .hash t) ∨
        t ∈ extra }

/-- Standard hash assumption 2 (ROM Preimage Knowledge on `S`):
whenever an event signs raw bytes `.nat v` matching `h256 t` for `t ∈ S`,
`.hash t` is already derivable from the terms published before that event. -/
def Hash256PreimageKnowledge (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (events : Nat → List SymEvent) (keyOf : Block → Nat × Nat)
    (gidSeed gRand : Nat) (G : Block) : Prop :=
  ∀ (r : Nat) (k : Fin (events r).length) (v : Nat) (t : SymTerm),
    (events r)[k].msg = .nat v →
    t ∈ S →
    v = Rust.hashToNat (h256 t) →
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t)

/-- Event `ev` signs block `B` under `B`'s producer key and `B`'s 256-bit hashed id in `S`. -/
def EventSignsBlock256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (ev : SymEvent) (B : Block) : Prop :=
  ev.key = keyOf B ∧
  ∃ pSig : SymTerm,
    blockPreimage B pSig ∈ S ∧
    B.id = Rust.hashToNat (h256 (blockPreimage B pSig)) ∧
    msgDigest256 h256 ev.msg = Option.some B.id

open Classical in
/-- Recover the unique domain-1 block in `S` signed by `ev`, if any. -/
noncomputable def eventBlock256? (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (ev : SymEvent) : Option Block :=
  if h : ∃ B, EventSignsBlock256 h256 S keyOf ev B
  then Option.some (Classical.choose h) else Option.none

open Classical in
/-- Project the per-slot event trace into the model's `TimedLog` via `EventSignsBlock256`. -/
noncomputable def traceLog256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (events : Nat → List SymEvent) : TimedLog :=
  fun r => ((events r).filterMap (eventBlock256? h256 S keyOf)).toFinset

/-- Inductive 256-bit symbolic formation of block `B` rooted at `G`, with every
hashed preimage belonging to the ROM domain `S`, allowing randomized parent signatures. -/
inductive SymFormedTerm256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G : Block) :
    Block → SymTerm → Prop
  | genesis :
      genesisPreimage gidSeed G ∈ S →
      G.prev = Option.none →
      G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)) →
      SymFormedTerm256 h256 S keyOf gidSeed G G (SymTerm.hash (genesisPreimage gidSeed G))
  | step {P B : Block} {pIdT pMsg : SymTerm} {ρP : Nat} :
      SymFormedTerm256 h256 S keyOf gidSeed G P pIdT →
      msgDigest256 h256 pMsg = Option.some P.id →
      blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP) ∈ S →
      B.prev = Option.some P.id →
      B.id = Rust.hashToNat (h256 (blockPreimage B
        (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP))) →
      SymFormedTerm256 h256 S keyOf gidSeed G B
        (SymTerm.hash (blockPreimage B
          (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP)))

/-- Existential wrapper: `B` has a 256-bit formed symbolic id chain rooted at `G` in `S`. -/
def SymFormed256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G B : Block) : Prop :=
  ∃ idT, SymFormedTerm256 h256 S keyOf gidSeed G B idT

/-- Verifier-at-`R` signature predicate in the 256-bit symbolic layer:
verifier at real slot `R` holds a verifying signature term on `msg` representing `B.id`
derivable from `publishedBy ... R` (for `B ≠ G`), where `blockPreimage B pSig ∈ S`
and `B.id = Rust.hashToNat (h256 (blockPreimage B pSig))`. -/
def SymSignedAtNonGen256 (h256 : SymTerm → molt_petit.Hash) (S : Set SymTerm)
    (keyOf : Block → Nat × Nat) (events : Nat → List SymEvent)
    (gidSeed gRand : Nat) (G : Block) (R : Nat) (B : Block) : Prop :=
  B ≠ G ∧
  ∃ (pSig msg : SymTerm) (ρ : Nat),
    blockPreimage B pSig ∈ S ∧
    B.id = Rust.hashToNat (h256 (blockPreimage B pSig)) ∧
    msgDigest256 h256 msg = Option.some B.id ∧
    Derivable (publishedBy events keyOf gidSeed gRand G R)
      (.sig (keyOf B).1 (keyOf B).2 msg ρ)

/-- 256-bit symbolic execution replacing `SigningExecutionOn`.
`(C1)` (`id_inj`) rests on `h256Inj : Hash256InjOn h256 (OccPreimages256 ...)` (`ass:hash`),
while `(C2)` (`ChainOrderOn`) and `(C3)` (`hbridge`) are derived. -/
structure SymbolicExecution256 (Adm : Block → Prop) (exposed : Exposure) (G : Block) where
  gidSeed  : Nat
  gRand    : Nat
  h256     : SymTerm → molt_petit.Hash
  extra    : Set SymTerm
  keyOf    : Block → Nat × Nat
  events   : Nat → List SymEvent
  hGFormed : G.prev = Option.none ∧
             G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G))
  hAdm     : ∀ ⦃B : Block⦄, Adm B →
             SymFormed256 h256 (OccPreimages256 events gidSeed G extra) keyOf gidSeed G B
  hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
             SymEventValid events keyOf gidSeed gRand G r k
  h256Inj  : Hash256InjOn h256 (OccPreimages256 events gidSeed G extra)
  h256Pre  : Hash256PreimageKnowledge h256 (OccPreimages256 events gidSeed G extra)
               events keyOf gidSeed gRand G
  hCustody : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
             let ev := (events r)[k]
             EventSignsBlock256 h256 (OccPreimages256 events gidSeed G extra) keyOf ev B →
             Adm B →
             (ev.honest = true ∧ ¬ exposed B.slot r) ∨
             (ev.honest = false ∧ exposed B.slot r)
  hHonOnce : ∀ (r r' : Nat) (k : Fin (events r).length) (k' : Fin (events r').length)
               (B B' : Block),
             let e₁ := (events r)[k]
             let e₂ := (events r')[k']
             EventSignsBlock256 h256 (OccPreimages256 events gidSeed G extra) keyOf e₁ B →
             EventSignsBlock256 h256 (OccPreimages256 events gidSeed G extra) keyOf e₂ B' →
             Adm B → Adm B' →
             e₁.honest = true → e₂.honest = true →
             B.slot = B'.slot →
             B = B'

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
  gRand           : Nat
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
                      SymEventValid events (symKeyOf n) gidSeed gRand
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) r k
  h256Inj         : Hash256InjOn h256
                      (OccPreimages256 events gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
  h256Pre         : Hash256PreimageKnowledge h256
                      (OccPreimages256 events gidSeed
                        (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                      events (symKeyOf n) gidSeed gRand
                      (genesisBlock (mkGenesisId256 h256 gidSeed))
  hT              : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo          : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi          : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreSigned  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256
                          (OccPreimages256 events gidSeed
                            (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                          (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (pre p s / K) B
  hRecvPostSigned : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                        SymSignedAtNonGen256 h256
                          (OccPreimages256 events gidSeed
                            (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                          (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) (post p s / K) B
  hCustody        : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
                      let ev := (events r)[k]
                      EventSignsBlock256 h256
                        (OccPreimages256 events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) ev B →
                      Adm B → spec.blockFilter B →
                      B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      (ev.honest = true ∧ ¬ exposed B.slot r) ∨
                      (ev.honest = false ∧ exposed B.slot r)
  hHonestProd     : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
                      let ev := (events r)[k]
                      EventSignsBlock256 h256
                        (OccPreimages256 events gidSeed
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) extra)
                        (symKeyOf n) ev B →
                      Adm B → spec.blockFilter B →
                      B ≠ genesisBlock (mkGenesisId256 h256 gidSeed) →
                      ev.honest = true →
                      ∃ (p : Owner) (s τ : Nat),
                        safetyProduced n Δ spec
                          (genesisBlock (mkGenesisId256 h256 gidSeed)) Adm offline ownerOf
                          newId ch kiOwn recvPre postChain p s = Option.some B ∧
                        pre p s ≤ τ ∧ τ ≤ pre p s + d_net ∧ τ / K = r

/-- Genesis block of a `SymbolicSafetyRun256`. -/
def SymbolicSafetyRun256.G {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) : Block :=
  genesisBlock (mkGenesisId256 r.h256 r.gidSeed)

/-- Derived `TimedLog` of a `SymbolicSafetyRun256`. -/
noncomputable def SymbolicSafetyRun256.log {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) : TimedLog :=
  traceLog256 r.h256 (OccPreimages256 r.events r.gidSeed r.G r.extra) (symKeyOf n) r.events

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
  verify pk _slot _height _prev id sig :=
    if 0 ≤ pk ∧ 0 ≤ id ∧ 0 ≤ sig ∧ sig.toNat < 2 ^ 256 then
      let k := pk.toNat.unpair
      match sigOfHash (natToHash256 sig.toNat) with
      | Option.some (.sig i j m _ρ) =>
        decide (i = k.1 ∧ j = k.2 ∧ msgDigest256 h256 m = Option.some id.toNat)
      | _ => false
    else false

end MoltPetit.Model

namespace Rust

open Aeneas Std Result MoltPetit.Model

/-- `I.verify` specification against `(h256, sigOfHash)` (Q9 + Q10):
whenever `b`'s id is the 256-bit hash of its fields with a parent signature `pSig`,
and `s` verifies on `b` under `(b.slot % n, b.key_index)`, `s` decodes via `sigOfHash`
to a symbolic signature under `(b.slot % n, b.key_index)` on a message `msg` whose
256-bit digest is `b.id`, with some randomness `ρ`. -/
def RustVerify256 {C : Type} (I : molt_petit.Crypto C) (crypto : C) (n : Std.U64)
    (h256 : SymTerm → molt_petit.Hash) (sigOfHash : molt_petit.Hash → Option SymTerm) : Prop :=
  ∀ (b : molt_petit.Block) (s : molt_petit.Hash) (pSig : SymTerm),
    b.id = h256 (blockPreimage (toModelBlock b) pSig) →
    SigOn I crypto n b s →
    ∃ (msg : SymTerm) (ρ : Nat),
      msgDigest256 h256 msg = Option.some (hashToNat b.id) ∧
      sigOfHash s = Option.some
        (.sig (symKeyOf n.val (toModelBlock b)).1
              (symKeyOf n.val (toModelBlock b)).2
              msg ρ)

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
  gRand       : Nat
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
                SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k
  hCustody    : ∀ (r : Nat) (k : Fin (events r).length) (B : MoltPetit.Model.Block),
                let ev := (events r)[k]
                EventSignsBlock256 h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  (symKeyOf n.val) ev B →
                Adm B →
                (ev.honest = true ∧ ¬ exposed B.slot r) ∨
                (ev.honest = false ∧ exposed B.slot r)
  hHonOnce    : ∀ (r r' : Nat) (k : Fin (events r).length) (k' : Fin (events r').length)
                  (B B' : MoltPetit.Model.Block),
                let e₁ := (events r)[k]
                let e₂ := (events r')[k']
                EventSignsBlock256 h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  (symKeyOf n.val) e₁ B →
                EventSignsBlock256 h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  (symKeyOf n.val) e₂ B' →
                Adm B → Adm B' →
                e₁.honest = true → e₂.honest = true →
                B.slot = B'.slot →
                B = B'
  h256InjOn   : Hash256InjOn h256 (OccPreimages256 events gidSeed (toModelBlock G) extra)
  h256PreKnow : Hash256PreimageKnowledge h256
                  (OccPreimages256 events gidSeed (toModelBlock G) extra)
                  events (symKeyOf n.val) gidSeed gRand (toModelBlock G)

/-- Check-time signature holding on a Rust `SignedChain` suffix. -/
def SymHeldRustSuffixAt (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed gRand : Nat)
    (G : MoltPetit.Model.Block) (R : Nat) : molt_petit.SignedChain → Prop
  | .SNil => True
  | .SCons b s tl =>
      (toModelBlock b ≠ G →
        ∃ sT : SymTerm, sigOfHash s = Option.some sT ∧
          Derivable (publishedBy events (symKeyOf n) gidSeed gRand G R) sT) ∧
      SymHeldRustSuffixAt sigOfHash n events gidSeed gRand G R tl

/-- Check-time signature holding on a Rust deployed history `bs` and suffix `suffix`. -/
def SymHeldRustChainAt (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed gRand : Nat)
    (G : MoltPetit.Model.Block) (R : Nat) (bs : List (molt_petit.Block × molt_petit.Hash))
    (suffix : molt_petit.SignedChain) : Prop :=
  (∀ p ∈ bs, toModelBlock p.1 ≠ G →
    ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed gRand G R) sT) ∧
  SymHeldRustSuffixAt sigOfHash n events gidSeed gRand G R suffix

/-- Check-time signature holding on a TS `SignedChain` with `< 2^256` integer
signature handles decoded via `sigOfHash`. -/
def SymHeldTSChainAt256 (sigOfHash : molt_petit.Hash → Option SymTerm)
    (n : Nat) (events : Nat → List SymEvent) (gidSeed gRand : Nat)
    (G : MoltPetit.Model.Block) (R : Nat)
    (sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature) : Prop :=
  ∀ sb ∈ sc, sb.block ≠ G →
    ∃ sT : SymTerm,
      0 ≤ sb.sig ∧ sb.sig.toNat < 2 ^ 256 ∧
      sigOfHash (natToHash256 sb.sig.toNat) = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed gRand G R) sT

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
