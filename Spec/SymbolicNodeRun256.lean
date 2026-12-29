import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.SymbolicCrypto256
import Spec.RustBridge

/-!
# Symbolic signatures and hashes for certified node runs: basic definitions

Additive layer for the symbolic form of Theorem 4 (certified chains, Rust). It fixes

* which links and blocks occur (`OccLink`, `OccBlock`),
* the logs that follow from the signing events (`symTickLog` per clock tick, `slotLogOf` per real
  slot),
* the assumptions on signatures and on the hash that do not mention time (`OccCrypto`).

`S` is always a set of hash inputs that somebody computes in the run. Collision freedom is assumed
on `S` only, never on all well-formed blocks: a 256-bit hash is not injective there.

The run itself is defined in `Rust/SymbolicNodeRunDefs256.lean`, since it needs definitions that
live in `Rust/`. Definitions only (`tools/paper-check.sh`).
-/

open Aeneas Std Result

namespace Rust

open molt_petit
open MoltPetit.Model (SymTerm SymEvent genesisPreimage blockPreimage symKeyOf Hash256InjOn
  traceLog256)

/-- `OccLink b s`: block `b` with signature `s` is reached from the genesis pair `(G, sG)` in steps
where the signature verifies, the id is the Rust hash over the parent's signature, and the hash
input is in `S`, the set of inputs that somebody hashes in the run. -/
inductive OccLink {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (G : Block) (sG : Hash)
    (sigOfHash : Hash → Option SymTerm) (S : Set SymTerm) : Block → Hash → Prop
  | genesis : OccLink I crypto n G sG sigOfHash S G sG
  | step {p b : Block} {sp sb : Hash} {t : SymTerm} :
      OccLink I crypto n G sG sigOfHash S p sp →
      sigOfHash sp = some t →
      blockPreimage (toModelBlock b) t ∈ S →
      b.prev = some p.id →
      I.block_id crypto b.slot b.height b.prev (some sp) b.contents_hash b.key_index = ok b.id →
      SigOn I.CryptoInst crypto n b sb →
      OccLink I crypto n G sG sigOfHash S b sb

/-- A model block that occurs: some Rust block and signature with an `OccLink` project to it. -/
def OccBlock {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (G : Block) (sG : Hash)
    (sigOfHash : Hash → Option SymTerm) (S : Set SymTerm) (B : MoltPetit.Model.Block) : Prop :=
  ∃ (b : Block) (s : Hash), toModelBlock b = B ∧ OccLink I crypto n G sG sigOfHash S b s

open Classical in
/-- Blocks signed at a tick: the blocks that an event at this tick signs and that occur. -/
noncomputable def symTickLog {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (G : Block)
    (sG : Hash) (h256 : SymTerm → Hash) (sigOfHash : Hash → Option SymTerm) (S : Set SymTerm)
    (events : Nat → List SymEvent) : MoltPetit.Model.TimedLog :=
  fun τ => (traceLog256 h256 S (symKeyOf n.val) events τ).filter
    (fun B => OccBlock I crypto n G sG sigOfHash S B)

open Classical in
/-- A tick log grouped by real slot: slot `ρ` holds the blocks of the ticks
`ρ * K, …, (ρ + 1) * K - 1`. -/
noncomputable def slotLogOf (K : Nat) (tickLog : MoltPetit.Model.TimedLog) :
    MoltPetit.Model.TimedLog :=
  fun ρ => (Finset.Ico (ρ * K) ((ρ + 1) * K)).biUnion tickLog

/-- The assumptions on signatures and on the hash that do not mention time. -/
structure OccCrypto {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (G : Block) (sG : Hash)
    (gidSeed gRand : Nat) (h256 : SymTerm → Hash) (sigOfHash : Hash → Option SymTerm)
    (S : Set SymTerm) : Prop where
  /-- The genesis input is one of the inputs that occur. -/
  hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S
  /-- The genesis block has no parent and its id is the hash of the genesis input. -/
  hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))
  /-- The genesis signature decodes to the genesis key's signature on the genesis hash. -/
  hSigGT : sigOfHash sG = some (.sig (symKeyOf n.val (toModelBlock G)).1
    (symKeyOf n.val (toModelBlock G)).2 (.hash (genesisPreimage gidSeed (toModelBlock G))) gRand)
  /-- A signature that verifies on a hashed block decodes to a signature term under the block's key
  on the block's id. -/
  hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash
  /-- The Rust id function is the hash of the block's fields and the decoded parent signature. -/
  hBlockId : RustBlockId256 I crypto h256 sigOfHash
  /-- No two inputs that occur have the same hash. -/
  h256Inj : Hash256InjOn h256 S

end Rust
