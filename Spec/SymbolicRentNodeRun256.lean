import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.SymbolicCrypto256
import Spec.SymbolicCrypto256H
import Spec.RustBridge
import Spec.Rust

/-!
# Symbolic signatures for a node run with a clock: definitions

Signing events are listed per clock tick. These definitions say which hash inputs occur in the run,
when bytes held by a node are a published signature, and which blocks are in the log of a tick and
of a real slot. They mention no order between blocks.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open MoltPetit.Model (SymTerm SymEvent Derivable SymEventValid genesisPreimage blockPreimage symKeyOf
  publishedBy msgDigest256 Hash256InjOn Hash256PreimageKnowledgeH OccPreimages256H
  EventSignsBlock256 traceLog256 SymFormed256 AvailableAt TimedLog natToHash256)

/-- The horizon `L` for which statements about times up to `L + 1` cover every tick of the real
slots `0, …, H + 1`. -/
def tickHorizon (H K : Nat) : Nat := (H + 2) * K - 2

/-- The hash inputs that occur: the genesis preimage, the hashed messages of events up to the last
tick, and `extra`. -/
def tickOcc (H K : Nat) (events : Nat → List SymEvent) (gidSeed : Nat) (G : Block)
    (extra : Set SymTerm) : Set SymTerm :=
  OccPreimages256H events (tickHorizon H K) gidSeed (toModelBlock G) extra

/-- `RustVerify256` only for blocks whose preimage is in `S`: a signature that verifies on such a
block decodes to a signature term under the block's key on the block's id. -/
def RustVerify256On {C : Type} (I : Crypto C) (crypto : C) (n : U64)
    (h256 : SymTerm → Hash) (sigOfHash : Hash → Option SymTerm) (S : Set SymTerm) : Prop :=
  ∀ (b : Block) (s : Hash) (pSig : SymTerm),
    blockPreimage (toModelBlock b) pSig ∈ S →
    b.id = h256 (blockPreimage (toModelBlock b) pSig) →
    SigOn I crypto n b s →
    ∃ (msg : SymTerm) (ρ : Nat),
      msgDigest256 h256 msg = some (hashToNat b.id) ∧
      sigOfHash s = some (.sig (symKeyOf n.val (toModelBlock b)).1
        (symKeyOf n.val (toModelBlock b)).2 msg ρ)

/-- If the bytes `s` are a signature term, that term is derivable from `pub`; other bytes are free. -/
def HeldIfDecoded (sigOfHash : Hash → Option SymTerm) (pub : Set SymTerm) (s : Hash) : Prop :=
  ∀ t, sigOfHash s = some t → Derivable pub t

/-- `HeldIfDecoded` for every signature of a suffix. -/
def SuffixHeld (sigOfHash : Hash → Option SymTerm) (pub : Set SymTerm) : SignedChain → Prop
  | .SNil => True
  | .SCons _ s tl => HeldIfDecoded sigOfHash pub s ∧ SuffixHeld sigOfHash pub tl

/-- `b` is formed from `G` inside `S`, and `s` decodes to a signature under `b`'s key on `b`'s id. -/
def SymSigned256 (n : U64) (h256 : SymTerm → Hash) (sigOfHash : Hash → Option SymTerm)
    (S : Set SymTerm) (gidSeed : Nat) (G b : Block) (s : Hash) : Prop :=
  SymFormed256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) (toModelBlock b) ∧
  ∃ (msg : SymTerm) (ρ : Nat),
    msgDigest256 h256 msg = some (hashToNat b.id) ∧
    sigOfHash s = some (.sig (symKeyOf n.val (toModelBlock b)).1
      (symKeyOf n.val (toModelBlock b)).2 msg ρ)

open Classical in
/-- The blocks signed in the events of each tick, kept only if they are formed from `G` inside `S`. -/
noncomputable def formedTraceLog256 (h256 : SymTerm → Hash) (S : Set SymTerm)
    (keyOf : MoltPetit.Model.Block → Nat × Nat) (gidSeed : Nat) (G : MoltPetit.Model.Block)
    (events : Nat → List SymEvent) : TimedLog :=
  fun τ => (traceLog256 h256 S keyOf events τ).filter (SymFormed256 h256 S keyOf gidSeed G)

open Classical in
/-- The log of a real slot: the union of the logs of its `K` ticks. -/
noncomputable def slotLog (K : Nat) (tickLog : TimedLog) : TimedLog :=
  fun ρ => ((Finset.range ((ρ + 1) * K)).filter fun τ => τ / K = ρ).biUnion tickLog

/-- The network rule for the suffix of a received pair `(cert, wsfx)`. With `pub` the terms published
up to some tick, it says that a suffix holds no signature term that could not be derived yet. Bytes
that do not decode to a signature term are free. -/
structure SuffixSym {C : Type} (I : CryptoD C) (crypto : C)
    (sigOfHash : Hash → Option SymTerm) (S pub : Set SymTerm)
    (cert : Hash) (wsfx : WireSignedChain) : Prop where
  /-- If the node can build the suffix and read the tip signature of the certificate, then every
  signature term in the suffix is derivable from `pub`. Also, the hash input of every suffix block
  whose parent signature decodes to a signature term is one of the inputs that occur. -/
  hSuffix : ∀ (sc : SignedChain) (ts : Hash),
    build_deployed_suffix I crypto cert wsfx = ok sc → I.cert_tip_sig crypto cert = ok ts →
    SuffixHeld sigOfHash pub sc ∧ suffixPreimages256 sigOfHash ts sc ⊆ S

end Rust
