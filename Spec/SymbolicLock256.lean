import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.RustBridge
import Spec.SymbolicCrypto256

/-!
# Mode 3 (lockstep) signatures in the symbolic model

Definitions for Lemmas 2 and 3 of the deployed Rust client without the
`SchedUnforgeableOn` premise. A signature is a term `SymTerm.sig i j m rand`.
It verifies for a block `B` when it names `B`'s seat and `B`'s own key version,
when its message has `B`'s id as digest, and when it can be built from what was
published up to the limit `L`. What honest seats signed is read off the event
list. The assumptions that stay are about people and keys, not about signatures.
-/

namespace MoltPetit.Model

/-- Event `ev` is a signature on the id of `B`, under the key of `B`'s seat at
the version `B` states. -/
def EventSignsId256 (h256 : SymTerm → molt_petit.Hash) (keyOf : Block → Nat × Nat)
    (ev : SymEvent) (B : Block) : Prop :=
  ev.key = keyOf B ∧ msgDigest256 h256 ev.msg = Option.some B.id

/-- The key directory of the symbolic model: the key of seat `i`, version `j`,
is the pair `(i, j)`. -/
def symLockRegistry : KeyRegistry (Nat × Nat) := fun i j => (i, j)

open Classical in
/-- Signature check over symbolic terms, at the limit `L`. The key must be the
key of the block's seat at the block's own version, the signed message must have
the block's id as digest, and the signature must be derivable from the terms
published up to `L`. Signing is not used in any statement. -/
noncomputable def symLockOps256 (h256 : SymTerm → molt_petit.Hash) (n : Nat)
    (events : Nat → List SymEvent) (gidSeed gRand : Nat) (G : Block) (L : Nat) :
    SigOps SymTerm (Nat × Nat) (Nat × Nat) where
  sign := fun _ _ => SymTerm.none
  verify := fun pk B s =>
    decide (pk = symKeyOf n B ∧
      ∃ (m : SymTerm) (ρ : Nat), s = SymTerm.sig pk.1 pk.2 m ρ ∧
        msgDigest256 h256 m = Option.some B.id ∧
        Derivable (publishedBy events (symKeyOf n) gidSeed gRand G L) s)

/-- `B` is the genesis, or an honest event up to `L` signs its id. -/
def SymLockHonestBlock256 (h256 : SymTerm → molt_petit.Hash) (n : Nat)
    (events : Nat → List SymEvent) (G : Block) (L : Nat) (B : Block) : Prop :=
  B = G ∨ ∃ r, r ≤ L ∧ ∃ ev ∈ events r,
    ev.honest = true ∧ EventSignsId256 h256 (symKeyOf n) ev B

open Classical in
/-- The honest signing log read off the events: the in-scope block that seat `i`
honestly signed for slot `s`, if there is one. -/
noncomputable def symLockHonest256 (InScope : Block → Prop) (h256 : SymTerm → molt_petit.Hash)
    (n : Nat) (events : Nat → List SymEvent) (G : Block) (L : Nat) :
    Nat → Nat → Option Block :=
  fun i s =>
    if h : ∃ B, InScope B ∧ B.slot = s ∧ producerForSlot n B.slot = i ∧
        SymLockHonestBlock256 h256 n events G L B
    then Option.some (Classical.choose h) else Option.none

/-- What is assumed about who signs, on the in-scope blocks and up to `L`:
`custody` (one way only): a dishonest signature on a block other than the genesis
means that the block's slot is rented or the key version it names is stolen;
`honestOnce`: honest seats do not sign two blocks for one slot;
`version`: an honestly signed block states the roster's version for its window;
`genesisGen`: the genesis states the roster's version for its window. -/
structure SymLockCustody256 (InScope : Block → Prop) (h256 : SymTerm → molt_petit.Hash)
    (n : Nat) (rosterGen : Nat → Nat) (events : Nat → List SymEvent) (G : Block) (L : Nat)
    (rented : ByzantineSlots) (Stolen : Nat → Nat → Prop) : Prop where
  custody : ∀ ⦃r : Nat⦄ ⦃ev : SymEvent⦄ ⦃B : Block⦄,
    r ≤ L → ev ∈ events r → ev.honest = false → InScope B → B ≠ G →
    EventSignsId256 h256 (symKeyOf n) ev B →
    rented B.slot ∨ Stolen (producerForSlot n B.slot) B.keyIndex
  honestOnce : ∀ ⦃r r' : Nat⦄ ⦃ev ev' : SymEvent⦄ ⦃B B' : Block⦄,
    r ≤ L → r' ≤ L → ev ∈ events r → ev' ∈ events r' →
    ev.honest = true → ev'.honest = true →
    InScope B → InScope B' → B ≠ G → B' ≠ G →
    EventSignsId256 h256 (symKeyOf n) ev B → EventSignsId256 h256 (symKeyOf n) ev' B' →
    B.slot = B'.slot → B = B'
  version : ∀ ⦃r : Nat⦄ ⦃ev : SymEvent⦄ ⦃B : Block⦄,
    r ≤ L → ev ∈ events r → ev.honest = true → InScope B → B ≠ G →
    EventSignsId256 h256 (symKeyOf n) ev B →
    B.keyIndex = rosterGen (B.slot / n)
  genesisGen : G.keyIndex = rosterGen (G.slot / n)

open Classical in
/-- The budgets of Lemma 2, as in `LockstepPackageGenOn`: per recent aligned
window, and per key version. -/
structure SymLockBudgetGen256 (n : Nat) (rosterGen : Nat → Nat) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (now Δ : Nat) : Prop where
  windowBound : ∀ W, now + 2 ≤ (W + 2) * n + Δ →
    (badSlotsIn (badLockAt n rosterGen rented Stolen) (W * n) n).card ≤ maxByzantine n
  genBound : ∀ j : Nat, ((Finset.range n).filter (fun i => Stolen i j)).card ≤ maxByzantine n

/-- The budgets of Lemma 3, as in `LockstepPackageOn`: `R` rented slots and `T`
exposed seats per window. -/
structure SymLockBudgetLife256 (n : Nat) (rosterGen : Nat → Nat) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (R T : Nat) : Prop where
  rentBound : ∀ u, (badSlotsIn rented u n).card ≤ R
  exposedBound : ∀ u, (exposedProducersSched n (lagSched n rosterGen) Stolen u).card ≤ T
  budget_le : R + T ≤ maxByzantine n

end MoltPetit.Model
