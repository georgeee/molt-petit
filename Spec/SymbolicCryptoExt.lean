import Mathlib
import Spec.Model
import Spec.SymbolicCrypto

/-!
# Extended Symbolic (Dolev-Yao) Cryptographic Definitions for MoltPetit

Additive definitions extending `Spec.SymbolicCrypto`:
- `tsSymSigOps`, `SymSignedTSChainAt`: TypeScript `MoltPetit.SigOps` instantiation
  over unbounded `Int` hashes/signatures and check-time signature holding on TS chains.
- `symRegistry`, `SymSignedChainAt`: key-rotation registry and check-time signature
  holding on model `SignedChain SymTerm`.
- `SymGenesisHashed`, `SymBlockHashed`, `SymHashed`, `SymChainHashed`: unchained
  domain-separated symbolic hashing predicates for Mode-3 key-theft theorems
  (even when made-up parents break `SymFormed` / `ChainOrderOn`).

Definitions only (`tools/paper-check.sh`).
-/

namespace MoltPetit.Model

/-! ## TypeScript Symbolic Signature Operations and Check-Time Holding -/

/-- Symbolic `MoltPetit.SigOps` instantiation over unbounded TypeScript `Int`
    hashes and signatures (`0`-tagged genesis hashes and `1`-tagged block hashes). -/
def tsSymSigOps (gidSeed : Nat) : MoltPetit.SigOps where
  keyFor i j :=
    if 0 ≤ i ∧ 0 ≤ j then Int.ofNat (Nat.pair i.toNat j.toNat) else -1
  sign _ _ _ _ _ := -1
  blockId slot height prev ps ch ki :=
    if 0 ≤ slot ∧ 0 ≤ height ∧ 0 ≤ ch ∧ 0 ≤ ki ∧ 0 ≤ ps then
      match prev with
      | Option.none =>
        match natToTerm? ps.toNat with
        | Option.some psT =>
          let b : Block :=
            { slot := slot.toNat
              height := height.toNat
              prev := Option.none
              id := 0
              contentsHash := ch.toNat
              keyIndex := ki.toNat }
          Int.ofNat (termToNat (.hash (blockPreimage b psT)))
        | Option.none => -1
      | Option.some p =>
        if 0 ≤ p then
          match natToTerm? ps.toNat with
          | Option.some psT =>
            let b : Block :=
              { slot := slot.toNat
                height := height.toNat
                prev := Option.some p.toNat
                id := 0
                contentsHash := ch.toNat
                keyIndex := ki.toNat }
            Int.ofNat (termToNat (.hash (blockPreimage b psT)))
          | Option.none => -1
        else -1
    else -1
  verify pk slot height prev id sig :=
    if 0 ≤ pk ∧ 0 ≤ slot ∧ 0 ≤ height ∧ 0 ≤ id ∧ 0 ≤ sig then
      let ij := pk.toNat.unpair
      let i := ij.1
      let j := ij.2
      match natToTerm? id.toNat with
      | Option.some (.hash pre) =>
        match pre with
        | .pair (.nat 0) (.pair (.nat gs) (.pair (.nat gSlot)
            (.pair (.nat gHeight) (.pair (.nat gCh) (.nat gKi))))) =>
          let b' : Block :=
            { slot := slot.toNat
              height := height.toNat
              prev := Option.none
              id := id.toNat
              contentsHash := gCh
              keyIndex := gKi }
          decide (gs = gidSeed ∧ gSlot = slot.toNat ∧ gHeight = height.toNat ∧
            prev = Option.none ∧ gKi = j ∧
            sig = Int.ofNat (termToNat (.sig i j (blockMsg b' (.hash pre)))))
        | .pair (.nat 1) (.pair (.nat bSlot) (.pair (.nat bHeight)
            (.pair bPrev (.pair _ (.pair (.nat bCh) (.nat bKi)))))) =>
          match prev with
          | Option.none =>
            let b' : Block :=
              { slot := slot.toNat
                height := height.toNat
                prev := Option.none
                id := id.toNat
                contentsHash := bCh
                keyIndex := bKi }
            decide (bSlot = slot.toNat ∧ bHeight = height.toNat ∧
              bPrev = .none ∧ bKi = j ∧
              sig = Int.ofNat (termToNat (.sig i j (blockMsg b' (.hash pre)))))
          | Option.some p =>
            if 0 ≤ p then
              let b' : Block :=
                { slot := slot.toNat
                  height := height.toNat
                  prev := Option.some p.toNat
                  id := id.toNat
                  contentsHash := bCh
                  keyIndex := bKi }
              decide (bSlot = slot.toNat ∧ bHeight = height.toNat ∧
                bPrev = .some (.nat p.toNat) ∧ bKi = j ∧
                sig = Int.ofNat (termToNat (.sig i j (blockMsg b' (.hash pre)))))
            else false
        | _ => false
      | _ => false
    else false

/-- Check-time signature holding on a TypeScript `SignedChain MoltPetit.RawSignature`:
    every non-genesis signature in `sc` is the `Int.ofNat (termToNat sT)` image of a
    `SymTerm` derivable from terms published at or before real slot `R`. -/
def SymSignedTSChainAt (n : Nat) (events : Nat → List SymEvent) (gidSeed : Nat)
    (G : Block) (R : Nat) (sc : SignedChain MoltPetit.RawSignature) : Prop :=
  ∀ sb ∈ sc, sb.block ≠ G →
    ∃ sT : SymTerm,
      sb.sig = Int.ofNat (termToNat sT) ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed G R) sT

/-! ## Key-Rotation Symbolic Registry and Check-Time Holding -/

/-- Symbolic key registry mapping `(seat, keyIndex)` to `(seat, keyIndex)`. -/
def symRegistry : KeyRegistry (Nat × Nat) := fun i j => (i, j)

/-- Check-time signature holding on a model `SignedChain SymTerm`:
    every non-genesis signature term carried in `sc` is derivable from terms
    published at or before real slot `R`. -/
def SymSignedChainAt (n : Nat) (events : Nat → List SymEvent) (gidSeed : Nat)
    (G : Block) (R : Nat) (sc : SignedChain SymTerm) : Prop :=
  ∀ sb ∈ sc, sb.block ≠ G →
    Derivable (publishedBy events (symKeyOf n) gidSeed G R) sb.sig

/-! ## Unchained Symbolic Block-Id Hashing (Mode-3 Key Theft) -/

/-- Domain-`0` symbolic hashing predicate for a height-`0` genesis block. -/
def SymGenesisHashed (gidSeed : Nat) (B : Block) : Prop :=
  B.prev = Option.none ∧ B.id = termToNat (.hash (genesisPreimage gidSeed B))

/-- Domain-`1` symbolic hashing predicate for a non-genesis block over an arbitrary
    parent term `p` (valid even when key theft produces a made-up parent). -/
def SymBlockHashed (B : Block) : Prop :=
  ∃ p : SymTerm, B.id = termToNat (.hash (blockPreimage B p))

/-- Disjoint union of `SymGenesisHashed` and `SymBlockHashed` for certified
    Mode-3 predicates covering both genesis and non-genesis blocks. -/
def SymHashed (gidSeed : Nat) (B : Block) : Prop :=
  SymGenesisHashed gidSeed B ∨ SymBlockHashed B

/-- Every block on `c` is symbolically hashed with domain tag `0` (height `0`)
    or `1` (height `> 0`). -/
def SymChainHashed (gidSeed : Nat) (c : Chain) : Prop :=
  ∀ B ∈ c, (B.height = 0 → SymGenesisHashed gidSeed B) ∧ (0 < B.height → SymBlockHashed B)

end MoltPetit.Model
