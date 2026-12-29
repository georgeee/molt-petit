import Mathlib
import Spec.Model
import Spec.SymbolicCrypto
import Spec.RustBridge
import Spec.SymbolicCrypto256
import Spec.SymbolicLock256

/-!
# Statements: Lemmas 2 and 3 for the deployed Rust client, signatures derived

The same results as `thm_symbolic_rust_deployed_lock_agreement` and
`thm_symbolic_rust_deployed_lock_lifetime_agreement`, without a package that
assumes unforgeability (`SchedUnforgeableOn`). Statements only, no proofs.
-/

set_option linter.unusedVariables false

namespace MoltPaper

section
open Aeneas Std Result Rust molt_petit

/-- Paper: `lem:lock-slot` for the deployed Rust client with signatures as symbolic
terms. Unforgeability is derived from derivability, not assumed. -/
def thm_symbolic_rust_deployed_lock_agreement_dy : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop}
    {G : Block} {now now' : U64}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (gidSeed gRand L : Nat) (h256 : MoltPetit.Model.SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (events : Nat → List MoltPetit.Model.SymEvent)
    (hCust : MoltPetit.Model.SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen)
    (hBud : MoltPetit.Model.SymLockBudgetGen256 n.val rosterGen rented Stolen
      (min now.val now'.val) Δ.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hVerify256 : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hDec  : SymLockSigsDecoded sigOfHash sG bs  suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (hHeld  : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs  suffix)
    (hHeld' : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs' suffix')
    (h256Inj : MoltPetit.Model.Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'))
    {h : Nat}
    (hDeep  : h + 2 * n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + 2 * n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

/-- Paper: `lem:lock-life` for the deployed Rust client with signatures as symbolic
terms. Unforgeability is derived from derivability, not assumed. -/
def thm_symbolic_rust_deployed_lock_lifetime_agreement_dy : Prop :=
  ∀ {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {rosterGen : Nat → Nat} {rented : MoltPetit.Model.ByzantineSlots}
    {Stolen : Nat → Nat → Prop}
    {G : Block} {now now' : U64} {R T : Nat}
    {tl tl' : Chain} {bs bs' : List (Block × Hash)}
    (gidSeed gRand L : Nat) (h256 : MoltPetit.Model.SymTerm → molt_petit.Hash)
    (sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm)
    (events : Nat → List MoltPetit.Model.SymEvent)
    (hCust : MoltPetit.Model.SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen)
    (hBud : MoltPetit.Model.SymLockBudgetLife256 n.val rosterGen rented Stolen R T)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed_lock I n now  Δ lead crypto cert  suffix  = ok true)
    (hval' : validate_deployed_lock I n now' Δ lead crypto cert' suffix' = ok true)
    (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto cert' = ok ts')
    {stO stO' : CertStateG U64} {gO gO' : U64}
    (hst  : I.cert_state crypto cert  = ok stO) (hst' : I.cert_state crypto cert' = ok stO')
    (hgen : I.cert_gen crypto cert = ok gO) (hgen' : I.cert_gen crypto cert' = ok gO')
    (hA  : AttestsLock I crypto n q G sG bs  stO  gO ts)
    (hA' : AttestsLock I crypto n q G sG bs' stO' gO' ts')
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hVerify256 : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hDec  : SymLockSigsDecoded sigOfHash sG bs  suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (hHeld  : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs  suffix)
    (hHeld' : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs' suffix')
    (h256Inj : MoltPetit.Model.Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'))
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    MoltPetit.Model.blockAt? (fullChain G bs tl) h = MoltPetit.Model.blockAt? (fullChain G bs' tl') h

end

end MoltPaper
