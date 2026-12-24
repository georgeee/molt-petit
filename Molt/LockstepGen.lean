import Molt.Rotation
import MoltPetit.Model.KeyStealingLockstepTimed
import MoltPetit.Model.KeyStealingLockstepGen
import MoltPetit.Model.KeyStealingWindowCore
import Spec.Model

/-!
# Molt — mode 3, per-generation census

Discharges the honest-scope bound that mode 3's budget was cumulative-only.
Re-export idiom of `Molt/Rotation.lean`'s mode-3 section: `abbrev` for the
Prop-valued packages, and a wrapper theorem proved by rewriting
`Molt.validSignedChainLock` to the core validator via
`validSignedChainLock_eq_core` (the idiom `lockstep_client_safety` itself
uses) rather than an `alias`, since the headline theorems here range over
`Molt.validSignedChainLock`/`SigningLog`, not core names directly.
-/

namespace Molt

/-- The per-generation lockstep package (scoped form). -/
abbrev LockstepPackageGenOn := @MoltPetit.Model.LockstepPackageGenOn

/-- The per-generation lockstep package: per-generation budget, no `mono`/
`genesis_gen` (unconsumed by the non-inductive, genesis-free pinning route). -/
abbrev LockstepPackageGen := @MoltPetit.Model.LockstepPackageGen

/-- Mode 3 with its temporal content formalized (scoped form). -/
abbrev LockstepPackageTimedOn := @MoltPetit.Model.LockstepPackageTimedOn

/-- Mode 3 with its temporal content formalized: theft is time-stamped,
erasure (`notAfter`) is load-bearing here — the mirror of mode 2's
`PackageBTimed`, where erasure is documentary. -/
abbrev LockstepPackageTimed := @MoltPetit.Model.LockstepPackageTimed

/-- The temporal erasure hypothesis for mode 3: no generation is stolen after
the roster moves past it (paper §6.3, mode 3). -/
abbrev ErasureTimedLock := @MoltPetit.Model.ErasureTimedLock

/-- The per-generation corruption predicate: a slot is bad if rented, or its
producer's key of the generation the roster is at in that grid window is
stolen. -/
abbrev badLockAt := @MoltPetit.Model.badLockAt

/-- The non-inductive, genesis-free per-window pinning theorem (paper §6.3,
mode 3, per-generation form). -/
alias lockstep_window_declares_rosterGen := MoltPetit.Model.lockstep_window_declares_rosterGen

/-- **Lockstep safety, per-generation form** (mode 3, `thm:lock-gen`).
Under the schedule-free lockstep validator and the per-generation package
alone: symmetric prefix agreement at the sharp depth
`n + (min sTip.slot sTip'.slot + 1) % n` (at most `2n - 1`) — no shared genesis
needed, the strengthening over `thm:lock` the aligned-window route buys. -/
theorem lockstep_client_safety_gen
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageGenOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  rw [validSignedChainLock_eq_core] at hVal hVal'
  rw [stripSigs_eq_core] at hP
  exact MoltPetit.Model.lockstepGen_shared_prefix_symmetric hn hP
    hVal hVal' hIds hTipS hTipS' hRecent hRecent' hDeep hDeep'

/-- **Lockstep safety, timed form** (mode 3, `thm:lock-gen` with real-time
theft): under the timed per-generation package — theft time-stamped, erasure
load-bearing — symmetric sharp prefix agreement without shared genesis. -/
theorem lockstep_client_safety_timed
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {stolenAt : Nat → Nat → Nat → Prop}
    {honestSigned : SigningLog} {now Δ : Nat}
    {sc sc' : SignedChain Sig}
    (hP : LockstepPackageTimedOn (fun B => B ∈ stripSigs sc ∨ B ∈ stripSigs sc')
      n rosterGen ops registry rented stolenAt honestSigned now Δ)
    (hVal  : validSignedChainLock n ops registry sc  = true)
    (hVal' : validSignedChainLock n ops registry sc' = true)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {h : Nat}
    (hDeep  : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc ).length)
    (hDeep' : h + n + (min sTip.slot sTip'.slot + 1) % n < (stripSigs sc').length) :
    blockAt? (stripSigs sc) h = blockAt? (stripSigs sc') h := by
  rw [validSignedChainLock_eq_core] at hVal hVal'
  rw [stripSigs_eq_core] at hP
  exact MoltPetit.Model.lockstepGen_shared_prefix_symmetric hn
    (MoltPetit.Model.LockstepPackageTimed.toGen hP)
    hVal hVal' hIds hTipS hTipS' hRecent hRecent' hDeep hDeep'

/-- Operator erasure turns while-live theft into timeless per-generation theft
(paper §6.3, mode 3). -/
alias genBound_of_preRetirementBound := MoltPetit.Model.genBound_of_preRetirementBound

/-- Mode 3's per-generation agreement at unequal tip heights (`thm:lock-gen`). -/
alias lockstepGen_recent_tip_ancestor_mem := MoltPetit.Model.lockstepGen_recent_tip_ancestor_mem

/-- Mode 3's per-generation genesis agreement without assuming shared genesis
(`thm:lock-gen`). -/
alias lockstepGen_recent_genesis_agreement := MoltPetit.Model.lockstepGen_recent_genesis_agreement

/-- Sharp depth bound for mode 3 per-generation agreement: exactly n + ((t+1) % n)
positions below lower tip slot t (paper §6.3). -/
alias lockstepGen_shared_prefix_sharp := MoltPetit.Model.lockstepGen_shared_prefix_sharp
alias lockstepGen_shared_prefix_symmetric := MoltPetit.Model.lockstepGen_shared_prefix_symmetric

/-- Window-aligned prefix sharing engine (paper §6.3). -/
alias window_shared_prefix := MoltPetit.Model.window_shared_prefix

/-- Package conversion: cumulative package implies per-generation package when
no generation is skipped (mode 3). -/
alias LockstepPackage.toGen := MoltPetit.Model.LockstepPackage.toGen

end Molt
