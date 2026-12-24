import Spec.Statements
import Spec.RustBridge
import Spec.SymbolicCrypto256
import Rust.SymbolicCrypto256
import Rust.SymbolicDeployed

/-!
# Cross-Time Non-Vacuity Witnesses for Symbolic Rust Deployed Finality Theorems (Q7)

Provides one joint non-vacuity witness for each of the 5 new cross-time Rust
deployed symbolic theorems (`n = 2`, `era = 2`, `Δ = 1`, `lead = 0`, `σ = 0`,
`δ_s = 0`, `ℓ = 1`, `φ = 1`, `R = 4, now = 4` vs `R' = 6, now' = 6`, `h = 2`),
with two distinct verifier states `crypto = false ≠ crypto' = true` whose
certificate verifiers accept distinct certificate hashes (`ct256Hash 20` vs
`ct256Hash 21`), whose signature checks inspect only `key`, `b.key_index`,
`b.id`, and `sig`, and with distinct suffix lengths (`[B1..B4]` vs `[B1..B5]`,
tip heights `4` vs `5`).
-/

open Aeneas Std Result
open MoltPetit.Model hiding Block Chain SignedChain CertClaim

namespace Rust
open molt_petit

section SymbolicCrossTimeWitness

private def ct256Hash (k : Nat) : Hash :=
  ⟨⟨BitVec.ofNat 64 k⟩, 0#u64, 0#u64, 0#u64⟩

private def beqHash (x y : Hash) : Bool :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

private lemma beqHash_iff (x y : Hash) : beqHash x y = true ↔ x = y := by
  cases x; cases y; simp [beqHash]

private def ct256KeyHash (i j : U64) : Hash :=
  ⟨i, j, 0#u64, 1#u64⟩

private def ct256Blk (s ki : Nat) (prev? : Option Hash) : Block :=
  { slot := ⟨BitVec.ofNat 64 s⟩
    height := ⟨BitVec.ofNat 64 s⟩
    prev := prev?
    id := ct256Hash s
    contents_hash := ct256Hash 0
    key_index := ⟨BitVec.ofNat 64 ki⟩ }

def ct256G  : Block := ct256Blk 0 0 none
def ct256B1 : Block := ct256Blk 1 0 (some (ct256Hash 0))
def ct256B2 : Block := ct256Blk 2 1 (some (ct256Hash 1))
def ct256B3 : Block := ct256Blk 3 1 (some (ct256Hash 2))
def ct256B4 : Block := ct256Blk 4 2 (some (ct256Hash 3))
def ct256B5 : Block := ct256Blk 5 2 (some (ct256Hash 4))

def ct256G_M  : MoltPetit.Model.Block := toModelBlock ct256G
def ct256B1_M : MoltPetit.Model.Block := toModelBlock ct256B1
def ct256B2_M : MoltPetit.Model.Block := toModelBlock ct256B2
def ct256B3_M : MoltPetit.Model.Block := toModelBlock ct256B3
def ct256B4_M : MoltPetit.Model.Block := toModelBlock ct256B4
def ct256B5_M : MoltPetit.Model.Block := toModelBlock ct256B5

private lemma hashToNat_ct256Hash {k : Nat} (hk : k < 2 ^ 64) :
    hashToNat (ct256Hash k) = k := by
  dsimp [hashToNat, ct256Hash]
  have h0 : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
    change (BitVec.ofNat 64 k).toNat = k
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hk
  have hzero : (0#u64 : U64).val = 0 := rfl
  rw [h0, hzero]
  omega

private lemma ct256G_M_eq :
    ct256G_M = { slot := 0, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 } := rfl
private lemma ct256B1_M_eq :
    ct256B1_M = { slot := 1, height := 1, prev := some 0, id := 1, contentsHash := 0, keyIndex := 0 } := rfl
private lemma ct256B2_M_eq :
    ct256B2_M = { slot := 2, height := 2, prev := some 1, id := 2, contentsHash := 0, keyIndex := 1 } := rfl
private lemma ct256B3_M_eq :
    ct256B3_M = { slot := 3, height := 3, prev := some 2, id := 3, contentsHash := 0, keyIndex := 1 } := rfl
private lemma ct256B4_M_eq :
    ct256B4_M = { slot := 4, height := 4, prev := some 3, id := 4, contentsHash := 0, keyIndex := 2 } := rfl
private lemma ct256B5_M_eq :
    ct256B5_M = { slot := 5, height := 5, prev := some 4, id := 5, contentsHash := 0, keyIndex := 2 } := rfl

def ct256H256 : SymTerm → Hash
  | .pair (.nat 0) _ => ct256Hash 0
  | .pair (.nat 1) (.pair (.nat s) _) => ct256Hash s
  | _ => ct256Hash 99

def ct256GPre   : SymTerm := genesisPreimage 0 ct256G_M
def ct256GIdT   : SymTerm := .hash ct256GPre
def ct256SigG_T : SymTerm := .sig (symKeyOf 2 ct256G_M).1 (symKeyOf 2 ct256G_M).2 ct256GIdT 0

def ct256B1Pre  : SymTerm := blockPreimage ct256B1_M ct256SigG_T
def ct256B1IdT  : SymTerm := .hash ct256B1Pre
def ct256Sig1_T : SymTerm := .sig (symKeyOf 2 ct256B1_M).1 (symKeyOf 2 ct256B1_M).2 ct256B1IdT 0

def ct256B2Pre  : SymTerm := blockPreimage ct256B2_M ct256Sig1_T
def ct256B2IdT  : SymTerm := .hash ct256B2Pre
def ct256Sig2_T : SymTerm := .sig (symKeyOf 2 ct256B2_M).1 (symKeyOf 2 ct256B2_M).2 ct256B2IdT 0

def ct256B3Pre  : SymTerm := blockPreimage ct256B3_M ct256Sig2_T
def ct256B3IdT  : SymTerm := .hash ct256B3Pre
def ct256Sig3_T : SymTerm := .sig (symKeyOf 2 ct256B3_M).1 (symKeyOf 2 ct256B3_M).2 ct256B3IdT 0

def ct256B4Pre  : SymTerm := blockPreimage ct256B4_M ct256Sig3_T
def ct256B4IdT  : SymTerm := .hash ct256B4Pre
def ct256Sig4_T : SymTerm := .sig (symKeyOf 2 ct256B4_M).1 (symKeyOf 2 ct256B4_M).2 ct256B4IdT 0

def ct256B5Pre  : SymTerm := blockPreimage ct256B5_M ct256Sig4_T
def ct256B5IdT  : SymTerm := .hash ct256B5Pre
def ct256Sig5_T : SymTerm := .sig (symKeyOf 2 ct256B5_M).1 (symKeyOf 2 ct256B5_M).2 ct256B5IdT 0

def ct256SigOfHash (h : Hash) : Option SymTerm :=
  if beqHash h (ct256Hash 10) then some ct256SigG_T
  else if beqHash h (ct256Hash 11) then some ct256Sig1_T
  else if beqHash h (ct256Hash 12) then some ct256Sig2_T
  else if beqHash h (ct256Hash 13) then some ct256Sig3_T
  else if beqHash h (ct256Hash 14) then some ct256Sig4_T
  else if beqHash h (ct256Hash 15) then some ct256Sig5_T
  else none

private def ct256CheckSig (key : Hash) (ki : U64) (bid s : Hash) : Bool :=
  (beqHash key (ct256KeyHash 0#u64 0#u64) && (ki == 0#u64) && beqHash bid (ct256Hash 0) && beqHash s (ct256Hash 10)) ||
  (beqHash key (ct256KeyHash 1#u64 0#u64) && (ki == 0#u64) && beqHash bid (ct256Hash 1) && beqHash s (ct256Hash 11)) ||
  (beqHash key (ct256KeyHash 0#u64 1#u64) && (ki == 1#u64) && beqHash bid (ct256Hash 2) && beqHash s (ct256Hash 12)) ||
  (beqHash key (ct256KeyHash 1#u64 1#u64) && (ki == 1#u64) && beqHash bid (ct256Hash 3) && beqHash s (ct256Hash 13)) ||
  (beqHash key (ct256KeyHash 0#u64 2#u64) && (ki == 2#u64) && beqHash bid (ct256Hash 4) && beqHash s (ct256Hash 14)) ||
  (beqHash key (ct256KeyHash 1#u64 2#u64) && (ki == 2#u64) && beqHash bid (ct256Hash 5) && beqHash s (ct256Hash 15))

def ct256State0 : CertStateG U64 := genesisState 2 ct256G
def ct256Floors0 : FloorsG U64 := initFloors 2 0#u64

def ct256TailBlk0 : Block :=
  { slot := 0#u64
    height := 0#u64
    prev := none
    id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
    contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
    key_index := 0#u64 }

def ct256Claim0 : CertClaim :=
  { tip_slot := 0#u64
    tip_height := 0#u64
    tip_id := ct256Hash 0
    tail := .Cons ct256TailBlk0 .Nil }

def ct256CryptoD : CryptoD Bool where
  CryptoInst :=
    { verify := fun _ key b s => ok (ct256CheckSig key b.key_index b.id s)
      key_for := fun _ i j => ok (ct256KeyHash i j)
      sign := fun _ _ _ => ok (ct256Hash 0)
      cert_verify := fun c cert =>
        ok (if c then beqHash cert (ct256Hash 21) else beqHash cert (ct256Hash 20))
      cert_claim := fun _ _ => ok ct256Claim0 }
  block_id := fun _ slot height prev parent_sig contents_hash key_index =>
    match parent_sig with
    | none => ok (ct256H256 (genesisPreimage 0
        { slot := slot.val, height := height.val, prev := none, id := 0,
          contentsHash := hashToNat contents_hash, keyIndex := key_index.val }))
    | some ps =>
      match ct256SigOfHash ps with
      | some pSigT => ok (ct256H256 (blockPreimage
          { slot := slot.val, height := height.val, prev := prev.map hashToNat, id := 0,
            contentsHash := hashToNat contents_hash, keyIndex := key_index.val } pSigT))
      | none => ok (ct256Hash 99)
  cert_tip_sig := fun _ _ => ok (ct256Hash 10)
  cert_state := fun _ _ => ok ct256State0
  cert_floors_state := fun _ _ => ok ct256Floors0
  cert_gen := fun _ _ => ok 0#u64

def ct256Ev1 : SymEvent := ⟨(symKeyOf 2 ct256B1_M), ct256B1IdT, 0, true⟩
def ct256Ev2 : SymEvent := ⟨(symKeyOf 2 ct256B2_M), ct256B2IdT, 0, true⟩
def ct256Ev3 : SymEvent := ⟨(symKeyOf 2 ct256B3_M), ct256B3IdT, 0, true⟩
def ct256Ev4 : SymEvent := ⟨(symKeyOf 2 ct256B4_M), ct256B4IdT, 0, true⟩
def ct256Ev5 : SymEvent := ⟨(symKeyOf 2 ct256B5_M), ct256B5IdT, 0, true⟩

def ct256Events : Nat → List SymEvent
  | 1 => [ct256Ev1]
  | 2 => [ct256Ev2]
  | 3 => [ct256Ev3]
  | 4 => [ct256Ev4]
  | 5 => [ct256Ev5]
  | _ => []

def ct256Adm (B : MoltPetit.Model.Block) : Prop :=
  B = ct256B1_M ∨ B = ct256B2_M ∨ B = ct256B3_M ∨ B = ct256B4_M ∨ B = ct256B5_M

private lemma ct256Events_mem {r : Nat} {ev : SymEvent} (h : ev ∈ ct256Events r) :
    (r = 1 ∧ ev = ct256Ev1) ∨ (r = 2 ∧ ev = ct256Ev2) ∨ (r = 3 ∧ ev = ct256Ev3) ∨
    (r = 4 ∧ ev = ct256Ev4) ∨ (r = 5 ∧ ev = ct256Ev5) := by
  match r with
  | 1 => simp [ct256Events] at h; exact Or.inl ⟨rfl, h⟩
  | 2 => simp [ct256Events] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
  | 3 => simp [ct256Events] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  | 4 => simp [ct256Events] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
  | 5 => simp [ct256Events] at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
  | 0 => simp [ct256Events] at h
  | _ + 6 => simp [ct256Events] at h

private lemma ct256Events_idx {r : Nat} (k : Fin (ct256Events r).length) :
    (r = 1 ∧ k.val = 0 ∧ (ct256Events r)[k] = ct256Ev1) ∨
    (r = 2 ∧ k.val = 0 ∧ (ct256Events r)[k] = ct256Ev2) ∨
    (r = 3 ∧ k.val = 0 ∧ (ct256Events r)[k] = ct256Ev3) ∨
    (r = 4 ∧ k.val = 0 ∧ (ct256Events r)[k] = ct256Ev4) ∨
    (r = 5 ∧ k.val = 0 ∧ (ct256Events r)[k] = ct256Ev5) := by
  rcases k with ⟨k, hkLt⟩
  match r with
  | 1 => have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt; subst hk0
         exact Or.inl ⟨rfl, rfl, rfl⟩
  | 2 => have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt; subst hk0
         exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | 3 => have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt; subst hk0
         exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | 4 => have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt; subst hk0
         exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  | 5 => have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt; subst hk0
         exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  | 0 => simp [ct256Events] at hkLt
  | _ + 6 => simp [ct256Events] at hkLt

private lemma ct256Occ_mem {t : SymTerm}
    (ht : t ∈ OccPreimages256 ct256Events 0 ct256G_M ∅) :
    t = ct256GPre ∨ t = ct256B1Pre ∨ t = ct256B2Pre ∨
    t = ct256B3Pre ∨ t = ct256B4Pre ∨ t = ct256B5Pre := by
  rcases ht with rfl | ⟨r, ev, hev, hmsg⟩ | hEmpty
  · exact Or.inl rfl
  · rcases ct256Events_mem hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [ct256Ev1, ct256B1IdT, SymTerm.hash.injEq] at hmsg; exact Or.inr (Or.inl hmsg.symm)
    · simp only [ct256Ev2, ct256B2IdT, SymTerm.hash.injEq] at hmsg; exact Or.inr (Or.inr (Or.inl hmsg.symm))
    · simp only [ct256Ev3, ct256B3IdT, SymTerm.hash.injEq] at hmsg; exact Or.inr (Or.inr (Or.inr (Or.inl hmsg.symm)))
    · simp only [ct256Ev4, ct256B4IdT, SymTerm.hash.injEq] at hmsg; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmsg.symm))))
    · simp only [ct256Ev5, ct256B5IdT, SymTerm.hash.injEq] at hmsg; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmsg.symm))))
  · exact False.elim hEmpty

private lemma ct256H256_GPre  : ct256H256 ct256GPre  = ct256Hash 0 := rfl
private lemma ct256H256_B1Pre : ct256H256 ct256B1Pre = ct256Hash 1 := rfl
private lemma ct256H256_B2Pre : ct256H256 ct256B2Pre = ct256Hash 2 := rfl
private lemma ct256H256_B3Pre : ct256H256 ct256B3Pre = ct256Hash 3 := rfl
private lemma ct256H256_B4Pre : ct256H256 ct256B4Pre = ct256Hash 4 := rfl
private lemma ct256H256_B5Pre : ct256H256 ct256B5Pre = ct256Hash 5 := rfl

private lemma ct256Hash_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ct256Hash a = ct256Hash b) : a = b := by
  have hNat := congrArg hashToNat h
  rwa [hashToNat_ct256Hash ha, hashToNat_ct256Hash hb] at hNat

private lemma ct256_h256InjOn :
    Hash256InjOn ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅) := by
  intro t₁ t₂ h₁ h₂ hEq
  rcases ct256Occ_mem h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ct256Occ_mem h₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp only [ct256H256_GPre, ct256H256_B1Pre, ct256H256_B2Pre,
         ct256H256_B3Pre, ct256H256_B4Pre, ct256H256_B5Pre] at hEq
       have hNum := ct256Hash_inj (by decide) (by decide) hEq
       omega)

private lemma ct256_h256Pre :
    Hash256PreimageKnowledge ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      ct256Events (symKeyOf 2) 0 0 ct256G_M := by
  intro r k v t hMsg _ _
  rcases ct256Events_idx k with ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ <;>
    rw [hEv] at hMsg <;> simp [ct256Ev1, ct256Ev2, ct256Ev3, ct256Ev4, ct256Ev5,
      ct256B1IdT, ct256B2IdT, ct256B3IdT, ct256B4IdT, ct256B5IdT] at hMsg

private lemma ct256_formed_G :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256G_M ct256GIdT :=
  SymFormedTerm256.genesis (Or.inl rfl) rfl (by rw [ct256G_M_eq]; rfl)

private lemma ct256_formed_B1 :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256B1_M ct256B1IdT :=
  SymFormedTerm256.step ct256_formed_G (by rw [ct256G_M_eq]; rfl)
    (Or.inr (Or.inl ⟨1, ct256Ev1, by simp [ct256Events], rfl⟩)) rfl (by rw [ct256B1_M_eq]; rfl)

private lemma ct256_formed_B2 :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256B2_M ct256B2IdT :=
  SymFormedTerm256.step ct256_formed_B1 (by rw [ct256B1_M_eq]; rfl)
    (Or.inr (Or.inl ⟨2, ct256Ev2, by simp [ct256Events], rfl⟩)) rfl (by rw [ct256B2_M_eq]; rfl)

private lemma ct256_formed_B3 :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256B3_M ct256B3IdT :=
  SymFormedTerm256.step ct256_formed_B2 (by rw [ct256B2_M_eq]; rfl)
    (Or.inr (Or.inl ⟨3, ct256Ev3, by simp [ct256Events], rfl⟩)) rfl (by rw [ct256B3_M_eq]; rfl)

private lemma ct256_formed_B4 :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256B4_M ct256B4IdT :=
  SymFormedTerm256.step ct256_formed_B3 (by rw [ct256B3_M_eq]; rfl)
    (Or.inr (Or.inl ⟨4, ct256Ev4, by simp [ct256Events], rfl⟩)) rfl (by rw [ct256B4_M_eq]; rfl)

private lemma ct256_formed_B5 :
    SymFormedTerm256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M ct256B5_M ct256B5IdT :=
  SymFormedTerm256.step ct256_formed_B4 (by rw [ct256B4_M_eq]; rfl)
    (Or.inr (Or.inl ⟨5, ct256Ev5, by simp [ct256Events], rfl⟩)) rfl (by rw [ct256B5_M_eq]; rfl)

private lemma ct256_admFormed : ∀ ⦃B : MoltPetit.Model.Block⦄, ct256Adm B →
    SymFormed256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) 0 ct256G_M B := by
  intro B hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact ⟨ct256B1IdT, ct256_formed_B1⟩
  · exact ⟨ct256B2IdT, ct256_formed_B2⟩
  · exact ⟨ct256B3IdT, ct256_formed_B3⟩
  · exact ⟨ct256B4IdT, ct256_formed_B4⟩
  · exact ⟨ct256B5IdT, ct256_formed_B5⟩

private lemma ct256_derivable_sigG (r : Nat) (k : Fin (ct256Events r).length) :
    Derivable (publishedBefore ct256Events (symKeyOf 2) 0 0 ct256G_M r k.val) ct256SigG_T :=
  Derivable.pub (Or.inl (Or.inr rfl))

private lemma ct256_derivable_ev {r₁ r : Nat} (hlt : r₁ < r)
    (k : Fin (ct256Events r).length) {ev : SymEvent} (hev : ev ∈ ct256Events r₁) :
    Derivable (publishedBefore ct256Events (symKeyOf 2) 0 0 ct256G_M r k.val) ev.sigTerm :=
  Derivable.pub (Or.inr (Or.inl ⟨r₁, hlt, ev, hev, rfl⟩))

private lemma ct256_validEv :
    ∀ (r : Nat) (k : Fin (ct256Events r).length),
      SymEventValid ct256Events (symKeyOf 2) 0 0 ct256G_M r k := by
  intro r k
  dsimp only [SymEventValid]
  rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ <;>
    rw [hEv] <;>
    refine Derivable.hash (Derivable.pair (Derivable.nat _) (Derivable.pair (Derivable.nat _)
      (Derivable.pair (Derivable.nat _) (Derivable.pair (Derivable.some (Derivable.nat _))
      (Derivable.pair ?_ (Derivable.pair (Derivable.nat _) (Derivable.nat _)))))))
  · exact ct256_derivable_sigG 1 k
  · exact ct256_derivable_ev (r₁ := 1) (ev := ct256Ev1) (by decide) k (by simp [ct256Events])
  · exact ct256_derivable_ev (r₁ := 2) (ev := ct256Ev2) (by decide) k (by simp [ct256Events])
  · exact ct256_derivable_ev (r₁ := 3) (ev := ct256Ev3) (by decide) k (by simp [ct256Events])
  · exact ct256_derivable_ev (r₁ := 4) (ev := ct256Ev4) (by decide) k (by simp [ct256Events])

private lemma ct256_optNatTerm_inj : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma ct256_blockPreimage_fields {B B' : MoltPetit.Model.Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, _, hCh, hKi⟩
  exact ⟨hSlot, hHeight, ct256_optNatTerm_inj hPrev, hCh, hKi⟩

private lemma ct256_ev_signs_block {r : Nat} (k : Fin (ct256Events r).length)
    (B : MoltPetit.Model.Block) :
    EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) (ct256Events r)[k] B →
    (r = 1 ∧ B = ct256B1_M) ∨ (r = 2 ∧ B = ct256B2_M) ∨ (r = 3 ∧ B = ct256B3_M) ∨
    (r = 4 ∧ B = ct256B4_M) ∨ (r = 5 ∧ B = ct256B5_M) := by
  intro ⟨_, pSig, hPreS, hBId, hDig⟩
  rcases ct256Occ_mem hPreS with hPre | hPre | hPre | hPre | hPre | hPre
  · exfalso; simp [blockPreimage, ct256GPre, genesisPreimage] at hPre
  · have ⟨hs, hh, hp, hc, hk⟩ := ct256_blockPreimage_fields hPre
    rw [hPre, ct256H256_B1Pre, hashToNat_ct256Hash (k := 1) (by decide)] at hBId
    have hEqB : B = ct256B1_M := by
      cases B; simp only [ct256B1_M_eq] at hs hh hp hBId hc hk ⊢
      subst hs hh hp hBId hc hk; rfl
    rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩
    · exact Or.inl ⟨rfl, hEqB⟩
    all_goals
      (rw [hEv] at hDig
       simp [ct256Ev2, ct256Ev3, ct256Ev4, ct256Ev5, msgDigest256,
         ct256B2IdT, ct256B3IdT, ct256B4IdT, ct256B5IdT,
         ct256H256_B2Pre, ct256H256_B3Pre, ct256H256_B4Pre, ct256H256_B5Pre,
         hashToNat_ct256Hash (k := 2) (by decide), hashToNat_ct256Hash (k := 3) (by decide),
         hashToNat_ct256Hash (k := 4) (by decide), hashToNat_ct256Hash (k := 5) (by decide),
         hBId] at hDig)
  · have ⟨hs, hh, hp, hc, hk⟩ := ct256_blockPreimage_fields hPre
    rw [hPre, ct256H256_B2Pre, hashToNat_ct256Hash (k := 2) (by decide)] at hBId
    have hEqB : B = ct256B2_M := by
      cases B; simp only [ct256B2_M_eq] at hs hh hp hBId hc hk ⊢
      subst hs hh hp hBId hc hk; rfl
    rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩
    · rw [hEv] at hDig; simp [ct256Ev1, msgDigest256, ct256B1IdT, ct256H256_B1Pre, hashToNat_ct256Hash (k := 1) (by decide), hBId] at hDig
    · exact Or.inr (Or.inl ⟨rfl, hEqB⟩)
    all_goals
      (rw [hEv] at hDig
       simp [ct256Ev3, ct256Ev4, ct256Ev5, msgDigest256, ct256B3IdT, ct256B4IdT, ct256B5IdT,
         ct256H256_B3Pre, ct256H256_B4Pre, ct256H256_B5Pre,
         hashToNat_ct256Hash (k := 3) (by decide), hashToNat_ct256Hash (k := 4) (by decide),
         hashToNat_ct256Hash (k := 5) (by decide), hBId] at hDig)
  · have ⟨hs, hh, hp, hc, hk⟩ := ct256_blockPreimage_fields hPre
    rw [hPre, ct256H256_B3Pre, hashToNat_ct256Hash (k := 3) (by decide)] at hBId
    have hEqB : B = ct256B3_M := by
      cases B; simp only [ct256B3_M_eq] at hs hh hp hBId hc hk ⊢
      subst hs hh hp hBId hc hk; rfl
    rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩
    · rw [hEv] at hDig; simp [ct256Ev1, msgDigest256, ct256B1IdT, ct256H256_B1Pre, hashToNat_ct256Hash (k := 1) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev2, msgDigest256, ct256B2IdT, ct256H256_B2Pre, hashToNat_ct256Hash (k := 2) (by decide), hBId] at hDig
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hEqB⟩))
    all_goals
      (rw [hEv] at hDig
       simp [ct256Ev4, ct256Ev5, msgDigest256, ct256B4IdT, ct256B5IdT,
         ct256H256_B4Pre, ct256H256_B5Pre,
         hashToNat_ct256Hash (k := 4) (by decide), hashToNat_ct256Hash (k := 5) (by decide),
         hBId] at hDig)
  · have ⟨hs, hh, hp, hc, hk⟩ := ct256_blockPreimage_fields hPre
    rw [hPre, ct256H256_B4Pre, hashToNat_ct256Hash (k := 4) (by decide)] at hBId
    have hEqB : B = ct256B4_M := by
      cases B; simp only [ct256B4_M_eq] at hs hh hp hBId hc hk ⊢
      subst hs hh hp hBId hc hk; rfl
    rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩
    · rw [hEv] at hDig; simp [ct256Ev1, msgDigest256, ct256B1IdT, ct256H256_B1Pre, hashToNat_ct256Hash (k := 1) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev2, msgDigest256, ct256B2IdT, ct256H256_B2Pre, hashToNat_ct256Hash (k := 2) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev3, msgDigest256, ct256B3IdT, ct256H256_B3Pre, hashToNat_ct256Hash (k := 3) (by decide), hBId] at hDig
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEqB⟩)))
    · rw [hEv] at hDig; simp [ct256Ev5, msgDigest256, ct256B5IdT, ct256H256_B5Pre, hashToNat_ct256Hash (k := 5) (by decide), hBId] at hDig
  · have ⟨hs, hh, hp, hc, hk⟩ := ct256_blockPreimage_fields hPre
    rw [hPre, ct256H256_B5Pre, hashToNat_ct256Hash (k := 5) (by decide)] at hBId
    have hEqB : B = ct256B5_M := by
      cases B; simp only [ct256B5_M_eq] at hs hh hp hBId hc hk ⊢
      subst hs hh hp hBId hc hk; rfl
    rcases ct256Events_idx k with ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩ | ⟨rfl, _, hEv⟩
    · rw [hEv] at hDig; simp [ct256Ev1, msgDigest256, ct256B1IdT, ct256H256_B1Pre, hashToNat_ct256Hash (k := 1) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev2, msgDigest256, ct256B2IdT, ct256H256_B2Pre, hashToNat_ct256Hash (k := 2) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev3, msgDigest256, ct256B3IdT, ct256H256_B3Pre, hashToNat_ct256Hash (k := 3) (by decide), hBId] at hDig
    · rw [hEv] at hDig; simp [ct256Ev4, msgDigest256, ct256B4IdT, ct256H256_B4Pre, hashToNat_ct256Hash (k := 4) (by decide), hBId] at hDig
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hEqB⟩)))

private lemma ct256_hCustody :
    ∀ (r : Nat) (k : Fin (ct256Events r).length) (B : MoltPetit.Model.Block),
      let ev := (ct256Events r)[k]
      EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅) (symKeyOf 2) ev B →
      ct256Adm B →
      (ev.honest = true ∧ ¬ (fun _ _ : Nat => False) B.slot r) ∨
      (ev.honest = false ∧ (fun _ _ : Nat => False) B.slot r) := by
  intro r k B
  dsimp only
  intro _ _
  rcases ct256Events_idx k with ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ | ⟨_, _, hEv⟩ <;>
    exact Or.inl ⟨by rw [hEv]; rfl, False.elim⟩

private lemma ct256_hHonOnce :
    ∀ (r r' : Nat) (k : Fin (ct256Events r).length) (k' : Fin (ct256Events r').length)
      (B B' : MoltPetit.Model.Block),
      let e₁ := (ct256Events r)[k]
      let e₂ := (ct256Events r')[k']
      EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅) (symKeyOf 2) e₁ B →
      EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅) (symKeyOf 2) e₂ B' →
      ct256Adm B → ct256Adm B' → e₁.honest = true → e₂.honest = true →
      B.slot = B'.slot → B = B' := by
  intro r r' k k' B B' _ _ h1 h2 _ _ _ _ hSlot
  rcases ct256_ev_signs_block k B h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases ct256_ev_signs_block k' B' h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    first | rfl | (simp [ct256B1_M_eq, ct256B2_M_eq, ct256B3_M_eq, ct256B4_M_eq, ct256B5_M_eq] at hSlot)

private lemma ct256_rustVerify256 (c : Bool) :
    RustVerify256 ct256CryptoD.CryptoInst c 2#u64 ct256H256 ct256SigOfHash := by
  intro b s pSig hBId hSig
  obtain ⟨_, _, _, _, hv⟩ := hSig
  dsimp [ct256CryptoD] at hv
  injection hv with hvB
  have hBLt : b.slot.val < 2 ^ 64 := by scalar_tac
  have hSlotVal : hashToNat b.id = b.slot.val := by
    have hNat := congrArg hashToNat hBId
    dsimp [ct256H256, blockPreimage, toModelBlock] at hNat
    rwa [hashToNat_ct256Hash hBLt] at hNat
  have hS : (b.slot.val = 0 ∧ b.key_index = 0#u64 ∧ b.id = ct256Hash 0 ∧ s = ct256Hash 10) ∨
      (b.slot.val = 1 ∧ b.key_index = 0#u64 ∧ b.id = ct256Hash 1 ∧ s = ct256Hash 11) ∨
      (b.slot.val = 2 ∧ b.key_index = 1#u64 ∧ b.id = ct256Hash 2 ∧ s = ct256Hash 12) ∨
      (b.slot.val = 3 ∧ b.key_index = 1#u64 ∧ b.id = ct256Hash 3 ∧ s = ct256Hash 13) ∨
      (b.slot.val = 4 ∧ b.key_index = 2#u64 ∧ b.id = ct256Hash 4 ∧ s = ct256Hash 14) ∨
      (b.slot.val = 5 ∧ b.key_index = 2#u64 ∧ b.id = ct256Hash 5 ∧ s = ct256Hash 15) := by
    simp only [ct256CheckSig, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beqHash_iff,
      and_assoc] at hvB
    rcases hvB with (((((⟨_, hki, hid, hs⟩ | ⟨_, hki, hid, hs⟩) | ⟨_, hki, hid, hs⟩) |
        ⟨_, hki, hid, hs⟩) | ⟨_, hki, hid, hs⟩) | ⟨_, hki, hid, hs⟩)
    · have hs0 : b.slot.val = 0 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 0) (by decide)]
      exact Or.inl ⟨hs0, hki, hid, hs⟩
    · have hs1 : b.slot.val = 1 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 1) (by decide)]
      exact Or.inr (Or.inl ⟨hs1, hki, hid, hs⟩)
    · have hs2 : b.slot.val = 2 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 2) (by decide)]
      exact Or.inr (Or.inr (Or.inl ⟨hs2, hki, hid, hs⟩))
    · have hs3 : b.slot.val = 3 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 3) (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs3, hki, hid, hs⟩)))
    · have hs4 : b.slot.val = 4 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 4) (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs4, hki, hid, hs⟩))))
    · have hs5 : b.slot.val = 5 := by rw [← hSlotVal, hid, hashToNat_ct256Hash (k := 5) (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs5, hki, hid, hs⟩))))
  rcases hS with ⟨h0, hki, hid, hs⟩ | ⟨h1, hki, hid, hs⟩ | ⟨h2, hki, hid, hs⟩ |
      ⟨h3, hki, hid, hs⟩ | ⟨h4, hki, hid, hs⟩ | ⟨h5, hki, hid, hs⟩
  · refine ⟨ct256GIdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256GIdT, ct256H256_GPre, toModelBlock, hid, hashToNat_ct256Hash (k := 0) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256SigG_T]
      simp [symKeyOf, producerForSlot, toModelBlock, h0, hki, ct256G_M_eq]
  · refine ⟨ct256B1IdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256B1IdT, ct256H256_B1Pre, toModelBlock, hid, hashToNat_ct256Hash (k := 1) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256Sig1_T,
        show ¬ (ct256Hash 11 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega]
      simp [symKeyOf, producerForSlot, toModelBlock, h1, hki, ct256B1_M_eq]
  · refine ⟨ct256B2IdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256B2IdT, ct256H256_B2Pre, toModelBlock, hid, hashToNat_ct256Hash (k := 2) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256Sig2_T,
        show ¬ (ct256Hash 12 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 12 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega]
      simp [symKeyOf, producerForSlot, toModelBlock, h2, hki, ct256B2_M_eq]
  · refine ⟨ct256B3IdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256B3IdT, ct256H256_B3Pre, toModelBlock, hid, hashToNat_ct256Hash (k := 3) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256Sig3_T,
        show ¬ (ct256Hash 13 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 13 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 13 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega]
      simp [symKeyOf, producerForSlot, toModelBlock, h3, hki, ct256B3_M_eq]
  · refine ⟨ct256B4IdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256B4IdT, ct256H256_B4Pre, toModelBlock, hid, hashToNat_ct256Hash (k := 4) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256Sig4_T,
        show ¬ (ct256Hash 14 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 14 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 14 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 14 = ct256Hash 13) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega]
      simp [symKeyOf, producerForSlot, toModelBlock, h4, hki, ct256B4_M_eq]
  · refine ⟨ct256B5IdT, 0, ?_, ?_⟩
    · simp [msgDigest256, ct256B5IdT, ct256H256_B5Pre, toModelBlock, hid, hashToNat_ct256Hash (k := 5) (by decide)]
    · subst hs; simp [ct256SigOfHash, beqHash_iff, ct256Sig5_T,
        show ¬ (ct256Hash 15 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 15 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 15 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 15 = ct256Hash 13) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
        show ¬ (ct256Hash 15 = ct256Hash 14) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega]
      simp [symKeyOf, producerForSlot, toModelBlock, h5, hki, ct256B5_M_eq]

def ct256Cfg : RustDeploySym256 ct256CryptoD false 2#u64 ct256G where
  Adm := ct256Adm
  exposed := fun _ _ => False
  gidSeed := 0
  gRand := 0
  h256 := ct256H256
  extra := ∅
  sigOfHash := ct256SigOfHash
  events := ct256Events
  hG256 := ⟨rfl, rfl⟩
  hAdmFormed := ct256_admFormed
  hValidEv := ct256_validEv
  h256InjOn := ct256_h256InjOn
  h256PreKnow := ct256_h256Pre
  hVerify256 := ct256_rustVerify256 false
  hCustody := ct256_hCustody
  hHonOnce := ct256_hHonOnce

private lemma ct256_mem_traceLog {r : Nat} {B : MoltPetit.Model.Block}
    (hLog : B ∈ traceLog256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) ct256Events r) :
    ∃ k : Fin (ct256Events r).length,
      EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
        (symKeyOf 2) (ct256Events r)[k] B := by
  rw [traceLog256, List.mem_toFinset, List.mem_filterMap] at hLog
  obtain ⟨ev, hev, hOpt⟩ := hLog
  obtain ⟨i, hi, hkEq⟩ := List.mem_iff_getElem.mp hev
  refine ⟨⟨i, hi⟩, ?_⟩
  by_cases hEx : ∃ B', EventSignsBlock256 ct256H256
      (OccPreimages256 ct256Events 0 ct256G_M ∅) (symKeyOf 2) ev B'
  · rw [eventBlock256?, dif_pos hEx] at hOpt
    have hBEq := Option.some.inj hOpt
    rw [← hBEq]
    have hEvSpec := Classical.choose_spec hEx
    change EventSignsBlock256 ct256H256 (OccPreimages256 ct256Events 0 ct256G_M ∅)
      (symKeyOf 2) (ct256Events r)[i] (Classical.choose hEx)
    rw [hkEq]
    exact hEvSpec
  · rw [eventBlock256?, dif_neg hEx] at hOpt
    cases hOpt

private lemma ct256_hClock :
    HonestClockOn ct256Cfg.Adm 0 ct256Cfg.exposed
      (traceLog256 ct256Cfg.h256
        (OccPreimages256 ct256Cfg.events ct256Cfg.gidSeed (toModelBlock ct256G) ct256Cfg.extra)
        (symKeyOf 2) ct256Cfg.events) := by
  intro r B hLog _ _
  obtain ⟨k, hk⟩ := ct256_mem_traceLog hLog
  rcases ct256_ev_signs_block k B hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ct256B1_M_eq, ct256B2_M_eq, ct256B3_M_eq, ct256B4_M_eq, ct256B5_M_eq]

private lemma ct256_hLag :
    HonestLagOn ct256Cfg.Adm 0 ct256Cfg.exposed
      (traceLog256 ct256Cfg.h256
        (OccPreimages256 ct256Cfg.events ct256Cfg.gidSeed (toModelBlock ct256G) ct256Cfg.extra)
        (symKeyOf 2) ct256Cfg.events)
      (toModelBlock ct256G) := by
  intro r B hLog _ _ _
  obtain ⟨k, hk⟩ := ct256_mem_traceLog hLog
  rcases ct256_ev_signs_block k B hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ct256B1_M_eq, ct256B2_M_eq, ct256B3_M_eq, ct256B4_M_eq, ct256B5_M_eq]

private lemma ct256_quorum2 : molt_petit.quorum 2#u64 = ok 2#u64 := by
  rw [molt_petit.quorum]
  have ha : (2#u64 + 2#u64 : Result U64) = ok 4#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 2#u64) (y := 2#u64) (by change 2 + 2 < 2 ^ 64; omega)
    have hEq : x = 4#u64 := UScalar.eq_of_val_eq hxv
    subst hEq; exact hx
  have hb : (4#u64 + 2#u64 : Result U64) = ok 6#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 4#u64) (y := 2#u64) (by change 4 + 2 < 2 ^ 64; omega)
    have hEq : x = 6#u64 := UScalar.eq_of_val_eq hxv
    subst hEq; exact hx
  have hc : (6#u64 / 3#u64 : Result U64) = ok 2#u64 := by
    obtain ⟨z, hz, hzv⟩ := UScalar.div_spec 6#u64 (y := 3#u64) (by decide)
    have hEq : z = 2#u64 := UScalar.eq_of_val_eq hzv
    subst hEq; exact hz
  rw [ha, bind_tc_ok, hb, bind_tc_ok, hc]

private lemma ct256_certG_ok : cert_genesis_ok_be UB () (toBlockG ct256G) = ok true := by
  simp only [ct256G, ct256Blk, ct256Hash, toBlockG, cert_genesis_ok_be, genesis_ok_be,
    U64Backend.Insts.Molt_petitBackendU64Bool.zero,
    U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok,
    decide_eq_true_eq, Option.isSome_none, Bool.not_false, ↓reduceIte]
  rfl

private lemma ct256_producer_for_slot {s : U64} (hs : s.val < 6) :
    producer_for_slot 2#u64 s = ok (if s.val % 2 = 0 then 0#u64 else 1#u64) := by
  obtain ⟨z, hz, hzv⟩ := ubk_rem s 2#u64 (by decide)
  have hMod : s.val % 2 = 0 ∨ s.val % 2 = 1 := by omega
  rcases hMod with h0 | h1
  · have hze : z = 0#u64 := UScalar.eq_of_val_eq (by rw [hzv, show (2#u64).val = 2 from rfl, h0]; rfl)
    subst hze; simp only [h0, ↓reduceIte]; simpa [producer_for_slot] using hz
  · have hze : z = 1#u64 := UScalar.eq_of_val_eq (by rw [hzv, show (2#u64).val = 2 from rfl, h1]; rfl)
    subst hze; simp only [h1]; simpa [producer_for_slot] using hz

private lemma ct256_sigOn_G (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256G (ct256Hash 10) :=
  ⟨0#u64, ct256KeyHash 0#u64 0#u64, by simpa using ct256_producer_for_slot (s := 0#u64) (by decide), rfl, rfl⟩

private lemma ct256_sigOn_B1 (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256B1 (ct256Hash 11) :=
  ⟨1#u64, ct256KeyHash 1#u64 0#u64, by simpa using ct256_producer_for_slot (s := 1#u64) (by decide), rfl, rfl⟩

private lemma ct256_sigOn_B2 (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256B2 (ct256Hash 12) :=
  ⟨0#u64, ct256KeyHash 0#u64 1#u64, by simpa using ct256_producer_for_slot (s := 2#u64) (by decide), rfl, rfl⟩

private lemma ct256_sigOn_B3 (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256B3 (ct256Hash 13) :=
  ⟨1#u64, ct256KeyHash 1#u64 1#u64, by simpa using ct256_producer_for_slot (s := 3#u64) (by decide), rfl, rfl⟩

private lemma ct256_sigOn_B4 (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256B4 (ct256Hash 14) :=
  ⟨0#u64, ct256KeyHash 0#u64 2#u64, by simpa using ct256_producer_for_slot (s := 4#u64) (by decide), rfl, rfl⟩

private lemma ct256_sigOn_B5 (c : Bool) :
    SigOn ct256CryptoD.CryptoInst c 2#u64 ct256B5 (ct256Hash 15) :=
  ⟨1#u64, ct256KeyHash 1#u64 2#u64, by simpa using ct256_producer_for_slot (s := 5#u64) (by decide), rfl, rfl⟩

def ct256Suffix1 : SignedChain :=
  .SCons ct256B1 (ct256Hash 11) (.SCons ct256B2 (ct256Hash 12)
    (.SCons ct256B3 (ct256Hash 13) (.SCons ct256B4 (ct256Hash 14) .SNil)))

def ct256Suffix2 : SignedChain :=
  .SCons ct256B1 (ct256Hash 11) (.SCons ct256B2 (ct256Hash 12)
    (.SCons ct256B3 (ct256Hash 13) (.SCons ct256B4 (ct256Hash 14)
      (.SCons ct256B5 (ct256Hash 15) .SNil))))

def ct256Tl1 : Chain := .Cons ct256B1 (.Cons ct256B2 (.Cons ct256B3 (.Cons ct256B4 .Nil)))
def ct256Tl2 : Chain :=
  .Cons ct256B1 (.Cons ct256B2 (.Cons ct256B3 (.Cons ct256B4 (.Cons ct256B5 .Nil))))

private lemma ct256_strip_cons (b : Block) (s : Hash) (tl : SignedChain) {c : Chain}
    (htl : strip_sigs tl = ok c) :
    strip_sigs (.SCons b s tl) = ok (.Cons b c) := by
  rw [strip_sigs, htl]; rfl

private lemma ct256_strip1 : strip_sigs ct256Suffix1 = ok ct256Tl1 := by
  refine ct256_strip_cons _ _ _ (ct256_strip_cons _ _ _
    (ct256_strip_cons _ _ _ (ct256_strip_cons _ _ _ (by rw [strip_sigs]))))

private lemma ct256_strip2 : strip_sigs ct256Suffix2 = ok ct256Tl2 := by
  refine ct256_strip_cons _ _ _ (ct256_strip_cons _ _ _
    (ct256_strip_cons _ _ _ (ct256_strip_cons _ _ _ (ct256_strip_cons _ _ _ (by rw [strip_sigs])))))

private lemma ct256_sigsOk_cons (c : Bool) (b : Block) (s : Hash) (tl : SignedChain)
    (hs : SigOn ct256CryptoD.CryptoInst c 2#u64 b s)
    (htl : sigs_ok ct256CryptoD.CryptoInst 2#u64 c tl = ok true) :
    sigs_ok ct256CryptoD.CryptoInst 2#u64 c (.SCons b s tl) = ok true := by
  obtain ⟨i, key, hi, hkf, hv⟩ := hs
  rw [sigs_ok]
  simp only [hi, hkf, hv, ↓reduceIte, bind_tc_ok, htl]

private lemma ct256_sigsOk1 (c : Bool) : sigs_ok ct256CryptoD.CryptoInst 2#u64 c ct256Suffix1 = ok true := by
  dsimp [ct256Suffix1]
  refine ct256_sigsOk_cons c ct256B1 _ _ (ct256_sigOn_B1 c) ?_
  refine ct256_sigsOk_cons c ct256B2 _ _ (ct256_sigOn_B2 c) ?_
  refine ct256_sigsOk_cons c ct256B3 _ _ (ct256_sigOn_B3 c) ?_
  refine ct256_sigsOk_cons c ct256B4 _ _ (ct256_sigOn_B4 c) ?_
  rw [sigs_ok]

private lemma ct256_sigsOk2 (c : Bool) : sigs_ok ct256CryptoD.CryptoInst 2#u64 c ct256Suffix2 = ok true := by
  dsimp [ct256Suffix2]
  refine ct256_sigsOk_cons c ct256B1 _ _ (ct256_sigOn_B1 c) ?_
  refine ct256_sigsOk_cons c ct256B2 _ _ (ct256_sigOn_B2 c) ?_
  refine ct256_sigsOk_cons c ct256B3 _ _ (ct256_sigOn_B3 c) ?_
  refine ct256_sigsOk_cons c ct256B4 _ _ (ct256_sigOn_B4 c) ?_
  refine ct256_sigsOk_cons c ct256B5 _ _ (ct256_sigOn_B5 c) ?_
  rw [sigs_ok]

private lemma ct256_idsOk_cons (c : Bool) (ps : Hash) (b : Block) (s : Hash) (tl : SignedChain)
    (hid : ct256CryptoD.block_id c b.slot b.height b.prev (some ps) b.contents_hash b.key_index = ok b.id)
    (htl : ids_ok ct256CryptoD c (some s) tl = ok true) :
    ids_ok ct256CryptoD c (some ps) (.SCons b s tl) = ok true := by
  rw [ids_ok]
  have heq : hash_eq b.id b.id = ok true := by simp [hash_eq_iff]
  simp only [hid, heq, ↓reduceIte, bind_tc_ok, htl]

private lemma ct256_idsOk1 (c : Bool) :
    ids_ok ct256CryptoD c (some (ct256Hash 10)) ct256Suffix1 = ok true := by
  dsimp [ct256Suffix1]
  refine ct256_idsOk_cons c (ct256Hash 10) ct256B1 (ct256Hash 11) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff, beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B1, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 11) ct256B2 (ct256Hash 12) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 11 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B2, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 12) ct256B3 (ct256Hash 13) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 12 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 12 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B3, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 13) ct256B4 (ct256Hash 14) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 13 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 13 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 13 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B4, ct256Blk]; rfl) ?_
  rw [ids_ok]

private lemma ct256_idsOk2 (c : Bool) :
    ids_ok ct256CryptoD c (some (ct256Hash 10)) ct256Suffix2 = ok true := by
  dsimp [ct256Suffix2]
  refine ct256_idsOk_cons c (ct256Hash 10) ct256B1 (ct256Hash 11) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff, beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B1, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 11) ct256B2 (ct256Hash 12) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 11 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B2, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 12) ct256B3 (ct256Hash 13) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 12 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 12 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B3, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 13) ct256B4 (ct256Hash 14) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 13 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 13 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 13 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B4, ct256Blk]; rfl) ?_
  refine ct256_idsOk_cons c (ct256Hash 14) ct256B5 (ct256Hash 15) _ (by
    dsimp [ct256CryptoD, ct256SigOfHash]
    simp [beqHash_iff,
      show ¬ (ct256Hash 14 = ct256Hash 10) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 14 = ct256Hash 11) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 14 = ct256Hash 12) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      show ¬ (ct256Hash 14 = ct256Hash 13) from fun h => by have := ct256Hash_inj (by decide) (by decide) h; omega,
      beq_self_eq_true, ↓reduceIte, ct256H256, blockPreimage, ct256B5, ct256Blk]; rfl) ?_
  rw [ids_ok]

private lemma ct256_claimOfState :
    claim_of_state 2#u64 ct256State0 = ok ct256Claim0 := by
  have hs2 : (0#u64 + 2#u64 : Result U64) = ok 2#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 0#u64) (y := 2#u64) (by decide)
    rw [hx]; exact congrArg ok (UScalar.eq_of_val_eq hxv)
  have hlo : (2#u64 - 2#u64 : Result U64) = ok 0#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_sub_ok (x := 2#u64) (y := 2#u64) (by decide)
    rw [hx]; exact congrArg ok (UScalar.eq_of_val_eq hxv)
  have hSfx : suffix_lo 2#u64 0#u64 = ok 0#u64 := by
    rw [suffix_lo, hs2, bind_tc_ok, if_neg (by decide), hlo]
  have hNil : tail_of_buffer .TNil 0#u64 = ok .Nil := by rw [tail_of_buffer.eq_def]
  have hTail : tail_of_buffer ct256State0.tail 0#u64 = ok (.Cons ct256TailBlk0 .Nil) := by
    change tail_of_buffer (.TCons 1#u64 0#u64 .TNil) 0#u64 = ok (.Cons ct256TailBlk0 .Nil)
    rw [tail_of_buffer.eq_def]
    dsimp only
    rw [hNil]
    simp [ct256TailBlk0]
  have hTipH : ct256State0.tip_height = 0#u64 := rfl
  have hTipS : ct256State0.tip_slot = 0#u64 := rfl
  have hTipI : ct256State0.tip_id = toHashG (ct256Hash 0) := rfl
  rw [claim_of_state, hTipH, hTipS, hTipI, hSfx, bind_tc_ok, hTail, bind_tc_ok]
  rfl

private lemma ct256_linksToClaim :
    links_to_claim
      { tip_slot := ct256State0.tip_slot
        tip_height := ct256State0.tip_height
        tip_id := { a := ct256State0.tip_id.a, b := ct256State0.tip_id.b,
                    c := ct256State0.tip_id.c, d := ct256State0.tip_id.d }
        tail := Chain.Nil } ct256B1 = ok true := by
  refine links_to_claim_intro ?_ ?_ (by decide)
  · simp [ct256State0, genesisState, toHashG, ct256G, ct256B1, ct256Blk]
  · obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 0#u64) (y := 1#u64) (by decide)
    have hxeq : x = 1#u64 := UScalar.eq_of_val_eq hxv
    subst hxeq; exact hx

private lemma ct256_noOv (k : Nat) (hk : k ≤ 5) :
    k + 1 + (2#u64 : U64).val ≤ U64.max ∧ k + 1 ≤ U64.max := by
  scalar_tac

private lemma ct256_validateSuffix1 :
    validate_suffix 2#u64 ct256Claim0 ct256Tl1 = ok true := by
  have hStripM : toModelChain ct256Tl1 =
      MoltPetit.Model.stripSigs (toModelSignedChain ct256Suffix1) := by
    simp [ct256Tl1, ct256Suffix1, toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs]
  have hOv : SuffixNoOverflow 2#u64 (toModelClaim ct256Claim0) (toModelSignedChain ct256Suffix1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ct256Claim0, ct256Suffix1, toModelClaim, toModelSignedChain, toModelChain,
        List.length_cons, List.length_nil]
      scalar_tac
    · simp only [ct256Claim0, toModelClaim]; scalar_tac
    · simp only [ct256Claim0, toModelClaim]; scalar_tac
    · intro b hb
      simp only [ct256Claim0, ct256TailBlk0, toModelClaim, toModelChain, toModelBlock,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb; scalar_tac
    · intro sb hsb
      simp only [ct256Suffix1, toModelSignedChain, List.mem_cons, List.not_mem_nil,
        or_false] at hsb
      rcases hsb with rfl | rfl | rfl | rfl
      · change 1 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 1 + 1 ≤ U64.max; exact ct256_noOv 1 (by decide)
      · change 2 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 2 + 1 ≤ U64.max; exact ct256_noOv 2 (by decide)
      · change 3 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 3 + 1 ≤ U64.max; exact ct256_noOv 3 (by decide)
      · change 4 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 4 + 1 ≤ U64.max; exact ct256_noOv 4 (by decide)
  have hEq := validate_suffix_eq (n := 2#u64) (by scalar_tac) (by scalar_tac) hStripM hOv
  rw [hEq]
  simp only [ct256Claim0, ct256TailBlk0, ct256Suffix1, toModelClaim, toModelSignedChain, toModelChain,
    toModelBlock, ct256B1, ct256B2, ct256B3, ct256B4, ct256Blk,
    hashToNat_ct256Hash (k := 0) (by decide), hashToNat_ct256Hash (k := 1) (by decide),
    hashToNat_ct256Hash (k := 2) (by decide), hashToNat_ct256Hash (k := 3) (by decide),
    hashToNat_ct256Hash (k := 4) (by decide), MoltPetit.Model.stripSigs, ok.injEq]
  decide

private lemma ct256_validateSuffix2 :
    validate_suffix 2#u64 ct256Claim0 ct256Tl2 = ok true := by
  have hStripM : toModelChain ct256Tl2 =
      MoltPetit.Model.stripSigs (toModelSignedChain ct256Suffix2) := by
    simp [ct256Tl2, ct256Suffix2, toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs]
  have hOv : SuffixNoOverflow 2#u64 (toModelClaim ct256Claim0) (toModelSignedChain ct256Suffix2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ct256Claim0, ct256Suffix2, toModelClaim, toModelSignedChain, toModelChain,
        List.length_cons, List.length_nil]
      scalar_tac
    · simp only [ct256Claim0, toModelClaim]; scalar_tac
    · simp only [ct256Claim0, toModelClaim]; scalar_tac
    · intro b hb
      simp only [ct256Claim0, ct256TailBlk0, toModelClaim, toModelChain, toModelBlock,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb; scalar_tac
    · intro sb hsb
      simp only [ct256Suffix2, toModelSignedChain, List.mem_cons, List.not_mem_nil,
        or_false] at hsb
      rcases hsb with rfl | rfl | rfl | rfl | rfl
      · change 1 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 1 + 1 ≤ U64.max; exact ct256_noOv 1 (by decide)
      · change 2 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 2 + 1 ≤ U64.max; exact ct256_noOv 2 (by decide)
      · change 3 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 3 + 1 ≤ U64.max; exact ct256_noOv 3 (by decide)
      · change 4 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 4 + 1 ≤ U64.max; exact ct256_noOv 4 (by decide)
      · change 5 + 1 + (2#u64 : U64).val ≤ U64.max ∧ 5 + 1 ≤ U64.max; exact ct256_noOv 5 (by decide)
  have hEq := validate_suffix_eq (n := 2#u64) (by scalar_tac) (by scalar_tac) hStripM hOv
  rw [hEq]
  simp only [ct256Claim0, ct256TailBlk0, ct256Suffix2, toModelClaim, toModelSignedChain, toModelChain,
    toModelBlock, ct256B1, ct256B2, ct256B3, ct256B4, ct256B5, ct256Blk,
    hashToNat_ct256Hash (k := 0) (by decide), hashToNat_ct256Hash (k := 1) (by decide),
    hashToNat_ct256Hash (k := 2) (by decide), hashToNat_ct256Hash (k := 3) (by decide),
    hashToNat_ct256Hash (k := 4) (by decide), hashToNat_ct256Hash (k := 5) (by decide),
    MoltPetit.Model.stripSigs, ok.injEq]
  decide

private lemma ct256_links_step {a b : Block} (hs : a.slot < b.slot)
    (hh : a.height + 1#u64 = ok b.height) (hp : b.prev = some a.id)
    {tl : Chain} (htl : links_from b tl = ok true) :
    links_from a (.Cons b tl) = ok true := by
  have hCo : child_ok a b = ok true := by
    rw [child_ok, hp]
    simp only [hash_eq_iff, ↓reduceIte]
    change (if a.slot < b.slot then do
      let i ← a.height + 1#u64
      if b.height = i then ok (decide True) else ok false
    else ok false) = ok true
    rw [if_pos hs, hh, bind_tc_ok, if_pos rfl]
    rfl
  rw [links_from]
  simp only [hCo, ↓reduceIte, bind_tc_ok, htl]

private lemma ct256_linksFrom_tl1 :
    links_from ct256B1 (.Cons ct256B2 (.Cons ct256B3 (.Cons ct256B4 .Nil))) = ok true := by
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B1.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B2.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B2.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B3.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B3.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B4.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  rw [links_from]

private lemma ct256_linksFrom_tl2 :
    links_from ct256B1 (.Cons ct256B2 (.Cons ct256B3 (.Cons ct256B4 (.Cons ct256B5 .Nil)))) = ok true := by
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B1.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B2.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B2.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B3.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B3.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B4.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  refine ct256_links_step (by decide) (by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := ct256B4.height) (y := 1#u64) (by decide)
    have hEq : x = ct256B5.height := UScalar.eq_of_val_eq hxv; subst hEq; exact hx) rfl ?_
  rw [links_from]

private lemma ct256_validate_deployed1 :
    validate_deployed ct256CryptoD 2#u64 4#u64 1#u64 0#u64 false (ct256Hash 20) ct256Suffix1 = ok true := by
  rw [validate_deployed]
  have hSg := ct256_sigsOk1 false
  have hId := ct256_idsOk1 false
  dsimp only [ct256CryptoD] at hSg hId ⊢
  have hCv : beqHash (ct256Hash 20) (ct256Hash 20) = true := by decide
  have hNil : is_nil ct256Tl1 = ok false := by
    dsimp [ct256Tl1]; rw [molt_petit.is_nil.eq_def]
  have hTip : tip_slot_from ct256State0.tip_slot ct256Tl1 = ok 4#u64 := by
    obtain ⟨t, ht, htv⟩ := tip_slot_from_total ct256Tl1 ct256State0.tip_slot
    have ht4 : t = 4#u64 := UScalar.eq_of_val_eq (by
      simp only [ct256Tl1, toModelChain, List.getLast?_cons] at htv
      simpa [ct256B4, ct256Blk, toModelBlock] using htv)
    rwa [← ht4]
  have hFut : future_ok 4#u64 0#u64 4#u64 = ok true := by rw [future_ok, if_pos (by decide)]
  have hRec : recent_ok 4#u64 1#u64 4#u64 = ok true := by
    rw [recent_ok_iff]; exact congrArg ok (by decide)
  simp only [hCv, ct256_strip1, hNil, hTip, hSg, hId, hFut, hRec, ↓reduceIte, bind_tc_ok,
    Bool.false_eq_true, not_false_eq_true]
  dsimp only [ct256Tl1]
  simp only [ct256_linksToClaim, ct256_linksFrom_tl1, ct256_claimOfState, ↓reduceIte, bind_tc_ok]
  change (do
    let b5 ← validate_suffix 2#u64 ct256Claim0 ct256Tl1
    if b5 = true then ok true else ok false) = ok true
  rw [ct256_validateSuffix1, bind_tc_ok, if_pos rfl]

private lemma ct256_validate_deployed2 :
    validate_deployed ct256CryptoD 2#u64 6#u64 1#u64 0#u64 true (ct256Hash 21) ct256Suffix2 = ok true := by
  rw [validate_deployed]
  have hSg := ct256_sigsOk2 true
  have hId := ct256_idsOk2 true
  dsimp only [ct256CryptoD] at hSg hId ⊢
  have hCv : beqHash (ct256Hash 21) (ct256Hash 21) = true := by decide
  have hNil : is_nil ct256Tl2 = ok false := by
    dsimp [ct256Tl2]; rw [molt_petit.is_nil.eq_def]
  have hTip : tip_slot_from ct256State0.tip_slot ct256Tl2 = ok 5#u64 := by
    obtain ⟨t, ht, htv⟩ := tip_slot_from_total ct256Tl2 ct256State0.tip_slot
    have ht5 : t = 5#u64 := UScalar.eq_of_val_eq (by
      simp only [ct256Tl2, toModelChain, List.getLast?_cons] at htv
      simpa [ct256B5, ct256Blk, toModelBlock] using htv)
    rwa [← ht5]
  have hFut : future_ok 6#u64 0#u64 5#u64 = ok true := by rw [future_ok, if_pos (by decide)]
  have hRec : recent_ok 6#u64 1#u64 5#u64 = ok true := by
    rw [recent_ok_iff]; exact congrArg ok (by decide)
  simp only [hCv, ct256_strip2, hNil, hTip, hSg, hId, hFut, hRec, ↓reduceIte, bind_tc_ok,
    Bool.false_eq_true, not_false_eq_true]
  dsimp only [ct256Tl2]
  simp only [ct256_linksToClaim, ct256_linksFrom_tl2, ct256_claimOfState, ↓reduceIte, bind_tc_ok]
  change (do
    let b5 ← validate_suffix 2#u64 ct256Claim0 ct256Tl2
    if b5 = true then ok true else ok false) = ok true
  rw [ct256_validateSuffix2, bind_tc_ok, if_pos rfl]

private lemma ct256_floors_of_state0 :
    floors_of_state 0#u64 ct256Floors0 =
      ok (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) := by
  have h1 : (0#u64 + 1#u64 : Result U64) = ok 1#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 0#u64) (y := 1#u64) (by decide)
    have hEq : x = 1#u64 := UScalar.eq_of_val_eq hxv; subst hEq; exact hx
  have h2 : (1#u64 + 1#u64 : Result U64) = ok 2#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 1#u64) (y := 1#u64) (by decide)
    have hEq : x = 2#u64 := UScalar.eq_of_val_eq hxv; subst hEq; exact hx
  dsimp [ct256Floors0, initFloors, zeroFloors]
  rw [floors_of_state.eq_def]; simp only [h1, bind_tc_ok]
  rw [floors_of_state.eq_def]; simp only [h2, bind_tc_ok]
  rw [floors_of_state.eq_def]; rfl

private lemma ct256_floors_shape0 :
    floors_shape_ok 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) = ok true := by
  have h1 : (0#u64 + 1#u64 : Result U64) = ok 1#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 0#u64) (y := 1#u64) (by decide)
    have hEq : x = 1#u64 := UScalar.eq_of_val_eq hxv; subst hEq; exact hx
  have h2 : (1#u64 + 1#u64 : Result U64) = ok 2#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 1#u64) (y := 1#u64) (by decide)
    have hEq : x = 2#u64 := UScalar.eq_of_val_eq hxv; subst hEq; exact hx
  rw [floors_shape_ok]
  rw [floors_shape_from]; simp only [h1, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
  rw [floors_shape_from]; simp only [h2, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
  rw [floors_shape_from]; rfl

private lemma ct256_floor_bump0 (a b v : U64) :
    floor_bump (.FCons 0#u64 a (.FCons 1#u64 b .FNil)) 0#u64 v =
      ok (.FCons 0#u64 (if a < v then v else a) (.FCons 1#u64 b .FNil)) := by
  have hCloneNil : clone_floors .FNil = ok .FNil := by rw [clone_floors]
  have hClone1 : clone_floors (.FCons 1#u64 b .FNil) = ok (.FCons 1#u64 b .FNil) := by
    rw [clone_floors]; simp [hCloneNil]
  rw [floor_bump]
  simp only [↓reduceIte, hClone1, bind_tc_ok]
  split_ifs <;> rfl

private lemma ct256_floor_bump1 (a b v : U64) :
    floor_bump (.FCons 0#u64 a (.FCons 1#u64 b .FNil)) 1#u64 v =
      ok (.FCons 0#u64 a (.FCons 1#u64 (if b < v then v else b) .FNil)) := by
  have hCloneNil : clone_floors .FNil = ok .FNil := by rw [clone_floors]
  have hBumpNil : floor_bump (.FCons 1#u64 b .FNil) 1#u64 v =
      ok (.FCons 1#u64 (if b < v then v else b) .FNil) := by
    rw [floor_bump]
    simp only [↓reduceIte, hCloneNil, bind_tc_ok]
    split_ifs <;> rfl
  rw [floor_bump]
  have hNe : ¬ (0#u64 = 1#u64) := by decide
  simp only [hNe, ↓reduceIte, hBumpNil, bind_tc_ok]

private lemma ct256_keyMono_step {fl fl' : FloorList} {b : Block} {i f : U64} {tl : Chain}
    (hProd : producer_for_slot 2#u64 b.slot = ok i)
    (hLook : floor_lookup fl i = ok f) (hLe : f ≤ b.key_index)
    (hBump : floor_bump fl i b.key_index = ok fl')
    (hTail : key_mono_from 2#u64 fl' tl = ok true) :
    key_mono_from 2#u64 fl (.Cons b tl) = ok true := by
  rw [key_mono_from]
  simp only [hProd, hLook, hBump, hLe, ↓reduceIte, bind_tc_ok, hTail]

private lemma ct256_prod_B1 : producer_for_slot 2#u64 ct256B1.slot = ok 1#u64 := by
  have h := ct256_producer_for_slot (s := ct256B1.slot) (by decide)
  rwa [if_neg (by decide : ¬ (ct256B1.slot.val % 2 = 0))] at h

private lemma ct256_prod_B2 : producer_for_slot 2#u64 ct256B2.slot = ok 0#u64 := by
  have h := ct256_producer_for_slot (s := ct256B2.slot) (by decide)
  rwa [if_pos (by decide : ct256B2.slot.val % 2 = 0)] at h

private lemma ct256_prod_B3 : producer_for_slot 2#u64 ct256B3.slot = ok 1#u64 := by
  have h := ct256_producer_for_slot (s := ct256B3.slot) (by decide)
  rwa [if_neg (by decide : ¬ (ct256B3.slot.val % 2 = 0))] at h

private lemma ct256_prod_B4 : producer_for_slot 2#u64 ct256B4.slot = ok 0#u64 := by
  have h := ct256_producer_for_slot (s := ct256B4.slot) (by decide)
  rwa [if_pos (by decide : ct256B4.slot.val % 2 = 0)] at h

private lemma ct256_prod_B5 : producer_for_slot 2#u64 ct256B5.slot = ok 1#u64 := by
  have h := ct256_producer_for_slot (s := ct256B5.slot) (by decide)
  rwa [if_neg (by decide : ¬ (ct256B5.slot.val % 2 = 0))] at h

private lemma ct256_keyMono_tail_B2_B3_B4 :
    key_mono_from 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil))
      (.Cons ct256B2 (.Cons ct256B3 (.Cons ct256B4 .Nil))) = ok true := by
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B2
    (by rw [floor_lookup]; simp) (by decide)
    (by simpa [ct256B2, ct256Blk] using ct256_floor_bump0 0#u64 0#u64 1#u64) ?_
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B3
    (by rw [floor_lookup]; simp [if_neg (by decide : ¬ (0#u64 = 1#u64)), floor_lookup]) (by decide)
    (by simpa [ct256B3, ct256Blk] using ct256_floor_bump1 1#u64 0#u64 1#u64) ?_
  refine ct256_keyMono_step (f := 1#u64) ct256_prod_B4
    (by rw [floor_lookup]; simp) (by decide)
    (by simpa [ct256B4, ct256Blk] using ct256_floor_bump0 1#u64 1#u64 2#u64) ?_
  rw [key_mono_from]

private lemma ct256_keyMono1 :
    key_mono_from 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) ct256Tl1 = ok true := by
  dsimp [ct256Tl1]
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B1
    (by rw [floor_lookup]; simp [if_neg (by decide : ¬ (0#u64 = 1#u64)), floor_lookup]) (by decide)
    (by simpa [ct256B1, ct256Blk] using ct256_floor_bump1 0#u64 0#u64 0#u64)
    ct256_keyMono_tail_B2_B3_B4

private lemma ct256_keyMono2 :
    key_mono_from 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) ct256Tl2 = ok true := by
  dsimp [ct256Tl2]
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B1
    (by rw [floor_lookup]; simp [if_neg (by decide : ¬ (0#u64 = 1#u64)), floor_lookup]) (by decide)
    (by simpa [ct256B1, ct256Blk] using ct256_floor_bump1 0#u64 0#u64 0#u64) ?_
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B2
    (by rw [floor_lookup]; simp) (by decide)
    (by simpa [ct256B2, ct256Blk] using ct256_floor_bump0 0#u64 0#u64 1#u64) ?_
  refine ct256_keyMono_step (f := 0#u64) ct256_prod_B3
    (by rw [floor_lookup]; simp [if_neg (by decide : ¬ (0#u64 = 1#u64)), floor_lookup]) (by decide)
    (by simpa [ct256B3, ct256Blk] using ct256_floor_bump1 1#u64 0#u64 1#u64) ?_
  refine ct256_keyMono_step (f := 1#u64) ct256_prod_B4
    (by rw [floor_lookup]; simp) (by decide)
    (by simpa [ct256B4, ct256Blk] using ct256_floor_bump0 1#u64 1#u64 2#u64) ?_
  refine ct256_keyMono_step (f := 1#u64) ct256_prod_B5
    (by rw [floor_lookup]; simp [if_neg (by decide : ¬ (0#u64 = 1#u64)), floor_lookup]) (by decide)
    (by simpa [ct256B5, ct256Blk] using ct256_floor_bump1 2#u64 1#u64 2#u64) ?_
  rw [key_mono_from]

private lemma ct256_validate_deployed_k1 :
    validate_deployed_k ct256CryptoD 2#u64 4#u64 1#u64 0#u64 false (ct256Hash 20) ct256Suffix1 = ok true := by
  rw [validate_deployed_k]
  have hvd := ct256_validate_deployed1
  dsimp only [ct256CryptoD] at hvd ⊢
  simp only [hvd, ct256_strip1, ct256_floors_of_state0, ct256_floors_shape0,
    ct256_keyMono1, ↓reduceIte, bind_tc_ok]

private lemma ct256_validate_deployed_k2 :
    validate_deployed_k ct256CryptoD 2#u64 6#u64 1#u64 0#u64 true (ct256Hash 21) ct256Suffix2 = ok true := by
  rw [validate_deployed_k]
  have hvd := ct256_validate_deployed2
  dsimp only [ct256CryptoD] at hvd ⊢
  simp only [hvd, ct256_strip2, ct256_floors_of_state0, ct256_floors_shape0,
    ct256_keyMono2, ↓reduceIte, bind_tc_ok]

private lemma ct256_validate_deployed_sched1 :
    validate_deployed_sched ct256CryptoD 2#u64 2#u64 4#u64 1#u64 0#u64 false (ct256Hash 20) ct256Suffix1 = ok true := by
  rw [validate_deployed_sched]
  have hSched : sched_pin_ok 2#u64 ct256Tl1 = ok true := by
    rw [sched_pin_ok_iff 2#u64 (by decide)]
    simp only [ct256Tl1, toModelChain, toModelBlock, ct256B1, ct256B2, ct256B3, ct256B4, ct256Blk]
    exact congrArg ok (by decide)
  simp only [ct256_strip1, ct256_validate_deployed1, hSched, ↓reduceIte, bind_tc_ok]

private lemma ct256_validate_deployed_sched2 :
    validate_deployed_sched ct256CryptoD 2#u64 2#u64 6#u64 1#u64 0#u64 true (ct256Hash 21) ct256Suffix2 = ok true := by
  rw [validate_deployed_sched]
  have hSched : sched_pin_ok 2#u64 ct256Tl2 = ok true := by
    rw [sched_pin_ok_iff 2#u64 (by decide)]
    simp only [ct256Tl2, toModelChain, toModelBlock, ct256B1, ct256B2, ct256B3, ct256B4, ct256B5, ct256Blk]
    exact congrArg ok (by decide)
  simp only [ct256_strip2, ct256_validate_deployed2, hSched, ↓reduceIte, bind_tc_ok]

private lemma ct256_validate_deployed_lock1 :
    validate_deployed_lock ct256CryptoD 2#u64 4#u64 1#u64 0#u64 false (ct256Hash 20) ct256Suffix1 = ok true := by
  rw [validate_deployed_lock]
  have hvd := ct256_validate_deployed1
  dsimp only [ct256CryptoD] at hvd ⊢
  have hLock : lockstep_from 2#u64 ct256State0.tip_slot 0#u64 ct256Tl1 = ok true := by
    rw [lockstep_from_iff 2#u64 (by decide)]
    simp only [ct256Tl1, ct256State0, genesisState, ct256G, toModelChain, toModelBlock,
      ct256B1, ct256B2, ct256B3, ct256B4, ct256Blk]
    exact congrArg ok (by decide)
  simp only [ct256_strip1, hvd, hLock, ↓reduceIte, bind_tc_ok]

private lemma ct256_validate_deployed_lock2 :
    validate_deployed_lock ct256CryptoD 2#u64 6#u64 1#u64 0#u64 true (ct256Hash 21) ct256Suffix2 = ok true := by
  rw [validate_deployed_lock]
  have hvd := ct256_validate_deployed2
  dsimp only [ct256CryptoD] at hvd ⊢
  have hLock : lockstep_from 2#u64 ct256State0.tip_slot 0#u64 ct256Tl2 = ok true := by
    rw [lockstep_from_iff 2#u64 (by decide)]
    simp only [ct256Tl2, ct256State0, genesisState, ct256G, toModelChain, toModelBlock,
      ct256B1, ct256B2, ct256B3, ct256B4, ct256B5, ct256Blk]
    exact congrArg ok (by decide)
  simp only [ct256_strip2, hvd, hLock, ↓reduceIte, bind_tc_ok]

private lemma ct256_held1 :
    SymHeldRustChainAt ct256SigOfHash 2 ct256Events 0 0 ct256G_M 4 [] ct256Suffix1 := by
  refine ⟨fun _ hp => False.elim (List.not_mem_nil hp), ?_⟩
  refine ⟨fun _ => ⟨ct256Sig1_T, rfl, Derivable.pub (Or.inr ⟨1, by decide, ct256Ev1, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig2_T, rfl, Derivable.pub (Or.inr ⟨2, by decide, ct256Ev2, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig3_T, rfl, Derivable.pub (Or.inr ⟨3, by decide, ct256Ev3, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig4_T, rfl, Derivable.pub (Or.inr ⟨4, by decide, ct256Ev4, by simp [ct256Events], rfl⟩)⟩,
    trivial⟩

private lemma ct256_held2 :
    SymHeldRustChainAt ct256SigOfHash 2 ct256Events 0 0 ct256G_M 6 [] ct256Suffix2 := by
  refine ⟨fun _ hp => False.elim (List.not_mem_nil hp), ?_⟩
  refine ⟨fun _ => ⟨ct256Sig1_T, rfl, Derivable.pub (Or.inr ⟨1, by decide, ct256Ev1, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig2_T, rfl, Derivable.pub (Or.inr ⟨2, by decide, ct256Ev2, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig3_T, rfl, Derivable.pub (Or.inr ⟨3, by decide, ct256Ev3, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig4_T, rfl, Derivable.pub (Or.inr ⟨4, by decide, ct256Ev4, by simp [ct256Events], rfl⟩)⟩,
    fun _ => ⟨ct256Sig5_T, rfl, Derivable.pub (Or.inr ⟨5, by decide, ct256Ev5, by simp [ct256Events], rfl⟩)⟩,
    trivial⟩

private lemma ct256_adm1 :
    ∀ B ∈ fullChain ct256G [] ct256Tl1, B ≠ ct256G_M → ct256Adm B := by
  intro B hB hne
  simp only [fullChain, ct256Tl1, toModelChain, List.map, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private lemma ct256_adm2 :
    ∀ B ∈ fullChain ct256G [] ct256Tl2, B ≠ ct256G_M → ct256Adm B := by
  intro B hB hne
  simp only [fullChain, ct256Tl2, toModelChain, List.map, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma ct256_fullChain1_eq :
    fullChain ct256G [] ct256Tl1 = [ct256G_M, ct256B1_M, ct256B2_M, ct256B3_M, ct256B4_M] := by
  simp [fullChain, ct256Tl1, toModelChain, ct256G_M, ct256B1_M, ct256B2_M, ct256B3_M, ct256B4_M]

private lemma ct256_fullChain2_eq :
    fullChain ct256G [] ct256Tl2 = [ct256G_M, ct256B1_M, ct256B2_M, ct256B3_M, ct256B4_M, ct256B5_M] := by
  simp [fullChain, ct256Tl2, toModelChain,
    ct256G_M, ct256B1_M, ct256B2_M, ct256B3_M, ct256B4_M, ct256B5_M]

private lemma ct256_height1 : tipHeightD (fullChain ct256G [] ct256Tl1) = 4 := by
  rw [ct256_fullChain1_eq]; rfl

private lemma ct256_height2 : tipHeightD (fullChain ct256G [] ct256Tl2) = 5 := by
  rw [ct256_fullChain2_eq]; rfl

/-- Joint non-vacuity witness for `thm_symbolic_rust_deployed_finality`. -/
theorem thm_symbolic_rust_deployed_finality_witness :
    let σ := 0
    let δ_s := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let crypto := false
    let crypto' := true
    let G := ct256G
    let R := 4
    let R' := 6
    let sG := ct256Hash 10
    let cfg := ct256Cfg
    let now : U64 := 4#u64
    let now' : U64 := 6#u64
    let cert := ct256Hash 20
    let cert' := ct256Hash 21
    let suffix := ct256Suffix1
    let suffix' := ct256Suffix2
    let tl := ct256Tl1
    let tl' := ct256Tl2
    let bs : List (Block × Hash) := []
    let ts := ct256Hash 10
    let stO := ct256State0
    let h := 2
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (crypto ≠ crypto') ∧
    (R ≠ R') ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn ct256CryptoD.CryptoInst crypto n G sG ∧
    SigOn ct256CryptoD.CryptoInst crypto' n G sG ∧
    RustVerify256 ct256CryptoD.CryptoInst crypto' n cfg.h256 cfg.sigOfHash ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    HonestLagOn cfg.Adm δ_s cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) (toModelBlock G) ∧
    (δ_s < φ) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (R + Δ.val ≤ now.val + φ) ∧
    (R' + Δ.val ≤ now'.val + φ) ∧
    (validate_deployed ct256CryptoD n now Δ lead crypto cert suffix = ok true) ∧
    (validate_deployed ct256CryptoD n now' Δ lead crypto' cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (ct256CryptoD.cert_tip_sig crypto cert = ok ts) ∧
    (ct256CryptoD.cert_tip_sig crypto' cert' = ok ts) ∧
    (ct256CryptoD.cert_state crypto cert = ok stO) ∧
    (ct256CryptoD.cert_state crypto' cert' = ok stO) ∧
    AttestsCore ct256CryptoD crypto n q G sG bs stO ts ∧
    AttestsCore ct256CryptoD crypto' n q G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs suffix' ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (∀ B ∈ fullChain G bs tl', B ≠ toModelBlock G → cfg.Adm B) ∧
    (tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs tl')) ∧
    (h + n.val ≤ tipHeightD (fullChain G bs tl)) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl') h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hVerify' := ct256_rustVerify256 true
  have hLagLt : (0 : Nat) < 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 ct256Cfg.exposed := fun _ => by simp [ct256Cfg]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk  : 4 + (1#u64 : U64).val ≤ (4#u64 : U64).val + 1 := by decide
  have hClk' : 6 + (1#u64 : U64).val ≤ (6#u64 : U64).val + 1 := by decide
  have hHLe  : tipHeightD (fullChain ct256G [] ct256Tl1) ≤ tipHeightD (fullChain ct256G [] ct256Tl2) := by
    rw [ct256_height1, ct256_height2]; decide
  have hDeep : 2 + (2#u64 : U64).val ≤ tipHeightD (fullChain ct256G [] ct256Tl1) := by
    rw [ct256_height1]; decide
  have hA  : AttestsCore ct256CryptoD false 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  have hA' : AttestsCore ct256CryptoD true  2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  exact ⟨hn, ct256_quorum2, by decide, by decide, ct256_certG_ok, ct256_sigOn_G false, ct256_sigOn_G true,
    hVerify', ct256_hClock, ct256_hLag, hLagLt, hBudget, hL', hClk, hClk',
    ct256_validate_deployed1, ct256_validate_deployed2, ct256_strip1, ct256_strip2,
    rfl, rfl, rfl, rfl, hA, hA',
    ct256_held1, ct256_held2, ct256_adm1, ct256_adm2, hHLe, hDeep,
    symbolic_rust_deployed_finality hn ct256_quorum2 ct256CryptoD false true ct256_certG_ok
      (ct256_sigOn_G false) (ct256_sigOn_G true) ct256Cfg hVerify'
      ct256_hClock ct256_hLag hLagLt hBudget hL' hClk hClk'
      ct256_validate_deployed1 ct256_validate_deployed2 ct256_strip1 ct256_strip2
      rfl rfl rfl rfl hA hA' ct256_held1 ct256_held2 ct256_adm1 ct256_adm2 hHLe hDeep⟩

/-- Joint non-vacuity witness for `thm_symbolic_rust_deployed_k_finality`. -/
theorem thm_symbolic_rust_deployed_k_finality_witness :
    let σ := 0
    let δ_s := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let crypto := false
    let crypto' := true
    let G := ct256G
    let R := 4
    let R' := 6
    let sG := ct256Hash 10
    let cfg := ct256Cfg
    let now : U64 := 4#u64
    let now' : U64 := 6#u64
    let cert := ct256Hash 20
    let cert' := ct256Hash 21
    let suffix := ct256Suffix1
    let suffix' := ct256Suffix2
    let tl := ct256Tl1
    let tl' := ct256Tl2
    let bs : List (Block × Hash) := []
    let ts := ct256Hash 10
    let stO := ct256State0
    let out := ct256Floors0
    let h := 2
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (crypto ≠ crypto') ∧
    (R ≠ R') ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn ct256CryptoD.CryptoInst crypto n G sG ∧
    SigOn ct256CryptoD.CryptoInst crypto' n G sG ∧
    RustVerify256 ct256CryptoD.CryptoInst crypto' n cfg.h256 cfg.sigOfHash ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    HonestLagOn cfg.Adm δ_s cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) (toModelBlock G) ∧
    (δ_s < φ) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (R + Δ.val ≤ now.val + φ) ∧
    (R' + Δ.val ≤ now'.val + φ) ∧
    (validate_deployed_k ct256CryptoD n now Δ lead crypto cert suffix = ok true) ∧
    (validate_deployed_k ct256CryptoD n now' Δ lead crypto' cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (ct256CryptoD.cert_tip_sig crypto cert = ok ts) ∧
    (ct256CryptoD.cert_tip_sig crypto' cert' = ok ts) ∧
    (ct256CryptoD.cert_state crypto cert = ok stO) ∧
    (ct256CryptoD.cert_state crypto' cert' = ok stO) ∧
    (ct256CryptoD.cert_floors_state crypto cert = ok out) ∧
    (ct256CryptoD.cert_floors_state crypto' cert' = ok out) ∧
    AttestsK ct256CryptoD crypto n q G sG bs stO out ts ∧
    AttestsK ct256CryptoD crypto' n q G sG bs stO out ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs suffix' ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (∀ B ∈ fullChain G bs tl', B ≠ toModelBlock G → cfg.Adm B) ∧
    (tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs tl')) ∧
    (h + n.val ≤ tipHeightD (fullChain G bs tl)) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl') h ∧
     KeyIndexMonotone n.val (fullChain G bs tl) ∧
     KeyIndexMonotone n.val (fullChain G bs tl')) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hVerify' := ct256_rustVerify256 true
  have hLagLt : (0 : Nat) < 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 ct256Cfg.exposed := fun _ => by simp [ct256Cfg]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk  : 4 + (1#u64 : U64).val ≤ (4#u64 : U64).val + 1 := by decide
  have hClk' : 6 + (1#u64 : U64).val ≤ (6#u64 : U64).val + 1 := by decide
  have hHLe  : tipHeightD (fullChain ct256G [] ct256Tl1) ≤ tipHeightD (fullChain ct256G [] ct256Tl2) := by
    rw [ct256_height1, ct256_height2]; decide
  have hDeep : 2 + (2#u64 : U64).val ≤ tipHeightD (fullChain ct256G [] ct256Tl1) := by
    rw [ct256_height1]; decide
  have hA  : AttestsK ct256CryptoD false 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 ct256Floors0 (ct256Hash 10) := ⟨rfl, rfl, rfl⟩
  have hA' : AttestsK ct256CryptoD true  2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 ct256Floors0 (ct256Hash 10) := ⟨rfl, rfl, rfl⟩
  exact ⟨hn, ct256_quorum2, by decide, by decide, ct256_certG_ok, ct256_sigOn_G false, ct256_sigOn_G true,
    hVerify', ct256_hClock, ct256_hLag, hLagLt, hBudget, hL', hClk, hClk',
    ct256_validate_deployed_k1, ct256_validate_deployed_k2, ct256_strip1, ct256_strip2,
    rfl, rfl, rfl, rfl, rfl, rfl, hA, hA',
    ct256_held1, ct256_held2, ct256_adm1, ct256_adm2, hHLe, hDeep,
    symbolic_rust_deployed_k_finality hn ct256_quorum2 ct256CryptoD false true ct256_certG_ok
      (ct256_sigOn_G false) (ct256_sigOn_G true) ct256Cfg hVerify'
      ct256_hClock ct256_hLag hLagLt hBudget hL' hClk hClk'
      ct256_validate_deployed_k1 ct256_validate_deployed_k2 ct256_strip1 ct256_strip2
      rfl rfl rfl rfl rfl rfl hA hA' ct256_held1 ct256_held2 ct256_adm1 ct256_adm2 hHLe hDeep⟩

/-- Joint non-vacuity witness for `thm_symbolic_rust_deployed_sched_finality`. -/
theorem thm_symbolic_rust_deployed_sched_finality_witness :
    let σ := 0
    let δ_s := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let era : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let Controlled : Nat → Nat → Prop := fun _ _ => False
    let Stolen : Nat → Nat → Nat → Prop := fun _ _ _ => False
    let crypto := false
    let crypto' := true
    let G := ct256G
    let R := 4
    let R' := 6
    let sG := ct256Hash 10
    let cfg := ct256Cfg
    let now : U64 := 4#u64
    let now' : U64 := 6#u64
    let cert := ct256Hash 20
    let cert' := ct256Hash 21
    let suffix := ct256Suffix1
    let suffix' := ct256Suffix2
    let tl := ct256Tl1
    let tl' := ct256Tl2
    let bs : List (Block × Hash) := []
    let ts := ct256Hash 10
    let stO := ct256State0
    let h := 2
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (0 < era.val) ∧
    (crypto ≠ crypto') ∧
    (R ≠ R') ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn ct256CryptoD.CryptoInst crypto n G sG ∧
    SigOn ct256CryptoD.CryptoInst crypto' n G sG ∧
    RustVerify256 ct256CryptoD.CryptoInst crypto' n cfg.h256 cfg.sigOfHash ∧
    (cfg.exposed = schedExposed n.val (fun s => s / era.val) Controlled Stolen) ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    HonestLagOn cfg.Adm δ_s cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) (toModelBlock G) ∧
    (δ_s < φ) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (R + Δ.val ≤ now.val + φ) ∧
    (R' + Δ.val ≤ now'.val + φ) ∧
    (validate_deployed_sched ct256CryptoD n era now Δ lead crypto cert suffix = ok true) ∧
    (validate_deployed_sched ct256CryptoD n era now' Δ lead crypto' cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (ct256CryptoD.cert_tip_sig crypto cert = ok ts) ∧
    (ct256CryptoD.cert_tip_sig crypto' cert' = ok ts) ∧
    (ct256CryptoD.cert_state crypto cert = ok stO) ∧
    (ct256CryptoD.cert_state crypto' cert' = ok stO) ∧
    AttestsSched ct256CryptoD crypto n q era G sG bs stO ts ∧
    AttestsSched ct256CryptoD crypto' n q era G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs suffix' ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (∀ B ∈ fullChain G bs tl', B ≠ toModelBlock G → cfg.Adm B) ∧
    (tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs tl')) ∧
    (h + n.val ≤ tipHeightD (fullChain G bs tl)) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl') h ∧
     (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
     (∀ B ∈ fullChain G bs tl', B.slot / era.val ≤ B.keyIndex)) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hera : 0 < (2#u64 : U64).val := by decide
  have hVerify' := ct256_rustVerify256 true
  have hExp : ct256Cfg.exposed = schedExposed 2 (fun s => s / 2) (fun _ _ => False) (fun _ _ _ => False) := by
    funext s r; apply propext; simp [ct256Cfg, schedExposed]
  have hLagLt : (0 : Nat) < 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 ct256Cfg.exposed := fun _ => by simp [ct256Cfg]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk  : 4 + (1#u64 : U64).val ≤ (4#u64 : U64).val + 1 := by decide
  have hClk' : 6 + (1#u64 : U64).val ≤ (6#u64 : U64).val + 1 := by decide
  have hHLe  : tipHeightD (fullChain ct256G [] ct256Tl1) ≤ tipHeightD (fullChain ct256G [] ct256Tl2) := by
    rw [ct256_height1, ct256_height2]; decide
  have hDeep : 2 + (2#u64 : U64).val ≤ tipHeightD (fullChain ct256G [] ct256Tl1) := by
    rw [ct256_height1]; decide
  have hA  : AttestsSched ct256CryptoD false 2#u64 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  have hA' : AttestsSched ct256CryptoD true  2#u64 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  exact ⟨hn, ct256_quorum2, hera, by decide, by decide, ct256_certG_ok,
    ct256_sigOn_G false, ct256_sigOn_G true, hVerify', hExp,
    ct256_hClock, ct256_hLag, hLagLt, hBudget, hL', hClk, hClk',
    ct256_validate_deployed_sched1, ct256_validate_deployed_sched2, ct256_strip1, ct256_strip2,
    rfl, rfl, rfl, rfl, hA, hA',
    ct256_held1, ct256_held2, ct256_adm1, ct256_adm2, hHLe, hDeep,
    symbolic_rust_deployed_sched_finality hn ct256_quorum2 hera ct256CryptoD false true ct256_certG_ok
      (ct256_sigOn_G false) (ct256_sigOn_G true) ct256Cfg hVerify' hExp
      ct256_hClock ct256_hLag hLagLt hBudget hL' hClk hClk'
      ct256_validate_deployed_sched1 ct256_validate_deployed_sched2 ct256_strip1 ct256_strip2
      rfl rfl rfl rfl hA hA' ct256_held1 ct256_held2 ct256_adm1 ct256_adm2 hHLe hDeep⟩

/-- Joint non-vacuity witness for `thm_symbolic_rust_deployed_sched_loss_finality`. -/
theorem thm_symbolic_rust_deployed_sched_loss_finality_witness :
    let σ := 0
    let δ_s := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let era : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let crypto := false
    let crypto' := true
    let G := ct256G
    let R := 4
    let R' := 6
    let sG := ct256Hash 10
    let cfg := ct256Cfg
    let now : U64 := 4#u64
    let now' : U64 := 6#u64
    let cert := ct256Hash 20
    let cert' := ct256Hash 21
    let suffix := ct256Suffix1
    let suffix' := ct256Suffix2
    let tl := ct256Tl1
    let tl' := ct256Tl2
    let bs : List (Block × Hash) := []
    let ts := ct256Hash 10
    let stO := ct256State0
    let h := 2
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (crypto ≠ crypto') ∧
    (R ≠ R') ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn ct256CryptoD.CryptoInst crypto n G sG ∧
    SigOn ct256CryptoD.CryptoInst crypto' n G sG ∧
    RustVerify256 ct256CryptoD.CryptoInst crypto' n cfg.h256 cfg.sigOfHash ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    HonestLagOn cfg.Adm δ_s cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) (toModelBlock G) ∧
    (δ_s < φ) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (R + Δ.val ≤ now.val + φ) ∧
    (R' + Δ.val ≤ now'.val + φ) ∧
    (validate_deployed_sched ct256CryptoD n era now Δ lead crypto cert suffix = ok true) ∧
    (validate_deployed_sched ct256CryptoD n era now' Δ lead crypto' cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (ct256CryptoD.cert_tip_sig crypto cert = ok ts) ∧
    (ct256CryptoD.cert_tip_sig crypto' cert' = ok ts) ∧
    (ct256CryptoD.cert_state crypto cert = ok stO) ∧
    (ct256CryptoD.cert_state crypto' cert' = ok stO) ∧
    AttestsSched ct256CryptoD crypto n q era G sG bs stO ts ∧
    AttestsSched ct256CryptoD crypto' n q era G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs suffix' ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (∀ B ∈ fullChain G bs tl', B ≠ toModelBlock G → cfg.Adm B) ∧
    (tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs tl')) ∧
    (h + n.val ≤ tipHeightD (fullChain G bs tl)) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl') h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hVerify' := ct256_rustVerify256 true
  have hLagLt : (0 : Nat) < 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 ct256Cfg.exposed := fun _ => by simp [ct256Cfg]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk  : 4 + (1#u64 : U64).val ≤ (4#u64 : U64).val + 1 := by decide
  have hClk' : 6 + (1#u64 : U64).val ≤ (6#u64 : U64).val + 1 := by decide
  have hHLe  : tipHeightD (fullChain ct256G [] ct256Tl1) ≤ tipHeightD (fullChain ct256G [] ct256Tl2) := by
    rw [ct256_height1, ct256_height2]; decide
  have hDeep : 2 + (2#u64 : U64).val ≤ tipHeightD (fullChain ct256G [] ct256Tl1) := by
    rw [ct256_height1]; decide
  have hA  : AttestsSched ct256CryptoD false 2#u64 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  have hA' : AttestsSched ct256CryptoD true  2#u64 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 (ct256Hash 10) := ⟨rfl, rfl⟩
  exact ⟨hn, ct256_quorum2, by decide, by decide, ct256_certG_ok, ct256_sigOn_G false, ct256_sigOn_G true,
    hVerify', ct256_hClock, ct256_hLag, hLagLt, hBudget, hL', hClk, hClk',
    ct256_validate_deployed_sched1, ct256_validate_deployed_sched2, ct256_strip1, ct256_strip2,
    rfl, rfl, rfl, rfl, hA, hA',
    ct256_held1, ct256_held2, ct256_adm1, ct256_adm2, hHLe, hDeep,
    symbolic_rust_deployed_sched_loss_finality hn ct256_quorum2 ct256CryptoD false true ct256_certG_ok
      (ct256_sigOn_G false) (ct256_sigOn_G true) ct256Cfg hVerify'
      ct256_hClock ct256_hLag hLagLt hBudget hL' hClk hClk'
      ct256_validate_deployed_sched1 ct256_validate_deployed_sched2 ct256_strip1 ct256_strip2
      rfl rfl rfl rfl hA hA' ct256_held1 ct256_held2 ct256_adm1 ct256_adm2 hHLe hDeep⟩

/-- Joint non-vacuity witness for `thm_symbolic_rust_deployed_lock_loss_finality`. -/
theorem thm_symbolic_rust_deployed_lock_loss_finality_witness :
    let σ := 0
    let δ_s := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let crypto := false
    let crypto' := true
    let G := ct256G
    let R := 4
    let R' := 6
    let sG := ct256Hash 10
    let cfg := ct256Cfg
    let now : U64 := 4#u64
    let now' : U64 := 6#u64
    let cert := ct256Hash 20
    let cert' := ct256Hash 21
    let suffix := ct256Suffix1
    let suffix' := ct256Suffix2
    let tl := ct256Tl1
    let tl' := ct256Tl2
    let bs : List (Block × Hash) := []
    let ts := ct256Hash 10
    let stO := ct256State0
    let gO : U64 := 0#u64
    let h := 2
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (crypto ≠ crypto') ∧
    (R ≠ R') ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn ct256CryptoD.CryptoInst crypto n G sG ∧
    SigOn ct256CryptoD.CryptoInst crypto' n G sG ∧
    RustVerify256 ct256CryptoD.CryptoInst crypto' n cfg.h256 cfg.sigOfHash ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    HonestLagOn cfg.Adm δ_s cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) (toModelBlock G) ∧
    (δ_s < φ) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (R + Δ.val ≤ now.val + φ) ∧
    (R' + Δ.val ≤ now'.val + φ) ∧
    (validate_deployed_lock ct256CryptoD n now Δ lead crypto cert suffix = ok true) ∧
    (validate_deployed_lock ct256CryptoD n now' Δ lead crypto' cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (ct256CryptoD.cert_tip_sig crypto cert = ok ts) ∧
    (ct256CryptoD.cert_tip_sig crypto' cert' = ok ts) ∧
    (ct256CryptoD.cert_state crypto cert = ok stO) ∧
    (ct256CryptoD.cert_state crypto' cert' = ok stO) ∧
    (ct256CryptoD.cert_gen crypto cert = ok gO) ∧
    (ct256CryptoD.cert_gen crypto' cert' = ok gO) ∧
    AttestsLock ct256CryptoD crypto n q G sG bs stO gO ts ∧
    AttestsLock ct256CryptoD crypto' n q G sG bs stO gO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R' bs suffix' ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (∀ B ∈ fullChain G bs tl', B ≠ toModelBlock G → cfg.Adm B) ∧
    (tipHeightD (fullChain G bs tl) ≤ tipHeightD (fullChain G bs tl')) ∧
    (h + n.val ≤ tipHeightD (fullChain G bs tl)) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl') h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hVerify' := ct256_rustVerify256 true
  have hLagLt : (0 : Nat) < 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 ct256Cfg.exposed := fun _ => by simp [ct256Cfg]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk  : 4 + (1#u64 : U64).val ≤ (4#u64 : U64).val + 1 := by decide
  have hClk' : 6 + (1#u64 : U64).val ≤ (6#u64 : U64).val + 1 := by decide
  have hHLe  : tipHeightD (fullChain ct256G [] ct256Tl1) ≤ tipHeightD (fullChain ct256G [] ct256Tl2) := by
    rw [ct256_height1, ct256_height2]; decide
  have hDeep : 2 + (2#u64 : U64).val ≤ tipHeightD (fullChain ct256G [] ct256Tl1) := by
    rw [ct256_height1]; decide
  have hA  : AttestsLock ct256CryptoD false 2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 0#u64 (ct256Hash 10) := ⟨rfl, rfl, rfl⟩
  have hA' : AttestsLock ct256CryptoD true  2#u64 2#u64 ct256G (ct256Hash 10) [] ct256State0 0#u64 (ct256Hash 10) := ⟨rfl, rfl, rfl⟩
  exact ⟨hn, ct256_quorum2, by decide, by decide, ct256_certG_ok, ct256_sigOn_G false, ct256_sigOn_G true,
    hVerify', ct256_hClock, ct256_hLag, hLagLt, hBudget, hL', hClk, hClk',
    ct256_validate_deployed_lock1, ct256_validate_deployed_lock2, ct256_strip1, ct256_strip2,
    rfl, rfl, rfl, rfl, rfl, rfl, hA, hA',
    ct256_held1, ct256_held2, ct256_adm1, ct256_adm2, hHLe, hDeep,
    symbolic_rust_deployed_lock_loss_finality hn ct256_quorum2 ct256CryptoD false true ct256_certG_ok
      (ct256_sigOn_G false) (ct256_sigOn_G true) ct256Cfg hVerify'
      ct256_hClock ct256_hLag hLagLt hBudget hL' hClk hClk'
      ct256_validate_deployed_lock1 ct256_validate_deployed_lock2 ct256_strip1 ct256_strip2
      rfl rfl rfl rfl rfl rfl hA hA' ct256_held1 ct256_held2 ct256_adm1 ct256_adm2 hHLe hDeep⟩

end SymbolicCrossTimeWitness
end Rust
