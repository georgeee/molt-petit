import Spec.SymbolicCrypto256
import Rust.Select
import Rust.SymbolicDeployed
import Rust.SymbolicSelectTimed
import MoltPetit.TS.AttestsBridge

/-!
# Joint Non-Vacuity Witnesses for the 256-bit Symbolic Layer

Provides ONE concrete joint satisfiability witness `Rust.<name>_witness`
(no `sorry`, no `native_decide`) for EACH of the 12 `thm_symbolic_*` theorems in
`Spec/Statements.lean`, stating all premises on shared `n = 2`, 6-block (`length = 6`)
concrete data (`wit256Bs` non-empty of length 2, `wit256Suffix` of length 3,
`ℓ = 1`, `Δ = 1`, `now = 5`, `R = 5`, `h = 1 ≥ 1`) and concluding by applying
the corresponding `Rust.symbolic_*` theorem:

1. `thm_symbolic_rust_timed_certified_agreement_witness`
2. `thm_symbolic_rust_deployed_agreement_witness`
3. `thm_symbolic_rust_deployed_k_agreement_witness`
4. `thm_symbolic_rust_deployed_sched_agreement_witness`
5. `thm_symbolic_rust_deployed_sched_loss_agreement_witness`
6. `thm_symbolic_rust_deployed_lock_loss_agreement_witness`
7. `thm_symbolic_rust_deployed_no_early_signing_witness`
8. `thm_symbolic_rust_select_chain_timed_safety_finality_witness` (plus `symbolic_safety_run256_nonvacuous`)
9. `thm_symbolic_ts_deployed_state_agreement_witness`
10. `thm_symbolic_rust_deployed_lock_agreement_witness`
11. `thm_symbolic_rust_deployed_lock_timed_agreement_witness`
12. `thm_symbolic_rust_deployed_lock_lifetime_agreement_witness`
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

/-! ## Shared Concrete 256-bit Crypto & 6-Block Chain (`n = 2`, `wit256Events` empty for `r > 5`) -/

def wit256Hash0 : molt_petit.Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash1 : molt_petit.Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash2 : molt_petit.Hash := ⟨2#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash3 : molt_petit.Hash := ⟨3#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash4 : molt_petit.Hash := ⟨4#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash5 : molt_petit.Hash := ⟨5#u64, 0#u64, 0#u64, 0#u64⟩
def wit256Hash6 : molt_petit.Hash := ⟨6#u64, 0#u64, 0#u64, 0#u64⟩

def wit256G : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := wit256Hash0,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256B1 : molt_petit.Block :=
  { slot := 1#u64, height := 1#u64, prev := some wit256Hash0, id := wit256Hash1,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256B2 : molt_petit.Block :=
  { slot := 2#u64, height := 2#u64, prev := some wit256Hash1, id := wit256Hash2,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256B3 : molt_petit.Block :=
  { slot := 3#u64, height := 3#u64, prev := some wit256Hash2, id := wit256Hash3,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256B4 : molt_petit.Block :=
  { slot := 4#u64, height := 4#u64, prev := some wit256Hash3, id := wit256Hash4,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256B5 : molt_petit.Block :=
  { slot := 5#u64, height := 5#u64, prev := some wit256Hash4, id := wit256Hash5,
    contents_hash := wit256Hash0, key_index := 0#u64 }

def wit256G_M : MoltPetit.Model.Block := toModelBlock wit256G
def wit256B1_M : MoltPetit.Model.Block := toModelBlock wit256B1
def wit256B2_M : MoltPetit.Model.Block := toModelBlock wit256B2
def wit256B3_M : MoltPetit.Model.Block := toModelBlock wit256B3
def wit256B4_M : MoltPetit.Model.Block := toModelBlock wit256B4
def wit256B5_M : MoltPetit.Model.Block := toModelBlock wit256B5

def wit256GPre : SymTerm := genesisPreimage 0 wit256G_M

def wit256SigG_term : SymTerm :=
  .sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 0

def wit256B1Pre : SymTerm := blockPreimage wit256B1_M wit256SigG_term

def wit256Sig1_term : SymTerm :=
  .sig (symKeyOf 2 wit256B1_M).1 (symKeyOf 2 wit256B1_M).2 (.hash wit256B1Pre) 0

def wit256B2Pre : SymTerm := blockPreimage wit256B2_M wit256Sig1_term

def wit256Sig2_term : SymTerm :=
  .sig (symKeyOf 2 wit256B2_M).1 (symKeyOf 2 wit256B2_M).2 (.hash wit256B2Pre) 0

def wit256B3Pre : SymTerm := blockPreimage wit256B3_M wit256Sig2_term

def wit256Sig3_term : SymTerm :=
  .sig (symKeyOf 2 wit256B3_M).1 (symKeyOf 2 wit256B3_M).2 (.hash wit256B3Pre) 0

def wit256B4Pre : SymTerm := blockPreimage wit256B4_M wit256Sig3_term

def wit256Sig4_term : SymTerm :=
  .sig (symKeyOf 2 wit256B4_M).1 (symKeyOf 2 wit256B4_M).2 (.hash wit256B4Pre) 0

def wit256B5Pre : SymTerm := blockPreimage wit256B5_M wit256Sig4_term

def wit256Sig5_term : SymTerm :=
  .sig (symKeyOf 2 wit256B5_M).1 (symKeyOf 2 wit256B5_M).2 (.hash wit256B5Pre) 0

def wit256H256 (t : SymTerm) : molt_petit.Hash :=
  if t = wit256GPre then wit256Hash0
  else if t = wit256B1Pre then wit256Hash1
  else if t = wit256B2Pre then wit256Hash2
  else if t = wit256B3Pre then wit256Hash3
  else if t = wit256B4Pre then wit256Hash4
  else if t = wit256B5Pre then wit256Hash5
  else wit256Hash6

def wit256SigOfHash (s : molt_petit.Hash) : Option SymTerm :=
  if s.b = 0#u64 ∧ s.c = 0#u64 ∧ s.d = 0#u64 then
    if s.a = 0#u64 then Option.some wit256SigG_term
    else if s.a = 1#u64 then Option.some wit256Sig1_term
    else if s.a = 2#u64 then Option.some wit256Sig2_term
    else if s.a = 3#u64 then Option.some wit256Sig3_term
    else if s.a = 4#u64 then Option.some wit256Sig4_term
    else if s.a = 5#u64 then Option.some wit256Sig5_term
    else Option.none
  else Option.none

private lemma hashToNat_wit0 : hashToNat wit256Hash0 = 0 := by simp [hashToNat, wit256Hash0]
private lemma hashToNat_wit1 : hashToNat wit256Hash1 = 1 := by simp [hashToNat, wit256Hash1]
private lemma hashToNat_wit2 : hashToNat wit256Hash2 = 2 := by simp [hashToNat, wit256Hash2]
private lemma hashToNat_wit3 : hashToNat wit256Hash3 = 3 := by simp [hashToNat, wit256Hash3]
private lemma hashToNat_wit4 : hashToNat wit256Hash4 = 4 := by simp [hashToNat, wit256Hash4]
private lemma hashToNat_wit5 : hashToNat wit256Hash5 = 5 := by simp [hashToNat, wit256Hash5]

private lemma natToHash256_small {v : Nat} (hv : v < 2 ^ 64) :
    natToHash256 v = ⟨⟨v, hv⟩, 0#u64, 0#u64, 0#u64⟩ := by
  have hlt128 : v < 2 ^ 128 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 128))
  have hlt192 : v < 2 ^ 192 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 192))
  simp only [natToHash256, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv,
    Nat.div_eq_of_lt hlt128, Nat.div_eq_of_lt hlt192, Nat.zero_mod]
  rfl

private lemma lt64_small (v : Nat) (h : v ≤ 10) : v < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private lemma natToHash256_2 : natToHash256 2 = wit256Hash2 := by
  rw [natToHash256_small (lt64_small 2 (by decide))]; rfl
private lemma natToHash256_3 : natToHash256 3 = wit256Hash3 := by
  rw [natToHash256_small (lt64_small 3 (by decide))]; rfl
private lemma natToHash256_4 : natToHash256 4 = wit256Hash4 := by
  rw [natToHash256_small (lt64_small 4 (by decide))]; rfl
private lemma natToHash256_5 : natToHash256 5 = wit256Hash5 := by
  rw [natToHash256_small (lt64_small 5 (by decide))]; rfl

private lemma wit256G_M_eq :
    wit256G_M = { slot := 0, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256G_M, toModelBlock, wit256G, hashToNat_wit0]

private lemma wit256B1_M_eq :
    wit256B1_M = { slot := 1, height := 1, prev := some 0, id := 1, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B1_M, toModelBlock, wit256B1, hashToNat_wit0, hashToNat_wit1]

private lemma wit256B2_M_eq :
    wit256B2_M = { slot := 2, height := 2, prev := some 1, id := 2, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B2_M, toModelBlock, wit256B2, hashToNat_wit0, hashToNat_wit1, hashToNat_wit2]

private lemma wit256B3_M_eq :
    wit256B3_M = { slot := 3, height := 3, prev := some 2, id := 3, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B3_M, toModelBlock, wit256B3, hashToNat_wit0, hashToNat_wit2, hashToNat_wit3]

private lemma wit256B4_M_eq :
    wit256B4_M = { slot := 4, height := 4, prev := some 3, id := 4, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B4_M, toModelBlock, wit256B4, hashToNat_wit0, hashToNat_wit3, hashToNat_wit4]

private lemma wit256B5_M_eq :
    wit256B5_M = { slot := 5, height := 5, prev := some 4, id := 5, contentsHash := 0, keyIndex := 0 } := by
  simp [wit256B5_M, toModelBlock, wit256B5, hashToNat_wit0, hashToNat_wit4, hashToNat_wit5]

private lemma wit256G_M_eq_genesis0 : wit256G_M = genesisBlock 0 := by
  rw [wit256G_M_eq, genesisBlock]

private lemma wit256SigOfHash_0 : wit256SigOfHash wit256Hash0 = Option.some wit256SigG_term := by
  simp [wit256SigOfHash, wit256Hash0]
private lemma wit256SigOfHash_1 : wit256SigOfHash wit256Hash1 = Option.some wit256Sig1_term := by
  simp [wit256SigOfHash, wit256Hash1, show (1#u64 : U64) ≠ 0#u64 by decide]
private lemma wit256SigOfHash_2 : wit256SigOfHash wit256Hash2 = Option.some wit256Sig2_term := by
  simp [wit256SigOfHash, wit256Hash2, show (2#u64 : U64) ≠ 0#u64 by decide,
    show (2#u64 : U64) ≠ 1#u64 by decide]
private lemma wit256SigOfHash_3 : wit256SigOfHash wit256Hash3 = Option.some wit256Sig3_term := by
  simp [wit256SigOfHash, wit256Hash3, show (3#u64 : U64) ≠ 0#u64 by decide,
    show (3#u64 : U64) ≠ 1#u64 by decide, show (3#u64 : U64) ≠ 2#u64 by decide]
private lemma wit256SigOfHash_4 : wit256SigOfHash wit256Hash4 = Option.some wit256Sig4_term := by
  simp [wit256SigOfHash, wit256Hash4, show (4#u64 : U64) ≠ 0#u64 by decide,
    show (4#u64 : U64) ≠ 1#u64 by decide, show (4#u64 : U64) ≠ 2#u64 by decide,
    show (4#u64 : U64) ≠ 3#u64 by decide]
private lemma wit256SigOfHash_5 : wit256SigOfHash wit256Hash5 = Option.some wit256Sig5_term := by
  simp [wit256SigOfHash, wit256Hash5, show (5#u64 : U64) ≠ 0#u64 by decide,
    show (5#u64 : U64) ≠ 1#u64 by decide, show (5#u64 : U64) ≠ 2#u64 by decide,
    show (5#u64 : U64) ≠ 3#u64 by decide, show (5#u64 : U64) ≠ 4#u64 by decide]

def wit256Ev1 : SymEvent :=
  { key := symKeyOf 2 wit256B1_M, msg := .hash wit256B1Pre, rand := 0, honest := true }
def wit256Ev2 : SymEvent :=
  { key := symKeyOf 2 wit256B2_M, msg := .hash wit256B2Pre, rand := 0, honest := true }
def wit256Ev3 : SymEvent :=
  { key := symKeyOf 2 wit256B3_M, msg := .hash wit256B3Pre, rand := 0, honest := true }
def wit256Ev4 : SymEvent :=
  { key := symKeyOf 2 wit256B4_M, msg := .hash wit256B4Pre, rand := 0, honest := true }
def wit256Ev5 : SymEvent :=
  { key := symKeyOf 2 wit256B5_M, msg := .hash wit256B5Pre, rand := 0, honest := true }

def wit256Events : Nat → List SymEvent
  | 1 => [wit256Ev1]
  | 2 => [wit256Ev2]
  | 3 => [wit256Ev3]
  | 4 => [wit256Ev4]
  | 5 => [wit256Ev5]
  | _ => []

private lemma genesisPre_ne_blockPre {s : Nat} {G B : MoltPetit.Model.Block} {p : SymTerm} :
    genesisPreimage s G ≠ blockPreimage B p := by
  intro h
  simp only [genesisPreimage, blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  exact absurd h.1 (by decide)

private lemma blockPre_ne_of_slot {B₁ B₂ : MoltPetit.Model.Block} {p₁ p₂ : SymTerm}
    (h : B₁.slot ≠ B₂.slot) : blockPreimage B₁ p₁ ≠ blockPreimage B₂ p₂ := by
  intro hEq
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hEq
  exact h hEq.2.1

private lemma wit256G_B1_ne : wit256GPre ≠ wit256B1Pre := genesisPre_ne_blockPre
private lemma wit256G_B2_ne : wit256GPre ≠ wit256B2Pre := genesisPre_ne_blockPre
private lemma wit256G_B3_ne : wit256GPre ≠ wit256B3Pre := genesisPre_ne_blockPre
private lemma wit256G_B4_ne : wit256GPre ≠ wit256B4Pre := genesisPre_ne_blockPre
private lemma wit256G_B5_ne : wit256GPre ≠ wit256B5Pre := genesisPre_ne_blockPre
private lemma wit256B1_B2_ne : wit256B1Pre ≠ wit256B2Pre :=
  blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B2_M_eq]; decide)
private lemma wit256B1_B3_ne : wit256B1Pre ≠ wit256B3Pre :=
  blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B3_M_eq]; decide)
private lemma wit256B1_B4_ne : wit256B1Pre ≠ wit256B4Pre :=
  blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B4_M_eq]; decide)
private lemma wit256B1_B5_ne : wit256B1Pre ≠ wit256B5Pre :=
  blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B5_M_eq]; decide)
private lemma wit256B2_B3_ne : wit256B2Pre ≠ wit256B3Pre :=
  blockPre_ne_of_slot (by rw [wit256B2_M_eq, wit256B3_M_eq]; decide)
private lemma wit256B2_B4_ne : wit256B2Pre ≠ wit256B4Pre :=
  blockPre_ne_of_slot (by rw [wit256B2_M_eq, wit256B4_M_eq]; decide)
private lemma wit256B2_B5_ne : wit256B2Pre ≠ wit256B5Pre :=
  blockPre_ne_of_slot (by rw [wit256B2_M_eq, wit256B5_M_eq]; decide)
private lemma wit256B3_B4_ne : wit256B3Pre ≠ wit256B4Pre :=
  blockPre_ne_of_slot (by rw [wit256B3_M_eq, wit256B4_M_eq]; decide)
private lemma wit256B3_B5_ne : wit256B3Pre ≠ wit256B5Pre :=
  blockPre_ne_of_slot (by rw [wit256B3_M_eq, wit256B5_M_eq]; decide)
private lemma wit256B4_B5_ne : wit256B4Pre ≠ wit256B5Pre :=
  blockPre_ne_of_slot (by rw [wit256B4_M_eq, wit256B5_M_eq]; decide)

private lemma wit256H256_GPre : wit256H256 wit256GPre = wit256Hash0 := by
  simp [wit256H256]
private lemma wit256H256_B1Pre : wit256H256 wit256B1Pre = wit256Hash1 := by
  simp [wit256H256, wit256G_B1_ne.symm]
private lemma wit256H256_B2Pre : wit256H256 wit256B2Pre = wit256Hash2 := by
  simp [wit256H256, wit256G_B2_ne.symm, wit256B1_B2_ne.symm]
private lemma wit256H256_B3Pre : wit256H256 wit256B3Pre = wit256Hash3 := by
  simp [wit256H256, wit256G_B3_ne.symm, wit256B1_B3_ne.symm, wit256B2_B3_ne.symm]
private lemma wit256H256_B4Pre : wit256H256 wit256B4Pre = wit256Hash4 := by
  simp [wit256H256, wit256G_B4_ne.symm, wit256B1_B4_ne.symm, wit256B2_B4_ne.symm,
    wit256B3_B4_ne.symm]
private lemma wit256H256_B5Pre : wit256H256 wit256B5Pre = wit256Hash5 := by
  simp [wit256H256, wit256G_B5_ne.symm, wit256B1_B5_ne.symm, wit256B2_B5_ne.symm,
    wit256B3_B5_ne.symm, wit256B4_B5_ne.symm]

private lemma wit256Hash_a_ne {x y : molt_petit.Hash} (h : x.a ≠ y.a) : x ≠ y := by
  intro hEq; exact h (congrArg molt_petit.Hash.a hEq)

private def wit256PreList : List SymTerm :=
  [wit256GPre, wit256B1Pre, wit256B2Pre, wit256B3Pre, wit256B4Pre, wit256B5Pre]

private lemma wit256_occ_mem_iff {t : SymTerm} :
    t ∈ OccPreimages256 wit256Events 0 wit256G_M ∅ → t ∈ wit256PreList := by
  intro ht
  rcases ht with rfl | ⟨r, ev, hev, hMsg⟩ | hEmpty
  · simp [wit256PreList, wit256GPre]
  · match r with
    | 0 => simp [wit256Events] at hev
    | 1 => simp only [wit256Events, List.mem_singleton] at hev; subst hev; cases hMsg
           simp [wit256PreList, wit256B1Pre, wit256Ev1]
    | 2 => simp only [wit256Events, List.mem_singleton] at hev; subst hev; cases hMsg
           simp [wit256PreList, wit256B2Pre, wit256Ev2]
    | 3 => simp only [wit256Events, List.mem_singleton] at hev; subst hev; cases hMsg
           simp [wit256PreList, wit256B3Pre, wit256Ev3]
    | 4 => simp only [wit256Events, List.mem_singleton] at hev; subst hev; cases hMsg
           simp [wit256PreList, wit256B4Pre, wit256Ev4]
    | 5 => simp only [wit256Events, List.mem_singleton] at hev; subst hev; cases hMsg
           simp [wit256PreList, wit256B5Pre, wit256Ev5]
    | _ + 6 => simp [wit256Events] at hev
  · exact False.elim hEmpty

private lemma wit256_h256_inj_on_preList : Hash256InjOn wit256H256 {t | t ∈ wit256PreList} := by
  intro t₁ t₂ ht₁ ht₂ hEq
  simp only [Set.mem_setOf_eq, wit256PreList, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rfl
    | (rw [wit256H256_GPre, wit256H256_B1Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_GPre, wit256H256_B2Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_GPre, wit256H256_B3Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_GPre, wit256H256_B4Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_GPre, wit256H256_B5Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B1Pre, wit256H256_GPre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B1Pre, wit256H256_B2Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B1Pre, wit256H256_B3Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B1Pre, wit256H256_B4Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B1Pre, wit256H256_B5Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B2Pre, wit256H256_GPre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B2Pre, wit256H256_B1Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B2Pre, wit256H256_B3Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B2Pre, wit256H256_B4Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B2Pre, wit256H256_B5Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B3Pre, wit256H256_GPre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B3Pre, wit256H256_B1Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B3Pre, wit256H256_B2Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B3Pre, wit256H256_B4Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B3Pre, wit256H256_B5Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B4Pre, wit256H256_GPre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B4Pre, wit256H256_B1Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B4Pre, wit256H256_B2Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B4Pre, wit256H256_B3Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B4Pre, wit256H256_B5Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B5Pre, wit256H256_GPre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B5Pre, wit256H256_B1Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B5Pre, wit256H256_B2Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B5Pre, wit256H256_B3Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))
    | (rw [wit256H256_B5Pre, wit256H256_B4Pre] at hEq; exact absurd hEq (wit256Hash_a_ne (by decide)))

private lemma wit256_h256InjOn :
    Hash256InjOn wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅) :=
  fun _ _ ht₁ ht₂ hEq =>
    wit256_h256_inj_on_preList (wit256_occ_mem_iff ht₁) (wit256_occ_mem_iff ht₂) hEq

private lemma derivable_blockPreimage {pub : Set SymTerm} {B : MoltPetit.Model.Block}
    {pId : Nat} {pSig : SymTerm}
    (hp : Derivable pub pSig) (hPrev : B.prev = Option.some pId) :
    Derivable pub (.hash (blockPreimage B pSig)) := by
  unfold blockPreimage
  rw [hPrev]
  exact Derivable.hash (Derivable.pair (Derivable.nat 1)
    (Derivable.pair (Derivable.nat B.slot)
      (Derivable.pair (Derivable.nat B.height)
        (Derivable.pair (Derivable.some (Derivable.nat pId))
          (Derivable.pair hp (Derivable.pair (Derivable.nat B.contentsHash) (Derivable.nat B.keyIndex)))))))

private lemma wit256_validEv :
    ∀ (r : Nat) (k : Fin (wit256Events r).length),
      SymEventValid wit256Events (symKeyOf 2) 0 0 wit256G_M r k := by
  intro r k
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0; dsimp only [SymEventValid]
    exact derivable_blockPreimage (Derivable.pub (Or.inl (Or.inr rfl)))
      (by change wit256B1_M.prev = Option.some 0; rw [wit256B1_M_eq])
  | 2 =>
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0; dsimp only [SymEventValid]
    exact derivable_blockPreimage
      (Derivable.pub (Or.inr (Or.inl ⟨1, by decide, wit256Ev1, by simp [wit256Events], rfl⟩)))
      (by change wit256B2_M.prev = Option.some 1; rw [wit256B2_M_eq])
  | 3 =>
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0; dsimp only [SymEventValid]
    exact derivable_blockPreimage
      (Derivable.pub (Or.inr (Or.inl ⟨2, by decide, wit256Ev2, by simp [wit256Events], rfl⟩)))
      (by change wit256B3_M.prev = Option.some 2; rw [wit256B3_M_eq])
  | 4 =>
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0; dsimp only [SymEventValid]
    exact derivable_blockPreimage
      (Derivable.pub (Or.inr (Or.inl ⟨3, by decide, wit256Ev3, by simp [wit256Events], rfl⟩)))
      (by change wit256B4_M.prev = Option.some 3; rw [wit256B4_M_eq])
  | 5 =>
    have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0; dsimp only [SymEventValid]
    exact derivable_blockPreimage
      (Derivable.pub (Or.inr (Or.inl ⟨4, by decide, wit256Ev4, by simp [wit256Events], rfl⟩)))
      (by change wit256B5_M.prev = Option.some 4; rw [wit256B5_M_eq])
  | _ + 6 => exact Fin.elim0 k

private lemma wit256_h256Pre :
    Hash256PreimageKnowledge wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      wit256Events (symKeyOf 2) 0 0 wit256G_M := by
  intro r k v t hMsg
  match r with
  | 0 => exact Fin.elim0 k
  | 1 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; cases hMsg
  | 2 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; cases hMsg
  | 3 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; cases hMsg
  | 4 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; cases hMsg
  | 5 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; cases hMsg
  | _ + 6 => exact Fin.elim0 k

private def wit256Adm (B : MoltPetit.Model.Block) : Prop :=
  B = wit256B1_M ∨ B = wit256B2_M ∨ B = wit256B3_M ∨ B = wit256B4_M ∨ B = wit256B5_M

private lemma wit256_adm_formed :
    ∀ ⦃B : MoltPetit.Model.Block⦄, wit256Adm B →
      SymFormed256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
        (symKeyOf 2) 0 wit256G_M B := by
  have hG : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256G_M (.hash wit256GPre) :=
    SymFormedTerm256.genesis (Or.inl rfl) rfl
      (by change 0 = hashToNat (wit256H256 wit256GPre); rw [wit256H256_GPre, hashToNat_wit0])
  have h1 : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256B1_M (.hash wit256B1Pre) :=
    SymFormedTerm256.step hG
      (by change Option.some (hashToNat (wit256H256 wit256GPre)) = _; rw [wit256H256_GPre, hashToNat_wit0]; rfl)
      (Or.inr (Or.inl ⟨1, wit256Ev1, by simp [wit256Events], rfl⟩))
      rfl (by change 1 = hashToNat (wit256H256 wit256B1Pre); rw [wit256H256_B1Pre, hashToNat_wit1])
  have h2 : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256B2_M (.hash wit256B2Pre) :=
    SymFormedTerm256.step h1
      (by change Option.some (hashToNat (wit256H256 wit256B1Pre)) = _; rw [wit256H256_B1Pre, hashToNat_wit1]; rfl)
      (Or.inr (Or.inl ⟨2, wit256Ev2, by simp [wit256Events], rfl⟩))
      rfl (by change 2 = hashToNat (wit256H256 wit256B2Pre); rw [wit256H256_B2Pre, hashToNat_wit2])
  have h3 : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256B3_M (.hash wit256B3Pre) :=
    SymFormedTerm256.step h2
      (by change Option.some (hashToNat (wit256H256 wit256B2Pre)) = _; rw [wit256H256_B2Pre, hashToNat_wit2]; rfl)
      (Or.inr (Or.inl ⟨3, wit256Ev3, by simp [wit256Events], rfl⟩))
      rfl (by change 3 = hashToNat (wit256H256 wit256B3Pre); rw [wit256H256_B3Pre, hashToNat_wit3])
  have h4 : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256B4_M (.hash wit256B4Pre) :=
    SymFormedTerm256.step h3
      (by change Option.some (hashToNat (wit256H256 wit256B3Pre)) = _; rw [wit256H256_B3Pre, hashToNat_wit3]; rfl)
      (Or.inr (Or.inl ⟨4, wit256Ev4, by simp [wit256Events], rfl⟩))
      rfl (by change 4 = hashToNat (wit256H256 wit256B4Pre); rw [wit256H256_B4Pre, hashToNat_wit4])
  have h5 : SymFormedTerm256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) 0 wit256G_M wit256B5_M (.hash wit256B5Pre) :=
    SymFormedTerm256.step h4
      (by change Option.some (hashToNat (wit256H256 wit256B4Pre)) = _; rw [wit256H256_B4Pre, hashToNat_wit4]; rfl)
      (Or.inr (Or.inl ⟨5, wit256Ev5, by simp [wit256Events], rfl⟩))
      rfl (by change 5 = hashToNat (wit256H256 wit256B5Pre); rw [wit256H256_B5Pre, hashToNat_wit5])
  intro B hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩
  · exact ⟨_, h5⟩

private lemma wit256Events_get {r : Nat} (k : Fin (wit256Events r).length) :
    (r = 1 ∧ (wit256Events r)[k] = wit256Ev1) ∨
    (r = 2 ∧ (wit256Events r)[k] = wit256Ev2) ∨
    (r = 3 ∧ (wit256Events r)[k] = wit256Ev3) ∨
    (r = 4 ∧ (wit256Events r)[k] = wit256Ev4) ∨
    (r = 5 ∧ (wit256Events r)[k] = wit256Ev5) := by
  match r with
  | 0 => exact Fin.elim0 k
  | 1 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; exact Or.inl ⟨rfl, rfl⟩
  | 2 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 3 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | 4 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | 5 => have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk0; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | _ + 6 => exact Fin.elim0 k

private lemma wit256_ev_eq_block (ev : SymEvent) (hEv : ev = wit256Ev1 ∨ ev = wit256Ev2 ∨
    ev = wit256Ev3 ∨ ev = wit256Ev4 ∨ ev = wit256Ev5)
    {B : MoltPetit.Model.Block} (hAdm : wit256Adm B)
    (hS : EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) ev B) :
    (ev = wit256Ev1 → B = wit256B1_M) ∧
    (ev = wit256Ev2 → B = wit256B2_M) ∧
    (ev = wit256Ev3 → B = wit256B3_M) ∧
    (ev = wit256Ev4 → B = wit256B4_M) ∧
    (ev = wit256Ev5 → B = wit256B5_M) := by
  obtain ⟨_, _, _, _, hDig⟩ := hS
  rcases hEv with rfl | rfl | rfl | rfl | rfl
  · simp only [wit256Ev1, msgDigest256, wit256H256_B1Pre, hashToNat_wit1, Option.some.injEq] at hDig
    refine ⟨fun _ => ?_, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    rcases hAdm with rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals simp [wit256B2_M_eq, wit256B3_M_eq, wit256B4_M_eq, wit256B5_M_eq] at hDig
  · simp only [wit256Ev2, msgDigest256, wit256H256_B2Pre, hashToNat_wit2, Option.some.injEq] at hDig
    refine ⟨fun h => (by cases h), fun _ => ?_, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    rcases hAdm with rfl | rfl | rfl | rfl | rfl
    · simp [wit256B1_M_eq] at hDig
    · rfl
    all_goals simp [wit256B3_M_eq, wit256B4_M_eq, wit256B5_M_eq] at hDig
  · simp only [wit256Ev3, msgDigest256, wit256H256_B3Pre, hashToNat_wit3, Option.some.injEq] at hDig
    refine ⟨fun h => (by cases h), fun h => (by cases h), fun _ => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    rcases hAdm with rfl | rfl | rfl | rfl | rfl
    · simp [wit256B1_M_eq] at hDig
    · simp [wit256B2_M_eq] at hDig
    · rfl
    all_goals simp [wit256B4_M_eq, wit256B5_M_eq] at hDig
  · simp only [wit256Ev4, msgDigest256, wit256H256_B4Pre, hashToNat_wit4, Option.some.injEq] at hDig
    refine ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ => ?_, fun h => (by cases h)⟩
    rcases hAdm with rfl | rfl | rfl | rfl | rfl
    · simp [wit256B1_M_eq] at hDig
    · simp [wit256B2_M_eq] at hDig
    · simp [wit256B3_M_eq] at hDig
    · rfl
    · simp [wit256B5_M_eq] at hDig
  · simp only [wit256Ev5, msgDigest256, wit256H256_B5Pre, hashToNat_wit5, Option.some.injEq] at hDig
    refine ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ => ?_⟩
    rcases hAdm with rfl | rfl | rfl | rfl | rfl
    · simp [wit256B1_M_eq] at hDig
    · simp [wit256B2_M_eq] at hDig
    · simp [wit256B3_M_eq] at hDig
    · simp [wit256B4_M_eq] at hDig
    · rfl

private lemma witDeploy_hCustody :
    ∀ (r : Nat) (k : Fin (wit256Events r).length) (B : MoltPetit.Model.Block),
      let ev := (wit256Events r)[k]
      EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
        (symKeyOf 2) ev B →
      wit256Adm B →
      (ev.honest = true ∧ ¬ False) ∨ (ev.honest = false ∧ False) := by
  intro r k B _ _ _
  rcases wit256Events_get k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩
  · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩
  · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩
  · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩
  · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩

private lemma wit256_block_of_get {r : Nat} {k : Fin (wit256Events r).length}
    {B : MoltPetit.Model.Block}
    (hA : wit256Adm B)
    (hS : EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
      (symKeyOf 2) (wit256Events r)[k] B) :
    (r = 1 ∧ B = wit256B1_M) ∨ (r = 2 ∧ B = wit256B2_M) ∨ (r = 3 ∧ B = wit256B3_M) ∨
    (r = 4 ∧ B = wit256B4_M) ∨ (r = 5 ∧ B = wit256B5_M) := by
  rcases wit256Events_get k with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, (wit256_ev_eq_block _ (by rw [h]; tauto) hA hS).1 h⟩
  · exact Or.inr (Or.inl ⟨rfl, (wit256_ev_eq_block _ (by rw [h]; tauto) hA hS).2.1 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (wit256_ev_eq_block _ (by rw [h]; tauto) hA hS).2.2.1 h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (wit256_ev_eq_block _ (by rw [h]; tauto) hA hS).2.2.2.1 h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (wit256_ev_eq_block _ (by rw [h]; tauto) hA hS).2.2.2.2 h⟩)))

private lemma witDeploy_hHonOnce :
    ∀ (r r' : Nat) (k : Fin (wit256Events r).length) (k' : Fin (wit256Events r').length)
      (B B' : MoltPetit.Model.Block),
      let e₁ := (wit256Events r)[k]
      let e₂ := (wit256Events r')[k']
      EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
        (symKeyOf 2) e₁ B →
      EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
        (symKeyOf 2) e₂ B' →
      wit256Adm B → wit256Adm B' →
      e₁.honest = true → e₂.honest = true →
      B.slot = B'.slot →
      B = B' := by
  intro r r' k k' B B'
  dsimp only
  intro hS1 hS2 hA1 hA2 _ _ hSlot
  rcases wit256_block_of_get hA1 hS1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases wit256_block_of_get hA2 hS2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    first | rfl | (simp [wit256B1_M_eq, wit256B2_M_eq, wit256B3_M_eq, wit256B4_M_eq, wit256B5_M_eq] at hSlot)

private lemma wit256_hClock :
    HonestClockOn wit256Adm 0 (fun _ _ => False)
      (traceLog256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅) (symKeyOf 2) wit256Events) := by
  intro r B hr hAdm _
  simp only [traceLog256, List.mem_toFinset, List.mem_filterMap] at hr
  obtain ⟨ev, hev, hEvB⟩ := hr
  dsimp only [eventBlock256?] at hEvB
  split_ifs at hEvB with hEx
  · obtain ⟨rfl⟩ := Option.some.inj hEvB
    have hSigns := Classical.choose_spec hEx
    match r with
    | 0 => cases hev
    | 1 => simp only [wit256Events, List.mem_singleton] at hev
           rw [(wit256_ev_eq_block ev (by rw [hev]; tauto) hAdm hSigns).1 hev, wit256B1_M_eq]
    | 2 => simp only [wit256Events, List.mem_singleton] at hev
           rw [(wit256_ev_eq_block ev (by rw [hev]; tauto) hAdm hSigns).2.1 hev, wit256B2_M_eq]
    | 3 => simp only [wit256Events, List.mem_singleton] at hev
           rw [(wit256_ev_eq_block ev (by rw [hev]; tauto) hAdm hSigns).2.2.1 hev, wit256B3_M_eq]
    | 4 => simp only [wit256Events, List.mem_singleton] at hev
           rw [(wit256_ev_eq_block ev (by rw [hev]; tauto) hAdm hSigns).2.2.2.1 hev, wit256B4_M_eq]
    | 5 => simp only [wit256Events, List.mem_singleton] at hev
           rw [(wit256_ev_eq_block ev (by rw [hev]; tauto) hAdm hSigns).2.2.2.2 hev, wit256B5_M_eq]
    | _ + 6 => cases hev

/-! ## Shared `CryptoD`, `RustDeploySym256`, `wit256Bs`, and `wit256Suffix` -/

def wit256BlockIdFn (_ : Unit) (slot height : U64) (prev ps : Option molt_petit.Hash)
    (ch : molt_petit.Hash) (ki : U64) : Result molt_petit.Hash :=
  ok (match ps with
    | some psH =>
      match wit256SigOfHash psH with
      | some pSig =>
        wit256H256 (blockPreimage
          { slot := slot.val, height := height.val, prev := prev.map hashToNat,
            id := 0, contentsHash := hashToNat ch, keyIndex := ki.val } pSig)
      | none => wit256Hash6
    | none => wit256Hash6)

private def wit256HashEq (x y : molt_petit.Hash) : Bool :=
  decide (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d)

private lemma wit256HashEq_true {x y : molt_petit.Hash} :
    wit256HashEq x y = true ↔ x = y := by
  cases x; cases y
  simp [wit256HashEq, molt_petit.Hash.mk.injEq]

private def wit256OptHashEq : Option molt_petit.Hash → Option molt_petit.Hash → Bool
  | none, none => true
  | some x, some y => wit256HashEq x y
  | _, _ => false

private lemma wit256OptHashEq_true {x y : Option molt_petit.Hash} :
    wit256OptHashEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [wit256OptHashEq, wit256HashEq_true]

private def wit256BlockEq (x y : molt_petit.Block) : Bool :=
  decide (x.slot = y.slot ∧ x.height = y.height) &&
  wit256OptHashEq x.prev y.prev &&
  wit256HashEq x.id y.id &&
  wit256HashEq x.contents_hash y.contents_hash &&
  decide (x.key_index = y.key_index)

private lemma wit256BlockEq_true {x y : molt_petit.Block} :
    wit256BlockEq x y = true ↔ x = y := by
  cases x; cases y
  simp [wit256BlockEq, Bool.and_eq_true, wit256OptHashEq_true, wit256HashEq_true,
    molt_petit.Block.mk.injEq, and_assoc]

def wit256CertState2 : CertStateG U64 :=
  stepState wit256B2 (.TCons 1#u64 2#u64 .TNil)

def wit256CertClaim2 : molt_petit.CertClaim :=
  molt_petit.CertClaim.mk 2#u64 2#u64 wit256Hash2 (.Cons wit256B2 .Nil)

def witDeployCryptoD : molt_petit.CryptoD Unit where
  CryptoInst :=
    { verify := fun _ _ b s =>
        ok ((wit256HashEq b.id wit256Hash0 && wit256HashEq s wit256Hash0) ||
            (wit256HashEq b.id wit256Hash1 && wit256HashEq s wit256Hash1) ||
            (wit256HashEq b.id wit256Hash2 && wit256HashEq s wit256Hash2) ||
            (wit256HashEq b.id wit256Hash3 && wit256HashEq s wit256Hash3) ||
            (wit256HashEq b.id wit256Hash4 && wit256HashEq s wit256Hash4) ||
            (wit256HashEq b.id wit256Hash5 && wit256HashEq s wit256Hash5))
      key_for := fun _ _ _ => ok wit256Hash0
      sign := fun _ _ _ => ok wit256Hash1
      cert_verify := fun _ _ => ok true
      cert_claim := fun _ _ => ok wit256CertClaim2 }
  block_id := wit256BlockIdFn
  cert_tip_sig := fun _ _ => ok wit256Hash2
  cert_state := fun _ _ => ok wit256CertState2
  cert_floors_state := fun _ _ => ok (initFloors 2 0#u64)
  cert_gen := fun _ _ => ok 0#u64

private lemma blockPreimage_with_id0 (b : molt_petit.Block) (pSig : SymTerm) :
    blockPreimage
      (MoltPetit.Model.Block.mk b.slot.val b.height.val (Option.map hashToNat b.prev) 0
        (hashToNat b.contents_hash) b.key_index.val) pSig =
    blockPreimage (toModelBlock b) pSig := by
  simp only [blockPreimage, toModelBlock]

private lemma witDeploy_hBlockId256 :
    RustBlockId256 witDeployCryptoD () wit256H256 wit256SigOfHash := by
  intro b ps bid pSig hDec hOk
  dsimp only [witDeployCryptoD, wit256BlockIdFn] at hOk
  rw [hDec] at hOk
  dsimp only at hOk
  rw [blockPreimage_with_id0] at hOk
  exact (ok.inj hOk).symm

private lemma blockPre_slot_ki_eq {B₁ B₂ : MoltPetit.Model.Block} {p₁ p₂ : SymTerm}
    (h : blockPreimage B₁ p₁ = blockPreimage B₂ p₂) :
    B₁.slot = B₂.slot ∧ B₁.keyIndex = B₂.keyIndex := by
  unfold blockPreimage at h
  simp only [SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  exact ⟨h.2.1, h.2.2.2.2.2.2⟩

private lemma witDeploy_hVerify256 :
    RustVerify256 witDeployCryptoD.CryptoInst () 2#u64 wit256H256 wit256SigOfHash := by
  intro b s pSig hbId hSig
  rcases hSig with ⟨_, _, _, _, hVer⟩
  dsimp only [witDeployCryptoD] at hVer
  have hB := ok.inj hVer
  simp only [Bool.or_eq_true, Bool.and_eq_true, wit256HashEq_true] at hB
  rcases hB with (((((⟨hId, rfl⟩ | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) <;>
    rw [hId] at hbId <;>
    dsimp only [wit256H256] at hbId <;>
    split_ifs at hbId with h0 h1 h2 h3 h4 h5
  · exact absurd h0.symm genesisPre_ne_blockPre
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0.symm genesisPre_ne_blockPre
  · obtain ⟨hSl, hKi⟩ := blockPre_slot_ki_eq h1
    refine ⟨.hash wit256B1Pre, 0,
      by rw [hId, hashToNat_wit1]; change Option.some (hashToNat (wit256H256 wit256B1Pre)) = _; rw [wit256H256_B1Pre, hashToNat_wit1],
      by rw [wit256SigOfHash_1, wit256Sig1_term]; simp only [symKeyOf, hSl, hKi, wit256B1_M_eq]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0.symm genesisPre_ne_blockPre
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPre_slot_ki_eq h2
    refine ⟨.hash wit256B2Pre, 0,
      by rw [hId, hashToNat_wit2]; change Option.some (hashToNat (wit256H256 wit256B2Pre)) = _; rw [wit256H256_B2Pre, hashToNat_wit2],
      by rw [wit256SigOfHash_2, wit256Sig2_term]; simp only [symKeyOf, hSl, hKi, wit256B2_M_eq]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0.symm genesisPre_ne_blockPre
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPre_slot_ki_eq h3
    refine ⟨.hash wit256B3Pre, 0,
      by rw [hId, hashToNat_wit3]; change Option.some (hashToNat (wit256H256 wit256B3Pre)) = _; rw [wit256H256_B3Pre, hashToNat_wit3],
      by rw [wit256SigOfHash_3, wit256Sig3_term]; simp only [symKeyOf, hSl, hKi, wit256B3_M_eq]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0.symm genesisPre_ne_blockPre
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPre_slot_ki_eq h4
    refine ⟨.hash wit256B4Pre, 0,
      by rw [hId, hashToNat_wit4]; change Option.some (hashToNat (wit256H256 wit256B4Pre)) = _; rw [wit256H256_B4Pre, hashToNat_wit4],
      by rw [wit256SigOfHash_4, wit256Sig4_term]; simp only [symKeyOf, hSl, hKi, wit256B4_M_eq]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0.symm genesisPre_ne_blockPre
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPre_slot_ki_eq h5
    refine ⟨.hash wit256B5Pre, 0,
      by rw [hId, hashToNat_wit5]; change Option.some (hashToNat (wit256H256 wit256B5Pre)) = _; rw [wit256H256_B5Pre, hashToNat_wit5],
      by rw [wit256SigOfHash_5, wit256Sig5_term]; simp only [symKeyOf, hSl, hKi, wit256B5_M_eq]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)

/-- Id-only `witDeployCryptoD.CryptoInst.verify` accepts `{ wit256B1 with height := 99#u64 }`
with `wit256Hash1`, whereas `witDeployCryptoD.block_id` returns `wit256Hash6 ≠ wit256Hash1`. -/
lemma witDeploy_verify_id_only_mutated :
    let bMut : molt_petit.Block := { wit256B1 with height := 99#u64 }
    witDeployCryptoD.CryptoInst.verify () wit256Hash0 bMut wit256Hash1 = ok true ∧
    witDeployCryptoD.block_id () bMut.slot bMut.height bMut.prev (some wit256Hash0)
      bMut.contents_hash bMut.key_index = ok wit256Hash6 := by
  refine ⟨?_, ?_⟩
  · simp only [witDeployCryptoD]
    have h1 : wit256HashEq wit256B1.id wit256Hash1 = true := wit256HashEq_true.mpr rfl
    have h2 : wit256HashEq wit256Hash1 wit256Hash1 = true := wit256HashEq_true.mpr rfl
    simp [h1, h2]
  · dsimp only [witDeployCryptoD, wit256BlockIdFn]
    rw [wit256SigOfHash_0]
    dsimp only [wit256H256]
    have hNeHt : ∀ {B : MoltPetit.Model.Block} {p : SymTerm}, B.height ≠ 99 →
        blockPreimage
            { slot := (wit256B1.slot : Nat), height := (99#u64 : U64).val,
              prev := Option.map hashToNat wit256B1.prev, id := 0,
              contentsHash := hashToNat wit256B1.contents_hash, keyIndex := (wit256B1.key_index : Nat) }
            wit256SigG_term ≠
          blockPreimage B p := by
      intro B p hNe h
      unfold blockPreimage at h
      simp only [SymTerm.pair.injEq, SymTerm.nat.injEq] at h
      exact hNe (h.2.2.1.symm.trans (by decide))
    dsimp only [wit256GPre, wit256B1Pre, wit256B2Pre, wit256B3Pre, wit256B4Pre, wit256B5Pre]
    rw [if_neg (fun h => genesisPre_ne_blockPre h.symm),
      if_neg (hNeHt (B := wit256B1_M) (by decide)),
      if_neg (hNeHt (B := wit256B2_M) (by decide)),
      if_neg (hNeHt (B := wit256B3_M) (by decide)),
      if_neg (hNeHt (B := wit256B4_M) (by decide)),
      if_neg (hNeHt (B := wit256B5_M) (by decide))]

/-- Two signatures on the same 256-bit block with distinct randomness `0 ≠ 1` yield
distinct parent signature terms, distinct `blockPreimage` inputs, and distinct `wit256H256` ids. -/
lemma randomized_sigs256_distinct_child_ids :
    let sig0 := SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 0
    let sig1 := SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 1
    sig0 ≠ sig1 ∧
    blockPreimage wit256B1_M sig0 ≠ blockPreimage wit256B1_M sig1 ∧
    wit256H256 (blockPreimage wit256B1_M sig0) ≠ wit256H256 (blockPreimage wit256B1_M sig1) := by
  have hS : SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 0 ≠
      SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 1 := by
    intro h; cases h
  refine ⟨hS, fun h => hS (by unfold blockPreimage at h; cases h), ?_⟩
  have hPre0 : blockPreimage wit256B1_M
      (SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 0) =
      wit256B1Pre := rfl
  have hPre1Ne : ∀ preR ∈ [wit256GPre, wit256B1Pre, wit256B2Pre, wit256B3Pre, wit256B4Pre, wit256B5Pre],
      blockPreimage wit256B1_M
        (SymTerm.sig (symKeyOf 2 wit256G_M).1 (symKeyOf 2 wit256G_M).2 (.hash wit256GPre) 1) ≠ preR := by
    intro preR hMem h
    rcases List.mem_cons.mp hMem with rfl | hMem
    · exact genesisPre_ne_blockPre h.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · exact absurd (by unfold wit256B1Pre blockPreimage wit256SigG_term at h; cases h) id
      · exact blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B2_M_eq]; decide) h
      · exact blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B3_M_eq]; decide) h
      · exact blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B4_M_eq]; decide) h
      · exact blockPre_ne_of_slot (by rw [wit256B1_M_eq, wit256B5_M_eq]; decide) h
  rw [hPre0, wit256H256_B1Pre]
  dsimp only [wit256H256]
  rw [if_neg (hPre1Ne _ (by simp)), if_neg (hPre1Ne _ (by simp)),
    if_neg (hPre1Ne _ (by simp)), if_neg (hPre1Ne _ (by simp)),
    if_neg (hPre1Ne _ (by simp)), if_neg (hPre1Ne _ (by simp))]
  exact wit256Hash_a_ne (by decide)

/-- Under 256-bit `SymEventValid` and `Hash256PreimageKnowledge`, a dishonest party may sign
arbitrary raw bytes `.nat 42` or a privately computed hash `.hash (.nat 77)`. -/
lemma thief256_raw_bytes_and_private_hash_valid :
    let evRaw : SymEvent := { key := (0, 0), msg := .nat 42, rand := 0, honest := false }
    let evPriv : SymEvent := { key := (0, 0), msg := .hash (.nat 77), rand := 1, honest := false }
    let events : Nat → List SymEvent := fun r => if r = 1 then [evRaw, evPriv] else []
    (∀ k : Fin (events 1).length, SymEventValid events (symKeyOf 2) 0 0 wit256G_M 1 k) ∧
    Hash256PreimageKnowledge wit256H256 {wit256GPre} events (symKeyOf 2) 0 0 wit256G_M := by
  intro evRaw evPriv events
  refine ⟨fun k => ?_, fun r k v t hMsg ht hv => ?_⟩
  · rcases k with ⟨k, hk⟩
    simp only [events, ↓reduceIte, List.length_cons, List.length_nil] at hk
    match k with
    | 0 => exact Derivable.nat 42
    | 1 => exact Derivable.hash (Derivable.nat 77)
    | _ + 2 => omega
  · obtain rfl : t = wit256GPre := ht
    have hv0 : v = 0 := by rw [hv, wit256H256_GPre, hashToNat_wit0]
    subst hv0
    by_cases hr1 : r = 1
    · subst hr1
      rcases k with ⟨k, hk⟩
      simp only [events, ↓reduceIte, List.length_cons, List.length_nil] at hk
      match k with
      | 0 => simp [events, evRaw] at hMsg
      | 1 => simp [events, evPriv] at hMsg
      | _ + 2 => omega
    · exfalso; exact absurd k.isLt (by simp [events, hr1])

def witDeploySym256 : RustDeploySym256 witDeployCryptoD () 2#u64 wit256G where
  gidSeed := 0
  gRand := 0
  h256 := wit256H256
  sigOfHash := wit256SigOfHash
  extra := ∅
  events := wit256Events
  Adm := wit256Adm
  exposed := fun _ _ => False
  hG256 := ⟨rfl, wit256H256_GPre.symm⟩
  hVerify256 := witDeploy_hVerify256
  hAdmFormed := wit256_adm_formed
  hValidEv := wit256_validEv
  hCustody := witDeploy_hCustody
  hHonOnce := witDeploy_hHonOnce
  h256InjOn := wit256_h256InjOn
  h256PreKnow := wit256_h256Pre

def wit256Bs : List (molt_petit.Block × molt_petit.Hash) :=
  [(wit256B1, wit256Hash1), (wit256B2, wit256Hash2)]

def wit256Suffix : molt_petit.SignedChain :=
  .SCons wit256B3 wit256Hash3 (.SCons wit256B4 wit256Hash4 (.SCons wit256B5 wit256Hash5 .SNil))

def wit256Tl : molt_petit.Chain :=
  .Cons wit256B3 (.Cons wit256B4 (.Cons wit256B5 .Nil))

private lemma wit_strip_sigs :
    molt_petit.strip_sigs wit256Suffix = ok wit256Tl := by
  rw [wit256Suffix, molt_petit.strip_sigs, molt_petit.strip_sigs,
    molt_petit.strip_sigs, molt_petit.strip_sigs]
  rfl

private lemma wit_verify_bool (b : molt_petit.Block) (s : molt_petit.Hash)
    (h : (b = wit256G ∧ s = wit256Hash0) ∨ (b = wit256B1 ∧ s = wit256Hash1) ∨
         (b = wit256B2 ∧ s = wit256Hash2) ∨ (b = wit256B3 ∧ s = wit256Hash3) ∨
         (b = wit256B4 ∧ s = wit256Hash4) ∨ (b = wit256B5 ∧ s = wit256Hash5)) :
    ((wit256HashEq b.id wit256Hash0 && wit256HashEq s wit256Hash0) ||
     (wit256HashEq b.id wit256Hash1 && wit256HashEq s wit256Hash1) ||
     (wit256HashEq b.id wit256Hash2 && wit256HashEq s wit256Hash2) ||
     (wit256HashEq b.id wit256Hash3 && wit256HashEq s wit256Hash3) ||
     (wit256HashEq b.id wit256Hash4 && wit256HashEq s wit256Hash4) ||
     (wit256HashEq b.id wit256Hash5 && wit256HashEq s wit256Hash5)) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, wit256HashEq_true]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; left; left; left; left; exact ⟨rfl, rfl⟩
  · left; left; left; left; right; exact ⟨rfl, rfl⟩
  · left; left; left; right; exact ⟨rfl, rfl⟩
  · left; left; right; exact ⟨rfl, rfl⟩
  · left; right; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

private lemma wit_verify_ok (b : molt_petit.Block) (s : molt_petit.Hash)
    (h : (b = wit256G ∧ s = wit256Hash0) ∨ (b = wit256B1 ∧ s = wit256Hash1) ∨
         (b = wit256B2 ∧ s = wit256Hash2) ∨ (b = wit256B3 ∧ s = wit256Hash3) ∨
         (b = wit256B4 ∧ s = wit256Hash4) ∨ (b = wit256B5 ∧ s = wit256Hash5)) :
    witDeployCryptoD.CryptoInst.verify () wit256Hash0 b s = ok true :=
  congrArg ok (wit_verify_bool b s h)

private lemma wit_sigOn_G : SigOn witDeployCryptoD.CryptoInst () 2#u64 wit256G wit256Hash0 := by
  obtain ⟨rem, hrem, hrv⟩ := u64_rem_tot (x := 0#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256G, hrem], rfl,
    wit_verify_ok wit256G wit256Hash0 (Or.inl ⟨rfl, rfl⟩)⟩

private lemma wit_sigOn_B1 : SigOn witDeployCryptoD.CryptoInst () 2#u64 wit256B1 wit256Hash1 := by
  obtain ⟨rem, hrem, hrv⟩ := u64_rem_tot (x := 1#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256B1, hrem], rfl,
    wit_verify_ok wit256B1 wit256Hash1 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private lemma wit_sigOn_B2 : SigOn witDeployCryptoD.CryptoInst () 2#u64 wit256B2 wit256Hash2 := by
  obtain ⟨rem, hrem, hrv⟩ := u64_rem_tot (x := 2#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256B2, hrem], rfl,
    wit_verify_ok wit256B2 wit256Hash2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

private lemma wit_sigs_ok :
    molt_petit.sigs_ok witDeployCryptoD.CryptoInst 2#u64 () wit256Suffix = ok true := by
  obtain ⟨r3, hr3, _⟩ := u64_rem_tot (x := 3#u64) (y := 2#u64) (by decide)
  obtain ⟨r4, hr4, _⟩ := u64_rem_tot (x := 4#u64) (y := 2#u64) (by decide)
  obtain ⟨r5, hr5, _⟩ := u64_rem_tot (x := 5#u64) (y := 2#u64) (by decide)
  have hv3 := wit_verify_ok wit256B3 wit256Hash3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hv4 := wit_verify_ok wit256B4 wit256Hash4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hv5 := wit_verify_ok wit256B5 wit256Hash5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hkf3 : witDeployCryptoD.CryptoInst.key_for () r3 0#u64 = ok wit256Hash0 := rfl
  have hkf4 : witDeployCryptoD.CryptoInst.key_for () r4 0#u64 = ok wit256Hash0 := rfl
  have hkf5 : witDeployCryptoD.CryptoInst.key_for () r5 0#u64 = ok wit256Hash0 := rfl
  have hbs3 : wit256B3.slot = 3#u64 := rfl
  have hbk3 : wit256B3.key_index = 0#u64 := rfl
  have hbs4 : wit256B4.slot = 4#u64 := rfl
  have hbk4 : wit256B4.key_index = 0#u64 := rfl
  have hbs5 : wit256B5.slot = 5#u64 := rfl
  have hbk5 : wit256B5.key_index = 0#u64 := rfl
  rw [wit256Suffix, molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs3, hbk3, hr3, hkf3, bind_tc_ok]
  rw [hv3]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs4, hbk4, hr4, hkf4, bind_tc_ok]
  rw [hv4]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs5, hbk5, hr5, hkf5, bind_tc_ok]
  rw [hv5]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]

private lemma wit_block_id_step (b : molt_petit.Block) (ps : molt_petit.Hash)
    (pSig : SymTerm) (pre : SymTerm) (hOut : molt_petit.Hash)
    (hDec : wit256SigOfHash ps = Option.some pSig)
    (hPre : blockPreimage (toModelBlock b) pSig = pre)
    (hHash : wit256H256 pre = hOut) :
    wit256BlockIdFn () b.slot b.height b.prev (some ps) b.contents_hash b.key_index = ok hOut := by
  dsimp only [wit256BlockIdFn]
  rw [hDec]
  dsimp only
  rw [blockPreimage_with_id0, hPre, hHash]

private lemma wit_ids_ok :
    molt_petit.ids_ok witDeployCryptoD () (some wit256Hash2) wit256Suffix = ok true := by
  have h3 : wit256BlockIdFn () wit256B3.slot wit256B3.height wit256B3.prev (some wit256Hash2)
      wit256B3.contents_hash wit256B3.key_index = ok wit256Hash3 :=
    wit_block_id_step wit256B3 wit256Hash2 wit256Sig2_term wit256B3Pre wit256Hash3
      wit256SigOfHash_2 rfl wit256H256_B3Pre
  have h4 : wit256BlockIdFn () wit256B4.slot wit256B4.height wit256B4.prev (some wit256Hash3)
      wit256B4.contents_hash wit256B4.key_index = ok wit256Hash4 :=
    wit_block_id_step wit256B4 wit256Hash3 wit256Sig3_term wit256B4Pre wit256Hash4
      wit256SigOfHash_3 rfl wit256H256_B4Pre
  have h5 : wit256BlockIdFn () wit256B5.slot wit256B5.height wit256B5.prev (some wit256Hash4)
      wit256B5.contents_hash wit256B5.key_index = ok wit256Hash5 :=
    wit_block_id_step wit256B5 wit256Hash4 wit256Sig4_term wit256B5Pre wit256Hash5
      wit256SigOfHash_4 rfl wit256H256_B5Pre
  rw [wit256Suffix, molt_petit.ids_ok]
  dsimp only [witDeployCryptoD]
  rw [h3]; simp only [bind_tc_ok, hash_eq_iff, wit256B3, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]
  dsimp only [witDeployCryptoD]
  rw [h4]; simp only [bind_tc_ok, hash_eq_iff, wit256B4, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]
  dsimp only [witDeployCryptoD]
  rw [h5]; simp only [bind_tc_ok, hash_eq_iff, wit256B5, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]

private lemma wit_sigHist :
    SigHist witDeployCryptoD () 2#u64 wit256Hash0 wit256Bs wit256Hash2 := by
  refine ⟨wit_sigOn_B1, ?_, wit_sigOn_B2, ?_, rfl⟩
  · exact wit_block_id_step wit256B1 wit256Hash0 wit256SigG_term wit256B1Pre wit256Hash1
      wit256SigOfHash_0 rfl wit256H256_B1Pre
  · exact wit_block_id_step wit256B2 wit256Hash1 wit256Sig1_term wit256B2Pre wit256Hash2
      wit256SigOfHash_1 rfl wit256H256_B2Pre

private lemma wit_tail_of_buffer_2 :
    molt_petit.tail_of_buffer (.TCons 1#u64 2#u64 .TNil) 2#u64 =
      ok (.Cons { slot := 2#u64, height := 0#u64, prev := none,
                  id := wit256Hash0, contents_hash := wit256Hash0, key_index := 0#u64 } .Nil) := by
  have hNil : molt_petit.tail_of_buffer .TNil 2#u64 = ok .Nil := by
    rw [molt_petit.tail_of_buffer.eq_def]
  rw [molt_petit.tail_of_buffer.eq_def]
  dsimp only
  rw [hNil]
  simp [wit256Hash0]

private lemma wit_claim_of_state :
    molt_petit.claim_of_state 2#u64 wit256CertState2 =
      ok (molt_petit.CertClaim.mk 2#u64 2#u64 wit256Hash2
        (.Cons { slot := 2#u64, height := 0#u64, prev := none,
                 id := wit256Hash0, contents_hash := wit256Hash0, key_index := 0#u64 } .Nil)) := by
  obtain ⟨o2, ho2, ho2v⟩ := u64_add_ok (x := 2#u64) (y := 2#u64) (by scalar_tac)
  have ho2_eq : o2 = 4#u64 := UScalar.eq_of_val_eq (by simpa using ho2v)
  subst ho2_eq
  obtain ⟨lo, hlo, hlov⟩ := u64_sub_ok (x := 4#u64) (y := 2#u64) (by scalar_tac)
  have hlo_eq : lo = 2#u64 := UScalar.eq_of_val_eq (by simpa using hlov)
  subst hlo_eq
  rw [molt_petit.claim_of_state, molt_petit.suffix_lo]
  simp only [wit256CertState2, stepState, wit256B2, ho2, hlo, bind_tc_ok,
    show ¬ ((4#u64 : U64) < 2#u64) by decide, ↓reduceIte, wit_tail_of_buffer_2]
  simp [toHashG, wit256Hash2]

private lemma wit_validate_sfx_state :
    molt_petit.validate_suffix 2#u64
      (molt_petit.CertClaim.mk 2#u64 2#u64 wit256Hash2
        (.Cons { slot := 2#u64, height := 0#u64, prev := none,
                 id := wit256Hash0, contents_hash := wit256Hash0, key_index := 0#u64 } .Nil))
      wit256Tl = ok true := by
  have hEq := validate_suffix_eq (n := 2#u64)
    (cl := molt_petit.CertClaim.mk 2#u64 2#u64 wit256Hash2
      (.Cons { slot := 2#u64, height := 0#u64, prev := none,
               id := wit256Hash0, contents_hash := wit256Hash0, key_index := 0#u64 } .Nil))
    (sfx := wit256Suffix) (stripped := wit256Tl) (by decide) (by scalar_tac)
    (by simp [wit256Suffix, wit256Tl, toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs])
    (by refine ⟨by simp [toModelClaim, toModelSignedChain, wit256Suffix]; scalar_tac,
        by simp [toModelClaim]; scalar_tac, by simp [toModelClaim]; scalar_tac,
        fun b hb => by simp [toModelClaim, toModelChain] at hb; subst hb; simp [toModelBlock]; scalar_tac,
        fun sb hsb => by
          simp only [toModelSignedChain, wit256Suffix, List.mem_cons, List.not_mem_nil, or_false] at hsb
          rcases hsb with rfl | rfl | rfl <;>
            simp only [wit256B3, wit256B4, wit256B5, toModelBlock] <;>
            constructor <;> scalar_tac⟩)
  rw [hEq]
  simp only [wit256Suffix, toModelSignedChain, MoltPetit.Model.stripSigs,
    toModelClaim, toModelChain, toModelBlock, wit256B3, wit256B4, wit256B5,
    hashToNat_wit0, hashToNat_wit2, hashToNat_wit3, hashToNat_wit4, hashToNat_wit5]
  exact congrArg ok (by decide)

private lemma wit_validate_sfx_claim2 :
    molt_petit.validate_suffix 2#u64 wit256CertClaim2 wit256Tl = ok true := by
  have hEq := validate_suffix_eq (n := 2#u64) (cl := wit256CertClaim2)
    (sfx := wit256Suffix) (stripped := wit256Tl) (by decide) (by scalar_tac)
    (by simp [wit256Suffix, wit256Tl, toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs])
    (by refine ⟨by simp [wit256CertClaim2, toModelClaim, toModelSignedChain, wit256Suffix]; scalar_tac,
        by simp [wit256CertClaim2, toModelClaim]; scalar_tac,
        by simp [wit256CertClaim2, toModelClaim]; scalar_tac,
        fun b hb => by simp [wit256CertClaim2, toModelClaim, toModelChain] at hb; subst hb; simp [wit256B2, toModelBlock]; scalar_tac,
        fun sb hsb => by
          simp only [toModelSignedChain, wit256Suffix, List.mem_cons, List.not_mem_nil, or_false] at hsb
          rcases hsb with rfl | rfl | rfl <;>
            simp only [wit256B3, wit256B4, wit256B5, toModelBlock] <;>
            constructor <;> scalar_tac⟩)
  rw [hEq]
  simp only [wit256CertClaim2, wit256Suffix, toModelSignedChain, MoltPetit.Model.stripSigs,
    toModelClaim, toModelChain, toModelBlock, wit256B2, wit256B3, wit256B4, wit256B5,
    hashToNat_wit0, hashToNat_wit1, hashToNat_wit2, hashToNat_wit3, hashToNat_wit4, hashToNat_wit5]
  exact congrArg ok (by decide)

private lemma wit_validate_deployed :
    molt_petit.validate_deployed witDeployCryptoD 2#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
  rw [molt_petit.validate_deployed]
  dsimp only [witDeployCryptoD]
  have hTip : molt_petit.tip_slot_from 2#u64 wit256Tl = ok 5#u64 := by
    obtain ⟨t, ht, htv⟩ := tip_slot_from_total wit256Tl 2#u64
    have ht5 : t = 5#u64 := UScalar.eq_of_val_eq (by
      simp only [wit256Tl, toModelChain, List.getLast?_cons] at htv
      simpa [wit256B5, toModelBlock] using htv)
    rwa [← ht5]
  have hRec : molt_petit.recent_ok 5#u64 1#u64 5#u64 = ok true := by
    rw [recent_ok_iff]; exact congrArg ok (by decide)
  have hFut : molt_petit.future_ok 5#u64 0#u64 5#u64 = ok true := by
    rw [molt_petit.future_ok]; simp
  have hNil : molt_petit.is_nil wit256Tl = ok false := by
    rw [wit256Tl, molt_petit.is_nil]
  have hsg := wit_sigs_ok; dsimp only [witDeployCryptoD] at hsg
  have hids := wit_ids_ok; dsimp only [witDeployCryptoD] at hids
  have hSfx0 := wit_validate_sfx_state
  rw [wit256Tl, molt_petit.validate_suffix] at hSfx0
  obtain ⟨b5, hb5, hSfx1⟩ := molt_petit.bind_inv hSfx0
  cases b5 with
  | false => simp at hSfx1
  | true =>
    dsimp only at hSfx1
    obtain ⟨b6, hb6, hSfx2⟩ := molt_petit.bind_inv hSfx1
    cases b6 with
    | false => simp at hSfx2
    | true =>
      have hRawFields :
          ({ tip_slot := wit256CertState2.tip_slot, tip_height := wit256CertState2.tip_height,
             tip_id := { a := wit256CertState2.tip_id.a, b := wit256CertState2.tip_id.b,
                         c := wit256CertState2.tip_id.c, d := wit256CertState2.tip_id.d },
             tail := Chain.Nil } : molt_petit.CertClaim) =
          { tip_slot := 2#u64, tip_height := 2#u64, tip_id := wit256Hash2, tail := Chain.Nil } := by
        have hcs := wit_claim_of_state
        rw [molt_petit.claim_of_state] at hcs
        obtain ⟨_, _, hcs⟩ := molt_petit.bind_inv hcs
        obtain ⟨_, _, hcs⟩ := molt_petit.bind_inv hcs
        injection hcs with hcs
        have hs := congrArg molt_petit.CertClaim.tip_slot hcs
        have hh := congrArg molt_petit.CertClaim.tip_height hcs
        have hi := congrArg molt_petit.CertClaim.tip_id hcs
        simp only [] at hs hh hi
        rw [hs, hh, hi]
      have hRawLink : molt_petit.links_to_claim
          { tip_slot := wit256CertState2.tip_slot, tip_height := wit256CertState2.tip_height,
            tip_id := { a := wit256CertState2.tip_id.a, b := wit256CertState2.tip_id.b,
                        c := wit256CertState2.tip_id.c, d := wit256CertState2.tip_id.d },
            tail := Chain.Nil } wit256B3 = ok true := by
        rw [hRawFields, molt_petit.links_to_claim]
        rw [molt_petit.links_to_claim] at hb5
        obtain ⟨⟨cl1, pok⟩, hm, hb⟩ := molt_petit.bind_inv hb5
        cases hp : wit256B3.prev with
        | none =>
          rw [hp] at hm; injection hm with hm
          obtain ⟨_, hpok⟩ := Prod.mk.inj hm; cases hpok
          change (if cl1.tip_slot < wit256B3.slot then (do
            let i ← cl1.tip_height + 1#u64
            if wit256B3.height = i then ok false else ok false) else ok false) = ok true at hb
          split at hb
          · obtain ⟨_, _, hb⟩ := molt_petit.bind_inv hb; split at hb <;> simp at hb
          · simp at hb
        | some p =>
          rw [hp] at hm
          obtain ⟨hev, hhe, hm⟩ := molt_petit.bind_inv hm
          injection hm with hm
          obtain ⟨hcl1, hpok⟩ := Prod.mk.inj hm
          cases hcl1; cases hpok
          dsimp
          rw [hhe]
          simp only [bind_tc_ok]
          dsimp
          exact hb
      have hSlot : wit256CertState2.tip_slot = 2#u64 :=
        congrArg molt_petit.CertClaim.tip_slot hRawFields
      rw [← hSlot] at hTip
      simp only [wit_claim_of_state, wit_strip_sigs, bind_tc_ok]
      simp only [hsg, hids, hNil, ↓reduceIte, bind_tc_ok]
      rw [wit256Tl]
      dsimp
      simp only [hRawLink, hb6, ↓reduceIte, bind_tc_ok]
      dsimp
      rw [← wit256Tl]
      simp only [wit_validate_sfx_state, hTip, hFut, hRec, ↓reduceIte, bind_tc_ok]

private lemma wit_validate_deployed_k :
    molt_petit.validate_deployed_k witDeployCryptoD 2#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
  rw [molt_petit.validate_deployed_k]
  dsimp only [witDeployCryptoD]
  obtain ⟨o1, ho1, ho1v⟩ := u64_add_ok (x := 0#u64) (y := 1#u64) (by scalar_tac)
  have ho1_eq : o1 = 1#u64 := UScalar.eq_of_val_eq (by simpa using ho1v); subst ho1_eq
  obtain ⟨o2, ho2, ho2v⟩ := u64_add_ok (x := 1#u64) (y := 1#u64) (by scalar_tac)
  have ho2_eq : o2 = 2#u64 := UScalar.eq_of_val_eq (by simpa using ho2v); subst ho2_eq
  have hFloors : molt_petit.floors_of_state 0#u64 (initFloors 2 0#u64) =
      ok (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) := by
    rw [molt_petit.floors_of_state.eq_def]
    simp only [initFloors, zeroFloors, ho1, bind_tc_ok]
    rw [molt_petit.floors_of_state.eq_def]
    simp only [ho2, bind_tc_ok]
    rw [molt_petit.floors_of_state.eq_def]
    simp only [bind_tc_ok]
  have hShape : molt_petit.floors_shape_ok 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) = ok true := by
    rw [molt_petit.floors_shape_ok, molt_petit.floors_shape_from]
    simp only [↓reduceIte, show (0#u64 : U64) < 2#u64 by decide, ho1, bind_tc_ok]
    rw [molt_petit.floors_shape_from]
    simp only [↓reduceIte, show (1#u64 : U64) < 2#u64 by decide, ho2, bind_tc_ok]
    rw [molt_petit.floors_shape_from]
    exact congrArg ok (by decide)
  have hLookupBump : ∀ (p : U64), (p = 0#u64 ∨ p = 1#u64) →
      (molt_petit.floor_lookup (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) p = ok 0#u64 ∧
       molt_petit.floor_bump (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) p 0#u64 =
         ok (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil))) := by
    intro p hp
    rcases hp with rfl | rfl
    · refine ⟨by rw [molt_petit.floor_lookup]; simp, ?_⟩
      rw [molt_petit.floor_bump, molt_petit.clone_floors, molt_petit.clone_floors]
      simp [show ¬ ((0#u64 : U64) < 0#u64) by decide]
    · refine ⟨?_, ?_⟩
      · rw [molt_petit.floor_lookup]; simp only [show (0#u64 : U64) ≠ 1#u64 by decide, ↓reduceIte]
        rw [molt_petit.floor_lookup]; simp
      · rw [molt_petit.floor_bump]; simp only [show (0#u64 : U64) ≠ 1#u64 by decide, ↓reduceIte]
        rw [molt_petit.floor_bump, molt_petit.clone_floors]
        simp [show ¬ ((0#u64 : U64) < 0#u64) by decide]
  have hLB0 := hLookupBump 0#u64 (Or.inl rfl)
  have hLB1 := hLookupBump 1#u64 (Or.inr rfl)
  obtain ⟨r3, hr3, hr3v⟩ := u64_rem_tot (x := 3#u64) (y := 2#u64) (by decide)
  have hr3_eq : r3 = 1#u64 := UScalar.eq_of_val_eq (by simpa using hr3v); subst hr3_eq
  obtain ⟨r4, hr4, hr4v⟩ := u64_rem_tot (x := 4#u64) (y := 2#u64) (by decide)
  have hr4_eq : r4 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hr4v); subst hr4_eq
  obtain ⟨r5, hr5, hr5v⟩ := u64_rem_tot (x := 5#u64) (y := 2#u64) (by decide)
  have hr5_eq : r5 = 1#u64 := UScalar.eq_of_val_eq (by simpa using hr5v); subst hr5_eq
  have hKeyMono : molt_petit.key_mono_from 2#u64 (.FCons 0#u64 0#u64 (.FCons 1#u64 0#u64 .FNil)) wit256Tl =
      ok true := by
    rw [wit256Tl, molt_petit.key_mono_from]
    simp only [wit256B3, molt_petit.producer_for_slot, hr3, hLB1.1, hLB1.2, bind_tc_ok,
      show (0#u64 : U64) ≤ 0#u64 by decide, ↓reduceIte]
    rw [molt_petit.key_mono_from]
    simp only [wit256B4, molt_petit.producer_for_slot, hr4, hLB0.1, hLB0.2, bind_tc_ok,
      show (0#u64 : U64) ≤ 0#u64 by decide, ↓reduceIte]
    rw [molt_petit.key_mono_from]
    simp only [wit256B5, molt_petit.producer_for_slot, hr5, hLB1.1, hLB1.2, bind_tc_ok,
      show (0#u64 : U64) ≤ 0#u64 by decide, ↓reduceIte]
    rw [molt_petit.key_mono_from]
  have hvd := wit_validate_deployed
  dsimp only [witDeployCryptoD] at hvd
  simp only [hFloors, wit_strip_sigs, hvd, hShape, hKeyMono, ↓reduceIte, bind_tc_ok]

private lemma wit_validate_deployed_sched :
    molt_petit.validate_deployed_sched witDeployCryptoD 2#u64 6#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
  rw [molt_petit.validate_deployed_sched]
  have hSched : molt_petit.sched_pin_ok 6#u64 wit256Tl = ok true := by
    rw [sched_pin_ok_iff 6#u64 (by decide)]
    simp only [wit256Tl, toModelChain, toModelBlock, wit256B3, wit256B4, wit256B5]
    exact congrArg ok (by decide)
  simp only [wit_strip_sigs, wit_validate_deployed, hSched, ↓reduceIte, bind_tc_ok]

private lemma wit_validate_deployed_lock :
    molt_petit.validate_deployed_lock witDeployCryptoD 2#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
  rw [molt_petit.validate_deployed_lock]
  dsimp only [witDeployCryptoD]
  have hLock : molt_petit.lockstep_from 2#u64 2#u64 0#u64 wit256Tl = ok true := by
    rw [lockstep_from_iff 2#u64 (by decide)]
    simp only [wit256Tl, toModelChain, toModelBlock, wit256B3, wit256B4, wit256B5]
    exact congrArg ok (by decide)
  have hvd := wit_validate_deployed
  dsimp only [witDeployCryptoD] at hvd
  simp only [wit_strip_sigs, hvd, bind_tc_ok]
  have hts : wit256CertState2.tip_slot = 2#u64 := rfl
  simp only [hts, if_pos trivial, hLock]

/-! ### Concrete `cert_step_*_be` proofs for `wit256Bs = [(B1, H1), (B2, H2)]` at `n = 2, q = 2` -/

private lemma wit_cert_next_tail_step (f0 s0 slot : U64) :
    cert_next_tail_be UB () (.TCons f0 s0 .TNil) slot = ok (.TCons 1#u64 slot .TNil) := by
  rw [cert_next_tail_be_corr]
  rfl

private lemma wit_tail_count_one (f0 s0 u : U64)
    (hu : u.val + 2 ≤ U64.max) :
    tail_count_be UBK.BackendInst () (.TCons f0 s0 .TNil) u 2#u64 =
      ok (if f0 = 1#u64 ∧ u ≤ s0 ∧ s0.val < u.val + 2 then 1#u64 else 0#u64) := by
  rw [tail_count_be.eq_def]
  obtain ⟨hi, hhi, hhiv⟩ := u64_add_ok (x := u) (y := 2#u64) (by scalar_tac)
  have hhiv' : hi.val = u.val + 2 := by simpa using hhiv
  dsimp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_to_num,
    U64Backend.Insts.Molt_petitBackendU64Bool.add, bind_tc_ok]
  rw [hhi]
  simp only [bind_tc_ok]
  rw [tail_count_be.eq_def]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.zero, bind_tc_ok]
  have hlt_iff : (s0 < hi) ↔ s0.val < u.val + 2 := by
    simp only [UScalar.lt_equiv]; omega
  have hle_iff : (u ≤ s0) ↔ ¬ (s0 < u) := by
    simp only [UScalar.le_equiv, UScalar.lt_equiv]; omega
  have hval_iff : (u.val ≤ s0.val) ↔ ¬ (s0 < u) := by
    simp only [UScalar.lt_equiv]; omega
  by_cases hf : f0 = 1#u64 <;> by_cases hge : ¬ s0 < u <;> by_cases hhi_s : s0 < hi
  · simp [hf, hge, hhi_s, hle_iff.mpr hge, hval_iff.mpr hge, hlt_iff.mp hhi_s]; rfl
  · simp [hf, hge, hhi_s, hle_iff.mpr hge, hval_iff.mpr hge, show ¬ s0.val < u.val + 2 from fun h => hhi_s (hlt_iff.mpr h)]; rfl
  · simp [hf, hge, hhi_s, show ¬ u ≤ s0 from fun h => hge (hle_iff.mp h), show ¬ u.val ≤ s0.val from fun h => hge (hval_iff.mp h)]; rfl
  · simp [hf, hge, hhi_s, show ¬ u ≤ s0 from fun h => hge (hle_iff.mp h), show ¬ u.val ≤ s0.val from fun h => hge (hval_iff.mp h)]; rfl
  · simp [hf, hge, hhi_s]; (try split_ifs) <;> rfl
  · simp [hf, hge, hhi_s]; (try split_ifs) <;> rfl
  · simp [hf, hge, hhi_s]; (try split_ifs) <;> rfl
  · simp [hf, hge, hhi_s]; (try split_ifs) <;> rfl

private lemma wit_fold_window_ok_dense (s0 tip_slot slot u : U64)
    (hu : u.val + 2 ≤ U64.max) (htip : tip_slot.val + 2 ≤ U64.max)
    (hslot : slot.val + 1 ≤ U64.max)
    (hDense : u ≤ s0 ∧ s0.val < u.val + 2 ∧ u ≤ slot ∧ slot.val < u.val + 2 ∧
      tip_slot.val ≤ u.val ∧ u.val + 1 ≤ slot.val) :
    fold_window_ok_be UBK.BackendInst () (.TCons 1#u64 s0 .TNil) tip_slot slot u 2#u64 2#u64 = ok true := by
  have htc := wit_tail_count_one 1#u64 s0 u hu
  rw [if_pos ⟨rfl, hDense.1, hDense.2.1⟩] at htc
  obtain ⟨un, hun, hunv⟩ := u64_add_ok (x := u) (y := 2#u64) (by scalar_tac)
  have hunv' : un.val = u.val + 2 := by simpa using hunv
  obtain ⟨ts2, hts2, hts2v⟩ := u64_add_ok (x := tip_slot) (y := 2#u64) (by scalar_tac)
  have hts2v' : ts2.val = tip_slot.val + 2 := by simpa using hts2v
  obtain ⟨s1, hs1, hs1v⟩ := u64_add_ok (x := slot) (y := 1#u64) (by scalar_tac)
  have hs1v' : s1.val = slot.val + 1 := by simpa using hs1v
  rw [fold_window_ok_be]
  dsimp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool] at htc ⊢
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.or,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_to_num, bind_tc_ok]
  have h11 : (1#u64 : U64) + 1#u64 = ok 2#u64 := rfl
  rw [hun, h11]; simp only [bind_tc_ok]
  rw [hts2, hs1, htc]
  simp only [bind_tc_ok]
  have hLo : ¬ un < ts2 := by simp only [UScalar.lt_equiv]; omega
  have hS1 : ¬ s1 < un := by simp only [UScalar.lt_equiv]; omega
  have hGe : ¬ slot < u := by simp only [UScalar.lt_equiv]; exact Nat.not_lt.mpr hDense.2.2.1
  have hHi : slot < un := by simp only [UScalar.lt_equiv]; omega
  have hdT : decide True = true := rfl
  have hdF : decide False = false := rfl
  have hdNFT : decide (¬ false = true) = true := rfl
  have hdNTT : decide (¬ true = true) = false := rfl
  simp only [hLo, hS1, hGe, hHi, hdF, hdT, hdNFT, hdNTT, Bool.false_eq_true, not_false_eq_true,
    ↓reduceIte, bind_tc_ok, h11, not_true_eq_false,
    show ¬ ((2#u64 : U64) < 2#u64) by decide]

private lemma wit_fold_window_ok_skip (s0 tip_slot slot u : U64)
    (hu : u.val + 2 ≤ U64.max) (htip : tip_slot.val + 2 ≤ U64.max)
    (hslot : slot.val + 1 ≤ U64.max)
    (hSkip : slot.val + 1 < u.val + 2) :
    fold_window_ok_be UBK.BackendInst () (.TCons 1#u64 s0 .TNil) tip_slot slot u 2#u64 2#u64 = ok true := by
  have htc := wit_tail_count_one 1#u64 s0 u hu
  obtain ⟨un, hun, hunv⟩ := u64_add_ok (x := u) (y := 2#u64) (by scalar_tac)
  have hunv' : un.val = u.val + 2 := by simpa using hunv
  obtain ⟨ts2, hts2, _⟩ := u64_add_ok (x := tip_slot) (y := 2#u64) (by scalar_tac)
  obtain ⟨s1, hs1, hs1v⟩ := u64_add_ok (x := slot) (y := 1#u64) (by scalar_tac)
  have hs1v' : s1.val = slot.val + 1 := by simpa using hs1v
  rw [fold_window_ok_be]
  dsimp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool] at htc ⊢
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.or,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_to_num, bind_tc_ok]
  have h11 : (1#u64 : U64) + 1#u64 = ok 2#u64 := rfl
  have h10 : (1#u64 : U64) + 0#u64 = ok 1#u64 := rfl
  have h01 : (0#u64 : U64) + 1#u64 = ok 1#u64 := rfl
  have h00 : (0#u64 : U64) + 0#u64 = ok 0#u64 := rfl
  rw [hun, h11]; simp only [bind_tc_ok]
  rw [hts2, hs1, htc]
  simp only [bind_tc_ok]
  have hs1_lt_un : s1 < un := by simp only [UScalar.lt_equiv]; omega
  have hslot_val_lt_un : slot.val < un.val := by omega
  have hdT : decide True = true := rfl
  have hdF : decide False = false := rfl
  have hdNFT : decide (¬ false = true) = true := rfl
  have hdNTT : decide (¬ true = true) = false := rfl
  simp only [hs1_lt_un, hslot_val_lt_un, hdF, hdT, hdNFT, hdNTT, not_true_eq_false,
    Bool.and_false, not_false_eq_true, ↓reduceIte, bind_tc_ok]
  split_ifs <;> simp [bind_tc_ok, h11, h10, h01, h00, hslot_val_lt_un, hdF, hdT, hdNFT, hdNTT]

private lemma wit_cert_step_core_B1 :
    cert_step_core_be UBK () 2#u64 2#u64 (genesisState 2 wit256G) (toBlockG wit256B1) = ok true := by
  have hBase := wit_fold_window_ok_dense 0#u64 0#u64 1#u64 0#u64
    (by scalar_tac) (by scalar_tac) (by scalar_tac)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hAnch1 := wit_fold_window_ok_skip 0#u64 0#u64 1#u64 1#u64
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by decide)
  rw [cert_step_core_be]
  dsimp only [genesisState, wit256G, initTail, toBlockG, wit256B1, toHashG, wit256Hash0, wit256Hash1,
    UBK, U64Backend.Insts.Molt_petitBackendKU64Bool] at hBase hAnch1 ⊢
  simp only [show ¬ ((2 : Nat) < 2) from by decide, ↓reduceIte, padTail, Nat.sub_self,
    Option.isSome_some]
  simp only [hashg_eq, U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendKU64Bool.monus, bind_tc_ok]
  have h01 : (0#u64 : U64) + 1#u64 = ok 1#u64 := rfl
  have h11 : (1#u64 : U64) + 1#u64 = ok 2#u64 := rfl
  have h02 : (0#u64 : U64) + 2#u64 = ok 2#u64 := rfl
  have hsub22 : (2#u64 : U64) - 2#u64 = ok 0#u64 := rfl
  rw [h01, h11]; simp only [bind_tc_ok]
  rw [h02]
  simp only [bind_tc_ok, show ¬ ((2#u64 : U64) < 2#u64) by decide, ↓reduceIte, hsub22,
    show (0#u64 : U64) < 1#u64 by decide]
  rw [hBase, fold_anchors_ok_be.eq_def]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok, h01]
  rw [hAnch1, fold_anchors_ok_be.eq_def]
  simp [U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and]

private lemma wit_cert_step_core_B2 :
    cert_step_core_be UBK () 2#u64 2#u64 (stepState wit256B1 (.TCons 1#u64 1#u64 .TNil))
      (toBlockG wit256B2) = ok true := by
  have hBase := wit_fold_window_ok_dense 1#u64 1#u64 2#u64 1#u64
    (by scalar_tac) (by scalar_tac) (by scalar_tac)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hAnch1 := wit_fold_window_ok_skip 1#u64 1#u64 2#u64 2#u64
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by decide)
  rw [cert_step_core_be]
  dsimp only [stepState, toBlockG, wit256B1, wit256B2, toHashG, wit256Hash1, wit256Hash2,
    UBK, U64Backend.Insts.Molt_petitBackendKU64Bool] at hBase hAnch1 ⊢
  simp only [Option.isSome_some]
  simp only [hashg_eq, U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendKU64Bool.monus, bind_tc_ok]
  have h11 : (1#u64 : U64) + 1#u64 = ok 2#u64 := rfl
  have h12 : (1#u64 : U64) + 2#u64 = ok 3#u64 := rfl
  have hsub32 : (3#u64 : U64) - 2#u64 = ok 1#u64 := rfl
  rw [h11]; simp only [bind_tc_ok]
  rw [h12]
  simp only [bind_tc_ok, show ¬ ((3#u64 : U64) < 2#u64) by decide, ↓reduceIte, hsub32,
    show (1#u64 : U64) < 2#u64 by decide]
  rw [hBase, fold_anchors_ok_be.eq_def]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok, h11]
  rw [hAnch1, fold_anchors_ok_be.eq_def]
  simp [U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and]

private lemma wit_fold_core :
    FoldCoreOut 2#u64 2#u64 (genesisState 2 wit256G) (wit256Bs.map Prod.fst) wit256CertState2 := by
  refine ⟨wit_cert_step_core_B1, .TCons 1#u64 1#u64 .TNil, ?_,
    wit_cert_step_core_B2, .TCons 1#u64 2#u64 .TNil, ?_, rfl⟩
  · exact wit_cert_next_tail_step 1#u64 0#u64 1#u64
  · exact wit_cert_next_tail_step 1#u64 1#u64 2#u64

private lemma wit_attestsCore :
    AttestsCore witDeployCryptoD () 2#u64 2#u64 wit256G wit256Hash0 wit256Bs wit256CertState2 wit256Hash2 :=
  ⟨wit_sigHist, wit_fold_core⟩

private lemma wit_floors_ok_zero (p : U64) :
    floors_ok_be UBK () (initFloors 2 0#u64) 0#u64 p 0#u64 = ok true := by
  rw [floors_ok_be.eq_def]
  dsimp only [initFloors, zeroFloors, UBK, U64Backend.Insts.Molt_petitBackendKU64Bool]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add, bind_tc_ok,
    show ¬ ((0#u64 : U64) < 0#u64) by decide,
    show (0#u64 : U64) + 1#u64 = ok 1#u64 from rfl]
  rw [floors_ok_be.eq_def]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add, bind_tc_ok,
    show ¬ ((0#u64 : U64) < 0#u64) by decide,
    show (1#u64 : U64) + 1#u64 = ok 2#u64 from rfl]
  rw [floors_ok_be.eq_def]
  simp [U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.and]

private lemma wit_floors_bump_zero (p : U64) :
    floors_bump_be UBK () (initFloors 2 0#u64) 0#u64 p 0#u64 = ok (initFloors 2 0#u64) := by
  rw [floors_bump_be.eq_def]
  dsimp only [initFloors, zeroFloors, UBK, U64Backend.Insts.Molt_petitBackendKU64Bool]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendKU64Bool.select, bind_tc_ok,
    show ¬ ((0#u64 : U64) < 0#u64) by decide,
    show (0#u64 : U64) + 1#u64 = ok 1#u64 from rfl]
  rw [floors_bump_be.eq_def]
  simp only [U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.lt,
    U64Backend.Insts.Molt_petitBackendU64Bool.and,
    U64Backend.Insts.Molt_petitBackendU64Bool.one,
    U64Backend.Insts.Molt_petitBackendU64Bool.add,
    U64Backend.Insts.Molt_petitBackendKU64Bool.select, bind_tc_ok,
    show ¬ ((0#u64 : U64) < 0#u64) by decide,
    show (1#u64 : U64) + 1#u64 = ok 2#u64 from rfl]
  rw [floors_bump_be.eq_def]
  simp only [bind_tc_ok, initFloors, zeroFloors]
  split_ifs <;> rfl

private lemma wit_attestsK :
    AttestsK witDeployCryptoD () 2#u64 2#u64 wit256G wit256Hash0 wit256Bs
      wit256CertState2 (initFloors 2 0#u64) wit256Hash2 := by
  refine ⟨wit_sigHist, ?_⟩
  obtain ⟨r1, hr1, hr1v⟩ := u64_rem_tot (x := 1#u64) (y := 2#u64) (by decide)
  have hr1_eq : r1 = 1#u64 := UScalar.eq_of_val_eq (by simpa using hr1v); subst hr1_eq
  obtain ⟨r2, hr2, hr2v⟩ := u64_rem_tot (x := 2#u64) (y := 2#u64) (by decide)
  have hr2_eq : r2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hr2v); subst hr2_eq
  have hStep1 : cert_step_k_be UBK () 2#u64 2#u64 (genesisState 2 wit256G) (initFloors 2 0#u64)
      (toBlockG wit256B1) 0#u64 = ok true := by
    rw [cert_step_k_be, wit_cert_step_core_B1]
    dsimp only [toBlockG, wit256B1]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.rem,
      U64Backend.Insts.Molt_petitBackendU64Bool.zero,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hr1]; simp only [bind_tc_ok, wit_floors_ok_zero, ↓reduceIte]
  have hBump1 : cert_next_floors_be UBK () 2#u64 (initFloors 2 0#u64) (toBlockG wit256B1) 0#u64 =
      ok (initFloors 2 0#u64) := by
    rw [cert_next_floors_be]
    dsimp only [toBlockG, wit256B1]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.rem,
      U64Backend.Insts.Molt_petitBackendU64Bool.zero, bind_tc_ok]
    rw [hr1]; simp only [bind_tc_ok, wit_floors_bump_zero]
  have hStep2 : cert_step_k_be UBK () 2#u64 2#u64 (stepState wit256B1 (.TCons 1#u64 1#u64 .TNil))
      (initFloors 2 0#u64) (toBlockG wit256B2) 0#u64 = ok true := by
    rw [cert_step_k_be, wit_cert_step_core_B2]
    dsimp only [toBlockG, wit256B2]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.rem,
      U64Backend.Insts.Molt_petitBackendU64Bool.zero,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hr2]; simp only [bind_tc_ok, wit_floors_ok_zero, ↓reduceIte]
  have hBump2 : cert_next_floors_be UBK () 2#u64 (initFloors 2 0#u64) (toBlockG wit256B2) 0#u64 =
      ok (initFloors 2 0#u64) := by
    rw [cert_next_floors_be]
    dsimp only [toBlockG, wit256B2]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.rem,
      U64Backend.Insts.Molt_petitBackendU64Bool.zero, bind_tc_ok]
    rw [hr2]; simp only [bind_tc_ok, wit_floors_bump_zero]
  exact ⟨hStep1, .TCons 1#u64 1#u64 .TNil, initFloors 2 0#u64,
    wit_cert_next_tail_step 1#u64 0#u64 1#u64, hBump1,
    hStep2, .TCons 1#u64 2#u64 .TNil, initFloors 2 0#u64,
    wit_cert_next_tail_step 1#u64 1#u64 2#u64, hBump2, rfl, rfl⟩

private lemma wit_attestsSched :
    AttestsSched witDeployCryptoD () 2#u64 2#u64 6#u64 wit256G wit256Hash0 wit256Bs
      wit256CertState2 wit256Hash2 := by
  refine ⟨wit_sigHist, ?_⟩
  obtain ⟨d1, hd1, hd1v⟩ := u64_div_tot (x := 1#u64) (y := 6#u64) (by decide)
  have hd1_0 : d1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hd1v); subst hd1_0
  obtain ⟨d2, hd2, hd2v⟩ := u64_div_tot (x := 2#u64) (y := 6#u64) (by decide)
  have hd2_0 : d2 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hd2v); subst hd2_0
  have hStep1 : cert_step_sched_be UBK () 2#u64 2#u64 6#u64 (genesisState 2 wit256G)
      (toBlockG wit256B1) 0#u64 = ok true := by
    rw [cert_step_sched_be, wit_cert_step_core_B1]
    dsimp only [toBlockG, wit256B1]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.div,
      U64Backend.Insts.Molt_petitBackendU64Bool.lt,
      U64Backend.Insts.Molt_petitBackendU64Bool.not,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hd1]; simp [show ¬ ((0#u64 : U64) < 0#u64) by decide]
  have hStep2 : cert_step_sched_be UBK () 2#u64 2#u64 6#u64
      (stepState wit256B1 (.TCons 1#u64 1#u64 .TNil)) (toBlockG wit256B2) 0#u64 = ok true := by
    rw [cert_step_sched_be, wit_cert_step_core_B2]
    dsimp only [toBlockG, wit256B2]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.div,
      U64Backend.Insts.Molt_petitBackendU64Bool.lt,
      U64Backend.Insts.Molt_petitBackendU64Bool.not,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hd2]; simp [show ¬ ((0#u64 : U64) < 0#u64) by decide]
  exact ⟨hStep1, .TCons 1#u64 1#u64 .TNil, wit_cert_next_tail_step 1#u64 0#u64 1#u64,
    hStep2, .TCons 1#u64 2#u64 .TNil, wit_cert_next_tail_step 1#u64 1#u64 2#u64, rfl⟩

private lemma wit_attestsLock :
    AttestsLock witDeployCryptoD () 2#u64 2#u64 wit256G wit256Hash0 wit256Bs
      wit256CertState2 0#u64 wit256Hash2 := by
  refine ⟨wit_sigHist, ?_⟩
  obtain ⟨d0, hd0, _⟩ := u64_div_tot (x := 0#u64) (y := 2#u64) (by decide)
  obtain ⟨d1, hd1, _⟩ := u64_div_tot (x := 1#u64) (y := 2#u64) (by decide)
  obtain ⟨d2, hd2, _⟩ := u64_div_tot (x := 2#u64) (y := 2#u64) (by decide)
  have hStep1 : cert_step_lock_be UBK () 2#u64 2#u64 (genesisState 2 wit256G) 0#u64
      (toBlockG wit256B1) 0#u64 = ok true := by
    rw [cert_step_lock_be, wit_cert_step_core_B1]
    dsimp only [genesisState, wit256G, toBlockG, wit256B1]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.div,
      U64Backend.Insts.Molt_petitBackendU64Bool.lt,
      U64Backend.Insts.Molt_petitBackendU64Bool.not,
      U64Backend.Insts.Molt_petitBackendU64Bool.eq,
      U64Backend.Insts.Molt_petitBackendU64Bool.or,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hd0, hd1]; simp
  have hStep2 : cert_step_lock_be UBK () 2#u64 2#u64
      (stepState wit256B1 (.TCons 1#u64 1#u64 .TNil)) 0#u64 (toBlockG wit256B2) 0#u64 = ok true := by
    rw [cert_step_lock_be, wit_cert_step_core_B2]
    dsimp only [stepState, wit256B1, toBlockG, wit256B2]
    simp only [UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
      U64Backend.Insts.Molt_petitBackendKU64Bool.div,
      U64Backend.Insts.Molt_petitBackendU64Bool.lt,
      U64Backend.Insts.Molt_petitBackendU64Bool.not,
      U64Backend.Insts.Molt_petitBackendU64Bool.eq,
      U64Backend.Insts.Molt_petitBackendU64Bool.or,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]
    rw [hd1, hd2]; simp
  exact ⟨hStep1, .TCons 1#u64 1#u64 .TNil, wit_cert_next_tail_step 1#u64 0#u64 1#u64,
    hStep2, .TCons 1#u64 2#u64 .TNil, wit_cert_next_tail_step 1#u64 1#u64 2#u64, rfl, rfl⟩

private lemma wit_held_bs :
    ∀ p ∈ wit256Bs, toModelBlock p.1 ≠ wit256G_M →
      ∃ sT : SymTerm, witDeploySym256.sigOfHash p.2 = Option.some sT ∧
        Derivable (publishedBy witDeploySym256.events (symKeyOf 2) witDeploySym256.gidSeed witDeploySym256.gRand wit256G_M 5) sT := by
  intro p hp _
  simp only [wit256Bs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨wit256Sig1_term, wit256SigOfHash_1,
      Derivable.pub (Or.inr ⟨1, by decide, wit256Ev1, List.Mem.head _, rfl⟩)⟩
  · exact ⟨wit256Sig2_term, wit256SigOfHash_2,
      Derivable.pub (Or.inr ⟨2, by decide, wit256Ev2, List.Mem.head _, rfl⟩)⟩

private lemma wit_held_suffix :
    SymHeldRustSuffixAt witDeploySym256.sigOfHash 2 witDeploySym256.events witDeploySym256.gidSeed
      witDeploySym256.gRand wit256G_M 5 wit256Suffix := by
  refine ⟨fun _ => ⟨wit256Sig3_term, wit256SigOfHash_3,
      Derivable.pub (Or.inr ⟨3, by decide, wit256Ev3, List.Mem.head _, rfl⟩)⟩,
    fun _ => ⟨wit256Sig4_term, wit256SigOfHash_4,
      Derivable.pub (Or.inr ⟨4, by decide, wit256Ev4, List.Mem.head _, rfl⟩)⟩,
    fun _ => ⟨wit256Sig5_term, wit256SigOfHash_5,
      Derivable.pub (Or.inr ⟨5, by decide, wit256Ev5, List.Mem.head _, rfl⟩)⟩,
    trivial⟩

private lemma wit_held_chain :
    SymHeldRustChainAt witDeploySym256.sigOfHash 2 witDeploySym256.events witDeploySym256.gidSeed
      witDeploySym256.gRand wit256G_M 5 wit256Bs wit256Suffix :=
  ⟨wit_held_bs, wit_held_suffix⟩

private lemma wit_fullChain_eq :
    fullChain wit256G wit256Bs wit256Tl =
      [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M, wit256B4_M, wit256B5_M] := rfl

private lemma wit_adm_fullChain :
    ∀ B ∈ fullChain wit256G wit256Bs wit256Tl, B ≠ wit256G_M → witDeploySym256.Adm B := by
  intro B hB hNeG
  rw [wit_fullChain_eq] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hNeG
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-! ## Witness 1: `thm_symbolic_rust_timed_certified_agreement` -/

def witSymExec256 :
    SymbolicExecution256 wit256Adm (fun _ _ => False) wit256G_M where
  gidSeed := 0
  gRand := 0
  h256 := wit256H256
  extra := ∅
  keyOf := symKeyOf 2
  events := wit256Events
  hGFormed := ⟨rfl, by
    change wit256G_M.id = hashToNat (wit256H256 wit256GPre)
    rw [wit256G_M_eq, wit256H256_GPre, hashToNat_wit0]⟩
  hAdm := wit256_adm_formed
  hValidEv := wit256_validEv
  h256Inj := wit256_h256InjOn
  h256Pre := wit256_h256Pre
  hCustody := witDeploy_hCustody
  hHonOnce := witDeploy_hHonOnce

private lemma wit_signed_B1 :
    SymSignedAtNonGen256 witSymExec256.h256
      (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
      (symKeyOf 2) witSymExec256.events
      witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 wit256B1_M ∧ wit256Adm wit256B1_M := by
  refine ⟨⟨?_, wit256SigG_term, .hash wit256B1Pre, 0,
    Or.inr (Or.inl ⟨1, wit256Ev1, by simp [witSymExec256, wit256Events], rfl⟩), ?_, ?_, ?_⟩, Or.inl rfl⟩
  · intro h; rw [wit256B1_M_eq, wit256G_M_eq] at h; cases h
  · change wit256B1_M.id = hashToNat (wit256H256 wit256B1Pre); rw [wit256B1_M_eq, wit256H256_B1Pre, hashToNat_wit1]
  · change Option.some (hashToNat (wit256H256 wit256B1Pre)) = _; rw [wit256H256_B1Pre, hashToNat_wit1, wit256B1_M_eq]
  · exact Derivable.pub (Or.inr ⟨1, by decide, wit256Ev1, List.Mem.head _, rfl⟩)

private lemma wit_signed_B2 :
    SymSignedAtNonGen256 witSymExec256.h256
      (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
      (symKeyOf 2) witSymExec256.events
      witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 wit256B2_M ∧ wit256Adm wit256B2_M := by
  refine ⟨⟨?_, wit256Sig1_term, .hash wit256B2Pre, 0,
    Or.inr (Or.inl ⟨2, wit256Ev2, by simp [witSymExec256, wit256Events], rfl⟩), ?_, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩
  · intro h; rw [wit256B2_M_eq, wit256G_M_eq] at h; cases h
  · change wit256B2_M.id = hashToNat (wit256H256 wit256B2Pre); rw [wit256B2_M_eq, wit256H256_B2Pre, hashToNat_wit2]
  · change Option.some (hashToNat (wit256H256 wit256B2Pre)) = _; rw [wit256H256_B2Pre, hashToNat_wit2, wit256B2_M_eq]
  · exact Derivable.pub (Or.inr ⟨2, by decide, wit256Ev2, List.Mem.head _, rfl⟩)

private lemma wit_groundedCert2 :
    GroundedCert 2
      (fun B => SymSignedAtNonGen256 witSymExec256.h256
        (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
        (symKeyOf 2) witSymExec256.events
        witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 B ∧ wit256Adm B)
      wit256G_M (toModelClaim wit256CertClaim2) := by
  have hcG := GroundedCert.genesis (n := 2) (G := wit256G_M)
    (Signed := fun B => SymSignedAtNonGen256 witSymExec256.h256
      (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
      (symKeyOf 2) witSymExec256.events
      witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 B ∧ wit256Adm B)
    (by rw [wit256G_M_eq]; decide) (by rw [wit256G_M_eq])
  have hc1 := GroundedCert.extend _ wit256B1_M hcG
    (by rw [wit256B1_M_eq, wit256G_M_eq]) (by rw [wit256B1_M_eq, wit256G_M_eq]; decide)
    (by rw [wit256B1_M_eq, wit256G_M_eq]) wit_signed_B1
    (by intro u hlo hhi; simp only [wit256G_M_eq, wit256B1_M_eq] at hlo hhi
        have hu : u = 0 := by omega
        subst hu; rw [wit256G_M_eq, wit256B1_M_eq]; decide)
  have hc2 := GroundedCert.extend _ wit256B2_M hc1
    (by rw [wit256B2_M_eq, wit256B1_M_eq]) (by rw [wit256B2_M_eq, wit256B1_M_eq]; decide)
    (by rw [wit256B2_M_eq, wit256B1_M_eq]) wit_signed_B2
    (by intro u hlo hhi; simp only [wit256B1_M_eq, wit256B2_M_eq] at hlo hhi
        have hu : u = 1 := by omega
        subst hu; rw [wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq]; decide)
  have hTailEq : (([wit256G_M].filter fun x => decide (wit256G_M.slot + 2 - 2 ≤ x.slot)) ++ [wit256B1_M]).filter
      (fun x => decide (wit256B1_M.slot + 2 - 2 ≤ x.slot)) = [wit256B1_M] := by
    rw [wit256G_M_eq, wit256B1_M_eq]; decide
  have hClaimEq : toModelClaim wit256CertClaim2 =
      { tipId := wit256B2_M.id, tipSlot := wit256B2_M.slot, tipHeight := wit256B2_M.height,
        tail := ((([wit256G_M].filter fun x => decide (wit256G_M.slot + 2 - 2 ≤ x.slot)) ++ [wit256B1_M]).filter
          (fun x => decide (wit256B1_M.slot + 2 - 2 ≤ x.slot)) ++ [wit256B2_M]).filter
          fun x => decide (wit256B2_M.slot + 2 - 2 ≤ x.slot) } := by
    rw [hTailEq, wit256CertClaim2, toModelClaim, toModelChain, toModelChain]
    simp only [wit256B2, toModelBlock, wit256B1_M_eq, wit256B2_M_eq,
      hashToNat_wit0, hashToNat_wit1, hashToNat_wit2]
    decide
  rw [hClaimEq]
  exact hc2

private lemma wit_groundedHistory2 :
    GroundedHistory 2
      (fun B => SymSignedAtNonGen256 witSymExec256.h256
        (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
        (symKeyOf 2) witSymExec256.events
        witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 B ∧ wit256Adm B)
      wit256G_M (toModelClaim wit256CertClaim2) [wit256G_M, wit256B1_M, wit256B2_M] := by
  refine ⟨by rw [wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq]; decide, rfl,
    ⟨wit256B2_M, by simp, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [wit256CertClaim2, toModelClaim, wit256B2_M_eq, hashToNat_wit2]
  · simp [wit256CertClaim2, toModelClaim, wit256B2_M_eq]
  · simp [wit256CertClaim2, toModelClaim, wit256B2_M_eq]
  · rw [wit256CertClaim2, toModelClaim, toModelChain, toModelChain,
      wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq]
    decide
  · simp [wit256CertClaim2, toModelClaim, wit256B2_M_eq]
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr wit_signed_B1
    · exact Or.inr wit_signed_B2

private lemma wit_validate_certified_chain :
    molt_petit.validate_certified_chain witDeployCryptoD.CryptoInst 2#u64 ()
      (.CC wit256Hash2 wit256Suffix) = ok true := by
  rw [molt_petit.validate_certified_chain]
  dsimp only [witDeployCryptoD]
  have hsg := wit_sigs_ok; dsimp only [witDeployCryptoD] at hsg
  simp only [wit_strip_sigs, hsg, wit_validate_sfx_claim2, bind_tc_ok, ↓reduceIte]

/-- Joint non-vacuity witness for #1 `thm_symbolic_rust_timed_certified_agreement`
(`n = 2`, `ℓ = 1`, `length = 6`, `h = 1`). -/
theorem thm_symbolic_rust_timed_certified_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let exposed : Exposure := fun _ _ => False
    let G := wit256G_M
    let R := 5
    let Adm := wit256Adm
    let Formed := wit256Adm
    let hexec := witSymExec256
    let sigOfHash := wit256SigOfHash
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let sr1 := wit256B3
    let srtl : molt_petit.Chain := .Cons wit256B4 (.Cons wit256B5 .Nil)
    let sTip := wit256B5_M
    let cl := wit256CertClaim2
    let c : MoltPetit.Model.Chain := [wit256G_M, wit256B1_M, wit256B2_M]
    let h := 1
    (1 ≤ n.val) ∧
    (hexec.keyOf = symKeyOf n.val) ∧
    HonestClockOn Adm σ exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        (symKeyOf n.val) hexec.events) ∧
    ExposureBounded n.val ℓ φ exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (∀ ⦃B : MoltPetit.Model.Block⦄, Formed B → Adm B) ∧
    RustVerify256 witDeployCryptoD.CryptoInst () n hexec.h256 sigOfHash ∧
    (∀ cert0 : molt_petit.Hash, witDeployCryptoD.CryptoInst.cert_verify () cert0 = ok true →
      ∃ cl0, witDeployCryptoD.CryptoInst.cert_claim () cert0 = ok cl0 ∧
        GroundedCert n.val
          (fun B => SymSignedAtNonGen256 hexec.h256
            (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
            (symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
          G (toModelClaim cl0)) ∧
    (molt_petit.validate_certified_chain witDeployCryptoD.CryptoInst n () (.CC cert suffix) = ok true) ∧
    SymHeldRustSuffixAt sigOfHash n.val hexec.events hexec.gidSeed hexec.gRand G R suffix ∧
    (molt_petit.strip_sigs suffix = ok (.Cons sr1 srtl)) ∧
    ((toModelBlock sr1 :: toModelChain srtl).getLast? = some sTip) ∧
    (∀ B ∈ toModelBlock sr1 :: toModelChain srtl, Formed B) ∧
    (R ≤ sTip.slot + φ) ∧
    (witDeployCryptoD.CryptoInst.cert_claim () cert = ok cl) ∧
    GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        (symKeyOf n.val) hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
      G (toModelClaim cl) c ∧
    (h + n.val < (c ++ toModelBlock sr1 :: toModelChain srtl).length) ∧
    (blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h =
     blockAt? (c ++ toModelBlock sr1 :: toModelChain srtl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hKey : witSymExec256.keyOf = symKeyOf (2#u64 : U64).val := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 (fun _ _ => False) := fun _ => by simp
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hFormedAdm : ∀ ⦃B : MoltPetit.Model.Block⦄, wit256Adm B → wit256Adm B := fun _ h => h
  have hUnf : ∀ cert0 : molt_petit.Hash, witDeployCryptoD.CryptoInst.cert_verify () cert0 = ok true →
      ∃ cl0, witDeployCryptoD.CryptoInst.cert_claim () cert0 = ok cl0 ∧
        GroundedCert (2#u64 : U64).val
          (fun B => SymSignedAtNonGen256 witSymExec256.h256
            (OccPreimages256 witSymExec256.events witSymExec256.gidSeed wit256G_M witSymExec256.extra)
            (symKeyOf (2#u64 : U64).val)
            witSymExec256.events witSymExec256.gidSeed witSymExec256.gRand wit256G_M 5 B ∧ wit256Adm B)
          wit256G_M (toModelClaim cl0) :=
    fun _ _ => ⟨wit256CertClaim2, rfl, wit_groundedCert2⟩
  have hTipS : (toModelBlock wit256B3 :: toModelChain (.Cons wit256B4 (.Cons wit256B5 .Nil))).getLast? =
      some wit256B5_M := rfl
  have hFormedS : ∀ B ∈ toModelBlock wit256B3 :: toModelChain (.Cons wit256B4 (.Cons wit256B5 .Nil)),
      wit256Adm B := by
    intro B hB
    simp only [toModelChain, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hRecent : 5 ≤ wit256B5_M.slot + 1 := by rw [wit256B5_M_eq]; decide
  have hDeep : 1 + (2#u64 : U64).val <
      ([wit256G_M, wit256B1_M, wit256B2_M] ++
        toModelBlock wit256B3 :: toModelChain (.Cons wit256B4 (.Cons wit256B5 .Nil))).length := by
    decide
  exact ⟨hn, hKey, wit256_hClock, hBudget, hL', hFormedAdm, witDeploy_hVerify256, hUnf,
    wit_validate_certified_chain, wit_held_suffix, wit_strip_sigs, hTipS, hFormedS,
    hRecent, rfl, wit_groundedHistory2, hDeep,
    symbolic_rust_timed_certified_agreement hn witDeployCryptoD.CryptoInst () () witSymExec256
      hKey wit256_hClock hBudget hL'
      hFormedAdm witDeploy_hVerify256 witDeploy_hVerify256 (hUnf wit256Hash2) (hUnf wit256Hash2)
      wit_validate_certified_chain wit_validate_certified_chain wit_held_suffix wit_held_suffix
      wit_strip_sigs wit_strip_sigs hTipS hTipS hFormedS hFormedS hRecent hRecent
      rfl rfl wit_groundedHistory2 wit_groundedHistory2 hDeep hDeep⟩

/-! ## Witnesses 2–7: Deployed Rust Theorems (`n = 2`, `ℓ = 1`, `bs` non-empty, `length = 6`, `h = 1`) -/

/-- Joint non-vacuity witness for #2 `thm_symbolic_rust_deployed_agreement`. -/
theorem thm_symbolic_rust_deployed_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let G := wit256G
    let R := 5
    let R' := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (max R R' + Δ.val ≤ now.val + φ) ∧
    (validate_deployed witDeployCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    AttestsCore witDeployCryptoD () n q G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : max 5 5 + (1#u64 : U64).val ≤ (5#u64 : U64).val + 1 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL', hClk,
    wit_validate_deployed, wit_strip_sigs, rfl, rfl, wit_attestsCore, wit_held_chain,
    wit_adm_fullChain, hDeep,
    symbolic_rust_deployed_agreement hn hq witDeployCryptoD () () hG wit_sigOn_G wit_sigOn_G
      witDeploySym256 witDeploySym256.hVerify256
      wit256_hClock hBudget hL' hClk hClk wit_validate_deployed wit_validate_deployed
      wit_strip_sigs wit_strip_sigs rfl rfl rfl rfl wit_attestsCore wit_attestsCore
      wit_held_chain wit_held_chain wit_adm_fullChain wit_adm_fullChain hDeep hDeep⟩

/-- Joint non-vacuity witness for #3 `thm_symbolic_rust_deployed_k_agreement`. -/
theorem thm_symbolic_rust_deployed_k_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let G := wit256G
    let R := 5
    let R' := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let out := initFloors 2 0#u64
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (max R R' + Δ.val ≤ now.val + φ) ∧
    (validate_deployed_k witDeployCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    (witDeployCryptoD.cert_floors_state () cert = ok out) ∧
    AttestsK witDeployCryptoD () n q G sG bs stO out ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h ∧
     KeyIndexMonotone n.val (fullChain G bs tl) ∧
     KeyIndexMonotone n.val (fullChain G bs tl)) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : max 5 5 + (1#u64 : U64).val ≤ (5#u64 : U64).val + 1 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL', hClk,
    wit_validate_deployed_k, wit_strip_sigs, rfl, rfl, rfl, wit_attestsK, wit_held_chain,
    wit_adm_fullChain, hDeep,
    symbolic_rust_deployed_k_agreement hn hq witDeployCryptoD () () hG wit_sigOn_G wit_sigOn_G
      witDeploySym256 witDeploySym256.hVerify256
      wit256_hClock hBudget hL' hClk hClk wit_validate_deployed_k wit_validate_deployed_k
      wit_strip_sigs wit_strip_sigs rfl rfl rfl rfl rfl rfl wit_attestsK wit_attestsK
      wit_held_chain wit_held_chain wit_adm_fullChain wit_adm_fullChain hDeep hDeep⟩

/-- Joint non-vacuity witness for #4 `thm_symbolic_rust_deployed_sched_agreement`. -/
theorem thm_symbolic_rust_deployed_sched_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let era : U64 := 6#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let Controlled : Nat → Nat → Prop := fun _ _ => False
    let Stolen : Nat → Nat → Nat → Prop := fun _ _ _ => False
    let G := wit256G
    let R := 5
    let R' := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (0 < era.val) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    (cfg.exposed = schedExposed n.val (fun s => s / era.val) Controlled Stolen) ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (max R R' + Δ.val ≤ now.val + φ) ∧
    (validate_deployed_sched witDeployCryptoD n era now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    AttestsSched witDeployCryptoD () n q era G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h ∧
     (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex) ∧
     (∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex)) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hera : 0 < (6#u64 : U64).val := by decide
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hExp : witDeploySym256.exposed = schedExposed (2#u64 : U64).val (fun s => s / (6#u64 : U64).val)
      (fun _ _ => False) (fun _ _ _ => False) := by
    funext s r; simp [witDeploySym256, schedExposed]
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : max 5 5 + (1#u64 : U64).val ≤ (5#u64 : U64).val + 1 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, hera, hG, wit_sigOn_G, hExp, wit256_hClock, hBudget, hL', hClk,
    wit_validate_deployed_sched, wit_strip_sigs, rfl, rfl, wit_attestsSched, wit_held_chain,
    wit_adm_fullChain, hDeep,
    symbolic_rust_deployed_sched_agreement hn hq hera witDeployCryptoD () () hG wit_sigOn_G wit_sigOn_G
      witDeploySym256 witDeploySym256.hVerify256
      hExp wit256_hClock hBudget hL' hClk hClk wit_validate_deployed_sched wit_validate_deployed_sched
      wit_strip_sigs wit_strip_sigs rfl rfl rfl rfl wit_attestsSched wit_attestsSched
      wit_held_chain wit_held_chain wit_adm_fullChain wit_adm_fullChain hDeep hDeep⟩

/-- Joint non-vacuity witness for #5 `thm_symbolic_rust_deployed_sched_loss_agreement`. -/
theorem thm_symbolic_rust_deployed_sched_loss_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let era : U64 := 6#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let G := wit256G
    let R := 5
    let R' := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (max R R' + Δ.val ≤ now.val + φ) ∧
    (validate_deployed_sched witDeployCryptoD n era now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    AttestsSched witDeployCryptoD () n q era G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : max 5 5 + (1#u64 : U64).val ≤ (5#u64 : U64).val + 1 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL', hClk,
    wit_validate_deployed_sched, wit_strip_sigs, rfl, rfl, wit_attestsSched, wit_held_chain,
    wit_adm_fullChain, hDeep,
    symbolic_rust_deployed_sched_loss_agreement hn hq witDeployCryptoD () () hG wit_sigOn_G wit_sigOn_G
      witDeploySym256 witDeploySym256.hVerify256
      wit256_hClock hBudget hL' hClk hClk wit_validate_deployed_sched wit_validate_deployed_sched
      wit_strip_sigs wit_strip_sigs rfl rfl rfl rfl wit_attestsSched wit_attestsSched
      wit_held_chain wit_held_chain wit_adm_fullChain wit_adm_fullChain hDeep hDeep⟩

/-- Joint non-vacuity witness for #6 `thm_symbolic_rust_deployed_lock_loss_agreement`. -/
theorem thm_symbolic_rust_deployed_lock_loss_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let G := wit256G
    let R := 5
    let R' := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (max R R' + Δ.val ≤ now.val + φ) ∧
    (validate_deployed_lock witDeployCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    (witDeployCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witDeployCryptoD () n q G sG bs stO gO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → cfg.Adm B) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : max 5 5 + (1#u64 : U64).val ≤ (5#u64 : U64).val + 1 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL', hClk,
    wit_validate_deployed_lock, wit_strip_sigs, rfl, rfl, rfl, wit_attestsLock, wit_held_chain,
    wit_adm_fullChain, hDeep,
    symbolic_rust_deployed_lock_loss_agreement hn hq witDeployCryptoD () () hG wit_sigOn_G wit_sigOn_G
      witDeploySym256 witDeploySym256.hVerify256
      wit256_hClock hBudget hL' hClk hClk wit_validate_deployed_lock wit_validate_deployed_lock
      wit_strip_sigs wit_strip_sigs rfl rfl rfl rfl rfl rfl wit_attestsLock wit_attestsLock
      wit_held_chain wit_held_chain wit_adm_fullChain wit_adm_fullChain hDeep hDeep⟩

/-- Joint non-vacuity witness for #7 `thm_symbolic_rust_deployed_no_early_signing`. -/
theorem thm_symbolic_rust_deployed_no_early_signing_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let G := wit256G
    let R := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let now : U64 := 5#u64
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let B := wit256B1_M
    let r := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val ≤ ℓ + 1) ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (validate_deployed witDeployCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witDeployCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witDeployCryptoD.cert_state () cert = ok stO) ∧
    AttestsCore witDeployCryptoD () n q G sG bs stO ts ∧
    SymHeldRustChainAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R bs suffix ∧
    (∀ B0 ∈ fullChain G bs tl, B0 ≠ toModelBlock G → cfg.Adm B0) ∧
    (B ∈ fullChain G bs tl) ∧
    (B ≠ toModelBlock G) ∧
    (B ∈ traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
      (symKeyOf n.val) cfg.events r) ∧
    (B.slot ≤ r + ℓ) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL : (2#u64 : U64).val ≤ 1 + 1 := by decide
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hB : wit256B1_M ∈ fullChain wit256G wit256Bs wit256Tl := by rw [wit_fullChain_eq]; simp
  have hBG : wit256B1_M ≠ toModelBlock wit256G := by
    intro h; change wit256B1_M = wit256G_M at h; rw [wit256B1_M_eq, wit256G_M_eq] at h; cases h
  have hr : wit256B1_M ∈ traceLog256 witDeploySym256.h256
      (OccPreimages256 witDeploySym256.events witDeploySym256.gidSeed (toModelBlock wit256G) witDeploySym256.extra)
      (symKeyOf (2#u64 : U64).val) witDeploySym256.events 1 := by
    simp only [witDeploySym256, traceLog256, wit256Events, List.filterMap_cons, List.filterMap_nil,
      List.mem_toFinset]
    have hSigns : EventSignsBlock256 wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅)
        (symKeyOf 2) wit256Ev1 wit256B1_M :=
      ⟨rfl, wit256SigG_term, Or.inr (Or.inl ⟨1, wit256Ev1, by simp [wit256Events], rfl⟩),
        by change wit256B1_M.id = hashToNat (wit256H256 wit256B1Pre); rw [wit256B1_M_eq, wit256H256_B1Pre, hashToNat_wit1],
        by change Option.some (hashToNat (wit256H256 wit256B1Pre)) = _; rw [wit256H256_B1Pre, hashToNat_wit1, wit256B1_M_eq]⟩
    have hEv1 : eventBlock256? wit256H256 (OccPreimages256 wit256Events 0 wit256G_M ∅) (symKeyOf 2) wit256Ev1 =
        Option.some wit256B1_M := by
      dsimp only [eventBlock256?]
      rw [dif_pos ⟨wit256B1_M, hSigns⟩]
      congr 1
      obtain ⟨_, pSig, hpPre, hBId, hDig⟩ := Classical.choose_spec ⟨wit256B1_M, hSigns⟩
      have hId1 : (Classical.choose ⟨wit256B1_M, hSigns⟩).id = 1 := by
        simp only [wit256Ev1, msgDigest256, wit256H256_B1Pre, hashToNat_wit1, Option.some.injEq] at hDig
        exact hDig.symm
      have hPreEq := wit256_h256InjOn hpPre
        (Or.inr (Or.inl ⟨1, wit256Ev1, by simp [wit256Events], rfl⟩))
        (hashToNat_inj (by rw [← hBId, hId1, wit256H256_B1Pre, hashToNat_wit1]))
      simp only [wit256B1Pre, blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hPreEq
      obtain ⟨_, hSl, hHt, hPv, _, hCh, hKi⟩ := hPreEq
      have hPv' : (Classical.choose ⟨wit256B1_M, hSigns⟩).prev = wit256B1_M.prev := by
        cases h1 : (Classical.choose ⟨wit256B1_M, hSigns⟩).prev <;>
          simp [optNatTerm, h1, wit256B1_M_eq] at hPv ⊢
        exact hPv
      have hBEq : Classical.choose ⟨wit256B1_M, hSigns⟩ = wit256B1_M := by
        have hId' : (Classical.choose ⟨wit256B1_M, hSigns⟩).id = wit256B1_M.id := by
          rw [hId1, wit256B1_M_eq]
        cases hChB : Classical.choose ⟨wit256B1_M, hSigns⟩
        rw [hChB] at hSl hHt hPv' hId' hCh hKi
        rw [wit256B1_M_eq] at hSl hHt hPv' hId' hCh hKi ⊢
        dsimp only at hSl hHt hPv' hId' hCh hKi
        cases hSl; cases hHt; cases hPv'; cases hId'; cases hCh; cases hKi; rfl
      exact hBEq
    rw [show toModelBlock wit256G = wit256G_M from rfl,
      show (2#u64 : U64).val = 2 from rfl, hEv1]
    simp
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL, hL',
    wit_validate_deployed, wit_strip_sigs, rfl, rfl, wit_attestsCore, wit_held_chain,
    wit_adm_fullChain, hB, hBG, hr,
    symbolic_rust_deployed_no_early_signing hn hq witDeployCryptoD () hG wit_sigOn_G witDeploySym256
      wit256_hClock hBudget hL hL' wit_validate_deployed wit_strip_sigs rfl rfl
      wit_attestsCore wit_held_chain wit_adm_fullChain hB hBG hr⟩

/-! ## Witness 8: `thm_symbolic_rust_select_chain_timed_safety_finality` (`n = 2`, `t = 4 < t' = 5`, lengths `5` and `6`, `k = 1`) -/

private def witRunChainM : Nat → MoltPetit.Model.Chain
  | 0 => [wit256G_M]
  | 1 => [wit256G_M, wit256B1_M]
  | 2 => [wit256G_M, wit256B1_M, wit256B2_M]
  | 3 => [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M]
  | 4 => [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M, wit256B4_M]
  | _ => [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M, wit256B4_M, wit256B5_M]

private def witRunChainR : Nat → molt_petit.Chain
  | 0 => .Cons wit256G .Nil
  | 1 => .Cons wit256G (.Cons wit256B1 .Nil)
  | 2 => .Cons wit256G (.Cons wit256B1 (.Cons wit256B2 .Nil))
  | 3 => .Cons wit256G (.Cons wit256B1 (.Cons wit256B2 (.Cons wit256B3 .Nil)))
  | 4 => .Cons wit256G (.Cons wit256B1 (.Cons wit256B2 (.Cons wit256B3 (.Cons wit256B4 .Nil))))
  | _ => .Cons wit256G (.Cons wit256B1 (.Cons wit256B2 (.Cons wit256B3 (.Cons wit256B4 (.Cons wit256B5 .Nil)))))

private lemma witRunChain_toModel (s : Nat) :
    toModelChain (witRunChainR s) = witRunChainM s := by
  rcases s with _ | _ | _ | _ | _ | s <;> rfl

private lemma witRunChain_valid {s : Nat} (hs : 1 ≤ s) (hs5 : s ≤ 5) :
    MoltPetit.Model.validChain 2 (witRunChainM s) = true := by
  rcases s with _ | _ | _ | _ | _ | _ | s
  · omega
  · simp only [witRunChainM, wit256G_M_eq, wit256B1_M_eq]; decide
  · simp only [witRunChainM, wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq]; decide
  · simp only [witRunChainM, wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq, wit256B3_M_eq]; decide
  · simp only [witRunChainM, wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq, wit256B3_M_eq, wit256B4_M_eq]; decide
  · simp only [witRunChainM, wit256G_M_eq, wit256B1_M_eq, wit256B2_M_eq, wit256B3_M_eq, wit256B4_M_eq, wit256B5_M_eq]; decide
  · omega

private lemma witRunChain_adm {s : Nat} :
    ∀ B ∈ witRunChainM s, B = wit256G_M ∨ (wit256Adm B ∧ True) := by
  match s with
  | 0 => intro B hB; simp only [witRunChainM, List.mem_singleton] at hB; subst hB; exact Or.inl rfl
  | 1 => intro B hB; simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨Or.inl rfl, trivial⟩
  | 2 => intro B hB; simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr ⟨Or.inl rfl, trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
  | 3 => intro B hB; simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr ⟨Or.inl rfl, trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
  | 4 => intro B hB; simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl | rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr ⟨Or.inl rfl, trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
         · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), trivial⟩
  | _ + 5 => intro B hB; simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
             rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
             · exact Or.inl rfl
             · exact Or.inr ⟨Or.inl rfl, trivial⟩
             · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
             · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
             · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), trivial⟩
             · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), trivial⟩

private lemma witRunChain_tip_slot {s : Nat} (hs : s ≤ 5) :
    tipSlotD (witRunChainM s) = s := by
  match s with
  | 0 => simp [tipSlotD, witRunChainM, wit256G_M_eq]
  | 1 => simp [tipSlotD, witRunChainM, wit256B1_M_eq]
  | 2 => simp [tipSlotD, witRunChainM, wit256B2_M_eq]
  | 3 => simp [tipSlotD, witRunChainM, wit256B3_M_eq]
  | 4 => simp [tipSlotD, witRunChainM, wit256B4_M_eq]
  | 5 => simp [tipSlotD, witRunChainM, wit256B5_M_eq]
  | _ + 6 => omega

private lemma witRunChain_head {s : Nat} :
    (witRunChainM s).head? = some wit256G_M := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private lemma witRunChain_len {s : Nat} (hs : s ≤ 5) :
    (witRunChainM s).length = s + 1 := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => omega

private lemma witRunChain_sel {s : Nat} (hs : s ≤ 4) :
    sel 2 0 (s + 1) (ModeSpec.plain 2) wit256G_M wit256Adm (witRunChainM s) (witRunChainM (s + 1)) =
      witRunChainM (s + 1) := by
  rw [sel, if_pos]
  refine ⟨witRunChain_valid (by omega) (by omega), rfl, witRunChain_head,
    fun B hB => witRunChain_adm B hB, ?_, ?_, ?_, ?_⟩
  · rw [witRunChain_tip_slot (by omega)]
  · rw [witRunChain_tip_slot (by omega)]
  · intro _ _; rw [witRunChain_tip_slot (by omega)]; omega
  · left; rw [witRunChain_len (by omega), witRunChain_len (by omega)]; omega

def witSafetyRun256 :
    SymbolicSafetyRun256 (2#u64 : U64).val
      (toModelMode256 (2#u64 : U64).val (fun _ => 0) .Plain) (0#u64 : U64).val where
  Owner := Fin 2
  ownerOf i := if h : i < 2 then Option.some ⟨i, h⟩ else Option.none
  gidSeed := 0
  gRand := 0
  h256 := wit256H256
  extra := ∅
  Adm := wit256Adm
  exposed := fun _ _ => False
  offline := fun s => 6 ≤ s
  events := wit256Events
  K := 1
  σ_t := 0
  δ_t := 0
  d_net := 0
  pre := fun _ s => s
  post := fun _ s => s
  newId := fun _ s => s
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := fun _ _ => []
  recvPost := fun _ s => if 1 ≤ s ∧ s ≤ 5 then [witRunChainM s] else []
  postChain := fun _ s => witRunChainM s
  hPostZero := fun _ => by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]; rfl
  hPostSucc := fun _ s => by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    have hG : genesisBlock (mkGenesisId256 wit256H256 0) = wit256G_M := by
      rw [hm]; exact wit256G_M_eq_genesis0.symm
    rcases Nat.lt_or_ge s 5 with hs5 | hs5
    · have hCond : 1 ≤ s + 1 ∧ s + 1 ≤ 5 := ⟨by omega, by omega⟩
      simp only [hCond, and_self, ↓reduceIte, List.foldl_nil, List.foldl_cons, toModelMode256, hG]
      exact (witRunChain_sel (by omega)).symm
    · have hNot : ¬ (1 ≤ s + 1 ∧ s + 1 ≤ 5) := by omega
      simp only [hNot, ↓reduceIte, List.foldl_nil]
      rcases s with _ | _ | _ | _ | _ | s
      · omega
      · omega
      · omega
      · omega
      · omega
      · rfl
  hAdmFormed := fun B hB => by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    exact wit256_adm_formed hB
  hValidEv := fun r k => by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    exact wit256_validEv r k
  h256Inj := by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    exact wit256_h256InjOn
  h256Pre := by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    exact wit256_h256Pre
  hT := by decide
  hPreLo := fun _ _ _ => by omega
  hPreHi := fun _ _ _ => by omega
  hPostHi := fun _ _ _ => by omega
  hRecvPreSigned := fun _ _ _ _ hMem => by simp at hMem
  hRecvPostSigned := by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    intro p s c hs hMem B hB hNeG
    split_ifs at hMem with hCond
    · simp only [List.mem_singleton] at hMem; subst hMem
      have hB' : B = wit256G_M ∨ B = wit256B1_M ∨ B = wit256B2_M ∨ B = wit256B3_M ∨
          B = wit256B4_M ∨ B = wit256B5_M := by
        rcases s with _ | _ | _ | _ | _ | _ | s <;>
          simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
        all_goals tauto
      rcases hB' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hNeG
      · refine ⟨hNeG, wit256SigG_term, .hash wit256B1Pre, 0,
          Or.inr (Or.inl ⟨1, wit256Ev1, by simp [wit256Events], rfl⟩),
          by change 1 = hashToNat (wit256H256 wit256B1Pre); rw [wit256H256_B1Pre, hashToNat_wit1],
          by change Option.some (hashToNat (wit256H256 wit256B1Pre)) = _; rw [wit256H256_B1Pre, hashToNat_wit1, wit256B1_M_eq],
          Derivable.pub (Or.inr ⟨1, by omega, wit256Ev1, by simp [wit256Events], rfl⟩)⟩
      · have hs2 : 2 ≤ s := by
          rcases s with _ | _ | s <;> [omega; simp [witRunChainM] at hB; omega]
          rcases hB with h | h <;> [rw [wit256G_M_eq, wit256B2_M_eq] at h; rw [wit256B1_M_eq, wit256B2_M_eq] at h] <;> cases h
        refine ⟨hNeG, wit256Sig1_term, .hash wit256B2Pre, 0,
          Or.inr (Or.inl ⟨2, wit256Ev2, by simp [wit256Events], rfl⟩),
          by change 2 = hashToNat (wit256H256 wit256B2Pre); rw [wit256H256_B2Pre, hashToNat_wit2],
          by change Option.some (hashToNat (wit256H256 wit256B2Pre)) = _; rw [wit256H256_B2Pre, hashToNat_wit2, wit256B2_M_eq],
          Derivable.pub (Or.inr ⟨2, by omega, wit256Ev2, by simp [wit256Events], rfl⟩)⟩
      · have hs3 : 3 ≤ s := by
          rcases s with _ | _ | _ | s <;> try omega
          · simp [witRunChainM] at hB; rcases hB with h | h <;> [rw [wit256G_M_eq, wit256B3_M_eq] at h; rw [wit256B1_M_eq, wit256B3_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h <;> [rw [wit256G_M_eq, wit256B3_M_eq] at h; rw [wit256B1_M_eq, wit256B3_M_eq] at h; rw [wit256B2_M_eq, wit256B3_M_eq] at h] <;> cases h
        refine ⟨hNeG, wit256Sig2_term, .hash wit256B3Pre, 0,
          Or.inr (Or.inl ⟨3, wit256Ev3, by simp [wit256Events], rfl⟩),
          by change 3 = hashToNat (wit256H256 wit256B3Pre); rw [wit256H256_B3Pre, hashToNat_wit3],
          by change Option.some (hashToNat (wit256H256 wit256B3Pre)) = _; rw [wit256H256_B3Pre, hashToNat_wit3, wit256B3_M_eq],
          Derivable.pub (Or.inr ⟨3, by omega, wit256Ev3, by simp [wit256Events], rfl⟩)⟩
      · have hs4 : 4 ≤ s := by
          rcases s with _ | _ | _ | _ | s <;> try omega
          · simp [witRunChainM] at hB; rcases hB with h | h <;> [rw [wit256G_M_eq, wit256B4_M_eq] at h; rw [wit256B1_M_eq, wit256B4_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h <;> [rw [wit256G_M_eq, wit256B4_M_eq] at h; rw [wit256B1_M_eq, wit256B4_M_eq] at h; rw [wit256B2_M_eq, wit256B4_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h | h <;> [rw [wit256G_M_eq, wit256B4_M_eq] at h; rw [wit256B1_M_eq, wit256B4_M_eq] at h; rw [wit256B2_M_eq, wit256B4_M_eq] at h; rw [wit256B3_M_eq, wit256B4_M_eq] at h] <;> cases h
        refine ⟨hNeG, wit256Sig3_term, .hash wit256B4Pre, 0,
          Or.inr (Or.inl ⟨4, wit256Ev4, by simp [wit256Events], rfl⟩),
          by change 4 = hashToNat (wit256H256 wit256B4Pre); rw [wit256H256_B4Pre, hashToNat_wit4],
          by change Option.some (hashToNat (wit256H256 wit256B4Pre)) = _; rw [wit256H256_B4Pre, hashToNat_wit4, wit256B4_M_eq],
          Derivable.pub (Or.inr ⟨4, by omega, wit256Ev4, by simp [wit256Events], rfl⟩)⟩
      · have hs5 : 5 ≤ s := by
          rcases s with _ | _ | _ | _ | _ | s <;> try omega
          · simp [witRunChainM] at hB; rcases hB with h | h <;> [rw [wit256G_M_eq, wit256B5_M_eq] at h; rw [wit256B1_M_eq, wit256B5_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h <;> [rw [wit256G_M_eq, wit256B5_M_eq] at h; rw [wit256B1_M_eq, wit256B5_M_eq] at h; rw [wit256B2_M_eq, wit256B5_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h | h <;> [rw [wit256G_M_eq, wit256B5_M_eq] at h; rw [wit256B1_M_eq, wit256B5_M_eq] at h; rw [wit256B2_M_eq, wit256B5_M_eq] at h; rw [wit256B3_M_eq, wit256B5_M_eq] at h] <;> cases h
          · simp [witRunChainM] at hB; rcases hB with h | h | h | h | h <;> [rw [wit256G_M_eq, wit256B5_M_eq] at h; rw [wit256B1_M_eq, wit256B5_M_eq] at h; rw [wit256B2_M_eq, wit256B5_M_eq] at h; rw [wit256B3_M_eq, wit256B5_M_eq] at h; rw [wit256B4_M_eq, wit256B5_M_eq] at h] <;> cases h
        refine ⟨hNeG, wit256Sig4_term, .hash wit256B5Pre, 0,
          Or.inr (Or.inl ⟨5, wit256Ev5, by simp [wit256Events], rfl⟩),
          by change 5 = hashToNat (wit256H256 wit256B5Pre); rw [wit256H256_B5Pre, hashToNat_wit5],
          by change Option.some (hashToNat (wit256H256 wit256B5Pre)) = _; rw [wit256H256_B5Pre, hashToNat_wit5, wit256B5_M_eq],
          Derivable.pub (Or.inr ⟨5, by omega, wit256Ev5, by simp [wit256Events], rfl⟩)⟩
    · simp at hMem
  hCustody := by
    intro r k _ _ _ _ _ _
    rcases wit256Events_get k with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      · left; exact ⟨by change (wit256Events r)[k].honest = true; rw [h]; rfl, fun f => f⟩
  hHonestProd := by
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm, ← wit256G_M_eq_genesis0]
    intro r k B
    dsimp only
    intro hSign hAdm _ _ _
    have hProd : ∀ (s : Nat), 1 ≤ s → s ≤ 5 →
        safetyProduced 2 0 (toModelMode256 2 (fun _ => 0) .Plain) wit256G_M wit256Adm
          (fun s => 6 ≤ s) (fun i => if h : i < 2 then some (⟨i, h⟩ : Fin 2) else none)
          (fun _ s => s) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => []) (fun _ s => witRunChainM s)
          (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) s =
        some (match s with
          | 1 => wit256B1_M | 2 => wit256B2_M | 3 => wit256B3_M
          | 4 => wit256B4_M | _ => wit256B5_M) := by
      intro s hs1 hs5
      unfold safetyProduced safetyPreChain
      have hOff : ¬ (6 ≤ s) := by omega
      have hlt : producerForSlot 2 s < 2 := Nat.mod_lt s (by decide)
      have hOw : (if h : producerForSlot 2 s < 2 then some (⟨producerForSlot 2 s, h⟩ : Fin 2) else none) =
          some (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) := by
        rw [dif_pos hlt]; rfl
      rw [if_pos ⟨hs1, hOff, hOw⟩]
      simp only [List.foldl_nil, produceBlock?, producerForSlot, ↓reduceIte]
      dsimp only [toModelMode256, ModeSpec.plain]
      match s with
      | 0 => omega
      | 1 =>
        have hTip : List.getLast? (witRunChainM 0) = some wit256G_M := rfl
        have hNext : nextBlock 1 1 0 0 wit256G_M = wit256B1_M := by
          simp [nextBlock, wit256G_M_eq, wit256B1_M_eq]
        have hv1 : validChain 2 (witRunChainM 0 ++ [wit256B1_M]) = true :=
          witRunChain_valid (s := 1) (by decide) (by decide)
        change (match List.getLast? (witRunChainM 0) with
          | none => none
          | some tip => if validChain 2 (witRunChainM 0 ++ [nextBlock 1 1 0 0 tip]) = true
              then some (nextBlock 1 1 0 0 tip) else none) = some wit256B1_M
        rw [hTip]; dsimp only; rw [hNext, if_pos hv1]
      | 2 =>
        have hTip : List.getLast? (witRunChainM 1) = some wit256B1_M := rfl
        have hNext : nextBlock 2 2 0 0 wit256B1_M = wit256B2_M := by
          simp [nextBlock, wit256B1_M_eq, wit256B2_M_eq]
        have hv2 : validChain 2 (witRunChainM 1 ++ [wit256B2_M]) = true :=
          witRunChain_valid (s := 2) (by decide) (by decide)
        change (match List.getLast? (witRunChainM 1) with
          | none => none
          | some tip => if validChain 2 (witRunChainM 1 ++ [nextBlock 2 2 0 0 tip]) = true
              then some (nextBlock 2 2 0 0 tip) else none) = some wit256B2_M
        rw [hTip]; dsimp only; rw [hNext, if_pos hv2]
      | 3 =>
        have hTip : List.getLast? (witRunChainM 2) = some wit256B2_M := rfl
        have hNext : nextBlock 3 3 0 0 wit256B2_M = wit256B3_M := by
          simp [nextBlock, wit256B2_M_eq, wit256B3_M_eq]
        have hv3 : validChain 2 (witRunChainM 2 ++ [wit256B3_M]) = true :=
          witRunChain_valid (s := 3) (by decide) (by decide)
        change (match List.getLast? (witRunChainM 2) with
          | none => none
          | some tip => if validChain 2 (witRunChainM 2 ++ [nextBlock 3 3 0 0 tip]) = true
              then some (nextBlock 3 3 0 0 tip) else none) = some wit256B3_M
        rw [hTip]; dsimp only; rw [hNext, if_pos hv3]
      | 4 =>
        have hTip : List.getLast? (witRunChainM 3) = some wit256B3_M := rfl
        have hNext : nextBlock 4 4 0 0 wit256B3_M = wit256B4_M := by
          simp [nextBlock, wit256B3_M_eq, wit256B4_M_eq]
        have hv4 : validChain 2 (witRunChainM 3 ++ [wit256B4_M]) = true :=
          witRunChain_valid (s := 4) (by decide) (by decide)
        change (match List.getLast? (witRunChainM 3) with
          | none => none
          | some tip => if validChain 2 (witRunChainM 3 ++ [nextBlock 4 4 0 0 tip]) = true
              then some (nextBlock 4 4 0 0 tip) else none) = some wit256B4_M
        rw [hTip]; dsimp only; rw [hNext, if_pos hv4]
      | 5 =>
        have hTip : List.getLast? (witRunChainM 4) = some wit256B4_M := rfl
        have hNext : nextBlock 5 5 0 0 wit256B4_M = wit256B5_M := by
          simp [nextBlock, wit256B4_M_eq, wit256B5_M_eq]
        have hv5 : validChain 2 (witRunChainM 4 ++ [wit256B5_M]) = true :=
          witRunChain_valid (s := 5) (by decide) (by decide)
        change (match List.getLast? (witRunChainM 4) with
          | none => none
          | some tip => if validChain 2 (witRunChainM 4 ++ [nextBlock 5 5 0 0 tip]) = true
              then some (nextBlock 5 5 0 0 tip) else none) = some wit256B5_M
        rw [hTip]; dsimp only; rw [hNext, if_pos hv5]
      | _ + 6 => omega
    rcases wit256Events_get k with ⟨rfl, hEv⟩ | ⟨rfl, hEv⟩ | ⟨rfl, hEv⟩ | ⟨rfl, hEv⟩ | ⟨rfl, hEv⟩
    · have hBeq := (wit256_ev_eq_block _ (by rw [hEv]; tauto) hAdm hSign).1 hEv
      subst hBeq; exact ⟨⟨1, by decide⟩, 1, 1, hProd 1 (by decide) (by decide), le_rfl, le_rfl, rfl⟩
    · have hBeq := (wit256_ev_eq_block _ (by rw [hEv]; tauto) hAdm hSign).2.1 hEv
      subst hBeq; exact ⟨⟨0, by decide⟩, 2, 2, hProd 2 (by decide) (by decide), le_rfl, le_rfl, rfl⟩
    · have hBeq := (wit256_ev_eq_block _ (by rw [hEv]; tauto) hAdm hSign).2.2.1 hEv
      subst hBeq; exact ⟨⟨1, by decide⟩, 3, 3, hProd 3 (by decide) (by decide), le_rfl, le_rfl, rfl⟩
    · have hBeq := (wit256_ev_eq_block _ (by rw [hEv]; tauto) hAdm hSign).2.2.2.1 hEv
      subst hBeq; exact ⟨⟨0, by decide⟩, 4, 4, hProd 4 (by decide) (by decide), le_rfl, le_rfl, rfl⟩
    · have hBeq := (wit256_ev_eq_block _ (by rw [hEv]; tauto) hAdm hSign).2.2.2.2 hEv
      subst hBeq; exact ⟨⟨1, by decide⟩, 5, 5, hProd 5 (by decide) (by decide), le_rfl, le_rfl, rfl⟩

private lemma witBlock_inj {a b : molt_petit.Block} (h : toModelBlock a = toModelBlock b) : a = b := by
  rcases a with ⟨s1, h1, p1, i1, c1, k1⟩; rcases b with ⟨s2, h2, p2, i2, c2, k2⟩
  simp only [toModelBlock, MoltPetit.Model.Block.mk.injEq] at h
  rcases h with ⟨hsl, hht, hpv, hid, hch, hki⟩
  have hsl' := UScalar.eq_of_val_eq hsl; have hht' := UScalar.eq_of_val_eq hht
  have hki' := UScalar.eq_of_val_eq hki; have hid' := hashToNat_inj hid
  have hch' := hashToNat_inj hch
  have hpv' : p1 = p2 := by
    cases p1 <;> cases p2 <;> simp at hpv ⊢; exact hashToNat_inj hpv
  subst hsl'; subst hht'; subst hpv'; subst hid'; subst hch'; subst hki'; rfl

private lemma witChain_inj : ∀ {c₁ c₂ : molt_petit.Chain}, toModelChain c₁ = toModelChain c₂ → c₁ = c₂
  | .Nil, .Nil, _ => rfl
  | .Nil, .Cons _ _, h => by simp [toModelChain] at h
  | .Cons _ _, .Nil, h => by simp [toModelChain] at h
  | .Cons b₁ tl₁, .Cons b₂ tl₂, h => by
    simp only [toModelChain, List.cons.injEq] at h
    rw [witBlock_inj h.1, witChain_inj h.2]

private lemma witRunChain_ov {s : Nat} (hs : s ≤ 5) :
    ChainNoOverflow256 2#u64 (toModelChain (witRunChainR s)) := by
  rw [witRunChain_toModel]
  refine ⟨by match s with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [witRunChainM]; scalar_tac
    | _ + 6 => omega, fun B hB => ?_⟩
  match s with
  | 0 => simp only [witRunChainM, List.mem_singleton] at hB; subst hB
         rw [wit256G_M_eq]; constructor <;> scalar_tac
  | 1 => simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl <;>
           first | (rw [wit256G_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B1_M_eq]; constructor <;> scalar_tac)
  | 2 => simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl <;>
           first | (rw [wit256G_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B1_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B2_M_eq]; constructor <;> scalar_tac)
  | 3 => simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl | rfl <;>
           first | (rw [wit256G_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B1_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B2_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B3_M_eq]; constructor <;> scalar_tac)
  | 4 => simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl | rfl | rfl <;>
           first | (rw [wit256G_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B1_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B2_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B3_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B4_M_eq]; constructor <;> scalar_tac)
  | 5 => simp only [witRunChainM, List.mem_cons, List.not_mem_nil, or_false] at hB
         rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
           first | (rw [wit256G_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B1_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B2_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B3_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B4_M_eq]; constructor <;> scalar_tac)
                 | (rw [wit256B5_M_eq]; constructor <;> scalar_tac)
  | _ + 6 => omega

private lemma wit_select_step (s : Nat) (hs : s ≤ 4) (sp1 : U64) (hsp1 : sp1.val = s + 1) :
    molt_petit.select_chain_list 2#u64 0#u64 sp1 .Plain wit256G (witRunChainR s)
      (.CCons (witRunChainR (s + 1)) .CNil) = ok (witRunChainR (s + 1)) := by
  have hnMax : 2 * (2#u64 : U64).val + 2 ≤ U64.max := by scalar_tac
  obtain ⟨res, hres, hM⟩ := select_chain_list_equiv (n := 2#u64) (delta := 0#u64)
    (now := sp1) (mode := .Plain) (rosterGen := fun _ => 0)
    (Adm := wit256Adm) (by decide) hnMax (fun _ h => nomatch h)
    (.CCons (witRunChainR (s + 1)) .CNil) (witRunChainR s)
    (Or.inr (by rw [hsp1]; scalar_tac))
    (fun c hc B hB => by
      simp only [toChainList, List.mem_singleton] at hc; subst hc
      rw [witRunChain_toModel] at hB
      exact witRunChain_adm B hB)
    (witRunChain_ov (s := s) (by omega)).1
  have hG_eq : toModelBlock wit256G = wit256G_M := rfl
  have h0val : (↑(0#u64 : U64) : Nat) = 0 := rfl
  have h2val : (↑(2#u64 : U64) : Nat) = 2 := rfl
  simp only [toChainList, List.map_cons, List.map_nil, toModelMode, hG_eq, hsp1, h0val, h2val,
    witRunChain_toModel, List.foldl_cons, List.foldl_nil] at hM
  change toModelChain res =
    sel 2 0 (s + 1) (ModeSpec.plain 2) wit256G_M wit256Adm (witRunChainM s) (witRunChainM (s + 1)) at hM
  rw [witRunChain_sel hs] at hM
  rw [← witRunChain_toModel (s + 1)] at hM
  have hEq := witChain_inj hM
  subst hEq
  exact hres

def witSafetyExec256 :
    @SymbolicRustSafetyTimedExecution 2#u64 0#u64 .Plain (fun _ => 0) witSafetyRun256 wit256G 6 where
  hG := by
    change genesisBlock (mkGenesisId256 wit256H256 0) = wit256G_M
    have hm : mkGenesisId256 wit256H256 0 = 0 := by
      simp only [mkGenesisId256, ← wit256G_M_eq_genesis0]
      change hashToNat (wit256H256 wit256GPre) = 0; rw [wit256H256_GPre, hashToNat_wit0]
    rw [hm]; exact wit256G_M_eq_genesis0.symm
  recvPreRust := fun _ _ => .CNil
  recvPostRust := fun _ s => if 1 ≤ s ∧ s ≤ 5 then .CCons (witRunChainR s) .CNil else .CNil
  hRecvPre := fun _ _ _ => rfl
  hRecvPost := fun _ s _ => by
    simp only [witSafetyRun256]
    split_ifs <;> simp [toChainList256, witRunChain_toModel]
  hPreAdm := fun _ _ _ _ hc => by simp [toChainList256] at hc
  hPostAdm := fun _ s _ c hc B hB => by
    split_ifs at hc with hCond
    · simp only [toChainList256, List.mem_singleton] at hc; subst hc
      rw [witRunChain_toModel] at hB
      exact witRunChain_adm B hB
    · simp [toChainList256] at hc
  rustPre := fun _ s => witRunChainR (s - 1)
  rustPost := fun _ s => witRunChainR s
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 hs hsu => by
    rw [molt_petit.select_chain_list]
    rfl
  hStepPost := fun _ s sp1 hs hsp1 => by
    simp only [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge s 5 with hs5 | hs5
    · have hCond : 1 ≤ s + 1 ∧ s + 1 ≤ 5 := ⟨by omega, by omega⟩
      simp only [hCond, and_self, ↓reduceIte]
      exact wit_select_step s (by omega) sp1 hsp1
    · have hNot : ¬ (1 ≤ s + 1 ∧ s + 1 ≤ 5) := by omega
      simp only [hNot, ↓reduceIte]
      rw [molt_petit.select_chain_list]
      have hs5_eq : s = 5 := by omega
      subst hs5_eq
      rfl

/-- Concrete non-vacuity witness for `thm_symbolic_rust_select_chain_timed_safety_finality`
(with `n = 2`, `t = 4 < t' = 5`, compared chain lengths `5` and `6`, `k = 1`). -/
theorem symbolic_safety_run256_nonvacuous :
    ∃ (n delta : U64) (mode : molt_petit.SelectMode) (rosterGen : Nat → Nat)
      (ℓ φ : Nat)
      (r : SymbolicSafetyRun256 n.val (toModelMode256 n.val rosterGen mode) delta.val)
      (g : molt_petit.Block) (H : Nat)
      (exec : SymbolicRustSafetyTimedExecution r g H)
      (v : r.Owner) (t t' k : Nat),
      1 ≤ n.val ∧ 2 * n.val + 2 ≤ U64.max ∧
      (∀ era, mode = .Sched era → 0 < era.val) ∧
      H + 1 + n.val ≤ U64.max ∧
      delta.val + 1 ≤ φ ∧
      ExposureBounded n.val ℓ φ r.exposed ∧
      n.val + maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤ MoltPetit.Model.quorum n.val + ℓ ∧
      t < t' ∧ t ≤ t' ∧ t' ≤ H ∧
      k + n.val < (toModelChain (exec.rustPost v t)).length := by
  refine ⟨2#u64, 0#u64, .Plain, fun _ => 0, 1, 1, witSafetyRun256, wit256G, 6, witSafetyExec256,
    (0 : Fin 2), 4, 5, 1, by decide, by scalar_tac, (fun _ h => nomatch h), by scalar_tac,
    by decide, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro v; simp [witSafetyRun256]
  · simp [witSafetyExec256, witRunChain_toModel, witRunChainM]

/-- Joint non-vacuity witness for #8 `thm_symbolic_rust_select_chain_timed_safety_finality`
(`n = 2`, `t = 4 < t' = 5`, compared chain lengths `5` and `6`, `k = 1`). -/
theorem thm_symbolic_rust_select_chain_timed_safety_finality_witness :
    let n : U64 := 2#u64
    let delta : U64 := 0#u64
    let mode : molt_petit.SelectMode := .Plain
    let rosterGen : Nat → Nat := fun _ => 0
    let ℓ := 1
    let φ := 1
    let r := witSafetyRun256
    let g := wit256G
    let H := 6
    let exec := witSafetyExec256
    let v : r.Owner := (0 : Fin 2)
    let t := 4
    let t' := 5
    let k := 1
    (1 ≤ n.val) ∧
    (2 * n.val + 2 ≤ U64.max) ∧
    (∀ era, mode = .Sched era → 0 < era.val) ∧
    (H + 1 + n.val ≤ U64.max) ∧
    (delta.val + 1 ≤ φ) ∧
    ExposureBounded n.val ℓ φ r.exposed ∧
    (n.val + maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    (t < t') ∧
    (t ≤ t') ∧
    (t' ≤ H) ∧
    (k + n.val < (toModelChain (exec.rustPost v t)).length) ∧
    (blockAt? (toModelChain (exec.rustPost v t)) k =
     blockAt? (toModelChain (exec.rustPost v t')) k) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hnMax : 2 * (2#u64 : U64).val + 2 ≤ U64.max := by scalar_tac
  have hEra : ∀ era, molt_petit.SelectMode.Plain = .Sched era → 0 < era.val := fun _ h => nomatch h
  have hH : 6 + 1 + (2#u64 : U64).val ≤ U64.max := by scalar_tac
  have hφ : (0#u64 : U64).val + 1 ≤ 1 := by decide
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witSafetyRun256.exposed := fun _ => by simp [witSafetyRun256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val +
      (witSafetyRun256.σ_t + witSafetyRun256.K - 1) / witSafetyRun256.K + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have ht : 4 ≤ 5 := by decide
  have ht' : 5 ≤ 6 := by decide
  have hDeep : 1 + (2#u64 : U64).val < (toModelChain (witSafetyExec256.rustPost (0 : Fin 2) 4)).length := by
    simp [witSafetyExec256, witRunChain_toModel, witRunChainM]
  exact ⟨hn, hnMax, hEra, hH, hφ, hBudget, hL', by decide, ht, ht', hDeep,
    symbolic_rust_select_chain_timed_safety_finality hn hnMax hEra witSafetyRun256 hH
      witSafetyExec256 hφ hBudget hL' (0 : Fin 2) ht ht' hDeep⟩

/-! ## Witness 9: `thm_symbolic_ts_deployed_state_agreement` -/

private def witTSCertOps : MoltPetit.CertOps where
  verify := fun _ => true
  claim := fun _ => MoltPetit.claimOfState 2 (toTSCertState wit256CertState2)
  certFor := fun _ => 0
  tipSig := fun _ => 2

private def witTSStateOf (_ : MoltPetit.RawCertificate) : MoltPetit.CertState :=
  toTSCertState wit256CertState2

private def witTSSC : MoltPetit.Model.SignedChain MoltPetit.RawSignature :=
  [{ block := wit256B3_M, sig := 3 },
   { block := wit256B4_M, sig := 4 },
   { block := wit256B5_M, sig := 5 }]

private lemma witTSStateOf_0 :
    witTSStateOf 0 = { tipId := 2, tipSlot := 2, tipHeight := 2, tail := .tcons 1 2 .tnil } := by
  simp only [witTSStateOf, toTSCertState, wit256CertState2, stepState, toHashG, hashGToNat,
    wit256B2, wit256Hash2, toTSTail]
  rfl

private lemma wit_ts_validateDeployedState :
    MoltPetit.validateDeployedState 2 5 1 0
      (tsSymSigOps256 wit256H256 wit256SigOfHash) witTSCertOps witTSStateOf
      (.cc 0 (toTSSigned witTSSC)) = true := by
  have hlt256 : ∀ m : Nat, m ≤ 5 → m < 2 ^ 256 := fun m hm =>
    Nat.lt_of_le_of_lt hm (by decide)
  have hSC : toTSSigned witTSSC =
      .cons 3 3 (Option.some (2 : Int)) 3 0 0 3
        (.cons 4 4 (Option.some (3 : Int)) 4 0 0 4
          (.cons 5 5 (Option.some (4 : Int)) 5 0 0 5 .nil)) := by
    simp [witTSSC, toTSSigned, wit256B3_M_eq, wit256B4_M_eq, wit256B5_M_eq]
  have hSigs : MoltPetit.sigsOk 2 (tsSymSigOps256 wit256H256 wit256SigOfHash)
      (toTSSigned witTSSC) = true := by
    rw [hSC]
    have h1 : (3 : Int) - 3 / 2 * 2 = 1 := rfl
    have h2 : (4 : Int) - 4 / 2 * 2 = 0 := rfl
    have h3 : (5 : Int) - 5 / 2 * 2 = 1 := rfl
    have hk3 : (tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 3) 0 = 2 := by
      dsimp only [tsSymSigOps256, MoltPetit.producerForSlot]; rw [h1]; rfl
    have hk4 : (tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 4) 0 = 0 := by
      dsimp only [tsSymSigOps256, MoltPetit.producerForSlot]; rw [h2]; rfl
    have hk5 : (tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 5) 0 = 2 := by
      dsimp only [tsSymSigOps256, MoltPetit.producerForSlot]; rw [h3]; rfl
    have hlt3 := hlt256 3 (by decide)
    have hlt4 := hlt256 4 (by decide)
    have hlt5 := hlt256 5 (by decide)
    have hG3 : ((0 : Int) ≤ 2 ∧ (0 : Int) ≤ 3 ∧ (0 : Int) ≤ 3 ∧ 3 < 2 ^ 256) := by decide
    have hG4 : ((0 : Int) ≤ 0 ∧ (0 : Int) ≤ 4 ∧ (0 : Int) ≤ 4 ∧ 4 < 2 ^ 256) := by decide
    have hG5 : ((0 : Int) ≤ 2 ∧ (0 : Int) ≤ 5 ∧ (0 : Int) ≤ 5 ∧ 5 < 2 ^ 256) := by decide
    have hunp2 : Nat.unpair 2 = (1, 0) := by
      rw [show (2 : Nat) = Nat.pair 1 0 from rfl, Nat.unpair_pair]
    have hV3 : (tsSymSigOps256 wit256H256 wit256SigOfHash).verify
        ((tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 3) 0)
        3 3 (Option.some (2 : Int)) 3 3 = true := by
      rw [hk3]; dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (3 : Int).toNat = 3 from rfl, show (2 : Int).toNat = 2 from rfl,
          natToHash256_3, wit256SigOfHash_3, wit256Sig3_term, symKeyOf, producerForSlot,
          msgDigest256, wit256H256_B3Pre, hashToNat_wit3, hunp2]
        decide
      · exact False.elim (hCond (by simp only [show (3 : Int).toNat = 3 from rfl]; exact hG3))
    have hV4 : (tsSymSigOps256 wit256H256 wit256SigOfHash).verify
        ((tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 4) 0)
        4 4 (Option.some (3 : Int)) 4 4 = true := by
      rw [hk4]; dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (4 : Int).toNat = 4 from rfl,
          show (0 : Int).toNat = 0 from rfl, natToHash256_4, wit256SigOfHash_4, wit256Sig4_term,
          symKeyOf, producerForSlot, msgDigest256, wit256H256_B4Pre, hashToNat_wit4]
        decide
      · exact False.elim (hCond (by simp only [show (4 : Int).toNat = 4 from rfl]; exact hG4))
    have hV5 : (tsSymSigOps256 wit256H256 wit256SigOfHash).verify
        ((tsSymSigOps256 wit256H256 wit256SigOfHash).keyFor (MoltPetit.producerForSlot 2 5) 0)
        5 5 (Option.some (4 : Int)) 5 5 = true := by
      rw [hk5]; dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (5 : Int).toNat = 5 from rfl,
          show (2 : Int).toNat = 2 from rfl, natToHash256_5, wit256SigOfHash_5, wit256Sig5_term,
          symKeyOf, producerForSlot, msgDigest256, wit256H256_B5Pre, hashToNat_wit5, hunp2]
        decide
      · exact False.elim (hCond (by simp only [show (5 : Int).toNat = 5 from rfl]; exact hG5))
    rw [MoltPetit.sigsOk]
    rw [hV3, Bool.true_and, MoltPetit.sigsOk]
    rw [hV4, Bool.true_and, MoltPetit.sigsOk]
    rw [hV5, Bool.true_and, MoltPetit.sigsOk]
  have hIds : MoltPetit.idsOk (tsSymSigOps256 wit256H256 wit256SigOfHash)
      (witTSCertOps.tipSig 0) (toTSSigned witTSSC) = true := by
    have hlt2 := hlt256 2 (by decide)
    have hlt3 := hlt256 3 (by decide)
    have hlt4 := hlt256 4 (by decide)
    have hC2 : ((0 : Int) ≤ 3 ∧ (0 : Int) ≤ 3 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0 ∧
        (0 : Int) ≤ 2 ∧ 2 < 2 ^ 256 ∧ (Option.some (2 : Int)).all (fun p => decide (0 ≤ p)) = true) := by decide
    have hC3 : ((0 : Int) ≤ 4 ∧ (0 : Int) ≤ 4 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0 ∧
        (0 : Int) ≤ 3 ∧ 3 < 2 ^ 256 ∧ (Option.some (3 : Int)).all (fun p => decide (0 ≤ p)) = true) := by decide
    have hC4 : ((0 : Int) ≤ 5 ∧ (0 : Int) ≤ 5 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0 ∧
        (0 : Int) ≤ 4 ∧ 4 < 2 ^ 256 ∧ (Option.some (4 : Int)).all (fun p => decide (0 ≤ p)) = true) := by decide
    have hB3 : (tsSymSigOps256 wit256H256 wit256SigOfHash).blockId 3 3 (Option.some 2) 2 0 0 = 3 := by
      dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (2 : Int).toNat = 2 from rfl, show (3 : Int).toNat = 3 from rfl,
          show (0 : Int).toNat = 0 from rfl, natToHash256_2, wit256SigOfHash_2, Option.map_some]
        have hb3 : blockPreimage { slot := 3, height := 3, prev := some 2, id := 0, contentsHash := 0, keyIndex := 0 }
            wit256Sig2_term = wit256B3Pre := by simp [wit256B3Pre, wit256B3_M_eq, blockPreimage]
        rw [hb3, wit256H256_B3Pre, hashToNat_wit3]; rfl
      · exact False.elim (hCond (by simp only [show (2 : Int).toNat = 2 from rfl]; exact hC2))
    have hB4 : (tsSymSigOps256 wit256H256 wit256SigOfHash).blockId 4 4 (Option.some 3) 3 0 0 = 4 := by
      dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (3 : Int).toNat = 3 from rfl, show (4 : Int).toNat = 4 from rfl,
          show (0 : Int).toNat = 0 from rfl, natToHash256_3, wit256SigOfHash_3, Option.map_some]
        have hb4 : blockPreimage { slot := 4, height := 4, prev := some 3, id := 0, contentsHash := 0, keyIndex := 0 }
            wit256Sig3_term = wit256B4Pre := by simp [wit256B4Pre, wit256B4_M_eq, blockPreimage]
        rw [hb4, wit256H256_B4Pre, hashToNat_wit4]; rfl
      · exact False.elim (hCond (by simp only [show (3 : Int).toNat = 3 from rfl]; exact hC3))
    have hB5 : (tsSymSigOps256 wit256H256 wit256SigOfHash).blockId 5 5 (Option.some 4) 4 0 0 = 5 := by
      dsimp only [tsSymSigOps256]
      split_ifs with hCond
      · simp only [show (4 : Int).toNat = 4 from rfl, show (5 : Int).toNat = 5 from rfl,
          show (0 : Int).toNat = 0 from rfl, natToHash256_4, wit256SigOfHash_4, Option.map_some]
        have hb5 : blockPreimage { slot := 5, height := 5, prev := some 4, id := 0, contentsHash := 0, keyIndex := 0 }
            wit256Sig4_term = wit256B5Pre := by simp [wit256B5Pre, wit256B5_M_eq, blockPreimage]
        rw [hb5, wit256H256_B5Pre, hashToNat_wit5]; rfl
      · exact False.elim (hCond (by simp only [show (4 : Int).toNat = 4 from rfl]; exact hC4))
    rw [hSC, MoltPetit.idsOk]
    dsimp only [witTSCertOps]
    rw [hB3]; simp only [beq_self_eq_true, Bool.true_and]
    rw [MoltPetit.idsOk]
    rw [hB4]; simp only [beq_self_eq_true, Bool.true_and]
    rw [MoltPetit.idsOk]
    rw [hB5]; simp only [beq_self_eq_true, Bool.true_and]
    rw [MoltPetit.idsOk]
  rw [MoltPetit.validateDeployedState]
  simp only [witTSStateOf_0, witTSCertOps, hSigs, hIds, Bool.true_and]
  rw [hSC]
  decide

private lemma wit_held_sc :
    SymHeldTSChainAt256 witDeploySym256.sigOfHash 2 witDeploySym256.events
      witDeploySym256.gidSeed witDeploySym256.gRand wit256G_M 5 witTSSC := by
  intro sb hsb _
  have hlt256 : ∀ m : Nat, m ≤ 5 → m < 2 ^ 256 := fun m hm => Nat.lt_of_le_of_lt hm (by decide)
  simp only [witTSSC, List.mem_cons, List.not_mem_nil, or_false] at hsb
  rcases hsb with rfl | rfl | rfl
  · refine ⟨wit256Sig3_term, by decide, hlt256 3 (by decide), ?_,
      Derivable.pub (Or.inr ⟨3, by decide, wit256Ev3, List.Mem.head _, rfl⟩)⟩
    rw [show natToHash256 (3 : Int).toNat = wit256Hash3 from natToHash256_3]; exact wit256SigOfHash_3
  · refine ⟨wit256Sig4_term, by decide, hlt256 4 (by decide), ?_,
      Derivable.pub (Or.inr ⟨4, by decide, wit256Ev4, List.Mem.head _, rfl⟩)⟩
    rw [show natToHash256 (4 : Int).toNat = wit256Hash4 from natToHash256_4]; exact wit256SigOfHash_4
  · refine ⟨wit256Sig5_term, by decide, hlt256 5 (by decide), ?_,
      Derivable.pub (Or.inr ⟨5, by decide, wit256Ev5, List.Mem.head _, rfl⟩)⟩
    rw [show natToHash256 (5 : Int).toNat = wit256Hash5 from natToHash256_5]; exact wit256SigOfHash_5

/-- Joint non-vacuity witness for #9 `thm_symbolic_ts_deployed_state_agreement`
(`n = 2`, `ℓ = 1`, non-empty `wit256Bs`, `length = 6`, `k = 1`). -/
theorem thm_symbolic_ts_deployed_state_agreement_witness :
    let σ := 0
    let ℓ := 1
    let φ := 1
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let G := wit256G
    let R : Nat := 5
    let R' : Nat := 5
    let sG := wit256Hash0
    let cfg := witDeploySym256
    let Δ : Int := 1
    let now : Int := 5
    let lead : Int := 0
    let certOps := witTSCertOps
    let stateOf := witTSStateOf
    let h : MoltPetit.RawCertificate := 0
    let sc := witTSSC
    let bs := wit256Bs
    let stO := wit256CertState2
    let ts := wit256Hash2
    let k := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witDeployCryptoD.CryptoInst () n G sG ∧
    HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events) ∧
    ExposureBounded n.val ℓ φ cfg.exposed ∧
    (n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ) ∧
    ((max R R' : Int) + Δ ≤ now + φ) ∧
    (MoltPetit.validateDeployedState (n.val : Int) now Δ lead
      (tsSymSigOps256 cfg.h256 cfg.sigOfHash) certOps stateOf
      (.cc h (toTSSigned sc)) = true) ∧
    AttestsCore witDeployCryptoD () n q G sG bs stO ts ∧
    (0 ≤ (stateOf h).tipId ∧ 0 ≤ (stateOf h).tipSlot ∧ 0 ≤ (stateOf h).tipHeight ∧
      tsStateView n.val (stateOf h) = stateView n.val stO) ∧
    (∀ p ∈ bs, toModelBlock p.1 ≠ toModelBlock G →
      ∃ sT : SymTerm, cfg.sigOfHash p.2 = Option.some sT ∧
        Derivable (publishedBy cfg.events (symKeyOf n.val) cfg.gidSeed cfg.gRand (toModelBlock G) R) sT) ∧
    SymHeldTSChainAt256 cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R sc ∧
    (∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock ++ stripSigs sc, B ≠ toModelBlock G → cfg.Adm B) ∧
    (k + n.val < ((G :: bs.map Prod.fst).map toModelBlock ++ stripSigs sc).length) ∧
    (blockAt? ((G :: bs.map Prod.fst).map toModelBlock ++ stripSigs sc) k =
     blockAt? ((G :: bs.map Prod.fst).map toModelBlock ++ stripSigs sc) k) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hBudget : ExposureBounded (2#u64 : U64).val 1 1 witDeploySym256.exposed := fun _ => by simp [witDeploySym256]
  have hL' : (2#u64 : U64).val + maxByzantine (2#u64 : U64).val + 0 + 1 ≤
      MoltPetit.Model.quorum (2#u64 : U64).val + 1 := by decide
  have hClk : (max 5 5 : Int) + 1 ≤ 5 + 1 := by decide
  have hAttest : 0 ≤ (witTSStateOf 0).tipId ∧ 0 ≤ (witTSStateOf 0).tipSlot ∧
      0 ≤ (witTSStateOf 0).tipHeight ∧
      tsStateView (2#u64 : U64).val (witTSStateOf 0) = stateView (2#u64 : U64).val wit256CertState2 :=
    ⟨by rw [witTSStateOf_0]; decide, by rw [witTSStateOf_0]; decide, by rw [witTSStateOf_0]; decide,
      tsStateView_toTSCertState 2 wit256CertState2⟩
  have hChainEq : (wit256G :: wit256Bs.map Prod.fst).map toModelBlock ++ stripSigs witTSSC =
      [wit256G_M, wit256B1_M, wit256B2_M, wit256B3_M, wit256B4_M, wit256B5_M] := rfl
  have hAdm : ∀ B ∈ (wit256G :: wit256Bs.map Prod.fst).map toModelBlock ++ stripSigs witTSSC,
      B ≠ toModelBlock wit256G → witDeploySym256.Adm B := by
    intro B hB hNeG
    rw [hChainEq] at hB
    have hB' : B ∈ fullChain wit256G wit256Bs wit256Tl := by rw [wit_fullChain_eq]; exact hB
    exact wit_adm_fullChain B hB' hNeG
  have hDeep : 1 + (2#u64 : U64).val <
      ((wit256G :: wit256Bs.map Prod.fst).map toModelBlock ++ stripSigs witTSSC).length := by
    rw [hChainEq]; decide
  exact ⟨hn, hq, hG, wit_sigOn_G, wit256_hClock, hBudget, hL', hClk,
    wit_ts_validateDeployedState, wit_attestsCore, hAttest, wit_held_bs, wit_held_sc, hAdm, hDeep,
    symbolic_ts_deployed_state_agreement hn hq witDeployCryptoD () hG wit_sigOn_G witDeploySym256
      wit256_hClock hBudget hL' hClk hClk wit_ts_validateDeployedState wit_ts_validateDeployedState
      wit_attestsCore wit_attestsCore hAttest hAttest wit_held_bs wit_held_bs wit_held_sc wit_held_sc
      hAdm hAdm hDeep hDeep⟩

/-! ## Witnesses 10–12: Mode-3 Lock Theorems (`n = 2`, `Δ = 1`, `now = 5`, `length = 6`, `h = 1`) -/

def witLockHonestSigned : Nat → Nat → Option MoltPetit.Model.Block
  | _, 0 => Option.some wit256G_M
  | _, 1 => Option.some wit256B1_M
  | _, 2 => Option.some wit256B2_M
  | _, 3 => Option.some wit256B3_M
  | _, 4 => Option.some wit256B4_M
  | _, 5 => Option.some wit256B5_M
  | _, _ => Option.none

/-- Id-only `CryptoD` for the Mode-3 witnesses: `verify` reads only `key`,
`b.key_index`, `b.id`, and `s` (ignoring `b.slot`, `b.height`, `b.prev`, and
`b.contents_hash`), matching `FoldVerifier::verify`. -/
def witLockCryptoD : molt_petit.CryptoD Unit where
  CryptoInst :=
    { witDeployCryptoD.CryptoInst with
      verify := fun _ key b s =>
        ok (wit256HashEq key wit256Hash0 &&
            ((wit256HashEq b.id wit256Hash0 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash0) ||
             (wit256HashEq b.id wit256Hash1 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash1) ||
             (wit256HashEq b.id wit256Hash2 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash2) ||
             (wit256HashEq b.id wit256Hash3 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash3) ||
             (wit256HashEq b.id wit256Hash4 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash4) ||
             (wit256HashEq b.id wit256Hash5 && decide (b.key_index = 0#u64) && wit256HashEq s wit256Hash5))) }
  block_id := witDeployCryptoD.block_id
  cert_tip_sig := witDeployCryptoD.cert_tip_sig
  cert_state := witDeployCryptoD.cert_state
  cert_floors_state := witDeployCryptoD.cert_floors_state
  cert_gen := witDeployCryptoD.cert_gen

private lemma witLock_verify_ok (b : molt_petit.Block) (s : molt_petit.Hash)
    (h : (b = wit256G ∧ s = wit256Hash0) ∨ (b = wit256B1 ∧ s = wit256Hash1) ∨
         (b = wit256B2 ∧ s = wit256Hash2) ∨ (b = wit256B3 ∧ s = wit256Hash3) ∨
         (b = wit256B4 ∧ s = wit256Hash4) ∨ (b = wit256B5 ∧ s = wit256Hash5)) :
    witLockCryptoD.CryptoInst.verify () wit256Hash0 b s = ok true := by
  dsimp only [witLockCryptoD]
  have hk : wit256HashEq wit256Hash0 wit256Hash0 = true := wit256HashEq_true.mpr rfl
  rw [hk, Bool.true_and]
  apply congrArg ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, wit256HashEq_true, decide_eq_true_eq]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; left; left; left; left; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · left; left; left; left; right; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · left; left; left; right; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · left; left; right; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · left; right; exact ⟨⟨rfl, rfl⟩, rfl⟩
  · right; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- `witLockCryptoD.CryptoInst.verify` accepts a mutated height/contents_hash
because it is id-only. -/
private lemma witLock_verify_id_only_mutated :
    witLockCryptoD.CryptoInst.verify () wit256Hash0
      { wit256B1 with height := 99#u64, contents_hash := wit256Hash6 } wit256Hash1 = ok true := by
  dsimp only [witLockCryptoD]
  have hk : wit256HashEq wit256Hash0 wit256Hash0 = true := wit256HashEq_true.mpr rfl
  have hid : wit256HashEq wit256B1.id wit256Hash1 = true := wit256HashEq_true.mpr rfl
  have hki : decide (wit256B1.key_index = 0#u64) = true := rfl
  have hs : wit256HashEq wit256Hash1 wit256Hash1 = true := wit256HashEq_true.mpr rfl
  simp [hk, hid, hki, hs]

private lemma witLock_sigOn_G : SigOn witLockCryptoD.CryptoInst () 2#u64 wit256G wit256Hash0 := by
  obtain ⟨rem, hrem, _⟩ := u64_rem_tot (x := 0#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256G, hrem], rfl,
    witLock_verify_ok wit256G wit256Hash0 (Or.inl ⟨rfl, rfl⟩)⟩

private lemma witLock_sigOn_B1 : SigOn witLockCryptoD.CryptoInst () 2#u64 wit256B1 wit256Hash1 := by
  obtain ⟨rem, hrem, _⟩ := u64_rem_tot (x := 1#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256B1, hrem], rfl,
    witLock_verify_ok wit256B1 wit256Hash1 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private lemma witLock_sigOn_B2 : SigOn witLockCryptoD.CryptoInst () 2#u64 wit256B2 wit256Hash2 := by
  obtain ⟨rem, hrem, _⟩ := u64_rem_tot (x := 2#u64) (y := 2#u64) (by decide)
  exact ⟨rem, wit256Hash0, by simp [producer_for_slot, wit256B2, hrem], rfl,
    witLock_verify_ok wit256B2 wit256Hash2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

private lemma witLock_sigs_ok :
    molt_petit.sigs_ok witLockCryptoD.CryptoInst 2#u64 () wit256Suffix = ok true := by
  obtain ⟨r3, hr3, _⟩ := u64_rem_tot (x := 3#u64) (y := 2#u64) (by decide)
  obtain ⟨r4, hr4, _⟩ := u64_rem_tot (x := 4#u64) (y := 2#u64) (by decide)
  obtain ⟨r5, hr5, _⟩ := u64_rem_tot (x := 5#u64) (y := 2#u64) (by decide)
  have hv3 := witLock_verify_ok wit256B3 wit256Hash3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hv4 := witLock_verify_ok wit256B4 wit256Hash4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hv5 := witLock_verify_ok wit256B5 wit256Hash5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hkf3 : witLockCryptoD.CryptoInst.key_for () r3 0#u64 = ok wit256Hash0 := rfl
  have hkf4 : witLockCryptoD.CryptoInst.key_for () r4 0#u64 = ok wit256Hash0 := rfl
  have hkf5 : witLockCryptoD.CryptoInst.key_for () r5 0#u64 = ok wit256Hash0 := rfl
  have hbs3 : wit256B3.slot = 3#u64 := rfl
  have hbk3 : wit256B3.key_index = 0#u64 := rfl
  have hbs4 : wit256B4.slot = 4#u64 := rfl
  have hbk4 : wit256B4.key_index = 0#u64 := rfl
  have hbs5 : wit256B5.slot = 5#u64 := rfl
  have hbk5 : wit256B5.key_index = 0#u64 := rfl
  rw [wit256Suffix, molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs3, hbk3, hr3, hkf3, bind_tc_ok]
  rw [hv3]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs4, hbk4, hr4, hkf4, bind_tc_ok]
  rw [hv4]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]
  simp only [molt_petit.producer_for_slot, hbs5, hbk5, hr5, hkf5, bind_tc_ok]
  rw [hv5]; simp only [bind_tc_ok, ↓reduceIte]; rw [molt_petit.sigs_ok]

private lemma witLock_ids_ok :
    molt_petit.ids_ok witLockCryptoD () (some wit256Hash2) wit256Suffix = ok true := by
  have h3 : wit256BlockIdFn () wit256B3.slot wit256B3.height wit256B3.prev (some wit256Hash2)
      wit256B3.contents_hash wit256B3.key_index = ok wit256Hash3 :=
    wit_block_id_step wit256B3 wit256Hash2 wit256Sig2_term wit256B3Pre wit256Hash3
      wit256SigOfHash_2 rfl wit256H256_B3Pre
  have h4 : wit256BlockIdFn () wit256B4.slot wit256B4.height wit256B4.prev (some wit256Hash3)
      wit256B4.contents_hash wit256B4.key_index = ok wit256Hash4 :=
    wit_block_id_step wit256B4 wit256Hash3 wit256Sig3_term wit256B4Pre wit256Hash4
      wit256SigOfHash_3 rfl wit256H256_B4Pre
  have h5 : wit256BlockIdFn () wit256B5.slot wit256B5.height wit256B5.prev (some wit256Hash4)
      wit256B5.contents_hash wit256B5.key_index = ok wit256Hash5 :=
    wit_block_id_step wit256B5 wit256Hash4 wit256Sig4_term wit256B5Pre wit256Hash5
      wit256SigOfHash_4 rfl wit256H256_B5Pre
  rw [wit256Suffix, molt_petit.ids_ok]
  dsimp only [witLockCryptoD, witDeployCryptoD]
  rw [h3]; simp only [bind_tc_ok, hash_eq_iff, wit256B3, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]
  dsimp only [witLockCryptoD, witDeployCryptoD]
  rw [h4]; simp only [bind_tc_ok, hash_eq_iff, wit256B4, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]
  dsimp only [witLockCryptoD, witDeployCryptoD]
  rw [h5]; simp only [bind_tc_ok, hash_eq_iff, wit256B5, decide_true, ↓reduceIte]; rw [molt_petit.ids_ok]

private lemma witLock_sigHist :
    SigHist witLockCryptoD () 2#u64 wit256Hash0 wit256Bs wit256Hash2 := by
  refine ⟨witLock_sigOn_B1, ?_, witLock_sigOn_B2, ?_, rfl⟩
  · exact wit_block_id_step wit256B1 wit256Hash0 wit256SigG_term wit256B1Pre wit256Hash1
      wit256SigOfHash_0 rfl wit256H256_B1Pre
  · exact wit_block_id_step wit256B2 wit256Hash1 wit256Sig1_term wit256B2Pre wit256Hash2
      wit256SigOfHash_1 rfl wit256H256_B2Pre

private lemma witLock_attestsLock :
    AttestsLock witLockCryptoD () 2#u64 2#u64 wit256G wit256Hash0 wit256Bs
      wit256CertState2 0#u64 wit256Hash2 :=
  ⟨witLock_sigHist, wit_attestsLock.2⟩

private lemma witLock_validate_deployed_lock :
    molt_petit.validate_deployed_lock witLockCryptoD 2#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
  have hvd : molt_petit.validate_deployed witLockCryptoD 2#u64 5#u64 1#u64 0#u64 () wit256Hash2 wit256Suffix =
      ok true := by
    rw [molt_petit.validate_deployed]
    dsimp only [witLockCryptoD, witDeployCryptoD]
    have hTip : molt_petit.tip_slot_from 2#u64 wit256Tl = ok 5#u64 := by
      obtain ⟨t, ht, htv⟩ := tip_slot_from_total wit256Tl 2#u64
      have ht5 : t = 5#u64 := UScalar.eq_of_val_eq (by
        simp only [wit256Tl, toModelChain, List.getLast?_cons] at htv
        simpa [wit256B5, toModelBlock] using htv)
      rwa [← ht5]
    have hRec : molt_petit.recent_ok 5#u64 1#u64 5#u64 = ok true := by
      rw [recent_ok_iff]; exact congrArg ok (by decide)
    have hFut : molt_petit.future_ok 5#u64 0#u64 5#u64 = ok true := by
      rw [molt_petit.future_ok]; simp
    have hNil : molt_petit.is_nil wit256Tl = ok false := by
      rw [wit256Tl, molt_petit.is_nil]
    have hsg := witLock_sigs_ok; dsimp only [witLockCryptoD, witDeployCryptoD] at hsg
    have hids := witLock_ids_ok; dsimp only [witLockCryptoD, witDeployCryptoD] at hids
    have hSfx0 := wit_validate_sfx_state
    rw [wit256Tl, molt_petit.validate_suffix] at hSfx0
    obtain ⟨b5, hb5, hSfx1⟩ := molt_petit.bind_inv hSfx0
    cases b5 with
    | false => simp at hSfx1
    | true =>
      dsimp only at hSfx1
      obtain ⟨b6, hb6, hSfx2⟩ := molt_petit.bind_inv hSfx1
      cases b6 with
      | false => simp at hSfx2
      | true =>
        have hRawFields :
            ({ tip_slot := wit256CertState2.tip_slot, tip_height := wit256CertState2.tip_height,
               tip_id := { a := wit256CertState2.tip_id.a, b := wit256CertState2.tip_id.b,
                           c := wit256CertState2.tip_id.c, d := wit256CertState2.tip_id.d },
               tail := Chain.Nil } : molt_petit.CertClaim) =
            { tip_slot := 2#u64, tip_height := 2#u64, tip_id := wit256Hash2, tail := Chain.Nil } := by
          have hcs := wit_claim_of_state
          rw [molt_petit.claim_of_state] at hcs
          obtain ⟨_, _, hcs⟩ := molt_petit.bind_inv hcs
          obtain ⟨_, _, hcs⟩ := molt_petit.bind_inv hcs
          injection hcs with hcs
          have hs := congrArg molt_petit.CertClaim.tip_slot hcs
          have hh := congrArg molt_petit.CertClaim.tip_height hcs
          have hi := congrArg molt_petit.CertClaim.tip_id hcs
          simp only [] at hs hh hi
          rw [hs, hh, hi]
        have hRawLink : molt_petit.links_to_claim
            { tip_slot := wit256CertState2.tip_slot, tip_height := wit256CertState2.tip_height,
              tip_id := { a := wit256CertState2.tip_id.a, b := wit256CertState2.tip_id.b,
                          c := wit256CertState2.tip_id.c, d := wit256CertState2.tip_id.d },
              tail := Chain.Nil } wit256B3 = ok true := by
          rw [hRawFields, molt_petit.links_to_claim]
          rw [molt_petit.links_to_claim] at hb5
          obtain ⟨⟨cl1, pok⟩, hm, hb⟩ := molt_petit.bind_inv hb5
          cases hp : wit256B3.prev with
          | none =>
            rw [hp] at hm; injection hm with hm
            obtain ⟨_, hpok⟩ := Prod.mk.inj hm; cases hpok
            change (if cl1.tip_slot < wit256B3.slot then (do
              let i ← cl1.tip_height + 1#u64
              if wit256B3.height = i then ok false else ok false) else ok false) = ok true at hb
            split at hb
            · obtain ⟨_, _, hb⟩ := molt_petit.bind_inv hb; split at hb <;> simp at hb
            · simp at hb
          | some p =>
            rw [hp] at hm
            obtain ⟨hev, hhe, hm⟩ := molt_petit.bind_inv hm
            injection hm with hm
            obtain ⟨hcl1, hpok⟩ := Prod.mk.inj hm
            cases hcl1; cases hpok
            dsimp
            rw [hhe]
            simp only [bind_tc_ok]
            dsimp
            exact hb
        have hSlot : wit256CertState2.tip_slot = 2#u64 :=
          congrArg molt_petit.CertClaim.tip_slot hRawFields
        rw [← hSlot] at hTip
        simp only [wit_claim_of_state, wit_strip_sigs, bind_tc_ok]
        simp only [hsg, hids, hNil, ↓reduceIte, bind_tc_ok]
        rw [wit256Tl]
        dsimp
        simp only [hRawLink, hb6, ↓reduceIte, bind_tc_ok]
        dsimp
        rw [← wit256Tl]
        simp only [wit_validate_sfx_state, hTip, hFut, hRec, ↓reduceIte, bind_tc_ok]
  rw [molt_petit.validate_deployed_lock]
  dsimp only [witLockCryptoD, witDeployCryptoD]
  have hLock : molt_petit.lockstep_from 2#u64 2#u64 0#u64 wit256Tl = ok true := by
    rw [lockstep_from_iff 2#u64 (by decide)]
    simp only [wit256Tl, toModelChain, toModelBlock, wit256B3, wit256B4, wit256B5]
    exact congrArg ok (by decide)
  dsimp only [witLockCryptoD, witDeployCryptoD] at hvd
  simp only [wit_strip_sigs, hvd, bind_tc_ok]
  have hts : wit256CertState2.tip_slot = 2#u64 := rfl
  simp only [hts, if_pos trivial, hLock]

private lemma witLock_unforgeable :
    SchedUnforgeableOn
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      2 (fun _ => 0)
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      (fun _ => False) (fun _ _ => False) witLockHonestSigned 5 1 := by
  refine ⟨?_⟩
  intro sc sb j _ _ hScope _ _ _ _
  rcases hScope with ⟨hMem, _⟩
  have hM : sb.block ∈ fullChain wit256G wit256Bs wit256Tl := by
    rcases hMem with h | h <;> exact h
  rw [wit_fullChain_eq] at hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with hEq | hEq | hEq | hEq | hEq | hEq <;> rw [hEq]
  · rw [wit256G_M_eq]; rfl
  · rw [wit256B1_M_eq]; rfl
  · rw [wit256B2_M_eq]; rfl
  · rw [wit256B3_M_eq]; rfl
  · rw [wit256B4_M_eq]; rfl
  · rw [wit256B5_M_eq]; rfl

private lemma witLock_declared :
    ∀ ⦃i s : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, witLockHonestSigned i s = Option.some B →
      B.keyIndex = (fun _ : Nat => 0) (s / 2) := by
  intro i s B hB
  rcases s with _ | _ | _ | _ | _ | _ | s
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256G_M_eq]
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256B1_M_eq]
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256B2_M_eq]
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256B3_M_eq]
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256B4_M_eq]
  · simp only [witLockHonestSigned, Option.some.injEq] at hB; subst hB; rw [wit256B5_M_eq]
  · simp [witLockHonestSigned] at hB

private lemma wit_symLockSigsDecoded :
    SymLockSigsDecoded wit256SigOfHash wit256Hash0 wit256Bs wit256Suffix := by
  refine ⟨⟨wit256SigG_term, wit256SigOfHash_0⟩, ?_, ?_⟩
  · intro p hp
    simp only [wit256Bs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨wit256Sig1_term, wit256SigOfHash_1⟩
    · exact ⟨wit256Sig2_term, wit256SigOfHash_2⟩
  · exact ⟨⟨wit256Sig3_term, wit256SigOfHash_3⟩, ⟨wit256Sig4_term, wit256SigOfHash_4⟩,
      ⟨wit256Sig5_term, wit256SigOfHash_5⟩, trivial⟩

private lemma wit_lock_h256InjOn :
    Hash256InjOn wit256H256
      (LockOccPreimages256 wit256SigOfHash 0 wit256G wit256Hash0 wit256Bs wit256Hash2 wit256Suffix
        wit256Bs wit256Hash2 wit256Suffix) := by
  have hSub : ∀ t, t ∈ LockOccPreimages256 wit256SigOfHash 0 wit256G wit256Hash0
      wit256Bs wit256Hash2 wit256Suffix wit256Bs wit256Hash2 wit256Suffix →
      t ∈ wit256PreList := by
    intro t ht
    have hHist : ∀ t0, t0 ∈ histPreimages256 wit256SigOfHash wit256Hash0 wit256Bs →
        t0 ∈ wit256PreList := by
      intro t0 ht0
      simp only [wit256Bs, histPreimages256, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, or_false] at ht0
      rcases ht0 with ⟨pSig, hpSig, rfl⟩ | ⟨pSig, hpSig, rfl⟩
      · rw [wit256SigOfHash_0] at hpSig; obtain rfl := Option.some.inj hpSig
        simp [wit256PreList, wit256B1Pre, wit256B1_M]
      · rw [wit256SigOfHash_1] at hpSig; obtain rfl := Option.some.inj hpSig
        simp [wit256PreList, wit256B2Pre, wit256B2_M]
    have hSfx : ∀ t0, t0 ∈ suffixPreimages256 wit256SigOfHash wit256Hash2 wit256Suffix →
        t0 ∈ wit256PreList := by
      intro t0 ht0
      simp only [wit256Suffix, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, or_false] at ht0
      rcases ht0 with ⟨pSig, hpSig, rfl⟩ | ⟨pSig, hpSig, rfl⟩ | ⟨pSig, hpSig, rfl⟩
      · rw [wit256SigOfHash_2] at hpSig; obtain rfl := Option.some.inj hpSig
        simp [wit256PreList, wit256B3Pre, wit256B3_M]
      · rw [wit256SigOfHash_3] at hpSig; obtain rfl := Option.some.inj hpSig
        simp [wit256PreList, wit256B4Pre, wit256B4_M]
      · rw [wit256SigOfHash_4] at hpSig; obtain rfl := Option.some.inj hpSig
        simp [wit256PreList, wit256B5Pre, wit256B5_M]
    simp only [LockOccPreimages256, Set.mem_union, Set.mem_setOf_eq] at ht
    rcases ht with (((hG | hH) | hS) | hH') | hS'
    · subst hG; simp [wit256PreList, wit256GPre, wit256G_M]
    · exact hHist t hH
    · exact hSfx t hS
    · exact hHist t hH'
    · exact hSfx t hS'
  exact fun _ _ ht₁ ht₂ hEq => wit256_h256_inj_on_preList (hSub _ ht₁) (hSub _ ht₂) hEq

private lemma wit_lockstepPackageGen :
    LockstepPackageGenOn
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      2 (fun _ => 0)
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      (fun _ => False) (fun _ _ => False) witLockHonestSigned (min (5#u64 : U64).val (5#u64 : U64).val)
      (1#u64 : U64).val :=
  ⟨witLock_unforgeable, witLock_declared,
    (fun W _ => by simp [badSlotsIn, badLockAt]),
    (fun j => by simp)⟩

private lemma wit_lockstepPackageTimed :
    LockstepPackageTimedOn
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      2 (fun _ => 0)
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      (fun _ => False) (fun _ _ _ => False) witLockHonestSigned (min (5#u64 : U64).val (5#u64 : U64).val)
      (1#u64 : U64).val := by
  have hUnfT : SchedUnforgeableOn
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      2 (fun _ => 0)
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      (fun _ => False) (stolenOf (fun _ _ _ => False)) witLockHonestSigned 5 1 := by
    have hEq : stolenOf (fun _ _ _ : Nat => False) = fun _ _ => False := by funext i j; simp [stolenOf]
    rw [hEq]; exact witLock_unforgeable
  exact ⟨hUnfT, witLock_declared, (fun _ _ _ h => False.elim h),
    (fun W _ => by simp [badSlotsIn]),
    (fun j => by simp [preRetirementTheftProducers])⟩

private lemma wit_lockstepPackage :
    LockstepPackageOn
      (fun B => (B ∈ fullChain wit256G wit256Bs wit256Tl ∨ B ∈ fullChain wit256G wit256Bs wit256Tl) ∧
        RustFormed witLockCryptoD () 2#u64 wit256G B)
      2 (fun _ => 0)
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      (fun _ => False) (fun _ _ => False) witLockHonestSigned (min (5#u64 : U64).val (5#u64 : U64).val)
      (1#u64 : U64).val wit256G_M 0 0 :=
  ⟨witLock_unforgeable, witLock_declared, (by rw [wit256G_M_eq]),
    (fun u => by simp [badSlotsIn]),
    (fun u => by simp [exposedProducersSched, theftSched]),
    by decide⟩

/-- Joint non-vacuity witness for #10 `thm_symbolic_rust_deployed_lock_agreement`
(`n = 2`, `Δ = 1`, `now = 5`, `bs` non-empty, `length = 6`, `h = 1`, `h + 2n = 5 < 6`). -/
theorem thm_symbolic_rust_deployed_lock_agreement_witness :
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun _ => False
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let honestSigned := witLockHonestSigned
    let G := wit256G
    let now : U64 := 5#u64
    let sG := wit256Hash0
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let gidSeed := 0
    let h256 := wit256H256
    let sigOfHash := wit256SigOfHash
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    Nonempty (LockstepPackageGenOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs tl) ∧ RustFormed witLockCryptoD () n G B)
      n.val rosterGen
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      rented Stolen honestSigned (min now.val now.val) Δ.val) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witLockCryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock witLockCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witLockCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witLockCryptoD.cert_state () cert = ok stO) ∧
    (witLockCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witLockCryptoD () n q G sG bs stO gO ts ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustBlockId256 witLockCryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs ts suffix) ∧
    (h + 2 * n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hG256 : wit256G.prev = Option.none ∧
      wit256G.id = wit256H256 (genesisPreimage 0 (toModelBlock wit256G)) :=
    ⟨rfl, wit256H256_GPre.symm⟩
  have hDeep : 1 + 2 * (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, ⟨wit_lockstepPackageGen⟩, hG, witLock_sigOn_G, witLock_validate_deployed_lock,
    wit_strip_sigs, rfl, rfl, rfl, witLock_attestsLock, hG256, witDeploy_hBlockId256,
    wit_symLockSigsDecoded, wit_lock_h256InjOn, hDeep,
    symbolic_rust_deployed_lock_agreement hn hq witLockCryptoD ()
      wit_lockstepPackageGen hG
      witLock_sigOn_G witLock_validate_deployed_lock witLock_validate_deployed_lock wit_strip_sigs wit_strip_sigs
      rfl rfl rfl rfl rfl rfl witLock_attestsLock witLock_attestsLock 0 wit256H256 wit256SigOfHash hG256
      witDeploy_hBlockId256 wit_symLockSigsDecoded wit_symLockSigsDecoded wit_lock_h256InjOn
      hDeep hDeep⟩

/-- Joint non-vacuity witness for #11 `thm_symbolic_rust_deployed_lock_timed_agreement`
(`n = 2`, `Δ = 1`, `now = 5`, `bs` non-empty, `length = 6`, `h = 1`, `h + 2n = 5 < 6`). -/
theorem thm_symbolic_rust_deployed_lock_timed_agreement_witness :
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun _ => False
    let stolenAt : Nat → Nat → Nat → Prop := fun _ _ _ => False
    let honestSigned := witLockHonestSigned
    let G := wit256G
    let now : U64 := 5#u64
    let sG := wit256Hash0
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let gidSeed := 0
    let h256 := wit256H256
    let sigOfHash := wit256SigOfHash
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    Nonempty (LockstepPackageTimedOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs tl) ∧ RustFormed witLockCryptoD () n G B)
      n.val rosterGen
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      rented stolenAt honestSigned (min now.val now.val) Δ.val) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witLockCryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock witLockCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witLockCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witLockCryptoD.cert_state () cert = ok stO) ∧
    (witLockCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witLockCryptoD () n q G sG bs stO gO ts ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustBlockId256 witLockCryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs ts suffix) ∧
    (h + 2 * n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hG256 : wit256G.prev = Option.none ∧
      wit256G.id = wit256H256 (genesisPreimage 0 (toModelBlock wit256G)) :=
    ⟨rfl, wit256H256_GPre.symm⟩
  have hDeep : 1 + 2 * (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, ⟨wit_lockstepPackageTimed⟩, hG, witLock_sigOn_G, witLock_validate_deployed_lock,
    wit_strip_sigs, rfl, rfl, rfl, witLock_attestsLock, hG256, witDeploy_hBlockId256,
    wit_symLockSigsDecoded, wit_lock_h256InjOn, hDeep,
    symbolic_rust_deployed_lock_timed_agreement hn hq witLockCryptoD ()
      wit_lockstepPackageTimed hG
      witLock_sigOn_G witLock_validate_deployed_lock witLock_validate_deployed_lock wit_strip_sigs wit_strip_sigs
      rfl rfl rfl rfl rfl rfl witLock_attestsLock witLock_attestsLock 0 wit256H256 wit256SigOfHash hG256
      witDeploy_hBlockId256 wit_symLockSigsDecoded wit_symLockSigsDecoded wit_lock_h256InjOn
      hDeep hDeep⟩

/-- Joint non-vacuity witness for #12 `thm_symbolic_rust_deployed_lock_lifetime_agreement`
(`n = 2`, `Δ = 1`, `now = 5`, `bs` non-empty, `length = 6`, `h = 1`, `h + n = 3 < 6`). -/
theorem thm_symbolic_rust_deployed_lock_lifetime_agreement_witness :
    let n : U64 := 2#u64
    let q : U64 := 2#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun _ => False
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let honestSigned := witLockHonestSigned
    let G := wit256G
    let now : U64 := 5#u64
    let R := 0
    let T := 0
    let sG := wit256Hash0
    let cert := wit256Hash2
    let suffix := wit256Suffix
    let tl := wit256Tl
    let bs := wit256Bs
    let ts := wit256Hash2
    let stO := wit256CertState2
    let gO : U64 := 0#u64
    let gidSeed := 0
    let h256 := wit256H256
    let sigOfHash := wit256SigOfHash
    let h := 1
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    Nonempty (LockstepPackageOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs tl) ∧ RustFormed witLockCryptoD () n G B)
      n.val rosterGen
      (rustOps witLockCryptoD.CryptoInst ()) (rustRegistry witLockCryptoD.CryptoInst ())
      rented Stolen honestSigned (min now.val now.val) Δ.val (toModelBlock G) R T) ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn witLockCryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock witLockCryptoD n now Δ lead () cert suffix = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (witLockCryptoD.cert_tip_sig () cert = ok ts) ∧
    (witLockCryptoD.cert_state () cert = ok stO) ∧
    (witLockCryptoD.cert_gen () cert = ok gO) ∧
    AttestsLock witLockCryptoD () n q G sG bs stO gO ts ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustBlockId256 witLockCryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs ts suffix) ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs tl) h) := by
  have hn : 1 ≤ (2#u64 : U64).val := by decide
  have hq : molt_petit.quorum 2#u64 = ok 2#u64 := rfl
  have hG : cert_genesis_ok_be UB () (toBlockG wit256G) = ok true := rfl
  have hG256 : wit256G.prev = Option.none ∧
      wit256G.id = wit256H256 (genesisPreimage 0 (toModelBlock wit256G)) :=
    ⟨rfl, wit256H256_GPre.symm⟩
  have hDeep : 1 + (2#u64 : U64).val < (fullChain wit256G wit256Bs wit256Tl).length := by
    rw [wit_fullChain_eq]; decide
  exact ⟨hn, hq, ⟨wit_lockstepPackage⟩, hG, witLock_sigOn_G, witLock_validate_deployed_lock,
    wit_strip_sigs, rfl, rfl, rfl, witLock_attestsLock, hG256, witDeploy_hBlockId256,
    wit_symLockSigsDecoded, wit_lock_h256InjOn, hDeep,
    symbolic_rust_deployed_lock_lifetime_agreement hn hq witLockCryptoD ()
      wit_lockstepPackage hG
      witLock_sigOn_G witLock_validate_deployed_lock witLock_validate_deployed_lock wit_strip_sigs wit_strip_sigs
      rfl rfl rfl rfl rfl rfl witLock_attestsLock witLock_attestsLock 0 wit256H256 wit256SigOfHash hG256
      witDeploy_hBlockId256 wit_symLockSigsDecoded wit_symLockSigsDecoded wit_lock_h256InjOn
      hDeep hDeep⟩

end Rust

