import Spec.SymbolicCrypto
import Spec.SymbolicCryptoExt
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.SymbolicRotationBridge

/-!
# Cross-Time Non-Vacuity Witnesses for Symbolic Model Finality Theorems (Q7)

Provides one joint non-vacuity witness for each of the 6 new cross-time model symbolic
theorems (`n = 4`, `σ = 0`, `δ_s = 0`, `ℓ = 3`, `φ = 2`, `schedule := fun s => s / 4`,
`R = 9 ≠ R' = 11`, `h = 5`), with:
- an exposed slot `9` at real slot `9` (`ctExposed 9 9`) that counts (`1 = maxByzantine 4`)
  in every window `[v, v + 4)` for `6 ≤ v ≤ 9`;
- an attacker's signing event `ctAttEv` at `r = 9` (`honest = false`) signing `ctAtt9`;
- two distinct chains `ctChain 9` (ending at `ctBlk 9`, `contentsHash = 0`) and
  `ctChain 8 ++ [ctAtt9]` (ending at `ctAtt9`, `contentsHash = 1`) agreeing at `h = 5`.

Never evaluates `termToNat` by `decide` / `rfl`: all id/hash equalities are proved
symbolically via `termToNat_injective` and structural `Block` field lemmas.
-/

namespace MoltPetit.Model

section SymbolicCrossTimeWitness

def ctG : Block := genesisBlock (mkGenesisId 0)

private def ctGIdT : SymTerm := SymTerm.hash (genesisPreimage 0 (genesisBlock 0))

private lemma block_with_id_id (b : Block) (v : Nat) :
    ({ b with id := v } : Block).id = v := rfl

private lemma blockPreimage_with_id (b : Block) (v : Nat) (p : SymTerm) :
    blockPreimage { b with id := v } p = blockPreimage b p := rfl

private lemma sym_termToNat_congr {a b : SymTerm} (h : a = b) :
    termToNat a = termToNat b := congrArg termToNat h

private lemma msgDigest_hash (t : SymTerm) :
    msgDigest (.hash t) = Option.some (termToNat (.hash t)) := rfl

def ctTriple : Nat → Block × SymTerm × SymTerm
  | 0 =>
    let sigT := SymTerm.sig (symKeyOf 4 ctG).1 (symKeyOf 4 ctG).2 ctGIdT 0
    (ctG, ctGIdT, sigT)
  | k + 1 =>
    let prev := ctTriple k
    let raw : Block :=
      { slot := k + 1
        height := k + 1
        prev := some prev.1.id
        id := 0
        contentsHash := 0
        keyIndex := (k + 1) / 4 }
    let idT := SymTerm.hash (blockPreimage raw prev.2.2)
    let blk : Block := { raw with id := termToNat idT }
    let sigT := SymTerm.sig (symKeyOf 4 blk).1 (symKeyOf 4 blk).2 idT 0
    (blk, idT, sigT)

def ctBlk (k : Nat) : Block := (ctTriple k).1
def ctIdT (k : Nat) : SymTerm := (ctTriple k).2.1
def ctSig (k : Nat) : SymTerm := (ctTriple k).2.2

private def ctAttRaw : Block :=
  { slot := 9
    height := 9
    prev := some (ctBlk 8).id
    id := 0
    contentsHash := 1
    keyIndex := 9 / 4 }

def ctAttIdT : SymTerm := .hash (blockPreimage ctAttRaw (ctSig 8))
def ctAtt9 : Block := { ctAttRaw with id := termToNat ctAttIdT }
def ctAttSig : SymTerm := .sig (symKeyOf 4 ctAtt9).1 (symKeyOf 4 ctAtt9).2 ctAttIdT 0

lemma ctBlk_zero : ctBlk 0 = ctG := rfl
lemma ctBlk_slot (k : Nat) : (ctBlk k).slot = k := by cases k <;> rfl
lemma ctBlk_height (k : Nat) : (ctBlk k).height = k := by cases k <;> rfl
lemma ctBlk_contentsHash (k : Nat) : (ctBlk k).contentsHash = 0 := by cases k <;> rfl
lemma ctBlk_keyIndex (k : Nat) : (ctBlk k).keyIndex = k / 4 := by cases k <;> rfl
lemma ctBlk_prev (k : Nat) : (ctBlk (k + 1)).prev = some (ctBlk k).id := rfl
lemma ctBlk_id (k : Nat) : (ctBlk k).id = termToNat (ctIdT k) := by
  cases k with
  | zero => exact sym_termToNat_congr rfl
  | succ m => exact block_with_id_id _ _
lemma ctSig_eq (k : Nat) :
    ctSig k = .sig (symKeyOf 4 (ctBlk k)).1 (symKeyOf 4 (ctBlk k)).2 (ctIdT k) 0 := by
  cases k <;> rfl

lemma ctAtt9_slot : ctAtt9.slot = 9 := rfl
lemma ctAtt9_height : ctAtt9.height = 9 := rfl
lemma ctAtt9_prev : ctAtt9.prev = some (ctBlk 8).id := rfl
lemma ctAtt9_id : ctAtt9.id = termToNat ctAttIdT := block_with_id_id ctAttRaw (termToNat ctAttIdT)
lemma ctAtt9_contentsHash : ctAtt9.contentsHash = 1 := rfl
lemma ctAtt9_keyIndex : ctAtt9.keyIndex = 9 / 4 := rfl

lemma ctAtt9_ne_ctBlk9 : ctAtt9 ≠ ctBlk 9 := by
  intro h
  have hch := congrArg Block.contentsHash h
  rw [ctAtt9_contentsHash, ctBlk_contentsHash] at hch
  omega

private lemma ctBlk_id_term (k : Nat) :
    (ctBlk (k + 1)).id = termToNat (.hash (blockPreimage (ctBlk (k + 1)) (ctSig k))) := by
  rw [ctBlk_id (k + 1)]
  exact sym_termToNat_congr (congrArg SymTerm.hash (blockPreimage_with_id _ _ _).symm)

private lemma ctAtt9_id_term :
    ctAtt9.id = termToNat (.hash (blockPreimage ctAtt9 (ctSig 8))) := by
  rw [ctAtt9_id]
  exact sym_termToNat_congr (congrArg SymTerm.hash (blockPreimage_with_id _ _ _).symm)

private lemma ctMsgDigest_idT (k : Nat) : msgDigest (ctIdT k) = Option.some (ctBlk k).id := by
  cases k with
  | zero =>
    change msgDigest (.hash (genesisPreimage 0 (genesisBlock 0))) = Option.some (ctBlk 0).id
    rw [msgDigest_hash, ctBlk_id 0]
    rfl
  | succ m =>
    rw [show ctIdT (m + 1) = .hash (blockPreimage _ (ctSig m)) from rfl, msgDigest_hash]
    exact congrArg Option.some (ctBlk_id (m + 1)).symm

private lemma ctMsgDigest_attIdT : msgDigest ctAttIdT = Option.some ctAtt9.id := by
  rw [show ctAttIdT = .hash (blockPreimage ctAttRaw (ctSig 8)) from rfl, msgDigest_hash]
  exact congrArg Option.some ctAtt9_id.symm

lemma ctBlk_formed (k : Nat) : SymFormedTerm (symKeyOf 4) 0 ctG (ctBlk k) (ctIdT k) := by
  induction k with
  | zero => exact SymFormedTerm.genesis rfl rfl
  | succ k ih =>
    rw [show ctIdT (k + 1) = SymTerm.hash (blockPreimage (ctBlk (k + 1)) (ctSig k)) from
      congrArg SymTerm.hash (blockPreimage_with_id _ _ _).symm]
    rw [ctSig_eq k]
    exact SymFormedTerm.step ih (ctMsgDigest_idT k) (ctBlk_prev k)
      (by rw [← ctSig_eq k]; exact ctBlk_id_term k)

lemma ctAtt9_formed : SymFormedTerm (symKeyOf 4) 0 ctG ctAtt9 ctAttIdT := by
  rw [show ctAttIdT = SymTerm.hash (blockPreimage ctAtt9 (ctSig 8)) from
    congrArg SymTerm.hash (blockPreimage_with_id _ _ _).symm]
  rw [ctSig_eq 8]
  exact SymFormedTerm.step (ctBlk_formed 8) ctMsgDigest_attIdT_prev ctAtt9_prev ctAtt9_id_term
where
  ctMsgDigest_attIdT_prev : msgDigest (ctIdT 8) = Option.some (ctBlk 8).id := ctMsgDigest_idT 8

def ctEv (k : Nat) : SymEvent :=
  { key := symKeyOf 4 (ctBlk k)
    msg := ctIdT k
    rand := 0
    honest := decide (k ≤ 8) }

def ctAttEv : SymEvent :=
  { key := symKeyOf 4 ctAtt9
    msg := ctAttIdT
    rand := 0
    honest := false }

def ctEvents : Nat → List SymEvent
  | 1 => [ctEv 1]
  | 2 => [ctEv 2]
  | 3 => [ctEv 3]
  | 4 => [ctEv 4]
  | 5 => [ctEv 5]
  | 6 => [ctEv 6]
  | 7 => [ctEv 7]
  | 8 => [ctEv 8]
  | 9 => [ctEv 9, ctAttEv]
  | _ => []

def ctAdm (B : Block) : Prop :=
  (∃ k, 1 ≤ k ∧ k ≤ 9 ∧ B = ctBlk k) ∨ B = ctAtt9

def ctControlled : Nat → Nat → Prop := fun _ _ => False
def ctStolen : Nat → Nat → Nat → Prop := fun p j r => p = 1 ∧ j = 2 ∧ r = 9
def ctExposed : Exposure := schedExposed 4 (fun s => s / 4) ctControlled ctStolen

private lemma ctExposed_iff (s r : Nat) :
    ctExposed s r ↔ (s % 4 = 1 ∧ s / 4 ≤ 2 ∧ r = 9) := by
  constructor
  · rintro (h | ⟨j, hj, hp, hj2, rfl⟩)
    · exact False.elim h
    · dsimp only at hj
      refine ⟨hp, ?_, rfl⟩
      omega
  · rintro ⟨hp, hs, rfl⟩
    exact Or.inr ⟨2, hs, hp, rfl, rfl⟩

private lemma ctExposed_not_le8 {r : Nat} (hr : 1 ≤ r) (hr8 : r ≤ 8) :
    ¬ ctExposed r r := by
  rw [ctExposed_iff]
  intro ⟨_, _, h9⟩
  omega

private lemma ctExposed_9 : ctExposed 9 9 :=
  (ctExposed_iff 9 9).mpr ⟨by decide, by decide, rfl⟩

private lemma block_eq_fields_ct {a b : Block}
    (h1 : a.slot = b.slot) (h2 : a.height = b.height) (h3 : a.prev = b.prev)
    (h4 : a.id = b.id) (h5 : a.contentsHash = b.contentsHash) (h6 : a.keyIndex = b.keyIndex) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma optNatTerm_inj_ct : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_eq_ct {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_inj_ct hPrev, hp, hCh, hKi⟩

private lemma ctEv_signs_iff {k : Nat} (hk : 1 ≤ k) (B : Block) :
    EventSignsBlock (symKeyOf 4) (ctEv k) B ↔ B = ctBlk k := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    change msgDigest (ctIdT k) = Option.some B.id at hDig
    rw [ctMsgDigest_idT k, Option.some.injEq] at hDig
    have hIdEq : B.id = (ctBlk k).id := hDig.symm
    cases k with
    | zero => omega
    | succ m =>
      have hPreEq := SymTerm.hash.inj
        (termToNat_injective (hBId.symm.trans (hIdEq.trans (ctBlk_id_term m))))
      obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_ct hPreEq
      exact block_eq_fields_ct h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    cases k with
    | zero => omega
    | succ m => exact ⟨rfl, ctSig m, ctBlk_id_term m, ctMsgDigest_idT (m + 1)⟩

private lemma ctAttEv_signs_iff (B : Block) :
    EventSignsBlock (symKeyOf 4) ctAttEv B ↔ B = ctAtt9 := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    change msgDigest ctAttIdT = Option.some B.id at hDig
    rw [ctMsgDigest_attIdT, Option.some.injEq] at hDig
    have hIdEq : B.id = ctAtt9.id := hDig.symm
    have hPreEq := SymTerm.hash.inj
      (termToNat_injective (hBId.symm.trans (hIdEq.trans ctAtt9_id_term)))
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_ct hPreEq
    exact block_eq_fields_ct h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    exact ⟨rfl, ctSig 8, ctAtt9_id_term, ctMsgDigest_attIdT⟩

private lemma derivable_optNatTerm_ct (pub : Set SymTerm) (o : Option Nat) :
    Derivable pub (optNatTerm o) := by
  cases o with
  | none => exact Derivable.none
  | some v => exact Derivable.some (Derivable.nat v)

private lemma derivable_blockPreimage_hash_ct {pub : Set SymTerm} (B : Block) {s : SymTerm}
    (hs : s ∈ pub) : Derivable pub (.hash (blockPreimage B s)) :=
  Derivable.hash (Derivable.pair (Derivable.nat 1)
    (Derivable.pair (Derivable.nat B.slot)
      (Derivable.pair (Derivable.nat B.height)
        (Derivable.pair (derivable_optNatTerm_ct pub B.prev)
          (Derivable.pair (Derivable.pub hs)
            (Derivable.pair (Derivable.nat B.contentsHash) (Derivable.nat B.keyIndex)))))))

private lemma ctSig_mem_publishedBefore (m r : Nat) (hmr : m < r) (hm9 : m ≤ 8) :
    ctSig m ∈ publishedBefore ctEvents (symKeyOf 4) 0 0 ctG r 0 := by
  cases m with
  | zero => exact Or.inl (Or.inr rfl)
  | succ j =>
    refine Or.inr (Or.inl ⟨j + 1, hmr, ctEv (j + 1), ?_, ?_⟩)
    · have h1 : j + 1 = 1 ∨ j + 1 = 2 ∨ j + 1 = 3 ∨ j + 1 = 4 ∨
          j + 1 = 5 ∨ j + 1 = 6 ∨ j + 1 = 7 ∨ j + 1 = 8 := by omega
      rcases h1 with h | h | h | h | h | h | h | h <;> rw [h] <;> simp [ctEvents]
    · rw [ctSig_eq (j + 1)]; rfl

private lemma ctEvents_idx {r : Nat} (k : Fin (ctEvents r).length) :
    (1 ≤ r ∧ r ≤ 8 ∧ k.val = 0 ∧ (ctEvents r)[k] = ctEv r) ∨
    (r = 9 ∧ ((k.val = 0 ∧ (ctEvents r)[k] = ctEv 9) ∨
              (k.val = 1 ∧ (ctEvents r)[k] = ctAttEv))) := by
  rcases k with ⟨k, hk⟩
  match r with
  | 0 => simp [ctEvents] at hk
  | 1 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 2 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 3 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 4 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 5 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 6 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 7 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 8 =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    exact Or.inl ⟨by omega, by omega, rfl, rfl⟩
  | 9 =>
    simp only [ctEvents, List.length_cons, List.length_nil] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  | _ + 10 => simp [ctEvents] at hk

private lemma ctExec_hValidEv :
    ∀ (r : Nat) (k : Fin (ctEvents r).length),
      SymEventValid ctEvents (symKeyOf 4) 0 0 ctG r k := by
  intro r k
  rcases ctEvents_idx k with ⟨hr1, hr8, hk0, hev⟩ | ⟨rfl, ⟨hk0, hev⟩ | ⟨hk1, hev⟩⟩
  · dsimp only [SymEventValid]
    rw [hev, hk0]
    cases r with
    | zero => omega
    | succ m =>
      have hs := ctSig_mem_publishedBefore m (m + 1) (Nat.lt_succ_self m) (by omega)
      exact derivable_blockPreimage_hash_ct _ hs
  · dsimp only [SymEventValid]
    rw [hev, hk0]
    have hs := ctSig_mem_publishedBefore 8 9 (by omega) (by omega)
    exact derivable_blockPreimage_hash_ct _ hs
  · dsimp only [SymEventValid]
    rw [hev, hk1]
    have hs : ctSig 8 ∈ publishedBefore ctEvents (symKeyOf 4) 0 0 ctG 9 1 :=
      derivable_pub_subset_ct (ctSig_mem_publishedBefore 8 9 (by omega) (by omega))
    exact derivable_blockPreimage_hash_ct _ hs
where
  derivable_pub_subset_ct {t : SymTerm}
      (ht : t ∈ publishedBefore ctEvents (symKeyOf 4) 0 0 ctG 9 0) :
      t ∈ publishedBefore ctEvents (symKeyOf 4) 0 0 ctG 9 1 := by
    rcases ht with hInit | ⟨r', hr', ev', hev', hpub⟩ | ⟨ev', hev', _⟩
    · exact Or.inl hInit
    · exact Or.inr (Or.inl ⟨r', hr', ev', hev', hpub⟩)
    · simp at hev'

private lemma ctExec_hPreKnow :
    HashPreimageKnowledge (fun B => ctAdm B ∧ B.slot / 4 ≤ B.keyIndex)
      ctEvents (symKeyOf 4) 0 0 ctG := by
  intro r k v t hm
  rcases ctEvents_idx k with ⟨_, _, _, hev⟩ | ⟨rfl, ⟨_, hev⟩ | ⟨_, hev⟩⟩
  · rw [hev] at hm; cases r <;> cases hm
  · rw [hev] at hm; cases hm
  · rw [hev] at hm; cases hm

private lemma ctExec_hCustody :
    ∀ (r : Nat) (k : Fin (ctEvents r).length) (B : Block),
      let ev := (ctEvents r)[k]
      EventSignsBlock (symKeyOf 4) ev B → (ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) →
        (ev.honest = true ∧ ¬ ctExposed B.slot r) ∨
        (ev.honest = false ∧ ctExposed B.slot r) := by
  intro r k B
  dsimp only
  intro hSigns _
  rcases ctEvents_idx k with ⟨hr1, hr8, _, hev⟩ | ⟨rfl, ⟨_, hev⟩ | ⟨_, hev⟩⟩
  · rw [hev] at hSigns ⊢
    obtain rfl := (ctEv_signs_iff hr1 B).mp hSigns
    rw [ctBlk_slot]
    exact Or.inl ⟨by simp [ctEv, hr8], ctExposed_not_le8 hr1 hr8⟩
  · rw [hev] at hSigns ⊢
    obtain rfl := (ctEv_signs_iff (by omega) B).mp hSigns
    rw [ctBlk_slot]
    exact Or.inr ⟨rfl, ctExposed_9⟩
  · rw [hev] at hSigns ⊢
    obtain rfl := (ctAttEv_signs_iff B).mp hSigns
    rw [ctAtt9_slot]
    exact Or.inr ⟨rfl, ctExposed_9⟩

private lemma ctExec_hHonOnce :
    ∀ (r r' : Nat) (k : Fin (ctEvents r).length) (k' : Fin (ctEvents r').length) (B B' : Block),
      let e₁ := (ctEvents r)[k]
      let e₂ := (ctEvents r')[k']
      EventSignsBlock (symKeyOf 4) e₁ B → EventSignsBlock (symKeyOf 4) e₂ B' →
      (ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) → (ctAdm B' ∧ B'.slot / 4 ≤ B'.keyIndex) →
      e₁.honest = true → e₂.honest = true →
      B.slot = B'.slot → B = B' := by
  intro r r' k k' B B'
  dsimp only
  intro hS1 hS2 _ _ hH1 hH2 hSlot
  rcases ctEvents_idx k with ⟨hr1, hr8, _, hev1⟩ | ⟨rfl, ⟨_, hev1⟩ | ⟨_, hev1⟩⟩
  · rcases ctEvents_idx k' with ⟨hr1', hr8', _, hev2⟩ | ⟨rfl, ⟨_, hev2⟩ | ⟨_, hev2⟩⟩
    · rw [hev1] at hS1; rw [hev2] at hS2
      obtain rfl := (ctEv_signs_iff hr1 B).mp hS1
      obtain rfl := (ctEv_signs_iff hr1' B').mp hS2
      rw [ctBlk_slot, ctBlk_slot] at hSlot
      subst hSlot; rfl
    · rw [hev2] at hH2; simp [ctEv] at hH2
    · rw [hev2] at hH2; simp [ctAttEv] at hH2
  · rw [hev1] at hH1; simp [ctEv] at hH1
  · rw [hev1] at hH1; simp [ctAttEv] at hH1

def ctExec : SymbolicExecution (fun B => ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) ctExposed ctG where
  gidSeed := 0
  gRand := 0
  keyOf := symKeyOf 4
  events := ctEvents
  hGFormed := ⟨rfl, rfl⟩
  hAdm := by
    rintro B ⟨⟨k, _, _, rfl⟩ | rfl, _⟩
    · exact ⟨ctIdT k, ctBlk_formed k⟩
    · exact ⟨ctAttIdT, ctAtt9_formed⟩
  hValidEv := ctExec_hValidEv
  hPreKnow := ctExec_hPreKnow
  hCustody := ctExec_hCustody
  hHonOnce := ctExec_hHonOnce

private lemma ctExec_honestClock :
    HonestClockOn (fun B => ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) 0 ctExposed
      (traceLog (symKeyOf 4) ctEvents) := by
  intro r B hLog _ hUnexp
  obtain ⟨k, hkSigns⟩ := mem_traceLog_iff.mp hLog
  rcases ctEvents_idx k with ⟨hr1, hr8, _, hev⟩ | ⟨rfl, ⟨_, hev⟩ | ⟨_, hev⟩⟩
  · rw [hev] at hkSigns
    obtain rfl := (ctEv_signs_iff hr1 B).mp hkSigns
    rw [ctBlk_slot]; omega
  · rw [hev] at hkSigns
    obtain rfl := (ctEv_signs_iff (by omega) B).mp hkSigns
    rw [ctBlk_slot] at hUnexp
    exact False.elim (hUnexp ctExposed_9)
  · rw [hev] at hkSigns
    obtain rfl := (ctAttEv_signs_iff B).mp hkSigns
    rw [ctAtt9_slot] at hUnexp
    exact False.elim (hUnexp ctExposed_9)

private lemma ctExec_honestLag :
    HonestLagOn (fun B => ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) 0 ctExposed
      (traceLog (symKeyOf 4) ctEvents) ctG := by
  intro r B hLog _ _ hUnexp
  obtain ⟨k, hkSigns⟩ := mem_traceLog_iff.mp hLog
  rcases ctEvents_idx k with ⟨hr1, hr8, _, hev⟩ | ⟨rfl, ⟨_, hev⟩ | ⟨_, hev⟩⟩
  · rw [hev] at hkSigns
    obtain rfl := (ctEv_signs_iff hr1 B).mp hkSigns
    rw [ctBlk_slot]; omega
  · rw [hev] at hkSigns
    obtain rfl := (ctEv_signs_iff (by omega) B).mp hkSigns
    rw [ctBlk_slot] at hUnexp
    exact False.elim (hUnexp ctExposed_9)
  · rw [hev] at hkSigns
    obtain rfl := (ctAttEv_signs_iff B).mp hkSigns
    rw [ctAtt9_slot] at hUnexp
    exact False.elim (hUnexp ctExposed_9)

open Classical in
private lemma ctExec_exposureBounded :
    ExposureBounded 4 3 2 ctExposed := by
  intro v
  have hSub :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ ctExposed s r) ⊆
      ((Finset.Ico v (v + 4)).filter fun s => s % 4 = 1) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with ⟨r, _, _, hExp⟩
    exact ((ctExposed_iff s r).mp hExp).1
  have hModLe :
      ((Finset.Ico v (v + 4)).filter fun s => s % 4 = 1).card ≤ 1 := by
    have hPairwise :
        ∀ a ∈ (Finset.Ico v (v + 4)).filter (fun s => s % 4 = 1),
        ∀ b ∈ (Finset.Ico v (v + 4)).filter (fun s => s % 4 = 1), a = b := by
      intro a ha b hb
      rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
      omega
    exact Finset.card_le_one.mpr hPairwise
  have hCard := le_trans (Finset.card_le_card hSub) hModLe
  have hMax : maxByzantine 4 = 1 := by decide
  omega

open Classical in
lemma ctWindowCounts9 (v : Nat) (hv1 : 6 ≤ v) (hv2 : v ≤ 9) :
    ((Finset.Ico v (v + 4)).filter fun s =>
      ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ ctExposed s r).card = maxByzantine 4 := by
  have hEq :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ ctExposed s r) = {9} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hs1, hs2⟩, r, _, _, hExp⟩
      have hiff := (ctExposed_iff s r).mp hExp
      omega
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, 9, by omega, by omega, ctExposed_9⟩
  rw [hEq]
  decide

/-! ## Chain & SignedChain Helpers -/

def ctChain (m : Nat) : Chain :=
  (List.range (m + 1)).map ctBlk

def ctSc : Nat → SignedChain SymTerm
  | 0 => [{ block := ctG, sig := ctSig 0 }]
  | m + 1 => ctSc m ++ [{ block := ctBlk (m + 1), sig := ctSig (m + 1) }]

def ctAttChain : Chain := ctChain 8 ++ [ctAtt9]
def ctAttSc : SignedChain SymTerm := ctSc 8 ++ [{ block := ctAtt9, sig := ctAttSig }]

lemma ctChain_succ (m : Nat) : ctChain (m + 1) = ctChain m ++ [ctBlk (m + 1)] := by
  simp [ctChain, List.range_succ]

lemma ctSc_strip (m : Nat) : stripSigs (ctSc m) = ctChain m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ctSc, stripSigs, List.map_append, List.map_cons, List.map_nil, ctChain_succ]
    change stripSigs (ctSc m) ++ [ctBlk (m + 1)] = ctChain m ++ [ctBlk (m + 1)]
    rw [ih]

lemma ctAttSc_strip : stripSigs ctAttSc = ctAttChain := by
  simp only [ctAttSc, ctAttChain, stripSigs, List.map_append, List.map_cons, List.map_nil]
  change stripSigs (ctSc 8) ++ [ctAtt9] = ctChain 8 ++ [ctAtt9]
  rw [ctSc_strip 8]

lemma ctChain_len (m : Nat) : (ctChain m).length = m + 1 := by
  simp [ctChain]

lemma ctChain_head (m : Nat) : blockAt? (ctChain m) 0 = some ctG := by
  simp [blockAt?, ctChain, ctBlk_zero]

lemma ctChain_tip (m : Nat) : (ctChain m).getLast? = some (ctBlk m) := by
  induction m with
  | zero => rfl
  | succ m _ => rw [ctChain_succ, List.getLast?_append]; rfl

lemma ctChain_mem_iff {m : Nat} {B : Block} :
    B ∈ ctChain m ↔ ∃ k ≤ m, B = ctBlk k := by
  simp [ctChain, List.mem_map, List.mem_range, eq_comm]

private lemma linksOk_append_single :
    ∀ (c : Chain) (tip b : Block),
      linksOk c = true →
      c.getLast? = some tip →
      childOk tip b = true →
      linksOk (c ++ [b]) = true
  | [], _, _, _, hLast, _ => by simp at hLast
  | [x], tip, b, _, hLast, hc => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hLast
    subst hLast
    simp [linksOk, hc]
  | x :: y :: rest, tip, b, hLinks, hLast, hc => by
    simp only [linksOk, Bool.and_eq_true] at hLinks
    have hLast' : (y :: rest).getLast? = some tip := by
      simpa [List.getLast?_cons] using hLast
    have ih := linksOk_append_single (y :: rest) tip b hLinks.2 hLast' hc
    simp only [List.cons_append, linksOk, Bool.and_eq_true]
    exact ⟨hLinks.1, ih⟩

lemma ctChain_linksOk (m : Nat) : linksOk (ctChain m) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ctChain_succ]
    refine linksOk_append_single (ctChain m) (ctBlk m) (ctBlk (m + 1)) ih (ctChain_tip m) ?_
    simp only [childOk, ctBlk_slot, ctBlk_height, ctBlk_prev, beq_self_eq_true,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
    try omega

lemma ctAttChain_linksOk : linksOk ctAttChain = true := by
  rw [ctAttChain]
  refine linksOk_append_single (ctChain 8) (ctBlk 8) ctAtt9 (ctChain_linksOk 8) (ctChain_tip 8) ?_
  simp only [childOk, ctBlk_slot, ctBlk_height, ctAtt9_slot, ctAtt9_height, ctAtt9_prev,
    beq_self_eq_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
  try omega

private lemma windowCount_eq_slot_count (c : Chain) (u n : Nat) :
    windowCount c u n =
      ((c.map Block.slot).filter fun s => decide (u ≤ s ∧ s < u + n)).length := by
  unfold windowCount
  induction c with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, blockInWindow]
    split_ifs <;> simp [List.length_cons, ih]

private lemma ctChain_slots (m : Nat) :
    (ctChain m).map Block.slot = List.range (m + 1) := by
  simp [ctChain, List.map_map, Function.comp_def, ctBlk_slot]

private lemma ctAttChain_slots :
    ctAttChain.map Block.slot = List.range 10 := by
  rw [ctAttChain, List.map_append, ctChain_slots 8, List.map_singleton, ctAtt9_slot]
  decide

open Classical in
lemma ctChain_dense (m : Nat) (u : Nat) (hu : u + 4 ≤ m + 1) :
    quorum 4 ≤ windowCount (ctChain m) u 4 := by
  rw [windowCount_eq_slot_count, ctChain_slots]
  have hSub : ([u, u + 1, u + 2, u + 3] : List Nat).toFinset ⊆
      ((List.range (m + 1)).filter fun x => decide (u ≤ x ∧ x < u + 4)).toFinset := by
    intro s hs
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_filter, List.mem_range, decide_eq_true_eq] at hs ⊢
    omega
  have hNd : ([u, u + 1, u + 2, u + 3] : List Nat).Nodup := by
    change ([0, 1, 2, 3].map (fun d => u + d)).Nodup
    exact (by decide : ([0, 1, 2, 3] : List Nat).Nodup).map (fun _ _ h => by omega)
  have hLen : 4 ≤ ((List.range (m + 1)).filter fun x => decide (u ≤ x ∧ x < u + 4)).length := by
    calc 4 = ([u, u + 1, u + 2, u + 3] : List Nat).toFinset.card := by
            rw [List.toFinset_card_of_nodup hNd]; rfl
      _ ≤ ((List.range (m + 1)).filter fun x => decide (u ≤ x ∧ x < u + 4)).toFinset.card :=
            Finset.card_le_card hSub
      _ ≤ ((List.range (m + 1)).filter fun x => decide (u ≤ x ∧ x < u + 4)).length :=
            List.toFinset_card_le _
  have hQ : quorum 4 = 3 := by decide
  omega

private lemma ctChain_cons_tail (m : Nat) : ∃ rest, ctChain m = ctG :: rest := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    rcases ih with ⟨rest, hr⟩
    exact ⟨rest ++ [ctBlk (m + 1)], by rw [ctChain_succ, hr]; rfl⟩

lemma ctChain_valid_bool (m : Nat) : validChain 4 (ctChain m) = true := by
  have hGen : genesisOk ctG = true := by
    simp only [genesisOk, ctG, genesisBlock, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  obtain ⟨rest, hList⟩ := ctChain_cons_tail m
  have hDense : maturedWindowsDense 4 (ctChain m) (ctBlk m).slot = true := by
    rw [ctBlk_slot]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense
    rw [decide_eq_true_eq]
    exact ctChain_dense m u (by omega)
  have hLinks : linksOk (ctG :: rest) = true := by rw [← hList]; exact ctChain_linksOk m
  have hTip : (ctG :: rest).getLast? = some (ctBlk m) := by rw [← hList]; exact ctChain_tip m
  rw [hList]
  dsimp only [validChain]
  rw [hGen, hLinks, hTip]
  dsimp only
  rw [← hList]
  exact hDense

lemma ctChain_valid (m : Nat) : ValidChain 4 (ctChain m) :=
  validChain_sound (ctChain_valid_bool m)

open Classical in
lemma ctAttChain_valid_bool : validChain 4 ctAttChain = true := by
  have hDense : ∀ u, u + 4 ≤ 10 →
      quorum 4 ≤ windowCount ctAttChain u 4 := by
    intro u hu
    rw [windowCount_eq_slot_count, ctAttChain_slots]
    have hSub : ([u, u + 1, u + 2, u + 3] : List Nat).toFinset ⊆
        ((List.range 10).filter fun x => decide (u ≤ x ∧ x < u + 4)).toFinset := by
      intro s hs
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_filter, List.mem_range, decide_eq_true_eq] at hs ⊢
      omega
    have hNd : ([u, u + 1, u + 2, u + 3] : List Nat).Nodup := by
      change ([0, 1, 2, 3].map (fun d => u + d)).Nodup
      exact (by decide : ([0, 1, 2, 3] : List Nat).Nodup).map (fun _ _ h => by omega)
    have hLen : 4 ≤ ((List.range 10).filter fun x => decide (u ≤ x ∧ x < u + 4)).length := by
      calc 4 = ([u, u + 1, u + 2, u + 3] : List Nat).toFinset.card := by
              rw [List.toFinset_card_of_nodup hNd]; rfl
        _ ≤ ((List.range 10).filter fun x => decide (u ≤ x ∧ x < u + 4)).toFinset.card :=
              Finset.card_le_card hSub
        _ ≤ ((List.range 10).filter fun x => decide (u ≤ x ∧ x < u + 4)).length :=
              List.toFinset_card_le _
    have hQ : quorum 4 = 3 := by decide
    omega
  have hGen : genesisOk ctG = true := by
    simp only [genesisOk, ctG, genesisBlock, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  obtain ⟨rest, hRest⟩ := ctChain_cons_tail 8
  have hList : ctAttChain = ctG :: (rest ++ [ctAtt9]) := by
    rw [ctAttChain, hRest]; rfl
  have hLinks : linksOk (ctG :: (rest ++ [ctAtt9])) = true := by
    rw [← hList]; exact ctAttChain_linksOk
  have hTip : (ctG :: (rest ++ [ctAtt9])).getLast? = some ctAtt9 := by
    rw [← hList, ctAttChain, List.getLast?_append]; rfl
  rw [hList]
  dsimp only [validChain]
  rw [hGen, hLinks, hTip]
  simp only [Bool.true_and, maturedWindowsDense, List.all_eq_true]
  intro u hu
  rw [List.mem_range, ctAtt9_slot] at hu
  unfold windowDense
  rw [decide_eq_true_eq, ← hList]
  exact hDense u (by omega)

lemma ctAttChain_valid : ValidChain 4 ctAttChain :=
  validChain_sound ctAttChain_valid_bool

lemma ctSc_sigsOk (m : Nat) : sigsOk 4 symSigOps symRegistry (ctSc m) = true := by
  induction m with
  | zero =>
    simp [ctSc, sigsOk, sigOk, symSigOps, symRegistry, symKeyOf, ctSig_eq 0, ctMsgDigest_idT 0,
      ctBlk_zero]
  | succ m ih =>
    rw [ctSc, sigsOk_append]
    refine ⟨ih, ?_⟩
    simp [sigsOk, sigOk, symSigOps, symRegistry, symKeyOf, ctSig_eq (m + 1), ctMsgDigest_idT (m + 1)]
where
  sigsOk_append : ∀ (a b : SignedChain SymTerm),
      sigsOk 4 symSigOps symRegistry (a ++ b) = true ↔
      sigsOk 4 symSigOps symRegistry a = true ∧ sigsOk 4 symSigOps symRegistry b = true := by
    intro a b
    simp [sigsOk, List.all_append]

lemma ctAttSc_sigsOk : sigsOk 4 symSigOps symRegistry ctAttSc = true := by
  rw [ctAttSc, sigsOk, List.all_append, Bool.and_eq_true]
  refine ⟨by simpa [sigsOk] using ctSc_sigsOk 8, ?_⟩
  simp [sigOk, symSigOps, symRegistry, symKeyOf, ctAttSig, ctMsgDigest_attIdT]

lemma ctChain_keyMonoOk (m : Nat) : keyMonoOk 4 (ctChain m) = true := by
  rw [keyMonoOk_iff_pairwise]
  have hPair : (ctChain m).Pairwise (fun a b => a.keyIndex ≤ b.keyIndex) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [ctChain, List.getElem_map, List.getElem_range, ctBlk_keyIndex]
    exact Nat.div_le_div_right (Nat.le_of_lt hij)
  exact hPair.imp fun {a b} (h : a.keyIndex ≤ b.keyIndex)
    (_ : producerForSlot 4 a.slot = producerForSlot 4 b.slot) => h

lemma ctAttChain_keyMonoOk : keyMonoOk 4 ctAttChain = true := by
  rw [keyMonoOk_iff_pairwise]
  have hPair : ctAttChain.Pairwise (fun a b => a.keyIndex ≤ b.keyIndex) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hLen : ctAttChain.length = 10 := by simp [ctAttChain, ctChain_len]
    have hKi : ∀ idx (hidx : idx < ctAttChain.length), ctAttChain[idx].keyIndex = idx / 4 := by
      intro idx hidx
      rw [hLen] at hidx
      by_cases h9 : idx = 9
      · subst h9; simp [ctAttChain, ctChain_len, ctAtt9_keyIndex]
      · have hC8 : (ctChain 8).length = 9 := ctChain_len 8
        dsimp only [ctAttChain]
        rw [List.getElem_append_left (by rw [hC8]; omega)]
        simp [ctChain, ctBlk_keyIndex]
    rw [hKi i hi, hKi j hj]
    exact Nat.div_le_div_right (Nat.le_of_lt hij)
  exact hPair.imp fun {a b} (h : a.keyIndex ≤ b.keyIndex)
    (_ : producerForSlot 4 a.slot = producerForSlot 4 b.slot) => h

lemma ctChain_lockstepOk (m : Nat) : lockstepOk 4 (ctChain m) = true := by
  suffices ∀ (l : Chain), l.Pairwise (fun a b => a.slot ≤ b.slot ∧ a.keyIndex = a.slot / 4 ∧ b.keyIndex = b.slot / 4) →
      lockstepOk 4 l = true by
    apply this
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [ctChain, List.getElem_map, List.getElem_range, ctBlk_slot, ctBlk_keyIndex]
    exact ⟨Nat.le_of_lt hij, trivial, trivial⟩
  intro l hp
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    simp only [lockstepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun y hy => ?_, ih hp.2⟩
    rcases hp.1 y hy with ⟨hle, hx, hyk⟩
    refine ⟨fun hdiv => ?_, ?_⟩
    · rw [hx, hyk, hdiv]
    · rw [hx, hyk]; exact Nat.div_le_div_right hle

lemma ctAttChain_lockstepOk : lockstepOk 4 ctAttChain = true := by
  suffices ∀ (l : Chain), l.Pairwise (fun a b => a.slot ≤ b.slot ∧ a.keyIndex = a.slot / 4 ∧ b.keyIndex = b.slot / 4) →
      lockstepOk 4 l = true by
    apply this
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hLen : ctAttChain.length = 10 := by simp [ctAttChain, ctChain_len]
    have hSlotKi : ∀ idx (hidx : idx < ctAttChain.length),
        ctAttChain[idx].slot = idx ∧ ctAttChain[idx].keyIndex = idx / 4 := by
      intro idx hidx
      rw [hLen] at hidx
      by_cases h9 : idx = 9
      · subst h9; simp [ctAttChain, ctChain_len, ctAtt9_slot, ctAtt9_keyIndex]
      · have hC8 : (ctChain 8).length = 9 := ctChain_len 8
        dsimp only [ctAttChain]
        rw [List.getElem_append_left (by rw [hC8]; omega)]
        simp [ctChain, ctBlk_slot, ctBlk_keyIndex]
    obtain ⟨his, hik⟩ := hSlotKi i hi
    obtain ⟨hjs, hjk⟩ := hSlotKi j hj
    exact ⟨by omega, by rw [his, hik], by rw [hjs, hjk]⟩
  intro l hp
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.pairwise_cons] at hp
    simp only [lockstepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun y hy => ?_, ih hp.2⟩
    rcases hp.1 y hy with ⟨hle, hx, hyk⟩
    refine ⟨fun hdiv => ?_, ?_⟩
    · rw [hx, hyk, hdiv]
    · rw [hx, hyk]; exact Nat.div_le_div_right hle

lemma ctChain_schedPinned (m : Nat) :
    schedPinned (fun s => s / 4) (ctChain m) = true := by
  rw [schedPinned, List.all_eq_true]
  intro B hB
  rcases ctChain_mem_iff.mp hB with ⟨k, _, rfl⟩
  rw [decide_eq_true_eq, ctBlk_slot, ctBlk_keyIndex]

lemma ctAttChain_schedPinned :
    schedPinned (fun s => s / 4) ctAttChain = true := by
  rw [schedPinned, List.all_eq_true]
  intro B hB
  rw [ctAttChain, List.mem_append] at hB
  rcases hB with hB8 | hB9
  · rcases ctChain_mem_iff.mp hB8 with ⟨k, _, rfl⟩
    rw [decide_eq_true_eq, ctBlk_slot, ctBlk_keyIndex]
  · simp only [List.mem_singleton] at hB9
    subst hB9
    rw [decide_eq_true_eq, ctAtt9_slot, ctAtt9_keyIndex]

lemma ctSc_signedAt (m : Nat) (hm : m ≤ 9) (R : Nat) (hmR : m ≤ R) :
    SymSignedChainAt 4 ctEvents 0 0 ctG R (ctSc m) := by
  induction m with
  | zero =>
    intro sb hsb hne
    simp only [ctSc, List.mem_singleton] at hsb
    subst hsb
    exact False.elim (hne ctBlk_zero)
  | succ m ih =>
    intro sb hsb hne
    rw [ctSc, List.mem_append, List.mem_singleton] at hsb
    rcases hsb with hsb | rfl
    · exact ih (by omega) (by omega) sb hsb hne
    · refine Derivable.pub (Or.inr ⟨m + 1, hmR, ctEv (m + 1), ?_, ?_⟩)
      · have hCases : m + 1 = 1 ∨ m + 1 = 2 ∨ m + 1 = 3 ∨ m + 1 = 4 ∨
            m + 1 = 5 ∨ m + 1 = 6 ∨ m + 1 = 7 ∨ m + 1 = 8 ∨ m + 1 = 9 := by omega
        rcases hCases with h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [ctEvents]
      · rw [ctSig_eq (m + 1)]; rfl

lemma ctAttSc_signedAt :
    SymSignedChainAt 4 ctEvents 0 0 ctG 11 ctAttSc := by
  intro sb hsb hne
  rw [ctAttSc, List.mem_append, List.mem_singleton] at hsb
  rcases hsb with hsb | rfl
  · exact ctSc_signedAt 8 (by omega) 11 (by omega) sb hsb hne
  · refine Derivable.pub (Or.inr ⟨9, by decide, ctAttEv, ?_, rfl⟩)
    simp [ctEvents]

lemma ctChain_adm (m : Nat) (hm : m ≤ 9) :
    ∀ B ∈ ctChain m, B ≠ ctG → ctAdm B ∧ B.slot / 4 ≤ B.keyIndex := by
  intro B hB hne
  rcases ctChain_mem_iff.mp hB with ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => exact False.elim (hne ctBlk_zero)
    | succ _ => omega
  exact ⟨Or.inl ⟨k, hk1, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩

lemma ctAttChain_adm :
    ∀ B ∈ ctAttChain, B ≠ ctG → ctAdm B ∧ B.slot / 4 ≤ B.keyIndex := by
  intro B hB hne
  rw [ctAttChain, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB8 | rfl
  · exact ctChain_adm 8 (by omega) B hB8 hne
  · exact ⟨Or.inr rfl, by rw [ctAtt9_slot, ctAtt9_keyIndex]⟩

private lemma ctBlk_signedAtNonGen {k R : Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hkR : k ≤ R) :
    SymSignedAtNonGen (symKeyOf 4) ctEvents 0 0 ctG R (ctBlk k) := by
  cases k with
  | zero => omega
  | succ m =>
    refine ⟨?_, ctSig m, ctIdT (m + 1), 0, ctBlk_id_term m, ctMsgDigest_idT (m + 1), ?_⟩
    · intro hEq
      have hs := congrArg Block.slot hEq
      rw [ctBlk_slot] at hs
      simp [ctG, genesisBlock] at hs
    · refine Derivable.pub (Or.inr ⟨m + 1, hkR, ctEv (m + 1), ?_, ?_⟩)
      · have hCases : m + 1 = 1 ∨ m + 1 = 2 ∨ m + 1 = 3 ∨ m + 1 = 4 ∨
            m + 1 = 5 ∨ m + 1 = 6 ∨ m + 1 = 7 ∨ m + 1 = 8 ∨ m + 1 = 9 := by omega
        rcases hCases with h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [ctEvents]
      · rfl

private lemma ctAtt9_signedAtNonGen :
    SymSignedAtNonGen (symKeyOf 4) ctEvents 0 0 ctG 11 ctAtt9 := by
  refine ⟨?_, ctSig 8, ctAttIdT, 0, ctAtt9_id_term, ctMsgDigest_attIdT, ?_⟩
  · intro hEq
    have hs := congrArg Block.slot hEq
    rw [ctAtt9_slot] at hs
    simp [ctG, genesisBlock] at hs
  · exact Derivable.pub (Or.inr ⟨9, by decide, ctAttEv, by simp [ctEvents], rfl⟩)

def ctClaim7 : CertClaim :=
  { tipId := (ctBlk 7).id
    tipSlot := 7
    tipHeight := 7
    tail := [ctBlk 5, ctBlk 6, ctBlk 7] }

private lemma ctClaim7_tail_eq :
    ctClaim7.tail = (ctChain 7).filter fun x => decide (ctClaim7.tipSlot + 2 - 4 ≤ x.slot) := by
  have h5 : (ctBlk 5).slot = 5 := ctBlk_slot 5
  have h6 : (ctBlk 6).slot = 6 := ctBlk_slot 6
  have h7 : (ctBlk 7).slot = 7 := ctBlk_slot 7
  have h0 : (ctBlk 0).slot = 0 := ctBlk_slot 0
  have h1 : (ctBlk 1).slot = 1 := ctBlk_slot 1
  have h2 : (ctBlk 2).slot = 2 := ctBlk_slot 2
  have h3 : (ctBlk 3).slot = 3 := ctBlk_slot 3
  have h4 : (ctBlk 4).slot = 4 := ctBlk_slot 4
  have hc : ctChain 7 = [ctBlk 0, ctBlk 1, ctBlk 2, ctBlk 3, ctBlk 4, ctBlk 5, ctBlk 6, ctBlk 7] := by
    simp [ctChain, List.range_succ]
  rw [hc]
  simp only [ctClaim7, List.filter_cons, List.filter_nil,
    h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

private lemma ctHistory7_signed (R : Nat) (hR : 7 ≤ R) :
    ∀ B ∈ ctChain 7, B = ctG ∨
      (SymSignedAtNonGen (symKeyOf 4) ctEvents 0 0 ctG R B ∧ ctAdm B ∧ B.slot / 4 ≤ B.keyIndex) := by
  intro B hB
  rcases ctChain_mem_iff.mp hB with ⟨k, hk7, rfl⟩
  cases k with
  | zero => exact Or.inl ctBlk_zero
  | succ m =>
    exact Or.inr ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
      Or.inl ⟨m + 1, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩

private lemma ctClaim7_tipId : (ctBlk 7).id = ctClaim7.tipId := by
  dsimp only [ctClaim7]

def ctGrounded7 (R : Nat) (hR : 7 ≤ R) :
    GroundedHistory 4
      (fun B => SymSignedAtNonGen (symKeyOf 4) ctEvents 0 0 ctG R B ∧
        (ctAdm B ∧ B.slot / 4 ≤ B.keyIndex))
      ctG ctClaim7 (ctChain 7) where
  valid := ctChain_valid_bool 7
  head := ctChain_head 7
  tip := ⟨ctBlk 7, ctChain_tip 7, ctClaim7_tipId, ctBlk_slot 7, ctBlk_height 7⟩
  tail_eq := ctClaim7_tail_eq
  len_eq := by rw [ctChain_len]; rfl
  signed := ctHistory7_signed R hR

def ctGroundedSched7 (R : Nat) (hR : 7 ≤ R) :
    GroundedHistorySched 4 (fun s => s / 4)
      (fun B => B = ctG ∨
        (SymSignedAtNonGen (symKeyOf 4) ctEvents 0 0 ctG R B ∧ ctAdm B))
      ctG ctClaim7 (ctChain 7) where
  valid := ctChain_valid_bool 7
  pinned := ctChain_schedPinned 7
  head := ctChain_head 7
  tip := ⟨ctBlk 7, ctChain_tip 7, ctClaim7_tipId, ctBlk_slot 7, ctBlk_height 7⟩
  tail_eq := ctClaim7_tail_eq
  len_eq := by rw [ctChain_len]; rfl
  signed := fun B hB => by
    rcases ctHistory7_signed R hR B hB with rfl | ⟨h1, h2, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩

private lemma ctDense_cert_hon (u : Nat) (hu1 : (ctClaim7.tipSlot : Int) + 2 - 4 ≤ (u : Int))
    (hu2 : u + 4 ≤ (ctBlk 9).slot + 1) :
    quorum 4 ≤ windowCount (ctClaim7.tail ++ [ctBlk 8, ctBlk 9]) u 4 := by
  rw [ctBlk_slot] at hu2
  have hu : u = 5 ∨ u = 6 := by dsimp [ctClaim7] at hu1; omega
  rw [windowCount_eq_slot_count]
  have hSlots : (ctClaim7.tail ++ [ctBlk 8, ctBlk 9]).map Block.slot = [5, 6, 7, 8, 9] := by
    simp [ctClaim7, ctBlk_slot]
  rw [hSlots]
  rcases hu with rfl | rfl <;> decide

private lemma ctDense_cert_att (u : Nat) (hu1 : (ctClaim7.tipSlot : Int) + 2 - 4 ≤ (u : Int))
    (hu2 : u + 4 ≤ ctAtt9.slot + 1) :
    quorum 4 ≤ windowCount (ctClaim7.tail ++ [ctBlk 8, ctAtt9]) u 4 := by
  rw [ctAtt9_slot] at hu2
  have hu : u = 5 ∨ u = 6 := by dsimp [ctClaim7] at hu1; omega
  rw [windowCount_eq_slot_count]
  have hSlots : (ctClaim7.tail ++ [ctBlk 8, ctAtt9]).map Block.slot = [5, 6, 7, 8, 9] := by
    simp [ctClaim7, ctBlk_slot, ctAtt9_slot]
  rw [hSlots]
  rcases hu with rfl | rfl <;> decide

private lemma ctLinks_cert_hon : linksOk [ctBlk 8, ctBlk 9] = true := by
  simp only [linksOk, childOk, ctBlk_slot, ctBlk_height, ctBlk_prev, beq_self_eq_true,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
  try omega

private lemma ctLinks_cert_att : linksOk [ctBlk 8, ctAtt9] = true := by
  simp only [linksOk, childOk, ctBlk_slot, ctBlk_height, ctAtt9_slot, ctAtt9_height, ctAtt9_prev,
    beq_self_eq_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
  try omega

/-! ## The 6 Joint Cross-Time Model Witnesses (`R = 9`, `R' = 11`, `h = 5`) -/

open Classical in
/-- #1 Joint cross-time witness for `symbolic_timed_light_client_finality`
(`n = 4, δ_s = 0 < φ = 2, R = 9, R' = 11, h = 5`), with exposed slot `9` at `r = 9`,
attacker event `ctAttEv` at `r = 9`, and differing chains `ctChain 9 ≠ ctAttChain`. -/
theorem symbolic_timed_light_client_finality_witness :
    ctExposed 9 9 ∧
    ctAttEv ∈ ctEvents 9 ∧
    ctAttEv.honest = false ∧
    ctChain 7 ++ [ctBlk 8, ctBlk 9] ≠ ctChain 7 ++ [ctBlk 8, ctAtt9] ∧
    (∀ v, 6 ≤ v → v ≤ 9 →
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 2 ∧ ctExposed s r).card = maxByzantine 4) ∧
    blockAt? (ctChain 7 ++ [ctBlk 8, ctBlk 9]) 5 =
      blockAt? (ctChain 7 ++ [ctBlk 8, ctAtt9]) 5 := by
  refine ⟨ctExposed_9, by simp [ctEvents], rfl, ?_, ctWindowCounts9, ?_⟩
  · intro h
    have hLast := congrArg List.getLast? h
    simp only [List.getLast?_append] at hLast
    injection hLast with hB
    exact ctAtt9_ne_ctBlk9 hB.symm
  · have h8slot : (ctBlk 8).slot = 8 := ctBlk_slot 8
    have h8ht : (ctBlk 8).height = 8 := ctBlk_height 8
    have h9slot : (ctBlk 9).slot = 9 := ctBlk_slot 9
    have h9ht : (ctBlk 9).height = 9 := ctBlk_height 9
    have ha9slot : ctAtt9.slot = 9 := ctAtt9_slot
    have ha9ht : ctAtt9.height = 9 := ctAtt9_height
    exact symbolic_timed_light_client_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
      (by decide) ctExec ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded
      (by decide) (R := 9) (R' := 11) (cl := ctClaim7) (cl' := ctClaim7)
      (s₁ := ctBlk 8) (s₁' := ctBlk 8) (srest := [ctBlk 9]) (srest' := [ctAtt9])
      (sTip := ctBlk 9) (sTip' := ctAtt9)
      rfl rfl
      ⟨h8ht, by dsimp [ctClaim7]; omega, by rw [ctBlk_prev 7, ctClaim7_tipId]⟩
      ctLinks_cert_hon ctDense_cert_hon
      ⟨h8ht, by dsimp [ctClaim7]; omega, by rw [ctBlk_prev 7, ctClaim7_tipId]⟩
      ctLinks_cert_att ctDense_cert_att
      (fun B hB => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
            Or.inl ⟨8, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩
        · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
            Or.inl ⟨9, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩)
      (fun B hB => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
            Or.inl ⟨8, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩
        · exact ⟨ctAtt9_signedAtNonGen, Or.inr rfl, by rw [ctAtt9_slot, ctAtt9_keyIndex]⟩)
      (by omega) (by omega)
      (ctGrounded7 9 (by omega)) (ctGrounded7 11 (by omega))
      (by omega)
      (h := 5) (by omega)

/-- #2 Joint cross-time witness for `symbolic_keyrot_loss_finality` (`R = 9, R' = 11, h = 5`). -/
theorem symbolic_keyrot_loss_finality_witness :
    stripSigs (ctSc 9) ≠ stripSigs ctAttSc ∧
    blockAt? (stripSigs (ctSc 9)) 5 = blockAt? (stripSigs ctAttSc) 5 := by
  have hS1 := ctSc_strip 9
  have hS2 := ctAttSc_strip
  refine ⟨?_, ?_⟩
  · intro h
    rw [hS1, hS2] at h
    have hLast := congrArg List.getLast? h
    rw [ctChain_tip 9, ctAttChain, List.getLast?_append] at hLast
    injection hLast with hB
    exact ctAtt9_ne_ctBlk9 hB.symm
  · have hVal1 : validSignedChainK 4 symSigOps symRegistry (ctSc 9) = true := by
      simp [validSignedChainK, validChainK, ctSc_sigsOk 9, hS1, ctChain_valid_bool 9,
        ctChain_keyMonoOk 9]
    have hVal2 : validSignedChainK 4 symSigOps symRegistry ctAttSc = true := by
      simp [validSignedChainK, validChainK, ctAttSc_sigsOk, hS2, ctAttChain_valid_bool,
        ctAttChain_keyMonoOk]
    exact symbolic_keyrot_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
      ctExec rfl ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded (by decide)
      (R := 9) (R' := 11) hVal1 hVal2
      (by rw [hS1]; exact ctChain_head 9)
      (by rw [hS2, ctAttChain, blockAt?, List.getElem?_append_left (by rw [ctChain_len]; omega)]
          exact ctChain_head 8)
      (by rw [hS1]; exact ctChain_adm 9 (by omega))
      (by rw [hS2]; exact ctAttChain_adm)
      (ctSc_signedAt 9 (by omega) 9 (by omega))
      ctAttSc_signedAt
      (by rw [hS1]; exact ctChain_tip 9)
      (by rw [hS2, ctAttChain, List.getLast?_append]; rfl)
      (by rw [ctBlk_slot]; omega)
      (by simp [ctAtt9_slot])
      (by simp [tipHeightD, hS1, hS2, ctChain_tip 9, ctAttChain, List.getLast?_append,
            ctBlk_height, ctAtt9_height])
      (h := 5) (by simp [tipHeightD, hS1, ctChain_tip 9, ctBlk_height])

/-- #3 Joint cross-time witness for `symbolic_lockstep_loss_finality` (`R = 9, R' = 11, h = 5`). -/
theorem symbolic_lockstep_loss_finality_witness :
    blockAt? (stripSigs (ctSc 9)) 5 = blockAt? (stripSigs ctAttSc) 5 := by
  have hS1 := ctSc_strip 9
  have hS2 := ctAttSc_strip
  have hVal1 : validSignedChainLock 4 symSigOps symRegistry (ctSc 9) = true := by
    simp [validSignedChainLock, validChainK, ctSc_sigsOk 9, hS1, ctChain_valid_bool 9,
      ctChain_keyMonoOk 9, ctChain_lockstepOk 9]
  have hVal2 : validSignedChainLock 4 symSigOps symRegistry ctAttSc = true := by
    simp [validSignedChainLock, validChainK, ctAttSc_sigsOk, hS2, ctAttChain_valid_bool,
      ctAttChain_keyMonoOk, ctAttChain_lockstepOk]
  exact symbolic_lockstep_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (by decide)
    ctExec rfl ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded (by decide)
    (R := 9) (R' := 11) hVal1 hVal2
    (by rw [hS1]; exact ctChain_head 9)
    (by rw [hS2, ctAttChain, blockAt?, List.getElem?_append_left (by rw [ctChain_len]; omega)]
        exact ctChain_head 8)
    (by rw [hS1]; exact ctChain_adm 9 (by omega))
    (by rw [hS2]; exact ctAttChain_adm)
    (ctSc_signedAt 9 (by omega) 9 (by omega))
    ctAttSc_signedAt
    (by rw [hS1]; exact ctChain_tip 9)
    (by rw [hS2, ctAttChain, List.getLast?_append]; rfl)
    (by rw [ctBlk_slot]; omega)
    (by simp [ctAtt9_slot])
    (by simp [tipHeightD, hS1, hS2, ctChain_tip 9, ctAttChain, List.getLast?_append,
          ctBlk_height, ctAtt9_height])
    (h := 5) (by simp [tipHeightD, hS1, ctChain_tip 9, ctBlk_height])

/-- #4 Joint cross-time witness for `symbolic_sched_loss_finality` (`R = 9, R' = 11, h = 5`). -/
theorem symbolic_sched_loss_finality_witness :
    blockAt? (stripSigs (ctSc 9)) 5 = blockAt? (stripSigs ctAttSc) 5 := by
  have hS1 := ctSc_strip 9
  have hS2 := ctAttSc_strip
  have hVal1 : validSignedChainSched 4 (fun s => s / 4) symSigOps symRegistry (ctSc 9) = true := by
    simp [validSignedChainSched, ctSc_sigsOk 9, hS1, ctChain_valid_bool 9, ctChain_schedPinned 9]
  have hVal2 : validSignedChainSched 4 (fun s => s / 4) symSigOps symRegistry ctAttSc = true := by
    simp [validSignedChainSched, ctAttSc_sigsOk, hS2, ctAttChain_valid_bool, ctAttChain_schedPinned]
  exact symbolic_sched_loss_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    ctExec rfl ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded (by decide)
    (R := 9) (R' := 11) hVal1 hVal2
    (by rw [hS1]; exact ctChain_head 9)
    (by rw [hS2, ctAttChain, blockAt?, List.getElem?_append_left (by rw [ctChain_len]; omega)]
        exact ctChain_head 8)
    (by rw [hS1]; exact ctChain_adm 9 (by omega))
    (by rw [hS2]; exact ctAttChain_adm)
    (ctSc_signedAt 9 (by omega) 9 (by omega))
    ctAttSc_signedAt
    (by rw [hS1]; exact ctChain_tip 9)
    (by rw [hS2, ctAttChain, List.getLast?_append]; rfl)
    (by rw [ctBlk_slot]; omega)
    (by simp [ctAtt9_slot])
    (by simp [tipHeightD, hS1, hS2, ctChain_tip 9, ctAttChain, List.getLast?_append,
          ctBlk_height, ctAtt9_height])
    (h := 5) (by simp [tipHeightD, hS1, ctChain_tip 9, ctBlk_height])

/-- #5 Joint cross-time witness for `symbolic_sched_exposure_finality` (`R = 9, R' = 11, h = 5`). -/
theorem symbolic_sched_exposure_finality_witness :
    blockAt? (stripSigs (ctSc 9)) 5 = blockAt? (stripSigs ctAttSc) 5 := by
  have hS1 := ctSc_strip 9
  have hS2 := ctAttSc_strip
  have hVal1 : validSignedChainSched 4 (fun s => s / 4) symSigOps symRegistry (ctSc 9) = true := by
    simp [validSignedChainSched, ctSc_sigsOk 9, hS1, ctChain_valid_bool 9, ctChain_schedPinned 9]
  have hVal2 : validSignedChainSched 4 (fun s => s / 4) symSigOps symRegistry ctAttSc = true := by
    simp [validSignedChainSched, ctAttSc_sigsOk, hS2, ctAttChain_valid_bool, ctAttChain_schedPinned]
  exact symbolic_sched_exposure_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (Adm := ctAdm) (Controlled := ctControlled) (Stolen := ctStolen)
    ctExec rfl ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded (by decide)
    (R := 9) (R' := 11) hVal1 hVal2
    (by rw [hS1]; exact ctChain_head 9)
    (by rw [hS2, ctAttChain, blockAt?, List.getElem?_append_left (by rw [ctChain_len]; omega)]
        exact ctChain_head 8)
    (by rw [hS1]; exact fun B hB hne => (ctChain_adm 9 (by omega) B hB hne).1)
    (by rw [hS2]; exact fun B hB hne => (ctAttChain_adm B hB hne).1)
    (ctSc_signedAt 9 (by omega) 9 (by omega))
    ctAttSc_signedAt
    (by rw [hS1]; exact ctChain_tip 9)
    (by rw [hS2, ctAttChain, List.getLast?_append]; rfl)
    (by rw [ctBlk_slot]; omega)
    (by simp [ctAtt9_slot])
    (by simp [tipHeightD, hS1, hS2, ctChain_tip 9, ctAttChain, List.getLast?_append,
          ctBlk_height, ctAtt9_height])
    (h := 5) (by simp [tipHeightD, hS1, ctChain_tip 9, ctBlk_height])

/-- #6 Joint cross-time witness for `symbolic_sched_exposure_certified_finality` (`R = 9, R' = 11, h = 5`). -/
theorem symbolic_sched_exposure_certified_finality_witness :
    blockAt? (ctChain 7 ++ [ctBlk 8, ctBlk 9]) 5 =
      blockAt? (ctChain 7 ++ [ctBlk 8, ctAtt9]) 5 := by
  have h8slot : (ctBlk 8).slot = 8 := ctBlk_slot 8
  have h8ht : (ctBlk 8).height = 8 := ctBlk_height 8
  have h9slot : (ctBlk 9).slot = 9 := ctBlk_slot 9
  have h9ht : (ctBlk 9).height = 9 := ctBlk_height 9
  have ha9slot : ctAtt9.slot = 9 := ctAtt9_slot
  have ha9ht : ctAtt9.height = 9 := ctAtt9_height
  exact symbolic_sched_exposure_certified_finality (n := 4) (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (schedule := fun s => s / 4) (by decide)
    (Adm := ctAdm) (Controlled := ctControlled) (Stolen := ctStolen)
    ctExec rfl ctExec_honestClock ctExec_honestLag (by decide) ctExec_exposureBounded (by decide)
    (R := 9) (R' := 11) (cl := ctClaim7) (cl' := ctClaim7)
    (s₁ := ctBlk 8) (s₁' := ctBlk 8) (srest := [ctBlk 9]) (srest' := [ctAtt9])
    (sTip := ctBlk 9) (sTip' := ctAtt9)
    rfl rfl
    ⟨h8ht, by dsimp [ctClaim7]; omega, by rw [ctBlk_prev 7, ctClaim7_tipId]⟩
    ctLinks_cert_hon ctDense_cert_hon
    ⟨h8ht, by dsimp [ctClaim7]; omega, by rw [ctBlk_prev 7, ctClaim7_tipId]⟩
    ctLinks_cert_att ctDense_cert_att
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
          Or.inl ⟨8, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩
      · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
          Or.inl ⟨9, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact ⟨ctBlk_signedAtNonGen (by omega) (by omega) (by omega),
          Or.inl ⟨8, by omega, by omega, rfl⟩, by rw [ctBlk_slot, ctBlk_keyIndex]⟩
      · exact ⟨ctAtt9_signedAtNonGen, Or.inr rfl, by rw [ctAtt9_slot, ctAtt9_keyIndex]⟩)
    (by omega) (by omega)
    (ctGroundedSched7 9 (by omega)) (ctGroundedSched7 11 (by omega))
    (by omega)
    (h := 5) (by omega)

end SymbolicCrossTimeWitness

end MoltPetit.Model
