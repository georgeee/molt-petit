import Spec.SymbolicCrypto256H
import Rust.SymbolicSelectTimedH

/-!
# Horizon-`8` Concrete Witness for the 256-bit Symbolic Live-Run Theorems

Instantiates `SymbolicSyncRun256H`, `SymbolicRustTimedExecution`, and
`SymbolicRustSignedTimedExecution` with `H = 8`, `n = 4`, `delta = 2`, `.Plain`,
and offline faults at slots `3` and `7` (plus an adversarial `witScBad` wire chain at
slot `1` rejected at runtime by `sigs_ok`), and applies all three headline Rust
corollaries — including a finality witness at two distinct times `t = 6 < t' = 8`
with `k = 1`, `k + n = 5 < 6` (`mB1` stays put).
-/

namespace Rust

open Aeneas Std Result MoltPetit.Model

def witRosterGen : Nat → Nat := fun s => s

def witH0 : molt_petit.Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
def witH1 : molt_petit.Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
def witH2 : molt_petit.Hash := ⟨2#u64, 0#u64, 0#u64, 0#u64⟩
def witH3 : molt_petit.Hash := ⟨3#u64, 0#u64, 0#u64, 0#u64⟩
def witH4 : molt_petit.Hash := ⟨4#u64, 0#u64, 0#u64, 0#u64⟩
def witH5 : molt_petit.Hash := ⟨5#u64, 0#u64, 0#u64, 0#u64⟩
def witH6 : molt_petit.Hash := ⟨6#u64, 0#u64, 0#u64, 0#u64⟩
def witH7 : molt_petit.Hash := ⟨7#u64, 0#u64, 0#u64, 0#u64⟩

def witG : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := witH0,
    contents_hash := witH0, key_index := 0#u64 }

def witB1 : molt_petit.Block :=
  { slot := 1#u64, height := 1#u64, prev := some witH0, id := witH1,
    contents_hash := witH0, key_index := 0#u64 }

def witB2 : molt_petit.Block :=
  { slot := 2#u64, height := 2#u64, prev := some witH1, id := witH2,
    contents_hash := witH0, key_index := 0#u64 }

def witB4 : molt_petit.Block :=
  { slot := 4#u64, height := 3#u64, prev := some witH2, id := witH3,
    contents_hash := witH0, key_index := 0#u64 }

def witB5 : molt_petit.Block :=
  { slot := 5#u64, height := 4#u64, prev := some witH3, id := witH4,
    contents_hash := witH0, key_index := 0#u64 }

def witB6 : molt_petit.Block :=
  { slot := 6#u64, height := 5#u64, prev := some witH4, id := witH5,
    contents_hash := witH0, key_index := 0#u64 }

def witB8 : molt_petit.Block :=
  { slot := 8#u64, height := 6#u64, prev := some witH5, id := witH6,
    contents_hash := witH0, key_index := 0#u64 }

def mB0 : MoltPetit.Model.Block := toModelBlock witG
def mB1 : MoltPetit.Model.Block := toModelBlock witB1
def mB2 : MoltPetit.Model.Block := toModelBlock witB2
def mB4 : MoltPetit.Model.Block := toModelBlock witB4
def mB5 : MoltPetit.Model.Block := toModelBlock witB5
def mB6 : MoltPetit.Model.Block := toModelBlock witB6
def mB8 : MoltPetit.Model.Block := toModelBlock witB8

def pre0 : SymTerm := genesisPreimage 0 mB0
def idT0 : SymTerm := SymTerm.hash pre0
def sig0 : SymTerm := SymTerm.sig (symKeyOf 4 mB0).1 (symKeyOf 4 mB0).2 idT0 0

def pre1 : SymTerm := blockPreimage mB1 sig0
def idT1 : SymTerm := SymTerm.hash pre1
def sig1 : SymTerm := SymTerm.sig (symKeyOf 4 mB1).1 (symKeyOf 4 mB1).2 idT1 0

def pre2 : SymTerm := blockPreimage mB2 sig1
def idT2 : SymTerm := SymTerm.hash pre2
def sig2 : SymTerm := SymTerm.sig (symKeyOf 4 mB2).1 (symKeyOf 4 mB2).2 idT2 0

def pre4 : SymTerm := blockPreimage mB4 sig2
def idT4 : SymTerm := SymTerm.hash pre4
def sig4 : SymTerm := SymTerm.sig (symKeyOf 4 mB4).1 (symKeyOf 4 mB4).2 idT4 0

def pre5 : SymTerm := blockPreimage mB5 sig4
def idT5 : SymTerm := SymTerm.hash pre5
def sig5 : SymTerm := SymTerm.sig (symKeyOf 4 mB5).1 (symKeyOf 4 mB5).2 idT5 0

def pre6 : SymTerm := blockPreimage mB6 sig5
def idT6 : SymTerm := SymTerm.hash pre6
def sig6 : SymTerm := SymTerm.sig (symKeyOf 4 mB6).1 (symKeyOf 4 mB6).2 idT6 0

def pre8 : SymTerm := blockPreimage mB8 sig6
def idT8 : SymTerm := SymTerm.hash pre8
def sig8 : SymTerm := SymTerm.sig (symKeyOf 4 mB8).1 (symKeyOf 4 mB8).2 idT8 0

def witH256 (t : SymTerm) : molt_petit.Hash :=
  if t = pre0 then witH0
  else if t = pre1 then witH1
  else if t = pre2 then witH2
  else if t = pre4 then witH3
  else if t = pre5 then witH4
  else if t = pre6 then witH5
  else if t = pre8 then witH6
  else witH7

def witEvents : Nat → List SymEvent
  | 1 => [{ key := symKeyOf 4 mB1, msg := idT1, rand := 0, honest := true }]
  | 2 => [{ key := symKeyOf 4 mB2, msg := idT2, rand := 0, honest := true }]
  | 4 => [{ key := symKeyOf 4 mB4, msg := idT4, rand := 0, honest := true }]
  | 5 => [{ key := symKeyOf 4 mB5, msg := idT5, rand := 0, honest := true }]
  | 6 => [{ key := symKeyOf 4 mB6, msg := idT6, rand := 0, honest := true }]
  | 8 => [{ key := symKeyOf 4 mB8, msg := idT8, rand := 0, honest := true }]
  | _ => []

def witSlotIdx : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 5
  | _ => 6

def canonM : Nat → MoltPetit.Model.Chain
  | 0 => [mB0]
  | 1 => [mB0, mB1]
  | 2 => [mB0, mB1, mB2]
  | 3 => [mB0, mB1, mB2, mB4]
  | 4 => [mB0, mB1, mB2, mB4, mB5]
  | 5 => [mB0, mB1, mB2, mB4, mB5, mB6]
  | _ => [mB0, mB1, mB2, mB4, mB5, mB6, mB8]

def witChainR : Nat → molt_petit.Chain
  | 0 => .Cons witG .Nil
  | 1 => .Cons witG (.Cons witB1 .Nil)
  | 2 => .Cons witG (.Cons witB1 (.Cons witB2 .Nil))
  | 3 => .Cons witG (.Cons witB1 (.Cons witB2 (.Cons witB4 .Nil)))
  | 4 => .Cons witG (.Cons witB1 (.Cons witB2 (.Cons witB4 (.Cons witB5 .Nil))))
  | 5 => .Cons witG (.Cons witB1 (.Cons witB2 (.Cons witB4 (.Cons witB5 (.Cons witB6 .Nil)))))
  | _ => .Cons witG (.Cons witB1 (.Cons witB2 (.Cons witB4 (.Cons witB5 (.Cons witB6 (.Cons witB8 .Nil))))))

def witRecvPreM (_ : Unit) (_ : Nat) : List MoltPetit.Model.Chain := []

def witRecvPostM (_ : Unit) : Nat → List MoltPetit.Model.Chain
  | 1 => [canonM 1]
  | 2 => [canonM 1, canonM 2]
  | 3 => [canonM 1, canonM 2]
  | 4 => [canonM 1, canonM 2, canonM 3]
  | 5 => [canonM 1, canonM 2, canonM 3, canonM 4]
  | 6 => [canonM 1, canonM 2, canonM 3, canonM 4, canonM 5]
  | 7 => [canonM 1, canonM 2, canonM 3, canonM 4, canonM 5]
  | 8 => [canonM 1, canonM 2, canonM 3, canonM 4, canonM 5, canonM 6]
  | _ => []

def witPostChainM (_ : Unit) (s : Nat) : MoltPetit.Model.Chain :=
  canonM (witSlotIdx s)

private def witNewId (_ : Unit) : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 8 => 6
  | _ => 0

def witAdm (B : MoltPetit.Model.Block) : Prop :=
  B = mB1 ∨ B = mB2 ∨ B = mB4 ∨ B = mB5 ∨ B = mB6 ∨ B = mB8

lemma witH256_pre0 : witH256 pre0 = witH0 := by simp [witH256]
lemma witH256_pre1 : witH256 pre1 = witH1 := by
  simp [witH256, (by decide : pre1 ≠ pre0)]
lemma witH256_pre2 : witH256 pre2 = witH2 := by
  simp [witH256, (by decide : pre2 ≠ pre0), (by decide : pre2 ≠ pre1)]
lemma witH256_pre4 : witH256 pre4 = witH3 := by
  simp [witH256, (by decide : pre4 ≠ pre0), (by decide : pre4 ≠ pre1),
    (by decide : pre4 ≠ pre2)]
lemma witH256_pre5 : witH256 pre5 = witH4 := by
  simp [witH256, (by decide : pre5 ≠ pre0), (by decide : pre5 ≠ pre1),
    (by decide : pre5 ≠ pre2), (by decide : pre5 ≠ pre4)]
lemma witH256_pre6 : witH256 pre6 = witH5 := by
  simp [witH256, (by decide : pre6 ≠ pre0), (by decide : pre6 ≠ pre1),
    (by decide : pre6 ≠ pre2), (by decide : pre6 ≠ pre4), (by decide : pre6 ≠ pre5)]
lemma witH256_pre8 : witH256 pre8 = witH6 := by
  simp [witH256, (by decide : pre8 ≠ pre0), (by decide : pre8 ≠ pre1),
    (by decide : pre8 ≠ pre2), (by decide : pre8 ≠ pre4), (by decide : pre8 ≠ pre5),
    (by decide : pre8 ≠ pre6)]

private lemma wit_mkGenesisId_eq : mkGenesisId256 witH256 0 = 0 := by
  unfold mkGenesisId256
  have hPre : genesisPreimage 0 (genesisBlock 0) = pre0 := by decide
  rw [hPre, witH256_pre0]
  decide

lemma wit_genesis_eq : genesisBlock (mkGenesisId256 witH256 0) = mB0 := by
  rw [wit_mkGenesisId_eq]
  decide

lemma wit_pre_in_occ :
    pre0 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre1 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre2 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre4 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre5 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre6 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
    pre8 ∈ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨1, by omega, (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)
  · exact Or.inr (Or.inl ⟨2, by omega, (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)
  · exact Or.inr (Or.inl ⟨4, by omega, (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)
  · exact Or.inr (Or.inl ⟨5, by omega, (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)
  · exact Or.inr (Or.inl ⟨6, by omega, (witEvents 6)[0]'(by decide), by simp [witEvents], rfl⟩)
  · exact Or.inr (Or.inl ⟨8, by omega, (witEvents 8)[0]'(by decide), by simp [witEvents], rfl⟩)

lemma wit_occ_sub :
    ∀ t ∈ OccPreimages256H witEvents 8 0 mB0 ∅,
      t = pre0 ∨ t = pre1 ∨ t = pre2 ∨ t = pre4 ∨ t = pre5 ∨ t = pre6 ∨ t = pre8 := by
  intro t ht
  rcases ht with rfl | ⟨r, hr, ev, hev, hMsg⟩ | hEmp
  · exact Or.inl rfl
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [witEvents, List.mem_singleton, List.not_mem_nil] at hev
    · subst hev; cases hMsg; exact Or.inr (Or.inl rfl)
    · subst hev; cases hMsg; exact Or.inr (Or.inr (Or.inl rfl))
    · subst hev; cases hMsg; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · subst hev; cases hMsg; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · subst hev; cases hMsg; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · subst hev; cases hMsg; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · cases hEmp

lemma wit_h256Inj :
    Hash256InjOn witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) := by
  intro t₁ t₂ h₁ h₂ hEq
  rcases wit_occ_sub t₁ h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases wit_occ_sub t₂ h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [witH256_pre0, witH256_pre1, witH256_pre2, witH256_pre4, witH256_pre5,
        witH256_pre6, witH256_pre8] at hEq
       exact absurd (congrArg (fun z => z.a.val) hEq) (by decide))

private lemma wit_formed :
    ∀ ⦃B : MoltPetit.Model.Block⦄, witAdm B →
      SymFormed256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 B := by
  have hS := wit_pre_in_occ
  have f0 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB0 idT0 :=
    SymFormedTerm256.genesis hS.1 (by decide) (by rw [show genesisPreimage 0 mB0 = pre0 from rfl, witH256_pre0]; decide)
  have f1 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB1 idT1 :=
    SymFormedTerm256.step f0
      (by change Option.some (Rust.hashToNat (witH256 pre0)) = Option.some mB0.id; rw [witH256_pre0]; decide)
      hS.2.1 (by decide) (by change mB1.id = hashToNat (witH256 pre1); rw [witH256_pre1]; decide)
  have f2 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB2 idT2 :=
    SymFormedTerm256.step f1
      (by change Option.some (Rust.hashToNat (witH256 pre1)) = Option.some mB1.id; rw [witH256_pre1]; decide)
      hS.2.2.1 (by decide) (by change mB2.id = hashToNat (witH256 pre2); rw [witH256_pre2]; decide)
  have f4 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB4 idT4 :=
    SymFormedTerm256.step f2
      (by change Option.some (Rust.hashToNat (witH256 pre2)) = Option.some mB2.id; rw [witH256_pre2]; decide)
      hS.2.2.2.1 (by decide) (by change mB4.id = hashToNat (witH256 pre4); rw [witH256_pre4]; decide)
  have f5 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB5 idT5 :=
    SymFormedTerm256.step f4
      (by change Option.some (Rust.hashToNat (witH256 pre4)) = Option.some mB4.id; rw [witH256_pre4]; decide)
      hS.2.2.2.2.1 (by decide) (by change mB5.id = hashToNat (witH256 pre5); rw [witH256_pre5]; decide)
  have f6 : SymFormedTerm256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 mB6 idT6 :=
    SymFormedTerm256.step f5
      (by change Option.some (Rust.hashToNat (witH256 pre5)) = Option.some mB5.id; rw [witH256_pre5]; decide)
      hS.2.2.2.2.2.1 (by decide) (by change mB6.id = hashToNat (witH256 pre6); rw [witH256_pre6]; decide)
  intro B hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, f1⟩
  · exact ⟨_, f2⟩
  · exact ⟨_, f4⟩
  · exact ⟨_, f5⟩
  · exact ⟨_, f6⟩
  · exact ⟨_, SymFormedTerm256.step f6
      (by change Option.some (Rust.hashToNat (witH256 pre6)) = Option.some mB6.id; rw [witH256_pre6]; decide)
      hS.2.2.2.2.2.2 (by decide)
      (by change mB8.id = hashToNat (witH256 pre8); rw [witH256_pre8]; decide)⟩

private lemma derivable_pair6 {pub : Set SymTerm}
    (a b c d e f : SymTerm)
    (ha : Derivable pub a) (hb : Derivable pub b) (hc : Derivable pub c)
    (hd : Derivable pub d) (he : Derivable pub e) (hf : Derivable pub f) :
    Derivable pub (.pair (.nat 1) (.pair a (.pair b (.pair c (.pair d (.pair e f)))))) :=
  Derivable.pair (Derivable.nat 1)
    (Derivable.pair ha (Derivable.pair hb (Derivable.pair hc (Derivable.pair hd (Derivable.pair he hf)))))

lemma wit_validEv :
    ∀ r ≤ 9, ∀ (k : Fin (witEvents r).length),
      SymEventValid witEvents (symKeyOf 4) 0 0 mB0 r k := by
  intro r hr k
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 1 0) (.hash pre1)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub (Or.inl (Or.inr rfl)))
      (Derivable.nat _) (Derivable.nat _))
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 2 0) (.hash pre2)
    have hPub : sig1 ∈ publishedBefore witEvents (symKeyOf 4) 0 0 mB0 2 0 :=
      Or.inr (Or.inl ⟨1, by omega, (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub hPub)
      (Derivable.nat _) (Derivable.nat _))
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 4 0) (.hash pre4)
    have hPub : sig2 ∈ publishedBefore witEvents (symKeyOf 4) 0 0 mB0 4 0 :=
      Or.inr (Or.inl ⟨2, by omega, (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub hPub)
      (Derivable.nat _) (Derivable.nat _))
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 5 0) (.hash pre5)
    have hPub : sig4 ∈ publishedBefore witEvents (symKeyOf 4) 0 0 mB0 5 0 :=
      Or.inr (Or.inl ⟨4, by omega, (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub hPub)
      (Derivable.nat _) (Derivable.nat _))
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 6 0) (.hash pre6)
    have hPub : sig5 ∈ publishedBefore witEvents (symKeyOf 4) 0 0 mB0 6 0 :=
      Or.inr (Or.inl ⟨5, by omega, (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub hPub)
      (Derivable.nat _) (Derivable.nat _))
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k
    simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change Derivable (publishedBefore witEvents (symKeyOf 4) 0 0 mB0 8 0) (.hash pre8)
    have hPub : sig6 ∈ publishedBefore witEvents (symKeyOf 4) 0 0 mB0 8 0 :=
      Or.inr (Or.inl ⟨6, by omega, (witEvents 6)[0]'(by decide), by simp [witEvents], rfl⟩)
    exact Derivable.hash (derivable_pair6 _ _ _ _ _ _ (Derivable.nat _) (Derivable.nat _)
      (Derivable.some (Derivable.nat _)) (Derivable.pub hPub)
      (Derivable.nat _) (Derivable.nat _))
  · exact Fin.elim0 k

private lemma wit_h256Pre :
    Hash256PreimageKnowledgeH witH256 (OccPreimages256H witEvents 8 0 mB0 ∅)
      witEvents 8 (symKeyOf 4) 0 0 mB0 := by
  intro r _ k v t hMsg
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; cases hMsg
  · exact Fin.elim0 k

private lemma wit_sel_keep_eq {now : Nat} {cur cand : MoltPetit.Model.Chain}
    (hLen : cand.length ≤ cur.length) (hTip : tipSlotD cand ≤ tipSlotD cur) :
    sel 4 2 now (toModelMode256 4 witRosterGen .Plain) mB0 witAdm cur cand = cur := by
  unfold sel selCond
  split_ifs with h
  · rcases h.2.2.2.2.2.2.2 with hGt | ⟨_, hSlotGt⟩ <;> omega
  · rfl

lemma wit_canonM_adm (k : Nat) :
    ∀ B ∈ canonM k, B = mB0 ∨ (witAdm B ∧ True) := by
  intro B hB
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk6
  · simp only [canonM, List.mem_singleton] at hB; exact Or.inl hB
  · simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, trivial⟩
  · simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
  · simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
  · simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), trivial⟩
  · simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl rfl, trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), trivial⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), trivial⟩
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
    | _ + 6 =>
      simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inl rfl, trivial⟩
      · exact Or.inr ⟨Or.inr (Or.inl rfl), trivial⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), trivial⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), trivial⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), trivial⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), trivial⟩

private lemma wit_sel_canonM_step {now : Nat} {a b : Nat}
    (ha : a ≤ 5) (hb : b = a + 1)
    (hVal : validChain 4 (canonM b) = true)
    (hHead : (canonM b).head? = some mB0)
    (hTipLo : tipSlotD (canonM b) ≤ now)
    (hTipHi : now ≤ tipSlotD (canonM b) + 2)
    (hRec : 4 ≤ now → 3 ≤ tipSlotD (canonM b)) :
    sel 4 2 now (toModelMode256 4 witRosterGen .Plain) mB0 witAdm (canonM a) (canonM b) = canonM b := by
  unfold sel
  rw [if_pos]
  refine ⟨hVal, rfl, hHead, wit_canonM_adm b, hTipLo, hTipHi, fun _ => hRec, Or.inl ?_⟩
  subst hb
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma wit_hPostSucc :
    ∀ (_p : Unit) (s : Nat), s + 1 ≤ 8 →
      witPostChainM () (s + 1) =
        let preC := (witRecvPreM () (s + 1)).foldl
          (sel 4 2 s (toModelMode256 4 witRosterGen .Plain) mB0 witAdm)
          (witPostChainM () s)
        (witRecvPostM () (s + 1)).foldl
          (sel 4 2 (s + 1) (toModelMode256 4 witRosterGen .Plain) mB0 witAdm)
          preC := by
  intro _ s hs
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    exact (wit_sel_canonM_step (a := 0) (b := 1) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun h4 => by omega)).symm
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 1) (cand := canonM 1) (by decide) (by decide)]
    exact (wit_sel_canonM_step (a := 1) (b := 2) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun h4 => by omega)).symm
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 2) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 2) (cand := canonM 2) (by decide) (by decide)]
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 2) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 2) (cand := canonM 2) (by decide) (by decide)]
    exact (wit_sel_canonM_step (a := 2) (b := 3) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun _ => by decide)).symm
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 3) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 3) (cand := canonM 2) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 3) (cand := canonM 3) (by decide) (by decide)]
    exact (wit_sel_canonM_step (a := 3) (b := 4) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun _ => by decide)).symm
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 4) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 4) (cand := canonM 2) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 4) (cand := canonM 3) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 4) (cand := canonM 4) (by decide) (by decide)]
    exact (wit_sel_canonM_step (a := 4) (b := 5) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun _ => by decide)).symm
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 2) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 3) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 4) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 5) (by decide) (by decide)]
  · simp only [witPostChainM, witSlotIdx, witRecvPreM, witRecvPostM, List.foldl_nil, List.foldl_cons]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 1) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 2) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 3) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 4) (by decide) (by decide)]
    rw [wit_sel_keep_eq (cur := canonM 5) (cand := canonM 5) (by decide) (by decide)]
    exact (wit_sel_canonM_step (a := 5) (b := 6) (by omega) rfl (by decide) (by decide)
      (by decide) (by decide) (fun _ => by decide)).symm

private lemma wit_produced_eq (s : Nat) (hs1 : 1 ≤ s) (hsH : s ≤ 8) :
    safetyProduced 4 2 (toModelMode256 4 witRosterGen .Plain) mB0 witAdm
      (fun u => u = 3 ∨ u = 7) (fun _ => some ()) witNewId (fun _ _ => 0) (fun _ _ => 0)
      witRecvPreM witPostChainM () s =
    match s with
    | 1 => some mB1
    | 2 => some mB2
    | 4 => some mB4
    | 5 => some mB5
    | 6 => some mB6
    | 8 => some mB8
    | _ => none := by
  dsimp only [safetyProduced]
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide
  · rw [if_neg (by omega)]
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide
  · rw [if_neg (by omega)]
  · rw [if_pos ⟨by omega, by omega, rfl⟩]
    dsimp only [safetyPreChain, witRecvPreM, List.foldl_nil, witPostChainM, witSlotIdx, witNewId,
      toModelMode256]
    decide

private lemma wit_preChain_canon (s : Nat) (hs : s ≤ 8) :
    safetyPreChain 4 2 (toModelMode256 4 witRosterGen .Plain) mB0 witAdm
      witRecvPreM witPostChainM () s =
    match s with
    | 0 => canonM 0
    | 1 => canonM 0
    | 2 => canonM 1
    | 3 => canonM 2
    | 4 => canonM 2
    | 5 => canonM 3
    | 6 => canonM 4
    | 7 => canonM 5
    | _ => canonM 5 := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma wit_ev_eq_block {r : Nat} (k : Fin (witEvents r).length) {B : MoltPetit.Model.Block}
    (hAdm : witAdm B)
    (hSign : EventSignsBlock256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) (witEvents r)[k] B) :
    match r with
    | 1 => B = mB1
    | 2 => B = mB2
    | 4 => B = mB4
    | 5 => B = mB5
    | 6 => B = mB6
    | 8 => B = mB8
    | _ => False := by
  obtain ⟨_, pSig, _, hBid, hDig⟩ := hSign
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r ≥ 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT1 = Option.some B.id at hDig
    simp only [idT1, msgDigest256, witH256_pre1] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd (Option.some.inj hDig) (by decide)
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT2 = Option.some B.id at hDig
    simp only [idT2, msgDigest256, witH256_pre2] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Option.some.inj hDig) (by decide)
    · rfl
    all_goals exact absurd (Option.some.inj hDig) (by decide)
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT4 = Option.some B.id at hDig
    simp only [idT4, msgDigest256, witH256_pre4] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · rfl
    all_goals exact absurd (Option.some.inj hDig) (by decide)
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT5 = Option.some B.id at hDig
    simp only [idT5, msgDigest256, witH256_pre5] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · rfl
    all_goals exact absurd (Option.some.inj hDig) (by decide)
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT6 = Option.some B.id at hDig
    simp only [idT6, msgDigest256, witH256_pre6] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · rfl
    · exact absurd (Option.some.inj hDig) (by decide)
  · exact Fin.elim0 k
  · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    change msgDigest256 witH256 idT8 = Option.some B.id at hDig
    simp only [idT8, msgDigest256, witH256_pre8] at hDig
    rcases hAdm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · exact absurd (Option.some.inj hDig) (by decide)
    · rfl
  · match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
    | _ + 9 => exact Fin.elim0 k

noncomputable def witRun :
    SymbolicSyncRun256H 4 (toModelMode256 4 witRosterGen .Plain) 2 8 where
  Owner := Unit
  ownerOf := fun _ => some ()
  inNet := fun _ _ => True
  honestNonempty := ⟨()⟩
  gidSeed := 0
  gRand := 0
  h256 := witH256
  extra := ∅
  Adm := witAdm
  exposed := fun _ _ => False
  rented := fun _ => False
  advBad := fun _ => False
  offline := fun s => s = 3 ∨ s = 7
  outOfT := fun _ => False
  honest_mapped := fun s _ _ _ => ⟨(), rfl, trivial, fun _ => trivial⟩
  events := witEvents
  K := 10
  σ_t := 1
  δ_t := 1
  d_net := 1
  pre := fun _ s => s * 10
  post := fun _ s => s * 10 + 9
  newId := witNewId
  ch := fun _ _ => 0
  kiOwn := fun _ _ => 0
  recvPre := witRecvPreM
  recvPost := witRecvPostM
  postChain := witPostChainM
  hPostZero := fun _ => by rw [wit_genesis_eq]; rfl
  hPostSucc := fun p s hs => by
    rw [wit_genesis_eq]
    exact wit_hPostSucc p s hs
  hMode := { genesis_ok := fun _ => ⟨rfl, trivial⟩, extend_ok := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, trivial⟩ }
  hAdmFormed := fun B hB => by
    rw [wit_genesis_eq]
    exact wit_formed hB
  hValidEv := fun r hr k => by
    rw [wit_genesis_eq]
    exact wit_validEv r hr k
  h256Inj := by
    rw [wit_genesis_eq]
    exact wit_h256Inj
  h256Pre := by
    rw [wit_genesis_eq]
    exact wit_h256Pre
  hT := by omega
  hPreLo := fun _ _ _ _ => by omega
  hPreHi := fun _ _ _ _ => by omega
  hPostLo := fun _ _ _ _ => by omega
  hPostHi := fun _ _ _ _ => by omega
  hRecvPreSigned := fun _ _ _ _ _ hc => by simp [witRecvPreM] at hc
  hRecvPostSigned := fun p s c hs1 hsH hc B hB hBG => by
    rw [wit_genesis_eq] at hBG ⊢
    refine ⟨hBG, ?_⟩
    have hS := wit_pre_in_occ
    have hSignedB : ∀ (R : Nat), B = mB1 ∨ B = mB2 ∨ B = mB4 ∨ B = mB5 ∨ B = mB6 ∨ B = mB8 →
        (B = mB1 → 1 ≤ R) → (B = mB2 → 2 ≤ R) → (B = mB4 → 4 ≤ R) →
        (B = mB5 → 5 ≤ R) → (B = mB6 → 6 ≤ R) → (B = mB8 → 8 ≤ R) →
        ∃ (pSig msg : SymTerm) (ρ : Nat),
          blockPreimage B pSig ∈ OccPreimages256H witEvents 8 0 mB0 ∅ ∧
          B.id = Rust.hashToNat (witH256 (blockPreimage B pSig)) ∧
          msgDigest256 witH256 msg = Option.some B.id ∧
          Derivable (publishedBy witEvents (symKeyOf 4) 0 0 mB0 R)
            (.sig (symKeyOf 4 B).1 (symKeyOf 4 B).2 msg ρ) := by
      intro R hBm h1 h2 h4 h5 h6 h8
      rcases hBm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨sig0, idT1, 0, hS.2.1, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre1)) = Option.some mB1.id; rw [witH256_pre1]; decide,
          Derivable.pub (Or.inr ⟨1, h1 rfl, (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
      · exact ⟨sig1, idT2, 0, hS.2.2.1, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre2)) = Option.some mB2.id; rw [witH256_pre2]; decide,
          Derivable.pub (Or.inr ⟨2, h2 rfl, (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
      · exact ⟨sig2, idT4, 0, hS.2.2.2.1, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre4)) = Option.some mB4.id; rw [witH256_pre4]; decide,
          Derivable.pub (Or.inr ⟨4, h4 rfl, (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
      · exact ⟨sig4, idT5, 0, hS.2.2.2.2.1, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre5)) = Option.some mB5.id; rw [witH256_pre5]; decide,
          Derivable.pub (Or.inr ⟨5, h5 rfl, (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
      · exact ⟨sig5, idT6, 0, hS.2.2.2.2.2.1, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre6)) = Option.some mB6.id; rw [witH256_pre6]; decide,
          Derivable.pub (Or.inr ⟨6, h6 rfl, (witEvents 6)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
      · exact ⟨sig6, idT8, 0, hS.2.2.2.2.2.2, by decide,
          by change Option.some (Rust.hashToNat (witH256 pre8)) = Option.some mB8.id; rw [witH256_pre8]; decide,
          Derivable.pub (Or.inr ⟨8, h8 rfl, (witEvents 8)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [witRecvPostM, List.mem_singleton] at hc; subst hc
      simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact False.elim (hBG rfl)
      · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h)
    · simp only [witRecvPostM, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
      · rcases hB with rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h)
      · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hBG rfl)
        · exact hSignedB _ (Or.inl rfl) (fun _ => by omega) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun _ => by omega) (fun h => by cases h) (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => by omega)
            (fun h => by cases h)
        · exact hSignedB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun _ => by omega)
  hHonAdm := fun _ s b hs1 hsH hProd => by
    rw [wit_genesis_eq, wit_produced_eq s hs1 hsH] at hProd
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hProd <;> subst hProd
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  hCustody := fun r hr k _ _ _ _ _ _ => Or.inl ⟨by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Fin.elim0 k
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · exact Fin.elim0 k
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · exact Fin.elim0 k
    · obtain ⟨k, hk⟩ := k; simp only [witEvents, List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    · exact Fin.elim0 k,
    id⟩
  hHonestProd := fun r hr k B hSign _ hAdm _ _ _ => by
    rw [wit_genesis_eq]
    rw [wit_genesis_eq] at hSign
    have hBeq := wit_ev_eq_block k hAdm hSign
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim hBeq
    · subst hBeq
      refine ⟨(), 1, 10, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 1 (by omega) (by omega)]
    · subst hBeq
      refine ⟨(), 2, 20, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 2 (by omega) (by omega)]
    · exact False.elim hBeq
    · subst hBeq
      refine ⟨(), 4, 40, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 4 (by omega) (by omega)]
    · subst hBeq
      refine ⟨(), 5, 50, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 5 (by omega) (by omega)]
    · subst hBeq
      refine ⟨(), 6, 60, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 6 (by omega) (by omega)]
    · exact False.elim hBeq
    · subst hBeq
      refine ⟨(), 8, 80, by omega, by omega, ?_, by omega, by omega, by decide⟩
      rw [wit_produced_eq 8 (by omega) (by omega)]
    · exact False.elim hBeq
  hExpDecomp := fun _ _ _ _ _ _ _ hExp => False.elim hExp
  hNet := fun _ s b hs1 hsH _ hProd v s' hs'H _ hArr => by
    rw [wit_genesis_eq, wit_produced_eq s hs1 hsH] at hProd
    rw [wit_genesis_eq, wit_preChain_canon s hsH]
    have hLe : s ≤ s' := by omega
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 0 ++ [mB1] = canonM 1 := rfl
      rw [hCat]
      rcases (by omega : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [witRecvPostM]
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 1 ++ [mB2] = canonM 2 := rfl
      rw [hCat]
      rcases (by omega : s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [witRecvPostM]
    · simp at hProd
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 2 ++ [mB4] = canonM 3 := rfl
      rw [hCat]
      rcases (by omega : s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with
        rfl | rfl | rfl | rfl | rfl <;> simp [witRecvPostM]
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 3 ++ [mB5] = canonM 4 := rfl
      rw [hCat]
      rcases (by omega : s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with rfl | rfl | rfl | rfl <;> simp [witRecvPostM]
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 4 ++ [mB6] = canonM 5 := rfl
      rw [hCat]
      rcases (by omega : s' = 6 ∨ s' = 7 ∨ s' = 8) with rfl | rfl | rfl <;> simp [witRecvPostM]
    · simp at hProd
    · simp only [Option.some.injEq] at hProd; subst hProd
      have hCat : canonM 5 ++ [mB8] = canonM 6 := rfl
      rw [hCat]
      rcases (by omega : s' = 8) with rfl; simp [witRecvPostM]

lemma wit_u64_le {m : Nat} (hm : m ≤ 20) : m ≤ U64.max := by scalar_tac

lemma wit_canonM_ov (k : Nat) : ChainNoOverflow256 4#u64 (canonM k) := by
  have hLen : (canonM k).length ≤ 20 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
      rfl | rfl | rfl | rfl | rfl | rfl | hk
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => simp [canonM]
  refine ⟨wit_u64_le hLen, fun B hB => ?_⟩
  rcases wit_canonM_adm k B hB with rfl | ⟨hA, _⟩
  · exact ⟨wit_u64_le (by decide), wit_u64_le (by decide)⟩
  · rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨wit_u64_le (by decide), wit_u64_le (by decide)⟩

private lemma wit_toModelChainR (k : Nat) : toModelChain (witChainR k) = canonM k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
    | _ + 6 => rfl

lemma wit_toModelBlock_inj {a b : molt_petit.Block} (h : toModelBlock a = toModelBlock b) :
    a = b := by
  cases a with | mk sa ha pa ia ca ka =>
  cases b with | mk sb hb pb ib cb kb =>
  simp only [toModelBlock, MoltPetit.Model.Block.mk.injEq] at h
  have hPrev : pa = pb := by
    cases pa <;> cases pb <;> simp at h
    · rfl
    · exact congrArg Option.some (hashToNat_inj h.2.2.1)
  have hs : sa = sb := UScalar.eq_of_val_eq h.1
  have hh : ha = hb := UScalar.eq_of_val_eq h.2.1
  have hi : ia = ib := hashToNat_inj h.2.2.2.1
  have hc : ca = cb := hashToNat_inj h.2.2.2.2.1
  have hk : ka = kb := UScalar.eq_of_val_eq h.2.2.2.2.2
  subst hPrev hs hh hi hc hk
  rfl

lemma wit_toModelChain_inj :
    ∀ {c₁ c₂ : molt_petit.Chain}, toModelChain c₁ = toModelChain c₂ → c₁ = c₂
  | .Nil, .Nil, _ => rfl
  | .Cons a t₁, .Cons b t₂, h => by
    simp only [toModelChain, List.cons.injEq] at h
    have hb : a = b := wit_toModelBlock_inj h.1
    have ht : t₁ = t₂ := wit_toModelChain_inj h.2
    rw [hb, ht]

private lemma wit_toChainList_eq (cs : molt_petit.ChainList) :
    toChainList cs = toChainList256 cs := by
  induction cs with
  | CNil => rfl
  | CCons _ _ ih => simp only [toChainList, toChainList256, ih]

lemma wit_foldl_adm_eq
    {n delta now : Nat} {spec : MoltPetit.Model.ModeSpec n} {G : MoltPetit.Model.Block}
    {Adm₁ Adm₂ : MoltPetit.Model.Block → Prop} :
    ∀ (l : List MoltPetit.Model.Chain) (acc : MoltPetit.Model.Chain),
      (∀ c ∈ l, ∀ B ∈ c, B = G ∨ (Adm₁ B ∧ spec.blockFilter B)) →
      (∀ c ∈ l, ∀ B ∈ c, B = G ∨ (Adm₂ B ∧ spec.blockFilter B)) →
      l.foldl (MoltPetit.Model.sel n delta now spec G Adm₁) acc =
        l.foldl (MoltPetit.Model.sel n delta now spec G Adm₂) acc
  | [], acc, _, _ => rfl
  | c :: cs, acc, h1, h2 => by
    have hc1 := h1 c (by simp)
    have hc2 := h2 c (by simp)
    have hcond : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c ↔
        MoltPetit.Model.selCond n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.selCond]
      exact ⟨fun ⟨a1, a2, a3, _, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, hc2, a5, a6, a7, a8⟩,
        fun ⟨a1, a2, a3, _, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, hc1, a5, a6, a7, a8⟩⟩
    have hstep : MoltPetit.Model.sel n delta now spec G Adm₁ acc c =
        MoltPetit.Model.sel n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.sel]
      by_cases hp : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c
      · rw [if_pos hp, if_pos (hcond.mp hp)]
      · rw [if_neg hp, if_neg (fun hq => hp (hcond.mpr hq))]
    simp only [List.foldl_cons, hstep]
    exact wit_foldl_adm_eq cs _ (fun c' hc' => h1 c' (by simp [hc']))
      (fun c' hc' => h2 c' (by simp [hc']))

private def witRecvPreRust (_ : Unit) (_ : Nat) : molt_petit.ChainList := .CNil

private def witRecvPostRust (_ : Unit) : Nat → molt_petit.ChainList
  | 1 => .CCons (witChainR 1) .CNil
  | 2 => .CCons (witChainR 1) (.CCons (witChainR 2) .CNil)
  | 3 => .CCons (witChainR 1) (.CCons (witChainR 2) .CNil)
  | 4 => .CCons (witChainR 1) (.CCons (witChainR 2) (.CCons (witChainR 3) .CNil))
  | 5 => .CCons (witChainR 1) (.CCons (witChainR 2) (.CCons (witChainR 3) (.CCons (witChainR 4) .CNil)))
  | 6 => .CCons (witChainR 1) (.CCons (witChainR 2) (.CCons (witChainR 3) (.CCons (witChainR 4) (.CCons (witChainR 5) .CNil))))
  | 7 => .CCons (witChainR 1) (.CCons (witChainR 2) (.CCons (witChainR 3) (.CCons (witChainR 4) (.CCons (witChainR 5) .CNil))))
  | 8 => .CCons (witChainR 1) (.CCons (witChainR 2) (.CCons (witChainR 3) (.CCons (witChainR 4) (.CCons (witChainR 5) (.CCons (witChainR 6) .CNil)))))
  | _ => .CNil

def witPreRust (_ : Unit) : Nat → molt_petit.Chain
  | 0 => witChainR 0
  | 1 => witChainR 0
  | 2 => witChainR 1
  | 3 => witChainR 2
  | 4 => witChainR 2
  | 5 => witChainR 3
  | 6 => witChainR 4
  | 7 => witChainR 5
  | _ => witChainR 5

def witPostRust (_ : Unit) (s : Nat) : molt_petit.Chain := witChainR (witSlotIdx s)

private lemma wit_recvPostRust_spec (s : Nat) (hs : s ≤ 8) (c : molt_petit.Chain)
    (hc : c ∈ toChainList256 (witRecvPostRust () s)) :
    ∃ j ≤ 6, c = witChainR j := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [witRecvPostRust, toChainList256] at hc
  · simp only [witRecvPostRust, toChainList256, List.mem_singleton] at hc
    exact ⟨1, by omega, hc⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  · simp only [witRecvPostRust, toChainList256, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩

private def witTimedExec :
    SymbolicRustTimedExecution
      (n := 4#u64) (delta := 2#u64) (mode := .Plain) (rosterGen := witRosterGen) (H := 8)
      witRun witG where
  hG := by change genesisBlock (mkGenesisId256 witH256 0) = mB0; exact wit_genesis_eq
  recvPreRust := witRecvPreRust
  recvPostRust := witRecvPostRust
  hRecvPre := fun _ _ _ => rfl
  hRecvPost := fun _ s hs => by
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hPreAdm := fun _ _ _ _ hc => by simp [witRecvPreRust, toChainList256] at hc
  hPostAdm := fun _ s hs c hc B hB => by
    obtain ⟨j, _, rfl⟩ := wit_recvPostRust_spec s hs c hc
    rw [wit_toModelChainR j] at hB
    exact wit_canonM_adm j B hB
  rustPre := witPreRust
  rustPost := witPostRust
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 hs hsu => by
    rw [witRecvPreRust, molt_petit.select_chain_list]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hStepPost := fun p s sp1 hs hsp1 => by
    cases p
    have hPreLen : (toModelChain (witPreRust () (s + 1))).length ≤ U64.max := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact wit_u64_le (by decide)
    have hAdm' : ∀ c ∈ toChainList (witRecvPostRust () (s + 1)), ∀ B ∈ toModelChain c,
        B = toModelBlock witG ∨ (witAdm B ∧ (toModelMode 4 witRosterGen .Plain).blockFilter B) := by
      intro c hc B hB
      rw [wit_toChainList_eq] at hc
      obtain ⟨j, _, rfl⟩ := wit_recvPostRust_spec (s + 1) hs c hc
      rw [wit_toModelChainR j] at hB
      exact wit_canonM_adm j B hB
    obtain ⟨res, hres, hresM⟩ := select_chain_list_equiv (n := 4#u64) (delta := 2#u64)
      (now := sp1) (by decide) (by scalar_tac) (fun _ h => by cases h)
      (g := witG) (Adm := witAdm) (witRecvPostRust () (s + 1)) (witPreRust () (s + 1))
      (Or.inr (by scalar_tac)) hAdm' hPreLen
    have hListEq : ((toChainList (witRecvPostRust () (s + 1))).map toModelChain) =
        witRecvPostM () (s + 1) := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hPreEq : toModelChain (witPreRust () (s + 1)) = witPostChainM () s := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hPostEq : toModelChain (witPostRust () (s + 1)) = witPostChainM () (s + 1) := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hResM' : toModelChain res = toModelChain (witPostRust () (s + 1)) := by
      rw [hresM, hListEq, hPreEq, hsp1, hPostEq]
      have hSucc := (wit_hPostSucc () s hs).symm
      simpa only [witRecvPreM, List.foldl_nil, toModelMode, toModelMode256] using hSucc
    rw [hres, wit_toModelChain_inj hResM']

private def witSig0 : molt_petit.Hash := ⟨100#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig1 : molt_petit.Hash := ⟨101#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig2 : molt_petit.Hash := ⟨102#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig3 : molt_petit.Hash := ⟨103#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig4 : molt_petit.Hash := ⟨104#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig5 : molt_petit.Hash := ⟨105#u64, 0#u64, 0#u64, 0#u64⟩
private def witSig6 : molt_petit.Hash := ⟨106#u64, 0#u64, 0#u64, 0#u64⟩

private def witHashEqb (x y : molt_petit.Hash) : Bool :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

private lemma witHashEqb_iff {x y : molt_petit.Hash} : witHashEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [witHashEqb, Bool.and_eq_true, beq_iff_eq]

private def witScBad : molt_petit.SignedChain := .SCons witG witH0 .SNil
private def witScHon1 : molt_petit.SignedChain := .SCons witG witSig0 (.SCons witB1 witSig1 .SNil)
private def witScHon2 : molt_petit.SignedChain :=
  .SCons witG witSig0 (.SCons witB1 witSig1 (.SCons witB2 witSig2 .SNil))
private def witScHon3 : molt_petit.SignedChain :=
  .SCons witG witSig0 (.SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 .SNil)))
private def witScHon4 : molt_petit.SignedChain :=
  .SCons witG witSig0 (.SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4 .SNil))))
private def witScHon5 : molt_petit.SignedChain :=
  .SCons witG witSig0 (.SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4 (.SCons witB6 witSig5 .SNil)))))
private def witScHon6 : molt_petit.SignedChain :=
  .SCons witG witSig0 (.SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4 (.SCons witB6 witSig5 (.SCons witB8 witSig6 .SNil))))))

private def witCrypto : molt_petit.Crypto Unit where
  verify := fun _ _ b s => ok (
    (witHashEqb b.id witH0 && witHashEqb s witSig0) ||
    (witHashEqb b.id witH1 && witHashEqb s witSig1) ||
    (witHashEqb b.id witH2 && witHashEqb s witSig2) ||
    (witHashEqb b.id witH3 && witHashEqb s witSig3) ||
    (witHashEqb b.id witH4 && witHashEqb s witSig4) ||
    (witHashEqb b.id witH5 && witHashEqb s witSig5) ||
    (witHashEqb b.id witH6 && witHashEqb s witSig6))
  key_for := fun _ _ _ => ok witH0
  sign := fun _ _ _ => ok witSig0
  cert_verify := fun _ _ => ok false
  cert_claim := fun _ _ => fail .panic

private def witSigOps : MoltPetit.Model.SigOps molt_petit.Hash Unit Unit where
  sign := fun _ _ => witSig0
  verify := fun _ B s =>
    (decide (B.id = 0) && witHashEqb s witSig0) ||
    (decide (B.id = 1) && witHashEqb s witSig1) ||
    (decide (B.id = 2) && witHashEqb s witSig2) ||
    (decide (B.id = 3) && witHashEqb s witSig3) ||
    (decide (B.id = 4) && witHashEqb s witSig4) ||
    (decide (B.id = 5) && witHashEqb s witSig5) ||
    (decide (B.id = 6) && witHashEqb s witSig6)

private def witRegistry : MoltPetit.Model.KeyRegistry Unit := fun _ _ => ()

private lemma wit_hSig :
    ∀ (n' : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n'.val →
      ∃ i key, molt_petit.producer_for_slot n' b.slot = ok i ∧
        witCrypto.key_for () i b.key_index = ok key ∧
        witCrypto.verify () key b s =
          ok (witSigOps.verify
            (witRegistry (MoltPetit.Model.producerForSlot n'.val b.slot.val) b.key_index.val)
            (toModelBlock b) s) := by
  intro n' b s hn'
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := n') hn'
  refine ⟨i, witH0, by simpa [molt_petit.producer_for_slot] using hi, rfl, ?_⟩
  dsimp [witCrypto, witSigOps]
  have hId : ∀ (x : molt_petit.Hash) (k : Nat), hashToNat x = k →
      witHashEqb b.id x = decide ((toModelBlock b).id = k) := by
    intro x k hx
    apply Bool.eq_iff_iff.mpr
    rw [witHashEqb_iff, decide_eq_true_eq]
    change b.id = x ↔ hashToNat b.id = k
    rw [← hx]
    exact ⟨fun h => congrArg hashToNat h, hashToNat_inj⟩
  simp only [
    hId witH0 0 (by simp [hashToNat, witH0]),
    hId witH1 1 (by simp [hashToNat, witH1]),
    hId witH2 2 (by simp [hashToNat, witH2]),
    hId witH3 3 (by simp [hashToNat, witH3]),
    hId witH4 4 (by simp [hashToNat, witH4]),
    hId witH5 5 (by simp [hashToNat, witH5]),
    hId witH6 6 (by simp [hashToNat, witH6])]

private def witRecvPreSigned (_ : Unit) (_ : Nat) : List molt_petit.SignedChain := []

private def witRecvPostSigned (_ : Unit) : Nat → List molt_petit.SignedChain
  | 1 => [witScBad, witScHon1]
  | 2 => [witScHon1, witScHon2]
  | 3 => [witScHon1, witScHon2]
  | 4 => [witScHon1, witScHon2, witScHon3]
  | 5 => [witScHon1, witScHon2, witScHon3, witScHon4]
  | 6 => [witScHon1, witScHon2, witScHon3, witScHon4, witScHon5]
  | 7 => [witScHon1, witScHon2, witScHon3, witScHon4, witScHon5]
  | 8 => [witScHon1, witScHon2, witScHon3, witScHon4, witScHon5, witScHon6]
  | _ => []

private lemma witSigs_bad :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScBad) = false := by
  decide

private lemma witSigs_hon1 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon1) = true := by
  decide

private lemma witSigs_hon2 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon2) = true := by
  decide

private lemma witSigs_hon3 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon3) = true := by
  decide

private lemma witSigs_hon4 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon4) = true := by
  decide

private lemma witSigs_hon5 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon5) = true := by
  decide

private lemma witSigs_hon6 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witScHon6) = true := by
  decide

private lemma wit_sc_spec (sc : molt_petit.SignedChain)
    (hsc : sc ∈ witRecvPostSigned () s) (hs : s ≤ 8)
    (hok : MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 sc) = true) :
    ∃ j ≤ 6, MoltPetit.Model.stripSigs (toModelSignedChain256 sc) = canonM j := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [witRecvPostSigned] at hsc
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · rw [witSigs_bad] at hok; cases hok
    · exact ⟨1, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  · simp only [witRecvPostSigned, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩

private lemma wit_toModelSignedChain_eq (sc : molt_petit.SignedChain) :
    toModelSignedChain256 sc = toModelSignedChain sc := by
  induction sc with
  | SNil => rfl
  | SCons _ _ _ ih => simp only [toModelSignedChain256, toModelSignedChain, ih]

private lemma wit_fold256_eq {C : Type} (I : molt_petit.Crypto C) (n delta now : U64)
    (mode : molt_petit.SelectMode) (g : molt_petit.Block) (crypto : C) :
    ∀ scs cur,
      selectSignedChainFold256 I n delta now mode g crypto cur scs =
        selectSignedChainFold I n delta now mode g crypto cur scs
  | [], _ => rfl
  | cand :: rest, cur => by
    simp only [selectSignedChainFold256, selectSignedChainFold]
    cases molt_petit.select_signed_chain I n delta now mode g crypto cur cand with
    | ok next => exact wit_fold256_eq I n delta now mode g crypto rest next
    | fail _ => rfl
    | div => rfl

private def witSignedExec :
    SymbolicRustSignedTimedExecution witCrypto () witSigOps witRegistry
      (n := 4#u64) (delta := 2#u64) (mode := .Plain) (rosterGen := witRosterGen) (H := 8)
      witRun witG where
  hG := by change genesisBlock (mkGenesisId256 witH256 0) = mB0; exact wit_genesis_eq
  recvPreSigned := witRecvPreSigned
  recvPostSigned := witRecvPostSigned
  hRecvPre := fun _ _ _ => rfl
  hRecvPost := fun _ s hs => by
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · simp only [witRecvPostSigned, witRecvPostM, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_bad, witSigs_hon1, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, witSigs_hon3, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
        ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
        witSigs_hon5, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
        witSigs_hon5, ↓reduceIte]; rfl
    · simp only [witRecvPostSigned, List.filter_cons, List.filter_nil,
        show (4#u64).val = 4 from rfl, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
        witSigs_hon5, witSigs_hon6, ↓reduceIte]; rfl
  hPreAdm := fun _ _ _ _ hc => by simp [witRecvPreSigned] at hc
  hPostAdm := fun _ s hs sc hsc hok B hB => by
    obtain ⟨j, _, hEq⟩ := wit_sc_spec sc hsc hs hok
    rw [hEq] at hB
    exact wit_canonM_adm j B hB
  rustPre := witPreRust
  rustPost := witPostRust
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 hs hsu => by
    rw [witRecvPreSigned, selectSignedChainFold256]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hStepPost := fun p s sp1 hs hsp1 => by
    rw [wit_fold256_eq,
      selectSignedChainFold_filter_sigsOk witCrypto () witSigOps witRegistry wit_hSig (by decide)]
    let filt := (witRecvPostSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain sc))
    have hSigs : ∀ cand ∈ filt,
        MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hAdmR : ∀ cand ∈ filt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock witG ∨ (witAdm B ∧ (toModelMode 4 witRosterGen .Plain).blockFilter B) := by
      intro cand hcand B hB
      have hm := List.mem_filter.mp hcand
      rw [← wit_toModelSignedChain_eq] at hB
      obtain ⟨j, _, hEq⟩ := wit_sc_spec cand hm.1 hs (by rw [wit_toModelSignedChain_eq]; exact hm.2)
      rw [hEq] at hB
      exact wit_canonM_adm j B hB
    have hFilt : ∀ cand ∈ filt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock witG ∨ (toModelMode 4 witRosterGen .Plain).blockFilter B :=
      fun cand hcand B hB => (hAdmR cand hcand B hB).elim Or.inl (fun h => Or.inr h.2)
    have hPreLen : (toModelChain (witPreRust p (s + 1))).length ≤ U64.max := by
      cases p
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact wit_u64_le (by decide)
    obtain ⟨res, hres, hresM⟩ := selectSignedChainFold_equiv witCrypto () witSigOps witRegistry
      wit_hSig (n := 4#u64) (delta := 2#u64) (now := sp1) (by decide) (by scalar_tac)
      (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
      (g := witG) filt (witPreRust p (s + 1)) hSigs hFilt (Or.inr (by scalar_tac)) hPreLen
    have hMapEq : filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) =
        witRecvPostM p (s + 1) := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_bad, witSigs_hon1, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, witSigs_hon3, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
          ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
          witSigs_hon5, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
          witSigs_hon5, ↓reduceIte]; rfl
      · simp only [filt, witRecvPostSigned, List.filter_cons, List.filter_nil,
          ← wit_toModelSignedChain_eq, witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4,
          witSigs_hon5, witSigs_hon6, ↓reduceIte]; rfl
    have hPreEq : toModelChain (witPreRust p (s + 1)) = witPostChainM p s := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hPostEq : toModelChain (witPostRust p (s + 1)) = witPostChainM p (s + 1) := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hBridge : (filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0
          (RustSigned witCrypto () 4#u64)) (witPostChainM p s) =
        (witRecvPostM p (s + 1)).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0 witAdm)
        (witPostChainM p s) := by
      rw [hMapEq]
      refine wit_foldl_adm_eq (witRecvPostM p (s + 1)) (witPostChainM p s) ?_ ?_
      · intro c hc B hB
        rw [← hMapEq] at hc
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        rcases hAdmR sc hsc B hB with h | ⟨_, hf⟩
        · exact Or.inl h
        · right
          refine ⟨?_, hf⟩
          obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq sc
          have hS := sigs_ok_iff witCrypto () witSigOps witRegistry wit_hSig (n := 4#u64) (by decide) sc
          rw [hSigs sc hsc] at hS
          exact sigs_ok_signed sc hS hstrip B (by rw [hstripM]; exact hB)
      · intro c hc B hB
        rw [← hMapEq] at hc
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        exact hAdmR sc hsc B hB
    have hResM' : toModelChain res = toModelChain (witPostRust p (s + 1)) := by
      rw [hresM, hPreEq, hsp1]
      change (filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0
          (RustSigned witCrypto () 4#u64)) (witPostChainM p s) =
        toModelChain (witPostRust p (s + 1))
      rw [hBridge, hPostEq]
      have hSucc := (wit_hPostSucc p s hs).symm
      simpa only [witRecvPreM, List.foldl_nil, toModelMode, toModelMode256] using hSucc
    rw [hres, wit_toModelChain_inj hResM']

lemma wit_budget :
    ByzantineBoundedG (livenessBudget (4#u64).val) (4#u64).val (badUpTo witRun.bad 8) := by
  intro u
  by_cases h3 : u ≤ 3
  · have hSub : badSlotsIn (badUpTo witRun.bad 8) u 4 ⊆ ({3} : Finset Nat) := by
      intro s hs
      simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, badUpTo, SymbolicSyncRun256H.bad,
        witRun] at hs
      rcases hs with ⟨⟨_, hsLt⟩, _, hFalse | hFalse | (rfl | rfl) | hFalse⟩
      · cases hFalse
      · cases hFalse
      · exact Finset.mem_singleton.mpr rfl
      · omega
      · cases hFalse
    calc
      (badSlotsIn (badUpTo witRun.bad 8) u 4).card ≤ ({3} : Finset Nat).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton 3
      _ = livenessBudget 4 := by decide
  · have hSub : badSlotsIn (badUpTo witRun.bad 8) u 4 ⊆ ({7} : Finset Nat) := by
      intro s hs
      simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, badUpTo, SymbolicSyncRun256H.bad,
        witRun] at hs
      rcases hs with ⟨⟨hsGe, _⟩, _, hFalse | hFalse | (rfl | rfl) | hFalse⟩
      · cases hFalse
      · cases hFalse
      · omega
      · exact Finset.mem_singleton.mpr rfl
      · cases hFalse
    calc
      (badSlotsIn (badUpTo witRun.bad 8) u 4).card ≤ ({7} : Finset Nat).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton 7
      _ = livenessBudget 4 := by decide

/-- Concrete horizon-`8` non-vacuity witness for `symbolic_rust_select_chain_timed_liveness`. -/
theorem symbolic_rust_timed_liveness_witness :
    (toModelChain (witTimedExec.rustPost () 8)).length ≥ 1 + honestSlotsIn witRun.bad 1 8 ∧
    validChain 4 (toModelChain (witTimedExec.rustPost () 8)) = true := by
  have h := symbolic_rust_select_chain_timed_liveness (n := 4#u64) (delta := 2#u64)
    (by decide) (by scalar_tac) (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    witRun (g := witG) (by scalar_tac) witTimedExec (by decide) wit_budget 8 (by omega)
  have hv := (h.2 ()).1
  have hlen := (h.2 ()).2.2 (fun _ => trivial)
  exact ⟨hlen, hv⟩

/-- Concrete horizon-`8` finality witness at two distinct times `t = 6 < t' = 8` showing
the produced non-genesis block `mB1` at depth `k = 1` (`1 + 4 < 6`) stays put. -/
theorem symbolic_rust_timed_finality_witness :
    blockAt? (toModelChain (witTimedExec.rustPost () 6)) 1 =
      blockAt? (toModelChain (witTimedExec.rustPost () 8)) 1 ∧
    blockAt? (toModelChain (witTimedExec.rustPost () 6)) 1 = some mB1 ∧
    (toModelChain (witTimedExec.rustPost () 6)).length = 6 ∧
    (toModelChain (witTimedExec.rustPost () 8)).length = 7 := by
  have hDeep : 1 + (4#u64).val < (toModelChain (witTimedExec.rustPost () 6)).length := by decide
  have hFin := symbolic_rust_select_chain_timed_finality (n := 4#u64) (delta := 2#u64)
    (by decide) (by scalar_tac) (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    witRun (g := witG) (by scalar_tac) witTimedExec (by decide) wit_budget ()
    (t := 6) (t' := 8) (by omega) (by omega) hDeep
  exact ⟨hFin, rfl, by decide, by decide⟩

/-- Concrete horizon-`8` non-vacuity witness for `symbolic_rust_select_signed_chain_timed_liveness`
with adversarial wire chain `witScBad` rejected at runtime. -/
theorem symbolic_rust_signed_timed_liveness_witness :
    (toModelChain (witSignedExec.rustPost () 8)).length ≥ 1 + honestSlotsIn witRun.bad 1 8 ∧
    validChain 4 (toModelChain (witSignedExec.rustPost () 8)) = true := by
  have h := symbolic_rust_select_signed_chain_timed_liveness witCrypto () witSigOps witRegistry
    wit_hSig (n := 4#u64) (delta := 2#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    witRun (g := witG) (by scalar_tac) witSignedExec (by decide) wit_budget 8 (by omega)
  have hv := (h.2 ()).1
  have hlen := (h.2 ()).2.2 (fun _ => trivial)
  exact ⟨hlen, hv⟩

end Rust
