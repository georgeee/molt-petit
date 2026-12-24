import Spec.SymbolicCrypto256H
import Spec.SymbolicWire256H
import Rust.SymbolicSelectWireTimedH
import Rust.SymbolicWitness256H

/-!
# Crypto Instance and Built Wire Chains for Symbolic Wire Witness
-/

namespace Rust.WireWitness

open Aeneas Std Result MoltPetit.Model
/-! ## New `witCryptoD : CryptoD Unit` with Distinct Signature Hashes & `witSigOfHash` -/

def witSig0 : molt_petit.Hash := ⟨100#u64, 0#u64, 0#u64, 0#u64⟩
def witSig1 : molt_petit.Hash := ⟨101#u64, 0#u64, 0#u64, 0#u64⟩
def witSig2 : molt_petit.Hash := ⟨102#u64, 0#u64, 0#u64, 0#u64⟩
def witSig3 : molt_petit.Hash := ⟨103#u64, 0#u64, 0#u64, 0#u64⟩
def witSig4 : molt_petit.Hash := ⟨104#u64, 0#u64, 0#u64, 0#u64⟩
def witSig5 : molt_petit.Hash := ⟨105#u64, 0#u64, 0#u64, 0#u64⟩
def witSig6 : molt_petit.Hash := ⟨106#u64, 0#u64, 0#u64, 0#u64⟩

def witSigOfHash (s : molt_petit.Hash) : Option SymTerm :=
  if s.b = 0#u64 ∧ s.c = 0#u64 ∧ s.d = 0#u64 then
    if s.a = 100#u64 then Option.some sig0
    else if s.a = 101#u64 then Option.some sig1
    else if s.a = 102#u64 then Option.some sig2
    else if s.a = 103#u64 then Option.some sig4
    else if s.a = 104#u64 then Option.some sig5
    else if s.a = 105#u64 then Option.some sig6
    else if s.a = 106#u64 then Option.some sig8
    else Option.none
  else Option.none

lemma witSigOfHash_0 : witSigOfHash witSig0 = Option.some sig0 := by
  simp [witSigOfHash, witSig0]
lemma witSigOfHash_1 : witSigOfHash witSig1 = Option.some sig1 := by
  simp [witSigOfHash, witSig1]
lemma witSigOfHash_2 : witSigOfHash witSig2 = Option.some sig2 := by
  simp [witSigOfHash, witSig2]
lemma witSigOfHash_3 : witSigOfHash witSig3 = Option.some sig4 := by
  simp [witSigOfHash, witSig3]
lemma witSigOfHash_4 : witSigOfHash witSig4 = Option.some sig5 := by
  simp [witSigOfHash, witSig4]
lemma witSigOfHash_5 : witSigOfHash witSig5 = Option.some sig6 := by
  simp [witSigOfHash, witSig5]
lemma witSigOfHash_6 : witSigOfHash witSig6 = Option.some sig8 := by
  simp [witSigOfHash, witSig6]

lemma hashToNat_zero_tail (a : U64) :
    hashToNat ⟨a, 0#u64, 0#u64, 0#u64⟩ = a.val := by
  simp [hashToNat]

lemma hashToNat_witH0 : hashToNat witH0 = 0 := hashToNat_zero_tail 0#u64
lemma hashToNat_witH1 : hashToNat witH1 = 1 := hashToNat_zero_tail 1#u64
lemma hashToNat_witH2 : hashToNat witH2 = 2 := hashToNat_zero_tail 2#u64
lemma hashToNat_witH3 : hashToNat witH3 = 3 := hashToNat_zero_tail 3#u64
lemma hashToNat_witH4 : hashToNat witH4 = 4 := hashToNat_zero_tail 4#u64
lemma hashToNat_witH5 : hashToNat witH5 = 5 := hashToNat_zero_tail 5#u64
lemma hashToNat_witH6 : hashToNat witH6 = 6 := hashToNat_zero_tail 6#u64
lemma hashToNat_witH7 : hashToNat witH7 = 7 := hashToNat_zero_tail 7#u64

def witBlockId (_ : Unit) (slot height : U64) (prev parent_sig : Option molt_petit.Hash)
    (ch : molt_petit.Hash) (ki : U64) : Result molt_petit.Hash :=
  match parent_sig with
  | some ps =>
    match witSigOfHash ps with
    | some pSig =>
      ok (witH256 (blockPreimage
        { slot := slot.val, height := height.val, prev := prev.map hashToNat,
          id := 0, contentsHash := hashToNat ch, keyIndex := ki.val } pSig))
    | none => ok witH7
  | none => ok witH7

def hashEqb (x y : molt_petit.Hash) : Bool :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

lemma hashEqb_iff {x y : molt_petit.Hash} : hashEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [hashEqb, Bool.and_eq_true, beq_iff_eq]

def optHashEqb : Option molt_petit.Hash → Option molt_petit.Hash → Bool
  | none, none => true
  | some x, some y => hashEqb x y
  | _, _ => false

lemma optHashEqb_iff {x y : Option molt_petit.Hash} : optHashEqb x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [optHashEqb, hashEqb_iff]

def blockEqb (x y : molt_petit.Block) : Bool :=
  x.slot == y.slot && x.height == y.height && optHashEqb x.prev y.prev &&
  hashEqb x.id y.id && hashEqb x.contents_hash y.contents_hash && x.key_index == y.key_index

lemma blockEqb_iff {x y : molt_petit.Block} : blockEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [blockEqb, Bool.and_eq_true, beq_iff_eq, optHashEqb_iff, hashEqb_iff]

def optNatEqb : Option Nat → Option Nat → Bool
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

lemma optNatEqb_iff {x y : Option Nat} : optNatEqb x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [optNatEqb, beq_iff_eq]

def modelBlockEqb (x y : MoltPetit.Model.Block) : Bool :=
  x.slot == y.slot && x.height == y.height && optNatEqb x.prev y.prev &&
  x.id == y.id && x.contentsHash == y.contentsHash && x.keyIndex == y.keyIndex

lemma modelBlockEqb_iff {x y : MoltPetit.Model.Block} : modelBlockEqb x y = true ↔ x = y := by
  cases x; cases y
  simp [modelBlockEqb, Bool.and_eq_true, beq_iff_eq, optNatEqb_iff]

def witCrypto : molt_petit.Crypto Unit where
  verify := fun _ _ b s => ok (
    (hashEqb b.id witH0 && hashEqb s witSig0) ||
    (hashEqb b.id witH1 && hashEqb s witSig1) ||
    (hashEqb b.id witH2 && hashEqb s witSig2) ||
    (hashEqb b.id witH3 && hashEqb s witSig3) ||
    (hashEqb b.id witH4 && hashEqb s witSig4) ||
    (hashEqb b.id witH5 && hashEqb s witSig5) ||
    (hashEqb b.id witH6 && hashEqb s witSig6))
  key_for := fun _ _ _ => ok witH0
  sign := fun _ _ _ => ok witSig0
  cert_verify := fun _ _ => ok false
  cert_claim := fun _ _ => fail .panic

def witCryptoD : molt_petit.CryptoD Unit where
  CryptoInst := witCrypto
  block_id := witBlockId
  cert_tip_sig := fun _ _ => fail .panic
  cert_state := fun _ _ => fail .panic
  cert_floors_state := fun _ _ => fail .panic
  cert_gen := fun _ _ => fail .panic

def witSigOps : MoltPetit.Model.SigOps molt_petit.Hash Unit Unit where
  sign := fun _ _ => witSig0
  verify := fun _ B s =>
    (decide (B.id = 0) && hashEqb s witSig0) ||
    (decide (B.id = 1) && hashEqb s witSig1) ||
    (decide (B.id = 2) && hashEqb s witSig2) ||
    (decide (B.id = 3) && hashEqb s witSig3) ||
    (decide (B.id = 4) && hashEqb s witSig4) ||
    (decide (B.id = 5) && hashEqb s witSig5) ||
    (decide (B.id = 6) && hashEqb s witSig6)

def witRegistry : MoltPetit.Model.KeyRegistry Unit := fun _ _ => ()

lemma wit_hSig :
    ∀ (n' : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n'.val →
      ∃ i key, molt_petit.producer_for_slot n' b.slot = ok i ∧
        witCryptoD.CryptoInst.key_for () i b.key_index = ok key ∧
        witCryptoD.CryptoInst.verify () key b s =
          ok (witSigOps.verify
            (witRegistry (MoltPetit.Model.producerForSlot n'.val b.slot.val) b.key_index.val)
            (toModelBlock b) s) := by
  intro n' b s hn'
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := n') hn'
  refine ⟨i, witH0, by simpa [molt_petit.producer_for_slot] using hi, rfl, ?_⟩
  dsimp [witCryptoD, witCrypto, witSigOps]
  have hId : ∀ (x : molt_petit.Hash) (k : Nat), hashToNat x = k →
      hashEqb b.id x = decide ((toModelBlock b).id = k) := by
    intro x k hx
    apply Bool.eq_iff_iff.mpr
    rw [hashEqb_iff, decide_eq_true_eq]
    change b.id = x ↔ hashToNat b.id = k
    rw [← hx]
    exact ⟨fun h => congrArg hashToNat h, hashToNat_inj⟩
  simp only [hId witH0 0 hashToNat_witH0, hId witH1 1 hashToNat_witH1,
    hId witH2 2 hashToNat_witH2, hId witH3 3 hashToNat_witH3,
    hId witH4 4 hashToNat_witH4, hId witH5 5 hashToNat_witH5,
    hId witH6 6 hashToNat_witH6]

private lemma wit_blockPreimage_with_id0 (b : molt_petit.Block) (pSig : SymTerm) :
    blockPreimage
      { slot := b.slot.val, height := b.height.val, prev := b.prev.map hashToNat,
        id := 0, contentsHash := hashToNat b.contents_hash, keyIndex := b.key_index.val } pSig =
    blockPreimage (toModelBlock b) pSig := by
  simp only [blockPreimage, toModelBlock]

lemma wit_hBlockId :
    RustBlockId256 witCryptoD () witH256 witSigOfHash := by
  intro b ps bid pSig hpSig hBid
  dsimp only [witCryptoD, witBlockId] at hBid
  rw [hpSig] at hBid
  dsimp only at hBid
  rw [wit_blockPreimage_with_id0] at hBid
  exact (ok.inj hBid).symm

lemma pre0_ne_blockPreimage (B : MoltPetit.Model.Block) (pSig : SymTerm) :
    blockPreimage B pSig ≠ pre0 := by
  intro h
  unfold blockPreimage pre0 genesisPreimage at h
  cases h

private lemma blockPreimage_slot_ki_eq {B₁ B₂ : MoltPetit.Model.Block} {p₁ p₂ : SymTerm}
    (h : blockPreimage B₁ p₁ = blockPreimage B₂ p₂) :
    B₁.slot = B₂.slot ∧ B₁.keyIndex = B₂.keyIndex := by
  unfold blockPreimage at h
  simp only [SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  exact ⟨h.2.1, h.2.2.2.2.2.2⟩

lemma block_eq_of_preimage_id {B₁ B₂ : MoltPetit.Model.Block} {p₁ p₂ : SymTerm}
    (hPre : blockPreimage B₁ p₁ = blockPreimage B₂ p₂) (hId : B₁.id = B₂.id) :
    B₁ = B₂ := by
  unfold blockPreimage at hPre
  simp only [SymTerm.pair.injEq, SymTerm.nat.injEq] at hPre
  obtain ⟨_, hSlot, hHt, hPrev, _, hCh, hKi⟩ := hPre
  have hPv : B₁.prev = B₂.prev := by
    cases p₁' : B₁.prev <;> cases p₂' : B₂.prev <;> simp [optNatTerm, p₁', p₂'] at hPrev ⊢
    exact hPrev
  rcases B₁ with ⟨s1, ht1, pv1, id1, ch1, ki1⟩
  rcases B₂ with ⟨s2, ht2, pv2, id2, ch2, ki2⟩
  dsimp only at hSlot hHt hPv hId hCh hKi
  subst hSlot; subst hHt; subst hPv; subst hId; subst hCh; subst hKi; rfl

lemma wit_hVerify :
    RustVerify256 witCryptoD.CryptoInst () 4#u64 witH256 witSigOfHash := by
  intro b s pSig hbId hSig
  obtain ⟨_, _, _, _, hVer⟩ := hSig
  dsimp only [witCryptoD, witCrypto] at hVer
  injection hVer with hVer
  simp only [Bool.or_eq_true, Bool.and_eq_true, hashEqb_iff] at hVer
  rcases hVer with (((((⟨hId, rfl⟩ | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) | ⟨hId, rfl⟩) |
      ⟨hId, rfl⟩) | ⟨hId, rfl⟩) | ⟨hId, rfl⟩ <;>
    rw [hId] at hbId <;>
    dsimp only [witH256] at hbId <;>
    split_ifs at hbId with h0 h1 h2 h4 h5 h6 h8
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h1
    refine ⟨idT1, 0, by rw [hId, hashToNat_witH1]; change Option.some (hashToNat (witH256 pre1)) = _; rw [witH256_pre1, hashToNat_witH1],
      by rw [witSigOfHash_1, sig1]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h2
    refine ⟨idT2, 0, by rw [hId, hashToNat_witH2]; change Option.some (hashToNat (witH256 pre2)) = _; rw [witH256_pre2, hashToNat_witH2],
      by rw [witSigOfHash_2, sig2]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h4
    refine ⟨idT4, 0, by rw [hId, hashToNat_witH3]; change Option.some (hashToNat (witH256 pre4)) = _; rw [witH256_pre4, hashToNat_witH3],
      by rw [witSigOfHash_3, sig4]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h5
    refine ⟨idT5, 0, by rw [hId, hashToNat_witH4]; change Option.some (hashToNat (witH256 pre5)) = _; rw [witH256_pre5, hashToNat_witH4],
      by rw [witSigOfHash_4, sig5]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h6
    refine ⟨idT6, 0, by rw [hId, hashToNat_witH5]; change Option.some (hashToNat (witH256 pre6)) = _; rw [witH256_pre6, hashToNat_witH5],
      by rw [witSigOfHash_5, sig6]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd h0 (pre0_ne_blockPreimage _ _)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)
  · obtain ⟨hSl, hKi⟩ := blockPreimage_slot_ki_eq h8
    refine ⟨idT8, 0, by rw [hId, hashToNat_witH6]; change Option.some (hashToNat (witH256 pre8)) = _; rw [witH256_pre8, hashToNat_witH6],
      by rw [witSigOfHash_6, sig8]; simp only [symKeyOf, hSl, hKi]; rfl⟩
  · exact absurd (congrArg (fun z => z.a.val) hbId) (by decide)

/-- Id-only `witCrypto.verify` accepts `{ witB1 with height := 99#u64 }` with `witSig1`,
whereas `witCryptoD.block_id` recomputes its id as `witH7 ≠ witH1`. -/
lemma wit_verify_id_only_mutated :
    let bMut : molt_petit.Block := { witB1 with height := 99#u64 }
    witCryptoD.CryptoInst.verify () witH0 bMut witSig1 = ok true ∧
    witCryptoD.block_id () bMut.slot bMut.height bMut.prev (some witSig0)
      bMut.contents_hash bMut.key_index = ok witH7 := by
  refine ⟨?_, ?_⟩
  · simp only [witCryptoD, witCrypto]
    have h1 : hashEqb witB1.id witH1 = true := hashEqb_iff.mpr rfl
    have h2 : hashEqb witSig1 witSig1 = true := hashEqb_iff.mpr rfl
    simp [h1, h2]
  · dsimp only [witCryptoD, witBlockId]
    rw [witSigOfHash_0]
    dsimp only [witH256]
    have hNeHt : ∀ {B : Block} {p : SymTerm}, B.height ≠ 99 →
        blockPreimage
            { slot := (witB1.slot : Nat), height := (99#u64 : U64).val,
              prev := Option.map hashToNat witB1.prev, id := 0,
              contentsHash := hashToNat witB1.contents_hash, keyIndex := (witB1.key_index : Nat) }
            sig0 ≠
          blockPreimage B p := by
      intro B p hNe h
      unfold blockPreimage at h
      simp only [SymTerm.pair.injEq, SymTerm.nat.injEq] at h
      exact hNe (h.2.2.1.symm.trans (by decide))
    dsimp only [pre1, pre2, pre4, pre5, pre6, pre8]
    rw [if_neg (pre0_ne_blockPreimage _ _),
      if_neg (hNeHt (B := mB1) (by decide)), if_neg (hNeHt (B := mB2) (by decide)),
      if_neg (hNeHt (B := mB4) (by decide)), if_neg (hNeHt (B := mB5) (by decide)),
      if_neg (hNeHt (B := mB6) (by decide)), if_neg (hNeHt (B := mB8) (by decide))]

lemma wit_hSigG :
    SigOn witCryptoD.CryptoInst () 4#u64 witG witSig0 := by
  refine ⟨0#u64, witH0, ?_, rfl, ?_⟩
  · obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := witG.slot) (y := 4#u64) (by decide)
    have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simpa [witG] using hiv)
    subst hi0
    simpa [molt_petit.producer_for_slot] using hi
  · simp only [witCryptoD, witCrypto]
    have h1 : hashEqb witG.id witH0 = true := hashEqb_iff.mpr rfl
    have h2 : hashEqb witSig0 witSig0 = true := hashEqb_iff.mpr rfl
    simp [h1, h2]

lemma wit_hSigGT :
    witSigOfHash witSig0 = Option.some
      (.sig (symKeyOf 4 witRun.G).1 (symKeyOf 4 witRun.G).2
        (.hash (genesisPreimage 0 witRun.G)) witRun.gRand) := by
  change witSigOfHash witSig0 = Option.some _
  rw [witSigOfHash_0]
  have hg : witRun.G = mB0 := by change genesisBlock (mkGenesisId256 witH256 0) = mB0; exact wit_genesis_eq
  rw [hg]
  rfl

lemma wit_hAdmOfSym :
    ∀ B r_check, r_check ≤ 9 →
      SymFormed256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅) (symKeyOf 4) 0 mB0 B →
      SymSignedAtNonGen256 witH256 (OccPreimages256H witEvents 8 0 mB0 ∅)
        (symKeyOf 4) witEvents 0 0 mB0 r_check B →
      witAdm B := by
  intro B _ _ _ hSigned
  have hLog := sym256_hbridge_nonGenH wit_h256Inj wit_pre_in_occ.1
    (show mB0.id = hashToNat (witH256 (genesisPreimage 0 mB0)) by
      change mB0.id = hashToNat (witH256 pre0); rw [witH256_pre0, hashToNat_witH0]; rfl)
    hSigned
  obtain ⟨r', _, hrLog⟩ := hLog
  simp only [traceLog256, List.mem_toFinset, List.mem_filterMap] at hrLog
  obtain ⟨ev, _, hEvB⟩ := hrLog
  dsimp only [eventBlock256?] at hEvB
  split_ifs at hEvB with hEx
  · obtain ⟨rfl⟩ := Option.some.inj hEvB
    obtain ⟨_, pSig, hpPre, hBId, _⟩ := Classical.choose_spec hEx
    rcases wit_occ_sub _ hpPre with hEq | hEq | hEq | hEq | hEq | hEq | hEq
    · exact False.elim (pre0_ne_blockPreimage _ _ hEq)
    · exact Or.inl (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre1, hashToNat_witH1]; decide))
    · exact Or.inr (Or.inl (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre2, hashToNat_witH2]; decide)))
    · exact Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre4, hashToNat_witH3]; decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre5, hashToNat_witH4]; decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre6, hashToNat_witH5]; decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (block_eq_of_preimage_id hEq (by rw [hBId, hEq, witH256_pre8, hashToNat_witH6]; decide))))))

/-! ## Wire Candidates and Reconstruction Lemmas -/

def witWb1 : molt_petit.WireBlock :=
  { slot := 1#u64, height := 1#u64, contents_hash := witH0, key_index := 0#u64 }
def witWb2 : molt_petit.WireBlock :=
  { slot := 2#u64, height := 2#u64, contents_hash := witH0, key_index := 0#u64 }
def witWb4 : molt_petit.WireBlock :=
  { slot := 4#u64, height := 3#u64, contents_hash := witH0, key_index := 0#u64 }
def witWb5 : molt_petit.WireBlock :=
  { slot := 5#u64, height := 4#u64, contents_hash := witH0, key_index := 0#u64 }
def witWb6 : molt_petit.WireBlock :=
  { slot := 6#u64, height := 5#u64, contents_hash := witH0, key_index := 0#u64 }
def witWb8 : molt_petit.WireBlock :=
  { slot := 8#u64, height := 6#u64, contents_hash := witH0, key_index := 0#u64 }

/-- Tampered wire block at slot 1 (`contents_hash` modified from `witH0` to `witH1`). -/
def witWb1Bad : molt_petit.WireBlock :=
  { slot := 1#u64, height := 1#u64, contents_hash := witH1, key_index := 0#u64 }

def witB1Bad : molt_petit.Block :=
  { slot := 1#u64, height := 1#u64, prev := some witH0, id := witH7,
    contents_hash := witH1, key_index := 0#u64 }

/-- Adversarial wire chain carrying `witB1`'s valid signature `witSig1` on a tampered block. -/
def witWcBad : molt_petit.WireSignedChain :=
  .WCons witWb1Bad witSig1 .WNil

def witWcHon1 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 .WNil
def witWcHon2 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 (.WCons witWb2 witSig2 .WNil)
def witWcHon3 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 (.WCons witWb2 witSig2 (.WCons witWb4 witSig3 .WNil))
def witWcHon4 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 (.WCons witWb2 witSig2 (.WCons witWb4 witSig3 (.WCons witWb5 witSig4 .WNil)))
def witWcHon5 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 (.WCons witWb2 witSig2 (.WCons witWb4 witSig3 (.WCons witWb5 witSig4
    (.WCons witWb6 witSig5 .WNil))))
def witWcHon6 : molt_petit.WireSignedChain :=
  .WCons witWb1 witSig1 (.WCons witWb2 witSig2 (.WCons witWb4 witSig3 (.WCons witWb5 witSig4
    (.WCons witWb6 witSig5 (.WCons witWb8 witSig6 .WNil)))))

def witTailBad : molt_petit.SignedChain := .SCons witB1Bad witSig1 .SNil
def witTailHon1 : molt_petit.SignedChain := .SCons witB1 witSig1 .SNil
def witTailHon2 : molt_petit.SignedChain := .SCons witB1 witSig1 (.SCons witB2 witSig2 .SNil)
def witTailHon3 : molt_petit.SignedChain :=
  .SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 .SNil))
def witTailHon4 : molt_petit.SignedChain :=
  .SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4 .SNil)))
def witTailHon5 : molt_petit.SignedChain :=
  .SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4
    (.SCons witB6 witSig5 .SNil))))
def witTailHon6 : molt_petit.SignedChain :=
  .SCons witB1 witSig1 (.SCons witB2 witSig2 (.SCons witB4 witSig3 (.SCons witB5 witSig4
    (.SCons witB6 witSig5 (.SCons witB8 witSig6 .SNil)))))

def witBuiltBad : molt_petit.SignedChain := .SCons witG witSig0 witTailBad
def witBuiltHon1 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon1
def witBuiltHon2 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon2
def witBuiltHon3 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon3
def witBuiltHon4 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon4
def witBuiltHon5 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon5
def witBuiltHon6 : molt_petit.SignedChain := .SCons witG witSig0 witTailHon6

lemma witBlockId_bad :
    witBlockId () 1#u64 1#u64 (some witH0) (some witSig0) witH1 0#u64 = ok witH7 := by
  dsimp [witBlockId]
  rw [witSigOfHash_0]
  simp only [Option.map, hashToNat_witH0, hashToNat_witH1]
  dsimp [witH256]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide)]

lemma witBlockId_1 :
    witBlockId () 1#u64 1#u64 (some witH0) (some witSig0) witH0 0#u64 = ok witH1 := by
  dsimp [witBlockId]; rw [witSigOfHash_0]
  exact congrArg ok witH256_pre1

lemma witBlockId_2 :
    witBlockId () 2#u64 2#u64 (some witH1) (some witSig1) witH0 0#u64 = ok witH2 := by
  dsimp [witBlockId]; rw [witSigOfHash_1]
  exact congrArg ok witH256_pre2

lemma witBlockId_4 :
    witBlockId () 4#u64 3#u64 (some witH2) (some witSig2) witH0 0#u64 = ok witH3 := by
  dsimp [witBlockId]; rw [witSigOfHash_2]
  exact congrArg ok witH256_pre4

lemma witBlockId_5 :
    witBlockId () 5#u64 4#u64 (some witH3) (some witSig3) witH0 0#u64 = ok witH4 := by
  dsimp [witBlockId]; rw [witSigOfHash_3]
  exact congrArg ok witH256_pre5

lemma witBlockId_6 :
    witBlockId () 6#u64 5#u64 (some witH4) (some witSig4) witH0 0#u64 = ok witH5 := by
  dsimp [witBlockId]; rw [witSigOfHash_4]
  exact congrArg ok witH256_pre6

lemma witBlockId_8 :
    witBlockId () 8#u64 6#u64 (some witH5) (some witSig5) witH0 0#u64 = ok witH6 := by
  dsimp [witBlockId]; rw [witSigOfHash_5]
  exact congrArg ok witH256_pre8

lemma build_wcons_step (wb : molt_petit.WireBlock) (sig pid psig bid : molt_petit.Hash)
    (tl : molt_petit.WireSignedChain) (sc_rest : molt_petit.SignedChain)
    (hbid : witBlockId () wb.slot wb.height (some pid) (some psig)
      wb.contents_hash wb.key_index = ok bid)
    (hrest : molt_petit.build_signed_chain_from witCryptoD () bid sig tl = ok sc_rest) :
    molt_petit.build_signed_chain_from witCryptoD () pid psig (.WCons wb sig tl) =
      ok (.SCons (molt_petit.Block.mk wb.slot wb.height (some pid) bid
        wb.contents_hash wb.key_index) sig sc_rest) := by
  rw [molt_petit.build_signed_chain_from]
  change (do let id ← witBlockId () wb.slot wb.height (some pid) (some psig)
                wb.contents_hash wb.key_index
             let sc ← molt_petit.build_signed_chain_from witCryptoD () id sig tl
             ok _) = ok _
  rw [hbid, bind_tc_ok, hrest, bind_tc_ok]

lemma witTail_bad_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcBad = ok witTailBad :=
  build_wcons_step witWb1Bad witSig1 witG.id witSig0 witH7 .WNil .SNil witBlockId_bad
    (by rw [molt_petit.build_signed_chain_from])

lemma witTail_hon1_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon1 = ok witTailHon1 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 .WNil .SNil witBlockId_1
    (by rw [molt_petit.build_signed_chain_from])

lemma witTail_hon2_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon2 = ok witTailHon2 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 _ _ witBlockId_1
    (build_wcons_step witWb2 witSig2 witH1 witSig1 witH2 .WNil .SNil witBlockId_2
      (by rw [molt_petit.build_signed_chain_from]))

lemma witTail_hon3_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon3 = ok witTailHon3 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 _ _ witBlockId_1
    (build_wcons_step witWb2 witSig2 witH1 witSig1 witH2 _ _ witBlockId_2
      (build_wcons_step witWb4 witSig3 witH2 witSig2 witH3 .WNil .SNil witBlockId_4
        (by rw [molt_petit.build_signed_chain_from])))

lemma witTail_hon4_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon4 = ok witTailHon4 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 _ _ witBlockId_1
    (build_wcons_step witWb2 witSig2 witH1 witSig1 witH2 _ _ witBlockId_2
      (build_wcons_step witWb4 witSig3 witH2 witSig2 witH3 _ _ witBlockId_4
        (build_wcons_step witWb5 witSig4 witH3 witSig3 witH4 .WNil .SNil witBlockId_5
          (by rw [molt_petit.build_signed_chain_from]))))

lemma witTail_hon5_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon5 = ok witTailHon5 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 _ _ witBlockId_1
    (build_wcons_step witWb2 witSig2 witH1 witSig1 witH2 _ _ witBlockId_2
      (build_wcons_step witWb4 witSig3 witH2 witSig2 witH3 _ _ witBlockId_4
        (build_wcons_step witWb5 witSig4 witH3 witSig3 witH4 _ _ witBlockId_5
          (build_wcons_step witWb6 witSig5 witH4 witSig4 witH5 .WNil .SNil witBlockId_6
            (by rw [molt_petit.build_signed_chain_from])))))

lemma witTail_hon6_eq :
    molt_petit.build_signed_chain_from witCryptoD () witG.id witSig0 witWcHon6 = ok witTailHon6 :=
  build_wcons_step witWb1 witSig1 witG.id witSig0 witH1 _ _ witBlockId_1
    (build_wcons_step witWb2 witSig2 witH1 witSig1 witH2 _ _ witBlockId_2
      (build_wcons_step witWb4 witSig3 witH2 witSig2 witH3 _ _ witBlockId_4
        (build_wcons_step witWb5 witSig4 witH3 witSig3 witH4 _ _ witBlockId_5
          (build_wcons_step witWb6 witSig5 witH4 witSig4 witH5 _ _ witBlockId_6
            (build_wcons_step witWb8 witSig6 witH5 witSig5 witH6 .WNil .SNil witBlockId_8
              (by rw [molt_petit.build_signed_chain_from]))))))

lemma witBuild_bad_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcBad = ok witBuiltBad := by
  rw [molt_petit.build_full_signed_chain, witTail_bad_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon1_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon1 = ok witBuiltHon1 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon1_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon2_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon2 = ok witBuiltHon2 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon2_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon3_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon3 = ok witBuiltHon3 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon3_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon4_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon4 = ok witBuiltHon4 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon4_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon5_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon5 = ok witBuiltHon5 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon5_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witBuild_hon6_eq :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcHon6 = ok witBuiltHon6 := by
  rw [molt_petit.build_full_signed_chain, witTail_hon6_eq, bind_tc_ok, molt_petit.clone_block,
    bind_tc_ok]
  rfl

lemma witSigOps_bad : witSigOps.verify () (toModelBlock witB1Bad) witSig1 = false := by
  have hB : toModelBlock witB1Bad =
      { slot := 1, height := 1, prev := some 0, id := 7, contentsHash := 1, keyIndex := 0 } := by
    simp [toModelBlock, witB1Bad, hashToNat_witH0, hashToNat_witH1, hashToNat_witH7]
  rw [hB]
  dsimp [witSigOps, hashEqb, witSig0, witSig1, witSig2, witSig3, witSig4, witSig5, witSig6]
  decide

lemma witSigOps_0 : witSigOps.verify () mB0 witSig0 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
lemma witSigOps_1 : witSigOps.verify () mB1 witSig1 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
lemma witSigOps_2 : witSigOps.verify () mB2 witSig2 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
lemma witSigOps_4 : witSigOps.verify () mB4 witSig3 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
lemma witSigOps_5 : witSigOps.verify () mB5 witSig4 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inl (Or.inr rfl))
lemma witSigOps_6 : witSigOps.verify () mB6 witSig5 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inl (Or.inr rfl)
lemma witSigOps_8 : witSigOps.verify () mB8 witSig6 = true := by
  simp [witSigOps, hashEqb_iff]
  exact Or.inr rfl


lemma toModelBlock_witG : toModelBlock witG = mB0 := by
  simp [toModelBlock, witG, mB0, hashToNat_witH0]
lemma toModelBlock_witB1 : toModelBlock witB1 = mB1 := by
  simp [toModelBlock, witB1, mB1, hashToNat_witH0, hashToNat_witH1]
lemma toModelBlock_witB2 : toModelBlock witB2 = mB2 := by
  simp [toModelBlock, witB2, mB2, hashToNat_witH0, hashToNat_witH1, hashToNat_witH2]
lemma toModelBlock_witB4 : toModelBlock witB4 = mB4 := by
  simp [toModelBlock, witB4, mB4, hashToNat_witH0, hashToNat_witH2, hashToNat_witH3]
lemma toModelBlock_witB5 : toModelBlock witB5 = mB5 := by
  simp [toModelBlock, witB5, mB5, hashToNat_witH0, hashToNat_witH3, hashToNat_witH4]
lemma toModelBlock_witB6 : toModelBlock witB6 = mB6 := by
  simp [toModelBlock, witB6, mB6, hashToNat_witH0, hashToNat_witH4, hashToNat_witH5]
lemma toModelBlock_witB8 : toModelBlock witB8 = mB8 := by
  simp [toModelBlock, witB8, mB8, hashToNat_witH0, hashToNat_witH5, hashToNat_witH6]

lemma toModelChain_witChainR (k : Nat) : toModelChain (witChainR k) = canonM k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG]
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1]
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2]
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2,
      toModelBlock_witB4]
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2,
      toModelBlock_witB4, toModelBlock_witB5]
  · simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2,
      toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6]
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
    | _ + 6 =>
      simp [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2,
        toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]

lemma witSigs_bad :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltBad) = false := by
  simp only [witBuiltBad, witTailBad, toModelSignedChain256, MoltPetit.Model.sigsOk,
    List.all_cons, List.all_nil, MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG,
    witSigOps_0, witSigOps_bad, Bool.false_and, Bool.true_and]

lemma witSigs_hon1 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon1) = true := by
  simp only [witBuiltHon1, witTailHon1, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    witSigOps_0, witSigOps_1, Bool.true_and]

lemma witSigs_hon2 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon2) = true := by
  simp only [witBuiltHon2, witTailHon2, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    toModelBlock_witB2, witSigOps_0, witSigOps_1, witSigOps_2, Bool.true_and]

lemma witSigs_hon3 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon3) = true := by
  simp only [witBuiltHon3, witTailHon3, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    toModelBlock_witB2, toModelBlock_witB4,
    witSigOps_0, witSigOps_1, witSigOps_2, witSigOps_4, Bool.true_and]

lemma witSigs_hon4 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon4) = true := by
  simp only [witBuiltHon4, witTailHon4, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    toModelBlock_witB2, toModelBlock_witB4,
    toModelBlock_witB5,
    witSigOps_0, witSigOps_1, witSigOps_2, witSigOps_4, witSigOps_5, Bool.true_and]

lemma witSigs_hon5 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon5) = true := by
  simp only [witBuiltHon5, witTailHon5, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    toModelBlock_witB2, toModelBlock_witB4,
    toModelBlock_witB5, toModelBlock_witB6,
    witSigOps_0, witSigOps_1, witSigOps_2, witSigOps_4, witSigOps_5, witSigOps_6, Bool.true_and]

lemma witSigs_hon6 :
    MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 witBuiltHon6) = true := by
  simp only [witBuiltHon6, witTailHon6, toModelSignedChain256, MoltPetit.Model.sigsOk, List.all_cons, List.all_nil,
    MoltPetit.Model.sigOk, witRegistry, toModelBlock_witG, toModelBlock_witB1,
    toModelBlock_witB2, toModelBlock_witB4,
    toModelBlock_witB5, toModelBlock_witB6,
    toModelBlock_witB8,
    witSigOps_0, witSigOps_1, witSigOps_2, witSigOps_4, witSigOps_5, witSigOps_6, witSigOps_8,
    Bool.true_and]


/-! ## Joint Execution Witness `witWireExec` -/

def witRecvPreWire (_ : Unit) (_ : Nat) : List molt_petit.WireSignedChain := []

def witRecvPostWire (_ : Unit) : Nat → List molt_petit.WireSignedChain
  | 1 => [witWcBad, witWcHon1]
  | 2 => [witWcHon1, witWcHon2]
  | 3 => [witWcHon1, witWcHon2]
  | 4 => [witWcHon1, witWcHon2, witWcHon3]
  | 5 => [witWcHon1, witWcHon2, witWcHon3, witWcHon4]
  | 6 => [witWcHon1, witWcHon2, witWcHon3, witWcHon4, witWcHon5]
  | 7 => [witWcHon1, witWcHon2, witWcHon3, witWcHon4, witWcHon5]
  | 8 => [witWcHon1, witWcHon2, witWcHon3, witWcHon4, witWcHon5, witWcHon6]
  | _ => []

lemma wit_held_hon1 {r_check : Nat} (hr : 1 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon1 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, trivial⟩⟩
  intro _
  exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, hr, (witEvents 1)[0]'(by decide),
    by simp [witEvents], rfl⟩)⟩

lemma wit_held_hon2 {r_check : Nat} (hr : 2 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon2 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, ?_, trivial⟩⟩
  · intro _; exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, by omega,
      (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig2, witSigOfHash_2, Derivable.pub (Or.inr ⟨2, hr,
      (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩

lemma wit_held_hon3 {r_check : Nat} (hr : 4 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon3 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, ?_, ?_, trivial⟩⟩
  · intro _; exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, by omega,
      (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig2, witSigOfHash_2, Derivable.pub (Or.inr ⟨2, by omega,
      (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig4, witSigOfHash_3, Derivable.pub (Or.inr ⟨4, hr,
      (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)⟩

lemma wit_held_hon4 {r_check : Nat} (hr : 5 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon4 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, ?_, ?_, ?_, trivial⟩⟩
  · intro _; exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, by omega,
      (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig2, witSigOfHash_2, Derivable.pub (Or.inr ⟨2, by omega,
      (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig4, witSigOfHash_3, Derivable.pub (Or.inr ⟨4, by omega,
      (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig5, witSigOfHash_4, Derivable.pub (Or.inr ⟨5, hr,
      (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)⟩

lemma wit_held_hon5 {r_check : Nat} (hr : 6 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon5 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, ?_, ?_, ?_, ?_, trivial⟩⟩
  · intro _; exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, by omega,
      (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig2, witSigOfHash_2, Derivable.pub (Or.inr ⟨2, by omega,
      (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig4, witSigOfHash_3, Derivable.pub (Or.inr ⟨4, by omega,
      (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig5, witSigOfHash_4, Derivable.pub (Or.inr ⟨5, by omega,
      (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig6, witSigOfHash_5, Derivable.pub (Or.inr ⟨6, hr,
      (witEvents 6)[0]'(by decide), by simp [witEvents], rfl⟩)⟩

lemma wit_held_hon6 {r_check : Nat} (hr : 8 ≤ r_check) :
    SymHeldRustChainAt witSigOfHash 4 witEvents 0 0 mB0 r_check [] witBuiltHon6 := by
  refine ⟨fun _ hp => by simp at hp, ⟨fun h => False.elim (h rfl), ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩⟩
  · intro _; exact ⟨sig1, witSigOfHash_1, Derivable.pub (Or.inr ⟨1, by omega,
      (witEvents 1)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig2, witSigOfHash_2, Derivable.pub (Or.inr ⟨2, by omega,
      (witEvents 2)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig4, witSigOfHash_3, Derivable.pub (Or.inr ⟨4, by omega,
      (witEvents 4)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig5, witSigOfHash_4, Derivable.pub (Or.inr ⟨5, by omega,
      (witEvents 5)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig6, witSigOfHash_5, Derivable.pub (Or.inr ⟨6, by omega,
      (witEvents 6)[0]'(by decide), by simp [witEvents], rfl⟩)⟩
  · intro _; exact ⟨sig8, witSigOfHash_6, Derivable.pub (Or.inr ⟨8, hr,
      (witEvents 8)[0]'(by decide), by simp [witEvents], rfl⟩)⟩

lemma wit_sub_hon1 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon1 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon1, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  obtain ⟨pSig, hp, rfl⟩ := ht
  rw [witSigOfHash_0] at hp; injection hp with hp; subst hp
  exact wit_pre_in_occ.2.1

lemma wit_sub_hon2 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon2 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon2, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  rcases ht with ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩
  · rw [witSigOfHash_0] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.1
  · rw [witSigOfHash_1] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.1

lemma wit_sub_hon3 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon3 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon3, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  rcases ht with ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩
  · rw [witSigOfHash_0] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.1
  · rw [witSigOfHash_1] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.1
  · rw [witSigOfHash_2] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.1

lemma wit_sub_hon4 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon4 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon4, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  rcases ht with ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩
  · rw [witSigOfHash_0] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.1
  · rw [witSigOfHash_1] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.1
  · rw [witSigOfHash_2] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.1
  · rw [witSigOfHash_3] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.1

lemma wit_sub_hon5 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon5 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon5, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  rcases ht with ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ |
      ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩
  · rw [witSigOfHash_0] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.1
  · rw [witSigOfHash_1] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.1
  · rw [witSigOfHash_2] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.1
  · rw [witSigOfHash_3] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.1
  · rw [witSigOfHash_4] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.2.1

lemma wit_sub_hon6 :
    suffixPreimages256 witSigOfHash witSig0 witTailHon6 ⊆ OccPreimages256H witEvents 8 0 mB0 ∅ := by
  intro t ht
  simp only [witTailHon6, suffixPreimages256, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, or_false] at ht
  rcases ht with ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ |
      ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩ | ⟨pSig, hp, rfl⟩
  · rw [witSigOfHash_0] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.1
  · rw [witSigOfHash_1] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.1
  · rw [witSigOfHash_2] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.1
  · rw [witSigOfHash_3] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.1
  · rw [witSigOfHash_4] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.2.1
  · rw [witSigOfHash_5] at hp; injection hp with hp; subst hp; exact wit_pre_in_occ.2.2.2.2.2.2

def witBuiltPostList : Nat → List molt_petit.SignedChain
  | 1 => [witBuiltBad, witBuiltHon1]
  | 2 => [witBuiltHon1, witBuiltHon2]
  | 3 => [witBuiltHon1, witBuiltHon2]
  | 4 => [witBuiltHon1, witBuiltHon2, witBuiltHon3]
  | 5 => [witBuiltHon1, witBuiltHon2, witBuiltHon3, witBuiltHon4]
  | 6 => [witBuiltHon1, witBuiltHon2, witBuiltHon3, witBuiltHon4, witBuiltHon5]
  | 7 => [witBuiltHon1, witBuiltHon2, witBuiltHon3, witBuiltHon4, witBuiltHon5]
  | 8 => [witBuiltHon1, witBuiltHon2, witBuiltHon3, witBuiltHon4, witBuiltHon5, witBuiltHon6]
  | _ => []

lemma wit_wire_forall₂ (s : Nat) (hs1 : 1 ≤ s) (hs8 : s ≤ 8) :
    List.Forall₂
      (fun wc sc => molt_petit.build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
      (witRecvPostWire () s) (witBuiltPostList s) := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [witBuiltPostList]
  · exact List.Forall₂.cons witBuild_bad_eq (List.Forall₂.cons witBuild_hon1_eq .nil)
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq .nil)
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq .nil)
  · exact List.Forall₂.cons witBuild_hon1_eq
      (List.Forall₂.cons witBuild_hon2_eq (List.Forall₂.cons witBuild_hon3_eq .nil))
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq
      (List.Forall₂.cons witBuild_hon3_eq (List.Forall₂.cons witBuild_hon4_eq .nil)))
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq
      (List.Forall₂.cons witBuild_hon3_eq (List.Forall₂.cons witBuild_hon4_eq
      (List.Forall₂.cons witBuild_hon5_eq .nil))))
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq
      (List.Forall₂.cons witBuild_hon3_eq (List.Forall₂.cons witBuild_hon4_eq
      (List.Forall₂.cons witBuild_hon5_eq .nil))))
  · exact List.Forall₂.cons witBuild_hon1_eq (List.Forall₂.cons witBuild_hon2_eq
      (List.Forall₂.cons witBuild_hon3_eq (List.Forall₂.cons witBuild_hon4_eq
      (List.Forall₂.cons witBuild_hon5_eq (List.Forall₂.cons witBuild_hon6_eq .nil)))))

lemma wit_toModelSignedChain_eq (sc : molt_petit.SignedChain) :
    toModelSignedChain256 sc = toModelSignedChain sc := by
  induction sc with
  | SNil => rfl
  | SCons _ _ _ ih => simp only [toModelSignedChain256, toModelSignedChain, ih]

lemma wit_wire_spec {s : Nat} (hs1 : 1 ≤ s) (hs8 : s ≤ 8)
    {wc : molt_petit.WireSignedChain} (hwc : wc ∈ witRecvPostWire () s)
    {sc : molt_petit.SignedChain}
    (hBuild : molt_petit.build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
    (hok : MoltPetit.Model.sigsOk 4 witSigOps witRegistry (toModelSignedChain256 sc) = true) :
    (wc = witWcHon1 ∧ sc = witBuiltHon1 ∧ 1 ≤ s) ∨
    (wc = witWcHon2 ∧ sc = witBuiltHon2 ∧ 2 ≤ s) ∨
    (wc = witWcHon3 ∧ sc = witBuiltHon3 ∧ 4 ≤ s) ∨
    (wc = witWcHon4 ∧ sc = witBuiltHon4 ∧ 5 ≤ s) ∨
    (wc = witWcHon5 ∧ sc = witBuiltHon5 ∧ 6 ≤ s) ∨
    (wc = witWcHon6 ∧ sc = witBuiltHon6 ∧ 8 ≤ s) := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [witRecvPostWire, List.mem_cons, List.not_mem_nil, or_false] at hwc
  · rcases hwc with rfl | rfl
    · rw [witBuild_bad_eq] at hBuild; injection hBuild with hsc; subst hsc
      rw [witSigs_bad] at hok; cases hok
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
  · rcases hwc with rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
  · rcases hwc with rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
  · rcases hwc with rfl | rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · rw [witBuild_hon3_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
  · rcases hwc with rfl | rfl | rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · rw [witBuild_hon3_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · rw [witBuild_hon4_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
  · rcases hwc with rfl | rfl | rfl | rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · rw [witBuild_hon3_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · rw [witBuild_hon4_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · rw [witBuild_hon5_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
  · rcases hwc with rfl | rfl | rfl | rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · rw [witBuild_hon3_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · rw [witBuild_hon4_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · rw [witBuild_hon5_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
  · rcases hwc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [witBuild_hon1_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rw [witBuild_hon2_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · rw [witBuild_hon3_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
    · rw [witBuild_hon4_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · rw [witBuild_hon5_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
    · rw [witBuild_hon6_eq] at hBuild; injection hBuild with hsc; subst hsc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))))

lemma wit_toWireChainList256_eq (l : List molt_petit.WireSignedChain) :
    toWireChainList256 l = toWireChainList l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [toWireChainList256, toWireChainList, ih]


lemma select_wire_chain_list_of_built (now : U64) (acc : molt_petit.Chain) :
    ∀ (wcs : List molt_petit.WireSignedChain) (scs : List molt_petit.SignedChain),
      List.Forall₂
        (fun wc sc => molt_petit.build_full_signed_chain witCryptoD () witG witSig0 wc = ok sc)
        wcs scs →
      molt_petit.select_wire_chain_list witCryptoD 4#u64 2#u64 now .Plain witG witSig0 ()
        acc (toWireChainList wcs) =
      selectSignedChainFold witCryptoD.CryptoInst 4#u64 2#u64 now .Plain witG () acc scs
  | [], [], .nil => by
    rw [toWireChainList, molt_petit.select_wire_chain_list, selectSignedChainFold]
  | _ :: _, _ :: _, .cons hBuild hRest => by
    simp only [toWireChainList, molt_petit.select_wire_chain_list, selectSignedChainFold]
    rw [select_wire_chain_eq _ _ _ _ _ _ _ _ _ _ hBuild]
    congr 1
    funext next
    exact select_wire_chain_list_of_built now next _ _ hRest


end Rust.WireWitness
