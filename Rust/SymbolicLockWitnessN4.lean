import Rust.SymbolicLock256
import Rust.SelectBase

/-!
# Witnesses for Lemmas 2 and 3 with `n = 4` and a real attack

One concrete run of the deployed Rust client in lock mode. Nothing is assumed:
every premise of the two lemmas is proved here for this run.

* `n = 4`, quorum 3, `Δ = 1`, `lead = 0`, `now = now' = 9`, limit `L = 9`, `h = 1`.
* Both clients hold the genesis certificate. All blocks are in the suffix.
* Blocks 1 to 8 are the same for both clients (slots 1 to 8).
* Slot 9 is rented. Its honest seat signs block `wn4B9`. The renter signs another
  block `wn4B9x` for the same slot. Client 1 accepts the first one, client 2 the
  second one. So the two chains are really different at height 9.
* Slot 9 is in the aligned window `W = 2`, which `windowBound` counts. The budget is
  `maxByzantine 4 = 1`, and this attack uses all of it.
* Lemma 3 runs with `R = 1` and `T = 0`.

Hashes are small numbers: the id and the signature of block `k` are both `k`.
The second block of slot 9 has the number 10. The number 11 stands for "anything else".
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

/-! ## Hashes and blocks -/

/-- The hash with number `a`. -/
def wn4H (a : U64) : molt_petit.Hash := ⟨a, 0#u64, 0#u64, 0#u64⟩

private lemma wn4H_toNat (a : U64) : hashToNat (wn4H a) = a.val := by
  simp [hashToNat, wn4H]

/-- The genesis block. -/
def wn4G : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := wn4H 0#u64,
    contents_hash := wn4H 0#u64, key_index := 0#u64 }

/-- The block of slot and height `k`, with parent id `p`, contents `c` and id `i`. -/
def wn4Blk (k p c i : U64) : molt_petit.Block :=
  { slot := k, height := k, prev := some (wn4H p), id := wn4H i,
    contents_hash := wn4H c, key_index := 0#u64 }

private lemma wn4Blk_M (k p c i : U64) :
    toModelBlock (wn4Blk k p c i) =
      { slot := k.val, height := k.val, prev := some p.val, id := i.val,
        contentsHash := c.val, keyIndex := (0#u64 : U64).val } := by
  simp only [toModelBlock, wn4Blk, Option.map_some, wn4H_toNat]

def wn4B1 : molt_petit.Block := wn4Blk 1#u64 0#u64 0#u64 1#u64
def wn4B2 : molt_petit.Block := wn4Blk 2#u64 1#u64 0#u64 2#u64
def wn4B3 : molt_petit.Block := wn4Blk 3#u64 2#u64 0#u64 3#u64
def wn4B4 : molt_petit.Block := wn4Blk 4#u64 3#u64 0#u64 4#u64
def wn4B5 : molt_petit.Block := wn4Blk 5#u64 4#u64 0#u64 5#u64
def wn4B6 : molt_petit.Block := wn4Blk 6#u64 5#u64 0#u64 6#u64
def wn4B7 : molt_petit.Block := wn4Blk 7#u64 6#u64 0#u64 7#u64
def wn4B8 : molt_petit.Block := wn4Blk 8#u64 7#u64 0#u64 8#u64
/-- The honest block of slot 9. -/
def wn4B9 : molt_petit.Block := wn4Blk 9#u64 8#u64 0#u64 9#u64
/-- The renter's block of slot 9: same parent, other contents, other id. -/
def wn4B9x : molt_petit.Block := wn4Blk 9#u64 8#u64 1#u64 10#u64

/-! ## Preimages and signature terms -/

/-- The signature term on the hash of `pre`, under the key of the block's seat. -/
def wn4Sig (b : molt_petit.Block) (pre : SymTerm) : SymTerm :=
  .sig (symKeyOf 4 (toModelBlock b)).1 (symKeyOf 4 (toModelBlock b)).2 (.hash pre) 0

def wn4PreG : SymTerm := genesisPreimage 0 (toModelBlock wn4G)
def wn4SigG : SymTerm := wn4Sig wn4G wn4PreG
def wn4Pre1 : SymTerm := blockPreimage (toModelBlock wn4B1) wn4SigG
def wn4Sig1 : SymTerm := wn4Sig wn4B1 wn4Pre1
def wn4Pre2 : SymTerm := blockPreimage (toModelBlock wn4B2) wn4Sig1
def wn4Sig2 : SymTerm := wn4Sig wn4B2 wn4Pre2
def wn4Pre3 : SymTerm := blockPreimage (toModelBlock wn4B3) wn4Sig2
def wn4Sig3 : SymTerm := wn4Sig wn4B3 wn4Pre3
def wn4Pre4 : SymTerm := blockPreimage (toModelBlock wn4B4) wn4Sig3
def wn4Sig4 : SymTerm := wn4Sig wn4B4 wn4Pre4
def wn4Pre5 : SymTerm := blockPreimage (toModelBlock wn4B5) wn4Sig4
def wn4Sig5 : SymTerm := wn4Sig wn4B5 wn4Pre5
def wn4Pre6 : SymTerm := blockPreimage (toModelBlock wn4B6) wn4Sig5
def wn4Sig6 : SymTerm := wn4Sig wn4B6 wn4Pre6
def wn4Pre7 : SymTerm := blockPreimage (toModelBlock wn4B7) wn4Sig6
def wn4Sig7 : SymTerm := wn4Sig wn4B7 wn4Pre7
def wn4Pre8 : SymTerm := blockPreimage (toModelBlock wn4B8) wn4Sig7
def wn4Sig8 : SymTerm := wn4Sig wn4B8 wn4Pre8
def wn4Pre9 : SymTerm := blockPreimage (toModelBlock wn4B9) wn4Sig8
def wn4Sig9 : SymTerm := wn4Sig wn4B9 wn4Pre9
def wn4Pre9x : SymTerm := blockPreimage (toModelBlock wn4B9x) wn4Sig8
def wn4Sig9x : SymTerm := wn4Sig wn4B9x wn4Pre9x

/-! ## The hash function

It reads the slot and the contents from the term. That is enough to tell the eleven
preimages of this run apart. -/

/-- The slot field of a block preimage. On the genesis preimage it reads the seed, 0. -/
def wn4SlotOf : SymTerm → Nat
  | .pair _ (.pair (.nat s) _) => s
  | _ => 0

/-- The contents field of a block preimage. The genesis preimage is shorter: 0. -/
def wn4ContentsOf : SymTerm → Nat
  | .pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair (.nat c) _))))) => c
  | _ => 0

/-- The table from (slot, contents) to the hash. -/
def wn4Code : Nat → Nat → molt_petit.Hash
  | 0, 0 => wn4H 0#u64
  | 1, 0 => wn4H 1#u64
  | 2, 0 => wn4H 2#u64
  | 3, 0 => wn4H 3#u64
  | 4, 0 => wn4H 4#u64
  | 5, 0 => wn4H 5#u64
  | 6, 0 => wn4H 6#u64
  | 7, 0 => wn4H 7#u64
  | 8, 0 => wn4H 8#u64
  | 9, 0 => wn4H 9#u64
  | 9, 1 => wn4H 10#u64
  | _, _ => wn4H 11#u64

def wn4H256 (t : SymTerm) : molt_petit.Hash := wn4Code (wn4SlotOf t) (wn4ContentsOf t)

private lemma wn4H256_blk (k p c i : U64) {kn cn : Nat} (hk : k.val = kn) (hc : c.val = cn)
    (pSig : SymTerm) :
    wn4H256 (blockPreimage (toModelBlock (wn4Blk k p c i)) pSig) = wn4Code kn cn := by
  subst hk
  subst hc
  have h := congrArg (fun B => wn4H256 (blockPreimage B pSig)) (wn4Blk_M k p c i)
  exact h.trans rfl

private lemma wn4_hashG : wn4H256 wn4PreG = wn4H 0#u64 := rfl
private lemma wn4_hash1 : wn4H256 wn4Pre1 = wn4H 1#u64 :=
  (wn4H256_blk 1#u64 0#u64 0#u64 1#u64 (kn := 1) (cn := 0) rfl rfl wn4SigG).trans rfl
private lemma wn4_hash2 : wn4H256 wn4Pre2 = wn4H 2#u64 :=
  (wn4H256_blk 2#u64 1#u64 0#u64 2#u64 (kn := 2) (cn := 0) rfl rfl wn4Sig1).trans rfl
private lemma wn4_hash3 : wn4H256 wn4Pre3 = wn4H 3#u64 :=
  (wn4H256_blk 3#u64 2#u64 0#u64 3#u64 (kn := 3) (cn := 0) rfl rfl wn4Sig2).trans rfl
private lemma wn4_hash4 : wn4H256 wn4Pre4 = wn4H 4#u64 :=
  (wn4H256_blk 4#u64 3#u64 0#u64 4#u64 (kn := 4) (cn := 0) rfl rfl wn4Sig3).trans rfl
private lemma wn4_hash5 : wn4H256 wn4Pre5 = wn4H 5#u64 :=
  (wn4H256_blk 5#u64 4#u64 0#u64 5#u64 (kn := 5) (cn := 0) rfl rfl wn4Sig4).trans rfl
private lemma wn4_hash6 : wn4H256 wn4Pre6 = wn4H 6#u64 :=
  (wn4H256_blk 6#u64 5#u64 0#u64 6#u64 (kn := 6) (cn := 0) rfl rfl wn4Sig5).trans rfl
private lemma wn4_hash7 : wn4H256 wn4Pre7 = wn4H 7#u64 :=
  (wn4H256_blk 7#u64 6#u64 0#u64 7#u64 (kn := 7) (cn := 0) rfl rfl wn4Sig6).trans rfl
private lemma wn4_hash8 : wn4H256 wn4Pre8 = wn4H 8#u64 :=
  (wn4H256_blk 8#u64 7#u64 0#u64 8#u64 (kn := 8) (cn := 0) rfl rfl wn4Sig7).trans rfl
private lemma wn4_hash9 : wn4H256 wn4Pre9 = wn4H 9#u64 :=
  (wn4H256_blk 9#u64 8#u64 0#u64 9#u64 (kn := 9) (cn := 0) rfl rfl wn4Sig8).trans rfl
private lemma wn4_hash9x : wn4H256 wn4Pre9x = wn4H 10#u64 :=
  (wn4H256_blk 9#u64 8#u64 1#u64 10#u64 (kn := 9) (cn := 1) rfl rfl wn4Sig8).trans rfl

/-! ## Decoding of signature hashes -/

def wn4SigTab : Nat → Option SymTerm
  | 0 => some wn4SigG
  | 1 => some wn4Sig1
  | 2 => some wn4Sig2
  | 3 => some wn4Sig3
  | 4 => some wn4Sig4
  | 5 => some wn4Sig5
  | 6 => some wn4Sig6
  | 7 => some wn4Sig7
  | 8 => some wn4Sig8
  | 9 => some wn4Sig9
  | 10 => some wn4Sig9x
  | _ => none

def wn4SigOfHash (s : molt_petit.Hash) : Option SymTerm :=
  if s.b = 0#u64 ∧ s.c = 0#u64 ∧ s.d = 0#u64 then wn4SigTab s.a.val else none

private lemma wn4SigOfHash_H (a : U64) {m : Nat} (hm : a.val = m) :
    wn4SigOfHash (wn4H a) = wn4SigTab m := by
  subst hm
  exact if_pos ⟨rfl, rfl, rfl⟩

private lemma wn4_sigG : wn4SigOfHash (wn4H 0#u64) = some wn4SigG :=
  (wn4SigOfHash_H 0#u64 (m := 0) rfl).trans rfl
private lemma wn4_sig1 : wn4SigOfHash (wn4H 1#u64) = some wn4Sig1 :=
  (wn4SigOfHash_H 1#u64 (m := 1) rfl).trans rfl
private lemma wn4_sig2 : wn4SigOfHash (wn4H 2#u64) = some wn4Sig2 :=
  (wn4SigOfHash_H 2#u64 (m := 2) rfl).trans rfl
private lemma wn4_sig3 : wn4SigOfHash (wn4H 3#u64) = some wn4Sig3 :=
  (wn4SigOfHash_H 3#u64 (m := 3) rfl).trans rfl
private lemma wn4_sig4 : wn4SigOfHash (wn4H 4#u64) = some wn4Sig4 :=
  (wn4SigOfHash_H 4#u64 (m := 4) rfl).trans rfl
private lemma wn4_sig5 : wn4SigOfHash (wn4H 5#u64) = some wn4Sig5 :=
  (wn4SigOfHash_H 5#u64 (m := 5) rfl).trans rfl
private lemma wn4_sig6 : wn4SigOfHash (wn4H 6#u64) = some wn4Sig6 :=
  (wn4SigOfHash_H 6#u64 (m := 6) rfl).trans rfl
private lemma wn4_sig7 : wn4SigOfHash (wn4H 7#u64) = some wn4Sig7 :=
  (wn4SigOfHash_H 7#u64 (m := 7) rfl).trans rfl
private lemma wn4_sig8 : wn4SigOfHash (wn4H 8#u64) = some wn4Sig8 :=
  (wn4SigOfHash_H 8#u64 (m := 8) rfl).trans rfl
private lemma wn4_sig9 : wn4SigOfHash (wn4H 9#u64) = some wn4Sig9 :=
  (wn4SigOfHash_H 9#u64 (m := 9) rfl).trans rfl
private lemma wn4_sig9x : wn4SigOfHash (wn4H 10#u64) = some wn4Sig9x :=
  (wn4SigOfHash_H 10#u64 (m := 10) rfl).trans rfl

/-! ## The crypto dictionary -/

def wn4HashEq (x y : molt_petit.Hash) : Bool :=
  decide (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d)

private lemma wn4HashEq_true {x y : molt_petit.Hash} : wn4HashEq x y = true ↔ x = y := by
  cases x; cases y
  simp [wn4HashEq, molt_petit.Hash.mk.injEq]

def wn4OptHashEq : Option molt_petit.Hash → Option molt_petit.Hash → Bool
  | none, none => true
  | some x, some y => wn4HashEq x y
  | _, _ => false

private lemma wn4OptHashEq_true {x y : Option molt_petit.Hash} :
    wn4OptHashEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [wn4OptHashEq, wn4HashEq_true]

def wn4BlockEq (x y : molt_petit.Block) : Bool :=
  decide (x.slot = y.slot ∧ x.height = y.height) &&
  wn4OptHashEq x.prev y.prev &&
  wn4HashEq x.id y.id &&
  wn4HashEq x.contents_hash y.contents_hash &&
  decide (x.key_index = y.key_index)

private lemma wn4BlockEq_true {x y : molt_petit.Block} : wn4BlockEq x y = true ↔ x = y := by
  cases x; cases y
  simp [wn4BlockEq, Bool.and_eq_true, wn4OptHashEq_true, wn4HashEq_true,
    molt_petit.Block.mk.injEq, and_assoc]

/-- The eleven signed blocks. The check accepts these pairs and no others. -/
def wn4Table : List (molt_petit.Block × molt_petit.Hash) :=
  [(wn4G, wn4H 0#u64), (wn4B1, wn4H 1#u64), (wn4B2, wn4H 2#u64), (wn4B3, wn4H 3#u64),
   (wn4B4, wn4H 4#u64), (wn4B5, wn4H 5#u64), (wn4B6, wn4H 6#u64), (wn4B7, wn4H 7#u64),
   (wn4B8, wn4H 8#u64), (wn4B9, wn4H 9#u64), (wn4B9x, wn4H 10#u64)]

/-- The id of a block whose parent signature decodes to the given term. -/
def wn4IdOf : Option SymTerm → MoltPetit.Model.Block → molt_petit.Hash
  | some p, B => wn4H256 (blockPreimage B p)
  | none, _ => wn4H 11#u64

def wn4BlockIdFn (_ : Unit) (slot height : U64) (prev ps : Option molt_petit.Hash)
    (ch : molt_petit.Hash) (ki : U64) : Result molt_petit.Hash :=
  ok (wn4IdOf (ps.bind wn4SigOfHash)
    { slot := slot.val, height := height.val, prev := prev.map hashToNat,
      id := 0, contentsHash := hashToNat ch, keyIndex := ki.val })

/-- The one block in the tail buffer of the genesis certificate. -/
def wn4TailB : molt_petit.Block :=
  { slot := 0#u64, height := 0#u64, prev := none,
    id := { a := 0#u64, b := 0#u64, c := 0#u64, d := 0#u64 },
    contents_hash := { a := 0#u64, b := 0#u64, c := 0#u64, d := 0#u64 },
    key_index := 0#u64 }

/-- What the genesis certificate claims. -/
def wn4Claim : molt_petit.CertClaim :=
  { tip_slot := 0#u64, tip_height := 0#u64, tip_id := wn4H 0#u64,
    tail := .Cons wn4TailB .Nil }

/-- The crypto dictionary. It knows one certificate, the genesis one, with number 0. -/
def wn4CryptoD : molt_petit.CryptoD Unit where
  CryptoInst :=
    { verify := fun _ key b s =>
        ok (wn4HashEq key (wn4H 0#u64) &&
          wn4Table.any (fun e => wn4BlockEq b e.1 && wn4HashEq s e.2))
      key_for := fun _ _ _ => ok (wn4H 0#u64)
      sign := fun _ _ _ => ok (wn4H 11#u64)
      cert_verify := fun _ c => ok (wn4HashEq c (wn4H 0#u64))
      cert_claim := fun _ _ => ok wn4Claim }
  block_id := wn4BlockIdFn
  cert_tip_sig := fun _ _ => ok (wn4H 0#u64)
  cert_state := fun _ _ => ok (genesisState 4 wn4G)
  cert_floors_state := fun _ _ => ok (initFloors 4 0#u64)
  cert_gen := fun _ _ => ok 0#u64

private lemma wn4_verify_iff (key : molt_petit.Hash) (b : molt_petit.Block)
    (s : molt_petit.Hash) :
    wn4CryptoD.CryptoInst.verify () key b s = ok true ↔
      key = wn4H 0#u64 ∧ (b, s) ∈ wn4Table := by
  show (ok (wn4HashEq key (wn4H 0#u64) &&
      wn4Table.any (fun e => wn4BlockEq b e.1 && wn4HashEq s e.2)) : Result Bool) = ok true ↔ _
  simp only [ok.injEq, Bool.and_eq_true, List.any_eq_true, wn4HashEq_true, wn4BlockEq_true]
  constructor
  · rintro ⟨hk, e, he, h1, h2⟩
    refine ⟨hk, ?_⟩
    rw [h1, h2]
    exact he
  · rintro ⟨hk, hm⟩
    exact ⟨hk, (b, s), hm, rfl, rfl⟩

private lemma wn4_memG : (wn4G, wn4H 0#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem1 : (wn4B1, wn4H 1#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem2 : (wn4B2, wn4H 2#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem3 : (wn4B3, wn4H 3#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem4 : (wn4B4, wn4H 4#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem5 : (wn4B5, wn4H 5#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem6 : (wn4B6, wn4H 6#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem7 : (wn4B7, wn4H 7#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem8 : (wn4B8, wn4H 8#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem9 : (wn4B9, wn4H 9#u64) ∈ wn4Table := by simp [wn4Table]
private lemma wn4_mem9x : (wn4B9x, wn4H 10#u64) ∈ wn4Table := by simp [wn4Table]

private lemma wn4_sigOn {b : molt_petit.Block} {s : molt_petit.Hash}
    (h : (b, s) ∈ wn4Table) : SigOn wn4CryptoD.CryptoInst () 4#u64 b s := by
  obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := 4#u64) (by decide)
  exact ⟨i, wn4H 0#u64, hi, rfl, (wn4_verify_iff _ b s).2 ⟨rfl, h⟩⟩

/-- `block_id` is the hash of the block preimage, when the parent signature decodes. -/
private lemma wn4_block_id {b : molt_petit.Block} {ps : molt_petit.Hash} {pSig : SymTerm}
    (hDec : wn4SigOfHash ps = some pSig) :
    wn4CryptoD.block_id () b.slot b.height b.prev (some ps) b.contents_hash b.key_index =
      ok (wn4H256 (blockPreimage (toModelBlock b) pSig)) := by
  have hPre : blockPreimage
      { slot := b.slot.val, height := b.height.val, prev := b.prev.map hashToNat,
        id := 0, contentsHash := hashToNat b.contents_hash,
        keyIndex := b.key_index.val } pSig = blockPreimage (toModelBlock b) pSig := by
    simp only [blockPreimage, toModelBlock]
  dsimp only [wn4CryptoD, wn4BlockIdFn, Option.bind_some]
  rw [hDec]
  dsimp only [wn4IdOf]
  rw [hPre]

private lemma wn4_id {b : molt_petit.Block} {ps : molt_petit.Hash} {pSig : SymTerm}
    (hDec : wn4SigOfHash ps = some pSig)
    (hH : wn4H256 (blockPreimage (toModelBlock b) pSig) = b.id) :
    wn4CryptoD.block_id () b.slot b.height b.prev (some ps) b.contents_hash b.key_index =
      ok b.id :=
  (wn4_block_id hDec).trans (congrArg ok hH)

private lemma wn4_blockId256 : RustBlockId256 wn4CryptoD () wn4H256 wn4SigOfHash := by
  intro b ps bid pSig hDec hOk
  exact (ok.inj ((wn4_block_id (b := b) hDec).symm.trans hOk)).symm

private lemma wn4_entry {b : molt_petit.Block} {s : molt_petit.Hash} {pre : SymTerm}
    (h : wn4H256 pre = b.id) (hs : wn4SigOfHash s = some (wn4Sig b pre)) :
    ∃ (msg : SymTerm) (ρ : Nat),
      msgDigest256 wn4H256 msg = Option.some (hashToNat b.id) ∧
      wn4SigOfHash s = Option.some
        (.sig (symKeyOf (4#u64 : U64).val (toModelBlock b)).1
          (symKeyOf (4#u64 : U64).val (toModelBlock b)).2 msg ρ) :=
  ⟨.hash pre, 0, congrArg (fun x => Option.some (hashToNat x)) h, hs⟩

private lemma wn4_verify256 :
    RustVerify256 wn4CryptoD.CryptoInst () 4#u64 wn4H256 wn4SigOfHash := by
  intro b s pSig _ hSig
  obtain ⟨i, key, _, _, hv⟩ := hSig
  have hm := ((wn4_verify_iff key b s).1 hv).2
  simp only [wn4Table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact wn4_entry (pre := wn4PreG) wn4_hashG wn4_sigG
  · exact wn4_entry (pre := wn4Pre1) wn4_hash1 wn4_sig1
  · exact wn4_entry (pre := wn4Pre2) wn4_hash2 wn4_sig2
  · exact wn4_entry (pre := wn4Pre3) wn4_hash3 wn4_sig3
  · exact wn4_entry (pre := wn4Pre4) wn4_hash4 wn4_sig4
  · exact wn4_entry (pre := wn4Pre5) wn4_hash5 wn4_sig5
  · exact wn4_entry (pre := wn4Pre6) wn4_hash6 wn4_sig6
  · exact wn4_entry (pre := wn4Pre7) wn4_hash7 wn4_sig7
  · exact wn4_entry (pre := wn4Pre8) wn4_hash8 wn4_sig8
  · exact wn4_entry (pre := wn4Pre9) wn4_hash9 wn4_sig9
  · exact wn4_entry (pre := wn4Pre9x) wn4_hash9x wn4_sig9x

/-! ## The two suffixes

Both suffixes are blocks 1 to 8 and then one last block `b` with signature `s`. -/

def wn4SfxOf (b : molt_petit.Block) (s : molt_petit.Hash) : molt_petit.SignedChain :=
  .SCons wn4B1 (wn4H 1#u64) (.SCons wn4B2 (wn4H 2#u64) (.SCons wn4B3 (wn4H 3#u64)
    (.SCons wn4B4 (wn4H 4#u64) (.SCons wn4B5 (wn4H 5#u64) (.SCons wn4B6 (wn4H 6#u64)
      (.SCons wn4B7 (wn4H 7#u64) (.SCons wn4B8 (wn4H 8#u64) (.SCons b s .SNil))))))))

def wn4RestOf (b : molt_petit.Block) : molt_petit.Chain :=
  .Cons wn4B2 (.Cons wn4B3 (.Cons wn4B4 (.Cons wn4B5 (.Cons wn4B6 (.Cons wn4B7
    (.Cons wn4B8 (.Cons b .Nil)))))))

def wn4TlOf (b : molt_petit.Block) : molt_petit.Chain := .Cons wn4B1 (wn4RestOf b)

/-- Suffix and chain of client 1 (honest block at slot 9). -/
abbrev wn4Sfx : molt_petit.SignedChain := wn4SfxOf wn4B9 (wn4H 9#u64)
abbrev wn4Tl : molt_petit.Chain := wn4TlOf wn4B9
/-- Suffix and chain of client 2 (renter's block at slot 9). -/
abbrev wn4Sfx' : molt_petit.SignedChain := wn4SfxOf wn4B9x (wn4H 10#u64)
abbrev wn4Tl' : molt_petit.Chain := wn4TlOf wn4B9x

/-! ## Step lemmas for the Rust checks

They hold for any dictionary. Each is used once per block. -/

private lemma wn4_strip_cons {b : molt_petit.Block} {s : molt_petit.Hash}
    {tl : molt_petit.SignedChain} {c : molt_petit.Chain}
    (h : molt_petit.strip_sigs tl = ok c) :
    molt_petit.strip_sigs (.SCons b s tl) = ok (.Cons b c) := by
  rw [molt_petit.strip_sigs]
  simp only [h, bind_tc_ok]

private lemma wn4_strip_nil : molt_petit.strip_sigs .SNil = ok .Nil := by
  rw [molt_petit.strip_sigs] <;> rfl

private lemma wn4_sigs_cons {C : Type} {I : molt_petit.Crypto C} {crypto : C} {n : U64}
    {b : molt_petit.Block} {s : molt_petit.Hash} {tl : molt_petit.SignedChain}
    (h : SigOn I crypto n b s) (htl : molt_petit.sigs_ok I n crypto tl = ok true) :
    molt_petit.sigs_ok I n crypto (.SCons b s tl) = ok true := by
  obtain ⟨i, key, hi, hk, hv⟩ := h
  rw [molt_petit.sigs_ok]
  simp only [hi, hk, hv, htl, bind_tc_ok, ↓reduceIte]

private lemma wn4_sigs_nil {C : Type} {I : molt_petit.Crypto C} {crypto : C} {n : U64} :
    molt_petit.sigs_ok I n crypto .SNil = ok true := by
  rw [molt_petit.sigs_ok] <;> rfl

private lemma wn4_ids_cons {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {ps : Option molt_petit.Hash} {b : molt_petit.Block} {s : molt_petit.Hash}
    {tl : molt_petit.SignedChain}
    (h : I.block_id crypto b.slot b.height b.prev ps b.contents_hash b.key_index = ok b.id)
    (htl : molt_petit.ids_ok I crypto (some s) tl = ok true) :
    molt_petit.ids_ok I crypto ps (.SCons b s tl) = ok true := by
  rw [molt_petit.ids_ok]
  simp only [h, htl, hash_eq_self, bind_tc_ok, ↓reduceIte]

private lemma wn4_ids_nil {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {ps : Option molt_petit.Hash} : molt_petit.ids_ok I crypto ps .SNil = ok true := by
  rw [molt_petit.ids_ok] <;> rfl

private lemma wn4_tip_cons {cur t : U64} {b : molt_petit.Block} {tl : molt_petit.Chain}
    (h : molt_petit.tip_slot_from b.slot tl = ok t) :
    molt_petit.tip_slot_from cur (.Cons b tl) = ok t := by
  rw [molt_petit.tip_slot_from]
  exact h

private lemma wn4_tip_nil {cur : U64} : molt_petit.tip_slot_from cur .Nil = ok cur := by
  rw [molt_petit.tip_slot_from] <;> rfl

/-- `validate_deployed` accepts when each of its checks accepts. -/
private lemma wn4_vd_intro {C : Type} {I : molt_petit.CryptoD C} {n now delta lead : U64}
    {crypto : C} {cert ts : molt_petit.Hash} {suffix : molt_petit.SignedChain}
    {s1 : molt_petit.Block} {tl : molt_petit.Chain} {st : CertStateG U64}
    {cl : molt_petit.CertClaim} {tip : U64}
    (hcv : I.CryptoInst.cert_verify crypto cert = ok true)
    (hst : I.cert_state crypto cert = ok st)
    (hstrip : molt_petit.strip_sigs suffix = ok (.Cons s1 tl))
    (htip : molt_petit.tip_slot_from st.tip_slot (.Cons s1 tl) = ok tip)
    (hsigs : molt_petit.sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (hids : molt_petit.ids_ok I crypto (some ts) suffix = ok true)
    (hfut : molt_petit.future_ok now lead tip = ok true)
    (hlink : molt_petit.links_to_claim
      { tip_slot := st.tip_slot, tip_height := st.tip_height,
        tip_id := { a := st.tip_id.a, b := st.tip_id.b, c := st.tip_id.c, d := st.tip_id.d },
        tail := Chain.Nil } s1 = ok true)
    (hlinks : molt_petit.links_from s1 tl = ok true)
    (hclaim : molt_petit.claim_of_state n st = ok cl)
    (hsfx : molt_petit.validate_suffix n cl (.Cons s1 tl) = ok true)
    (hrec : molt_petit.recent_ok now delta tip = ok true) :
    molt_petit.validate_deployed I n now delta lead crypto cert suffix = ok true := by
  have hNil : molt_petit.is_nil (.Cons s1 tl) = ok false := rfl
  rw [molt_petit.validate_deployed]
  simp only [hcv, hst, hstrip, hNil, htip, hsigs, hts, hids, hfut, hlink, hlinks, hclaim,
    hrec, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
  simp [hsfx]

/-- `validate_deployed_lock` accepts when the plain check and the lockstep check do. -/
private lemma wn4_vdl_intro {C : Type} {I : molt_petit.CryptoD C} {n now delta lead g : U64}
    {crypto : C} {cert : molt_petit.Hash} {suffix : molt_petit.SignedChain}
    {c : molt_petit.Chain} {st : CertStateG U64}
    (hst : I.cert_state crypto cert = ok st)
    (hgen : I.cert_gen crypto cert = ok g)
    (hstrip : molt_petit.strip_sigs suffix = ok c)
    (hvd : molt_petit.validate_deployed I n now delta lead crypto cert suffix = ok true)
    (hlock : molt_petit.lockstep_from n st.tip_slot g c = ok true) :
    molt_petit.validate_deployed_lock I n now delta lead crypto cert suffix = ok true := by
  rw [molt_petit.validate_deployed_lock]
  simp only [hst, hgen, hstrip, hvd, hlock, bind_tc_ok, ↓reduceIte]

/-! ## The claim of the genesis certificate -/

private lemma wn4_tob_nil {lo : U64} : molt_petit.tail_of_buffer .TNil lo = ok .Nil := by
  rw [molt_petit.tail_of_buffer.eq_def] <;> rfl

private lemma wn4_tob_zero {s lo : U64} {tl : TailG U64} {c : molt_petit.Chain}
    (h : molt_petit.tail_of_buffer tl lo = ok c) :
    molt_petit.tail_of_buffer (.TCons 0#u64 s tl) lo = ok c := by
  have hne : ¬ ((0#u64 : U64) = 1#u64) := by decide
  rw [molt_petit.tail_of_buffer.eq_def]
  simp only [h, bind_tc_ok, hne, ↓reduceIte]

private lemma wn4_tob_one {s lo : U64} {tl : TailG U64} {c : molt_petit.Chain}
    (h : molt_petit.tail_of_buffer tl lo = ok c) (hle : lo ≤ s) :
    molt_petit.tail_of_buffer (.TCons 1#u64 s tl) lo =
      ok (.Cons
        { slot := s, height := 0#u64, prev := none,
          id := { a := 0#u64, b := 0#u64, c := 0#u64, d := 0#u64 },
          contents_hash := { a := 0#u64, b := 0#u64, c := 0#u64, d := 0#u64 },
          key_index := 0#u64 } c) := by
  rw [molt_petit.tail_of_buffer.eq_def]
  simp only [h, bind_tc_ok, hle, ↓reduceIte]

private lemma wn4_add01 : (0#u64 + 1#u64 : Result U64) = ok 1#u64 := rfl
private lemma wn4_add02 : (0#u64 + 2#u64 : Result U64) = ok 2#u64 := rfl

private lemma wn4_suffix_lo : molt_petit.suffix_lo 4#u64 0#u64 = ok 0#u64 := by
  rw [molt_petit.suffix_lo, wn4_add02]
  simp only [bind_tc_ok]
  exact if_pos (by decide)

private lemma wn4_claim :
    molt_petit.claim_of_state 4#u64 (genesisState 4 wn4G) = ok wn4Claim := by
  have hs : (genesisState 4 wn4G).tip_slot = 0#u64 := rfl
  have ht : (genesisState 4 wn4G).tail =
      .TCons 0#u64 0#u64 (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 .TNil)) := rfl
  have hb : molt_petit.tail_of_buffer (genesisState 4 wn4G).tail 0#u64 =
      ok (.Cons wn4TailB .Nil) := by
    rw [ht]
    exact wn4_tob_zero (wn4_tob_zero (wn4_tob_one wn4_tob_nil (by decide)))
  have hlo : molt_petit.suffix_lo 4#u64 (genesisState 4 wn4G).tip_slot = ok 0#u64 := by
    rw [hs]
    exact wn4_suffix_lo
  rw [molt_petit.claim_of_state, hlo]
  simp only [hb, bind_tc_ok] <;> rfl

/-! ## Acceptance by the deployed client -/

private lemma wn4_strip (b : molt_petit.Block) (s : molt_petit.Hash) :
    molt_petit.strip_sigs (wn4SfxOf b s) = ok (.Cons wn4B1 (wn4RestOf b)) :=
  wn4_strip_cons (wn4_strip_cons (wn4_strip_cons (wn4_strip_cons (wn4_strip_cons
    (wn4_strip_cons (wn4_strip_cons (wn4_strip_cons (wn4_strip_cons wn4_strip_nil))))))))

private lemma wn4_sigs_ok {b : molt_petit.Block} {s : molt_petit.Hash}
    (h : (b, s) ∈ wn4Table) :
    molt_petit.sigs_ok wn4CryptoD.CryptoInst 4#u64 () (wn4SfxOf b s) = ok true :=
  wn4_sigs_cons (wn4_sigOn wn4_mem1) (wn4_sigs_cons (wn4_sigOn wn4_mem2)
    (wn4_sigs_cons (wn4_sigOn wn4_mem3) (wn4_sigs_cons (wn4_sigOn wn4_mem4)
      (wn4_sigs_cons (wn4_sigOn wn4_mem5) (wn4_sigs_cons (wn4_sigOn wn4_mem6)
        (wn4_sigs_cons (wn4_sigOn wn4_mem7) (wn4_sigs_cons (wn4_sigOn wn4_mem8)
          (wn4_sigs_cons (wn4_sigOn h) wn4_sigs_nil))))))))

private lemma wn4_ids_ok {b : molt_petit.Block} {s : molt_petit.Hash}
    (h : wn4H256 (blockPreimage (toModelBlock b) wn4Sig8) = b.id) :
    molt_petit.ids_ok wn4CryptoD () (some (wn4H 0#u64)) (wn4SfxOf b s) = ok true :=
  wn4_ids_cons (wn4_id (b := wn4B1) wn4_sigG wn4_hash1)
    (wn4_ids_cons (wn4_id (b := wn4B2) wn4_sig1 wn4_hash2)
      (wn4_ids_cons (wn4_id (b := wn4B3) wn4_sig2 wn4_hash3)
        (wn4_ids_cons (wn4_id (b := wn4B4) wn4_sig3 wn4_hash4)
          (wn4_ids_cons (wn4_id (b := wn4B5) wn4_sig4 wn4_hash5)
            (wn4_ids_cons (wn4_id (b := wn4B6) wn4_sig5 wn4_hash6)
              (wn4_ids_cons (wn4_id (b := wn4B7) wn4_sig6 wn4_hash7)
                (wn4_ids_cons (wn4_id (b := wn4B8) wn4_sig7 wn4_hash8)
                  (wn4_ids_cons (wn4_id (b := b) wn4_sig8 h) wn4_ids_nil))))))))

private lemma wn4_tip {cur : U64} {b : molt_petit.Block} (hb : b.slot = 9#u64) :
    molt_petit.tip_slot_from cur (.Cons wn4B1 (wn4RestOf b)) = ok 9#u64 :=
  wn4_tip_cons (wn4_tip_cons (wn4_tip_cons (wn4_tip_cons (wn4_tip_cons (wn4_tip_cons
    (wn4_tip_cons (wn4_tip_cons (wn4_tip_cons
      (wn4_tip_nil.trans (congrArg ok hb))))))))))

/-- The suffix check: links, heights, and quorum 3 in the windows that start at
slots 0 to 6. Each of these windows has four blocks. -/
private lemma wn4_validate_suffix {b : molt_petit.Block} {s : molt_petit.Hash}
    (hb : (b = wn4B9 ∧ s = wn4H 9#u64) ∨ (b = wn4B9x ∧ s = wn4H 10#u64)) :
    molt_petit.validate_suffix 4#u64 wn4Claim (.Cons wn4B1 (wn4RestOf b)) = ok true := by
  have h4 : (4#u64 : U64).val = 4 := rfl
  have hmax : 1000 ≤ U64.max := by scalar_tac
  have hle : ∀ sb ∈ toModelSignedChain (wn4SfxOf b s),
      sb.block.slot ≤ 9 ∧ sb.block.height ≤ 9 := by
    intro sb hsb
    simp only [toModelSignedChain, wn4SfxOf, List.mem_cons, List.not_mem_nil, or_false] at hsb
    rcases hsb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · decide +kernel
      · decide +kernel
  have hOv : SuffixNoOverflow 4#u64 (toModelClaim wn4Claim)
      (toModelSignedChain (wn4SfxOf b s)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h10 : 1 + 9 ≤ U64.max := by omega
      exact h10
    · have h2 : 0 + 2 ≤ U64.max := by omega
      exact h2
    · have h1 : 0 + 1 ≤ U64.max := by omega
      exact h1
    · intro tb htb
      have htb' : tb ∈ [toModelBlock wn4TailB] := htb
      rw [List.mem_singleton] at htb'
      have h0 : tb.slot = 0 := by rw [htb']; rfl
      omega
    · intro sb hsb
      obtain ⟨h1, h2⟩ := hle sb hsb
      constructor <;> omega
  have hEq := validate_suffix_eq (n := 4#u64) (cl := wn4Claim) (sfx := wn4SfxOf b s)
    (stripped := .Cons wn4B1 (wn4RestOf b)) (by decide) (by omega) rfl hOv
  rw [hEq]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrArg ok (by decide +kernel)
  · exact congrArg ok (by decide +kernel)

private lemma wn4_links {b : molt_petit.Block} (hb : b = wn4B9 ∨ b = wn4B9x) :
    molt_petit.links_from wn4B1 (wn4RestOf b) = ok true := by
  rw [links_from_iff_guarded (wn4RestOf b) wn4B1 (by decide)]
  rcases hb with rfl | rfl
  · exact congrArg ok (by decide +kernel)
  · exact congrArg ok (by decide +kernel)

private lemma wn4_lockstep {b : molt_petit.Block} (hb : b = wn4B9 ∨ b = wn4B9x) :
    molt_petit.lockstep_from 4#u64 (genesisState 4 wn4G).tip_slot 0#u64
      (.Cons wn4B1 (wn4RestOf b)) = ok true := by
  rw [lockstep_from_iff 4#u64 (by decide)]
  rcases hb with rfl | rfl
  · exact congrArg ok (by decide +kernel)
  · exact congrArg ok (by decide +kernel)

private lemma wn4_validate {b : molt_petit.Block} {s : molt_petit.Hash}
    (hb : (b = wn4B9 ∧ s = wn4H 9#u64) ∨ (b = wn4B9x ∧ s = wn4H 10#u64)) :
    molt_petit.validate_deployed_lock wn4CryptoD 4#u64 9#u64 1#u64 0#u64 () (wn4H 0#u64)
      (wn4SfxOf b s) = ok true := by
  have hb' : b = wn4B9 ∨ b = wn4B9x := hb.imp And.left And.left
  have hslot : b.slot = 9#u64 := by
    rcases hb' with rfl | rfl
    · rfl
    · rfl
  have hmem : (b, s) ∈ wn4Table := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact wn4_mem9
    · exact wn4_mem9x
  have hid : wn4H256 (blockPreimage (toModelBlock b) wn4Sig8) = b.id := by
    rcases hb' with rfl | rfl
    · exact wn4_hash9
    · exact wn4_hash9x
  have hcv : wn4CryptoD.CryptoInst.cert_verify () (wn4H 0#u64) = ok true :=
    congrArg ok (wn4HashEq_true.2 rfl)
  have hst : wn4CryptoD.cert_state () (wn4H 0#u64) = ok (genesisState 4 wn4G) := rfl
  have hts : wn4CryptoD.cert_tip_sig () (wn4H 0#u64) = ok (wn4H 0#u64) := rfl
  have hgen : wn4CryptoD.cert_gen () (wn4H 0#u64) = ok 0#u64 := rfl
  have hfut : molt_petit.future_ok 9#u64 0#u64 9#u64 = ok true := by
    rw [molt_petit.future_ok] <;> simp
  have hrec : molt_petit.recent_ok 9#u64 1#u64 9#u64 = ok true := by
    rw [recent_ok_iff]; exact congrArg ok (by decide)
  have hlink : molt_petit.links_to_claim
      { tip_slot := (genesisState 4 wn4G).tip_slot,
        tip_height := (genesisState 4 wn4G).tip_height,
        tip_id :=
          { a := (genesisState 4 wn4G).tip_id.a, b := (genesisState 4 wn4G).tip_id.b,
            c := (genesisState 4 wn4G).tip_id.c, d := (genesisState 4 wn4G).tip_id.d },
        tail := Chain.Nil } wn4B1 = ok true :=
    links_to_claim_intro rfl wn4_add01 (show (0#u64 : U64) < 1#u64 by decide)
  exact wn4_vdl_intro hst hgen (wn4_strip b s)
    (wn4_vd_intro hcv hst (wn4_strip b s) (wn4_tip hslot) (wn4_sigs_ok hmem) hts
      (wn4_ids_ok hid) hfut hlink (wn4_links hb') wn4_claim (wn4_validate_suffix hb) hrec)
    (wn4_lockstep hb')

private lemma wn4_val :
    validate_deployed_lock wn4CryptoD 4#u64 9#u64 1#u64 0#u64 () (wn4H 0#u64) wn4Sfx =
      ok true := wn4_validate (Or.inl ⟨rfl, rfl⟩)

private lemma wn4_val' :
    validate_deployed_lock wn4CryptoD 4#u64 9#u64 1#u64 0#u64 () (wn4H 0#u64) wn4Sfx' =
      ok true := wn4_validate (Or.inr ⟨rfl, rfl⟩)

private lemma wn4_str : strip_sigs wn4Sfx = ok wn4Tl := wn4_strip _ _
private lemma wn4_str' : strip_sigs wn4Sfx' = ok wn4Tl' := wn4_strip _ _

/-! ## Genesis, quorum, certificate history -/

private lemma wn4_hn : 1 ≤ (4#u64 : U64).val := by decide

/-- `(4 + 4 + 2) / 3 = 3`. -/
private lemma wn4_quorum : molt_petit.quorum 4#u64 = ok 3#u64 := rfl

private lemma wn4_genesis_ok : cert_genesis_ok_be UB () (toBlockG wn4G) = ok true := rfl

private lemma wn4_G256 :
    wn4G.prev = Option.none ∧
      wn4G.id = wn4H256 (genesisPreimage 0 (toModelBlock wn4G)) :=
  ⟨rfl, wn4_hashG.symm⟩

/-- The attested history is empty, so there is no fold to check. -/
private lemma wn4_attests :
    AttestsLock wn4CryptoD () 4#u64 3#u64 wn4G (wn4H 0#u64) [] (genesisState 4 wn4G) 0#u64
      (wn4H 0#u64) := ⟨rfl, rfl, rfl⟩

private lemma wn4_decoded {b : molt_petit.Block} {s : molt_petit.Hash} {sT : SymTerm}
    (hs : wn4SigOfHash s = some sT) :
    SymLockSigsDecoded wn4SigOfHash (wn4H 0#u64) [] (wn4SfxOf b s) := by
  refine ⟨⟨wn4SigG, wn4_sigG⟩, ?_, ?_⟩
  · intro p hp
    cases hp
  · exact ⟨⟨wn4Sig1, wn4_sig1⟩, ⟨wn4Sig2, wn4_sig2⟩, ⟨wn4Sig3, wn4_sig3⟩, ⟨wn4Sig4, wn4_sig4⟩,
      ⟨wn4Sig5, wn4_sig5⟩, ⟨wn4Sig6, wn4_sig6⟩, ⟨wn4Sig7, wn4_sig7⟩, ⟨wn4Sig8, wn4_sig8⟩,
      ⟨sT, hs⟩, trivial⟩

/-! ## The two full chains as model blocks -/

/-- The block of slot `k` on the honest chain. -/
def wn4Mk : Nat → MoltPetit.Model.Block
  | 0 => { slot := 0, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 }
  | k + 1 =>
    { slot := k + 1, height := k + 1, prev := some k, id := k + 1, contentsHash := 0,
      keyIndex := 0 }

/-- The renter's block. -/
def wn4Mx : MoltPetit.Model.Block :=
  { slot := 9, height := 9, prev := some 8, id := 10, contentsHash := 1, keyIndex := 0 }

private lemma wn4Mk_slot (k : Nat) : (wn4Mk k).slot = k := by cases k <;> rfl
private lemma wn4Mk_id (k : Nat) : (wn4Mk k).id = k := by cases k <;> rfl
private lemma wn4Mk_key (k : Nat) : (wn4Mk k).keyIndex = 0 := by cases k <;> rfl

private lemma wn4_chain : fullChain wn4G [] wn4Tl = (List.range 10).map wn4Mk := by
  decide +kernel

private lemma wn4_chain' : fullChain wn4G [] wn4Tl' = (List.range 9).map wn4Mk ++ [wn4Mx] := by
  decide +kernel

/-- The two clients hold different chains. -/
private lemma wn4_chains_ne : fullChain wn4G [] wn4Tl ≠ fullChain wn4G [] wn4Tl' := by
  decide +kernel

private lemma wn4_scope {B : MoltPetit.Model.Block}
    (h : B ∈ fullChain wn4G [] wn4Tl ∨ B ∈ fullChain wn4G [] wn4Tl') :
    (∃ k, k < 10 ∧ B = wn4Mk k) ∨ B = wn4Mx := by
  rw [wn4_chain, wn4_chain'] at h
  rcases h with h | h
  · obtain ⟨k, hk, hB⟩ := List.mem_map.1 h
    exact Or.inl ⟨k, List.mem_range.1 hk, hB.symm⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨k, hk, hB⟩ := List.mem_map.1 h
      exact Or.inl ⟨k, Nat.lt_succ_of_lt (List.mem_range.1 hk), hB.symm⟩
    · exact Or.inr (List.mem_singleton.1 h)

private lemma wn4_scope_key {B : MoltPetit.Model.Block}
    (h : B ∈ fullChain wn4G [] wn4Tl ∨ B ∈ fullChain wn4G [] wn4Tl') : B.keyIndex = 0 := by
  rcases wn4_scope h with ⟨k, _, hB⟩ | hB
  · rw [hB]; exact wn4Mk_key k
  · rw [hB]; rfl

/-! ## The signing events -/

def wn4Ev (b : molt_petit.Block) (pre : SymTerm) (honest : Bool) : SymEvent :=
  { key := symKeyOf 4 (toModelBlock b), msg := .hash pre, rand := 0, honest := honest }

def wn4Ev1 : SymEvent := wn4Ev wn4B1 wn4Pre1 true
def wn4Ev2 : SymEvent := wn4Ev wn4B2 wn4Pre2 true
def wn4Ev3 : SymEvent := wn4Ev wn4B3 wn4Pre3 true
def wn4Ev4 : SymEvent := wn4Ev wn4B4 wn4Pre4 true
def wn4Ev5 : SymEvent := wn4Ev wn4B5 wn4Pre5 true
def wn4Ev6 : SymEvent := wn4Ev wn4B6 wn4Pre6 true
def wn4Ev7 : SymEvent := wn4Ev wn4B7 wn4Pre7 true
def wn4Ev8 : SymEvent := wn4Ev wn4B8 wn4Pre8 true
/-- The honest signature of slot 9. -/
def wn4Ev9 : SymEvent := wn4Ev wn4B9 wn4Pre9 true
/-- The attack: the renter's signature of slot 9, on another block. -/
def wn4Ev9x : SymEvent := wn4Ev wn4B9x wn4Pre9x false

def wn4Events : Nat → List SymEvent
  | 1 => [wn4Ev1]
  | 2 => [wn4Ev2]
  | 3 => [wn4Ev3]
  | 4 => [wn4Ev4]
  | 5 => [wn4Ev5]
  | 6 => [wn4Ev6]
  | 7 => [wn4Ev7]
  | 8 => [wn4Ev8]
  | 9 => [wn4Ev9, wn4Ev9x]
  | _ => []

private lemma wn4_dig {pre : SymTerm} {a : U64} {m : Nat} (h : wn4H256 pre = wn4H a)
    (hm : a.val = m) : msgDigest256 wn4H256 (.hash pre) = some m := by
  show Option.some (hashToNat (wn4H256 pre)) = Option.some m
  rw [h, wn4H_toNat, hm]

private lemma wn4_dig9x : msgDigest256 wn4H256 wn4Ev9x.msg = some 10 := wn4_dig wn4_hash9x rfl
private lemma wn4_dig9 : msgDigest256 wn4H256 wn4Ev9.msg = some 9 := wn4_dig wn4_hash9 rfl

/-- An event is honest and signs an id below 10, or it is the attack. -/
private lemma wn4_ev_cases {r : Nat} {ev : SymEvent} (h : ev ∈ wn4Events r) :
    (ev.honest = true ∧ ∃ a, msgDigest256 wn4H256 ev.msg = some a ∧ a < 10) ∨
      ev = wn4Ev9x := by
  match r, h with
  | 0, h => simp [wn4Events] at h
  | 1, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 1, wn4_dig wn4_hash1 rfl, by decide⟩
  | 2, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 2, wn4_dig wn4_hash2 rfl, by decide⟩
  | 3, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 3, wn4_dig wn4_hash3 rfl, by decide⟩
  | 4, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 4, wn4_dig wn4_hash4 rfl, by decide⟩
  | 5, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 5, wn4_dig wn4_hash5 rfl, by decide⟩
  | 6, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 6, wn4_dig wn4_hash6 rfl, by decide⟩
  | 7, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 7, wn4_dig wn4_hash7 rfl, by decide⟩
  | 8, h =>
    simp only [wn4Events, List.mem_singleton] at h
    rw [h]; exact Or.inl ⟨rfl, 8, wn4_dig wn4_hash8 rfl, by decide⟩
  | 9, h =>
    simp only [wn4Events, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rw [h]; exact Or.inl ⟨rfl, 9, wn4_dig wn4_hash9 rfl, by decide⟩
    · exact Or.inr h
  | _ + 10, h => simp [wn4Events] at h

/-- A block that an honest event signs is the block of its slot on the honest chain. -/
private lemma wn4_honest_block {r : Nat} {ev : SymEvent} {B : MoltPetit.Model.Block}
    (hev : ev ∈ wn4Events r) (hh : ev.honest = true)
    (hB : B ∈ fullChain wn4G [] wn4Tl ∨ B ∈ fullChain wn4G [] wn4Tl')
    (hd : msgDigest256 wn4H256 ev.msg = some B.id) : B = wn4Mk B.slot := by
  rcases wn4_ev_cases hev with ⟨_, a, ha, hlt⟩ | hEv
  · have hid : a = B.id := Option.some.inj (ha.symm.trans hd)
    rcases wn4_scope hB with ⟨k, _, h⟩ | h
    · have hk : B.slot = k := by rw [h, wn4Mk_slot]
      rw [hk]
      exact h
    · have hx : B.id = 10 := by rw [h]; rfl
      omega
  · rw [hEv] at hh
    exact absurd (show false = true from hh) (by decide)

/-! ## Custody and budgets -/

private lemma wn4_custody :
    SymLockCustody256
      (fun B => (B ∈ fullChain wn4G [] wn4Tl ∨ B ∈ fullChain wn4G [] wn4Tl') ∧
        RustFormed wn4CryptoD () 4#u64 wn4G B)
      wn4H256 4 (fun _ => 0) wn4Events (toModelBlock wn4G) 9
      (fun s => s = 9) (fun _ _ => False) where
  custody := by
    intro r ev B _ hev hh hS _ hSign
    obtain ⟨_, hDig⟩ := hSign
    rcases wn4_ev_cases hev with ⟨hh', _⟩ | hEv
    · exact absurd (hh'.symm.trans hh) (by decide)
    · rw [hEv] at hDig
      have hid : B.id = 10 := (Option.some.inj (wn4_dig9x.symm.trans hDig)).symm
      left
      show B.slot = 9
      rcases wn4_scope hS.1 with ⟨k, hk, hB⟩ | hB
      · rw [hB, wn4Mk_id] at hid
        omega
      · rw [hB]; rfl
  honestOnce := by
    intro r r' ev ev' B B' _ _ hev hev' hh hh' hS hS' _ _ hs hs' hSlot
    obtain ⟨_, hd⟩ := hs
    obtain ⟨_, hd'⟩ := hs'
    have hB := wn4_honest_block hev hh hS.1 hd
    have hB' := wn4_honest_block hev' hh' hS'.1 hd'
    exact hB.trans ((congrArg wn4Mk hSlot).trans hB'.symm)
  version := by
    intro r ev B _ _ _ hS _ _
    exact wn4_scope_key hS.1
  genesisGen := rfl

private lemma wn4_maxByz : maxByzantine 4 = 1 := by decide

/-- If only slot 9 can be bad, every window has at most one bad slot. -/
private lemma wn4_bad_le (P : ByzantineSlots) (hP : ∀ s, P s → s = 9) (u : Nat) :
    (badSlotsIn P u 4).card ≤ 1 := by
  classical
  have hsub : badSlotsIn P u 4 ⊆ {9} := by
    intro s hs
    unfold badSlotsIn at hs
    rw [Finset.mem_filter] at hs
    exact Finset.mem_singleton.2 (hP s hs.2)
  exact _root_.le_trans (Finset.card_le_card hsub) (_root_.le_of_eq (Finset.card_singleton 9))

private lemma wn4_budget_lit :
    SymLockBudgetGen256 4 (fun _ => 0) (fun s => s = 9) (fun _ _ => False) 9 1 := by
  refine ⟨?_, fun j => by simp⟩
  intro W _
  rw [wn4_maxByz]
  exact wn4_bad_le (badLockAt 4 (fun _ => 0) (fun s => s = 9) (fun _ _ => False))
    (fun s h => Or.elim (show s = 9 ∨ False from h) id False.elim) (W * 4)

private lemma wn4_budget :
    SymLockBudgetGen256 4 (fun _ => 0) (fun s => s = 9) (fun _ _ => False)
      (min (9#u64 : U64).val (9#u64 : U64).val) (1#u64 : U64).val :=
  wn4_budget_lit

private lemma wn4_budget_life :
    SymLockBudgetLife256 4 (fun _ => 0) (fun s => s = 9) (fun _ _ => False) 1 0 :=
  ⟨fun u => wn4_bad_le (fun s => s = 9) (fun _ h => h) u,
    fun u => by simp [exposedProducersSched, theftSched],
    by decide⟩

/-! ## The signatures are held at `L = 9` -/

private lemma wn4_pub {r : Nat} {ev : SymEvent} {t : SymTerm} (hr : r ≤ 9)
    (hev : ev ∈ wn4Events r) (ht : t = ev.sigTerm) :
    Derivable (publishedBy wn4Events (symKeyOf 4) 0 0 (toModelBlock wn4G) 9) t :=
  Derivable.pub (Or.inr ⟨r, hr, ev, hev, ht⟩)

private lemma wn4_held_of {b : molt_petit.Block} {s : molt_petit.Hash} {sT : SymTerm}
    (hs : wn4SigOfHash s = some sT)
    (hd : Derivable (publishedBy wn4Events (symKeyOf 4) 0 0 (toModelBlock wn4G) 9) sT) :
    SymHeldRustChainAt wn4SigOfHash 4 wn4Events 0 0 (toModelBlock wn4G) 9 [] (wn4SfxOf b s) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    cases hp
  · exact
      ⟨fun _ => ⟨wn4Sig1, wn4_sig1,
          wn4_pub (r := 1) (ev := wn4Ev1) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig2, wn4_sig2,
          wn4_pub (r := 2) (ev := wn4Ev2) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig3, wn4_sig3,
          wn4_pub (r := 3) (ev := wn4Ev3) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig4, wn4_sig4,
          wn4_pub (r := 4) (ev := wn4Ev4) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig5, wn4_sig5,
          wn4_pub (r := 5) (ev := wn4Ev5) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig6, wn4_sig6,
          wn4_pub (r := 6) (ev := wn4Ev6) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig7, wn4_sig7,
          wn4_pub (r := 7) (ev := wn4Ev7) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨wn4Sig8, wn4_sig8,
          wn4_pub (r := 8) (ev := wn4Ev8) (by decide) (List.Mem.head _) rfl⟩,
        fun _ => ⟨sT, hs, hd⟩, trivial⟩

private lemma wn4_ev9_mem : wn4Ev9 ∈ wn4Events 9 := List.Mem.head _
private lemma wn4_ev9x_mem : wn4Ev9x ∈ wn4Events 9 := List.Mem.tail _ (List.Mem.head _)

private lemma wn4_held :
    SymHeldRustChainAt wn4SigOfHash 4 wn4Events 0 0 (toModelBlock wn4G) 9 [] wn4Sfx :=
  wn4_held_of wn4_sig9 (wn4_pub (r := 9) (ev := wn4Ev9) (by decide) wn4_ev9_mem rfl)

private lemma wn4_held' :
    SymHeldRustChainAt wn4SigOfHash 4 wn4Events 0 0 (toModelBlock wn4G) 9 [] wn4Sfx' :=
  wn4_held_of wn4_sig9x (wn4_pub (r := 9) (ev := wn4Ev9x) (by decide) wn4_ev9x_mem rfl)

/-! ## The hash has no collision on the inputs of the two chains

The hash number of a preimage gives the preimage back. -/

/-- The preimage with a given hash number. -/
def wn4PreOf : Nat → SymTerm
  | 0 => wn4PreG
  | 1 => wn4Pre1
  | 2 => wn4Pre2
  | 3 => wn4Pre3
  | 4 => wn4Pre4
  | 5 => wn4Pre5
  | 6 => wn4Pre6
  | 7 => wn4Pre7
  | 8 => wn4Pre8
  | 9 => wn4Pre9
  | 10 => wn4Pre9x
  | _ => .none

def wn4KeyOk (t : SymTerm) : Prop := t = wn4PreOf (wn4H256 t).a.val

private lemma wn4_key_intro {t : SymTerm} {a : U64} {m : Nat} (h : wn4H256 t = wn4H a)
    (hm : a.val = m) (hp : wn4PreOf m = t) : wn4KeyOk t := by
  have h1 : (wn4H256 t).a.val = m := by rw [h]; exact hm
  show t = wn4PreOf (wn4H256 t).a.val
  exact ((congrArg wn4PreOf h1).trans hp).symm

private lemma wn4_keyG : wn4KeyOk wn4PreG := wn4_key_intro (m := 0) wn4_hashG rfl rfl
private lemma wn4_key1 : wn4KeyOk wn4Pre1 := wn4_key_intro (m := 1) wn4_hash1 rfl rfl
private lemma wn4_key2 : wn4KeyOk wn4Pre2 := wn4_key_intro (m := 2) wn4_hash2 rfl rfl
private lemma wn4_key3 : wn4KeyOk wn4Pre3 := wn4_key_intro (m := 3) wn4_hash3 rfl rfl
private lemma wn4_key4 : wn4KeyOk wn4Pre4 := wn4_key_intro (m := 4) wn4_hash4 rfl rfl
private lemma wn4_key5 : wn4KeyOk wn4Pre5 := wn4_key_intro (m := 5) wn4_hash5 rfl rfl
private lemma wn4_key6 : wn4KeyOk wn4Pre6 := wn4_key_intro (m := 6) wn4_hash6 rfl rfl
private lemma wn4_key7 : wn4KeyOk wn4Pre7 := wn4_key_intro (m := 7) wn4_hash7 rfl rfl
private lemma wn4_key8 : wn4KeyOk wn4Pre8 := wn4_key_intro (m := 8) wn4_hash8 rfl rfl
private lemma wn4_key9 : wn4KeyOk wn4Pre9 := wn4_key_intro (m := 9) wn4_hash9 rfl rfl
private lemma wn4_key9x : wn4KeyOk wn4Pre9x := wn4_key_intro (m := 10) wn4_hash9x rfl rfl

private lemma wn4_occ_nil {ps : molt_petit.Hash} :
    ∀ t ∈ suffixPreimages256 wn4SigOfHash ps .SNil, wn4KeyOk t :=
  fun t ht => False.elim (show False from ht)

private lemma wn4_occ_cons {b : molt_petit.Block} {ps s : molt_petit.Hash}
    {tl : molt_petit.SignedChain} {pSig : SymTerm}
    (hd : wn4SigOfHash ps = some pSig)
    (h1 : wn4KeyOk (blockPreimage (toModelBlock b) pSig))
    (h2 : ∀ t ∈ suffixPreimages256 wn4SigOfHash s tl, wn4KeyOk t) :
    ∀ t ∈ suffixPreimages256 wn4SigOfHash ps (.SCons b s tl), wn4KeyOk t := by
  intro t ht
  have ht' : (∃ p : SymTerm, wn4SigOfHash ps = Option.some p ∧
      t = blockPreimage (toModelBlock b) p) ∨
      t ∈ suffixPreimages256 wn4SigOfHash s tl := ht
  rcases ht' with ⟨p, hp, hEq⟩ | h
  · have hpp : pSig = p := Option.some.inj (hd.symm.trans hp)
    rw [hEq, ← hpp]
    exact h1
  · exact h2 t h

private lemma wn4_occ {b : molt_petit.Block} {s : molt_petit.Hash}
    (h : wn4KeyOk (blockPreimage (toModelBlock b) wn4Sig8)) :
    ∀ t ∈ suffixPreimages256 wn4SigOfHash (wn4H 0#u64) (wn4SfxOf b s), wn4KeyOk t :=
  wn4_occ_cons (b := wn4B1) wn4_sigG wn4_key1
    (wn4_occ_cons (b := wn4B2) wn4_sig1 wn4_key2
      (wn4_occ_cons (b := wn4B3) wn4_sig2 wn4_key3
        (wn4_occ_cons (b := wn4B4) wn4_sig3 wn4_key4
          (wn4_occ_cons (b := wn4B5) wn4_sig4 wn4_key5
            (wn4_occ_cons (b := wn4B6) wn4_sig5 wn4_key6
              (wn4_occ_cons (b := wn4B7) wn4_sig6 wn4_key7
                (wn4_occ_cons (b := wn4B8) wn4_sig7 wn4_key8
                  (wn4_occ_cons (b := b) wn4_sig8 h wn4_occ_nil))))))))

private lemma wn4_occ_all {t : SymTerm}
    (ht : t ∈ LockOccPreimages256 wn4SigOfHash 0 wn4G (wn4H 0#u64) [] (wn4H 0#u64) wn4Sfx
      [] (wn4H 0#u64) wn4Sfx') : wn4KeyOk t := by
  have ht' : (((t = genesisPreimage 0 (toModelBlock wn4G) ∨ False) ∨
      t ∈ suffixPreimages256 wn4SigOfHash (wn4H 0#u64) wn4Sfx) ∨ False) ∨
      t ∈ suffixPreimages256 wn4SigOfHash (wn4H 0#u64) wn4Sfx' := ht
  rcases ht' with (((h | h) | h) | h) | h
  · rw [h]; exact wn4_keyG
  · exact False.elim h
  · exact wn4_occ wn4_key9 t h
  · exact False.elim h
  · exact wn4_occ wn4_key9x t h

private lemma wn4_inj :
    Hash256InjOn wn4H256
      (LockOccPreimages256 wn4SigOfHash 0 wn4G (wn4H 0#u64) [] (wn4H 0#u64) wn4Sfx
        [] (wn4H 0#u64) wn4Sfx') := by
  intro t₁ t₂ h₁ h₂ h
  have k₁ : t₁ = wn4PreOf (wn4H256 t₁).a.val := wn4_occ_all h₁
  have k₂ : t₂ = wn4PreOf (wn4H256 t₂).a.val := wn4_occ_all h₂
  exact k₁.trans
    ((congrArg (fun x : molt_petit.Hash => wn4PreOf x.a.val) h).trans k₂.symm)

/-! ## Depth, attack, counted window -/

private lemma wn4_deep :
    1 + 2 * (4#u64 : U64).val < (fullChain wn4G [] wn4Tl).length := by decide +kernel
private lemma wn4_deep' :
    1 + 2 * (4#u64 : U64).val < (fullChain wn4G [] wn4Tl').length := by decide +kernel
private lemma wn4_deep_life :
    1 + (4#u64 : U64).val < (fullChain wn4G [] wn4Tl).length := by decide +kernel
private lemma wn4_deep_life' :
    1 + (4#u64 : U64).val < (fullChain wn4G [] wn4Tl').length := by decide +kernel

private lemma wn4_bad_slot : (toModelBlock wn4B9x).slot = 9 := by decide +kernel
private lemma wn4_bad_id : (toModelBlock wn4B9x).id = 10 := by decide +kernel
private lemma wn4_good_slot : (toModelBlock wn4B9).slot = 9 := by decide +kernel
private lemma wn4_good_id : (toModelBlock wn4B9).id = 9 := by decide +kernel

/-- The dishonest event signs the slot 9 block of client 2. Client 1 does not have
that block. The slot is rented. -/
private lemma wn4_attack :
    ∃ ev ∈ wn4Events 9, ev.honest = false ∧
      EventSignsId256 wn4H256 (symKeyOf 4) ev (toModelBlock wn4B9x) ∧
      toModelBlock wn4B9x ∈ fullChain wn4G [] wn4Tl' ∧
      toModelBlock wn4B9x ∉ fullChain wn4G [] wn4Tl ∧
      (toModelBlock wn4B9x).slot = 9 := by
  refine ⟨wn4Ev9x, wn4_ev9x_mem, rfl, ⟨rfl, ?_⟩, by decide +kernel, by decide +kernel,
    wn4_bad_slot⟩
  rw [wn4_bad_id]
  exact wn4_dig9x

/-- The honest event of slot 9 signs the slot 9 block of client 1. -/
private lemma wn4_honest9 :
    ∃ ev ∈ wn4Events 9, ev.honest = true ∧
      EventSignsId256 wn4H256 (symKeyOf 4) ev (toModelBlock wn4B9) ∧
      toModelBlock wn4B9 ∈ fullChain wn4G [] wn4Tl ∧
      (toModelBlock wn4B9).slot = (toModelBlock wn4B9x).slot := by
  refine ⟨wn4Ev9, wn4_ev9_mem, rfl, ⟨rfl, ?_⟩, by decide +kernel,
    wn4_good_slot.trans wn4_bad_slot.symm⟩
  rw [wn4_good_id]
  exact wn4_dig9

private lemma wn4_mem_bad {bad : ByzantineSlots} {u n s : Nat} (h1 : u ≤ s) (h2 : s < u + n)
    (h3 : bad s) : s ∈ badSlotsIn bad u n := by
  classical
  unfold badSlotsIn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩

/-- `windowBound` counts window 2 (slots 8 to 11), and the attack slot is a bad slot of
that window. -/
private lemma wn4_counted :
    min (9#u64 : U64).val (9#u64 : U64).val + 2 ≤ (2 + 2) * (4#u64 : U64).val + (1#u64 : U64).val ∧
      (toModelBlock wn4B9x).slot ∈
        badSlotsIn (badLockAt 4 (fun _ => 0) (fun s => s = 9) (fun _ _ => False)) (2 * 4) 4 := by
  classical
  refine ⟨by decide +kernel, ?_⟩
  rw [wn4_bad_slot]
  exact wn4_mem_bad (by decide) (by decide) (Or.inl (show (9 : Nat) = 9 from rfl))

/-- `rentBound` counts every window. The one that starts at slot 8 has the attack slot. -/
private lemma wn4_counted_life :
    (toModelBlock wn4B9x).slot ∈ badSlotsIn (fun s => s = 9) 8 4 := by
  classical
  rw [wn4_bad_slot]
  exact wn4_mem_bad (by decide) (by decide) (show (9 : Nat) = 9 from rfl)

/-! ## Lemma 2 -/

/-- Joint witness for `thm_symbolic_rust_deployed_lock_agreement_dy` at `n = 4`: two
different accepted chains, and a dishonest signature in a rented slot of a counted
window. The last conjunct is the conclusion, taken from the lemma itself. -/
theorem thm_symbolic_rust_deployed_lock_agreement_dy_witness_n4 :
    let n : U64 := 4#u64
    let q : U64 := 3#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun s => s = 9
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let G := wn4G
    let now : U64 := 9#u64
    let now' : U64 := 9#u64
    let L := 9
    let sG := wn4H 0#u64
    let cert := wn4H 0#u64
    let cert' := wn4H 0#u64
    let suffix := wn4Sfx
    let suffix' := wn4Sfx'
    let tl := wn4Tl
    let tl' := wn4Tl'
    let bs : List (molt_petit.Block × molt_petit.Hash) := []
    let bs' : List (molt_petit.Block × molt_petit.Hash) := []
    let ts := wn4H 0#u64
    let ts' := wn4H 0#u64
    let stO := genesisState 4 wn4G
    let stO' := genesisState 4 wn4G
    let gO : U64 := 0#u64
    let gO' : U64 := 0#u64
    let gidSeed := 0
    let gRand := 0
    let h256 := wn4H256
    let sigOfHash := wn4SigOfHash
    let events := wn4Events
    let h := 1
    let W := 2
    let Bad := toModelBlock wn4B9x
    let Good := toModelBlock wn4B9
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed wn4CryptoD () n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen ∧
    SymLockBudgetGen256 n.val rosterGen rented Stolen (min now.val now'.val) Δ.val ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn wn4CryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock wn4CryptoD n now Δ lead () cert suffix = ok true) ∧
    (validate_deployed_lock wn4CryptoD n now' Δ lead () cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (wn4CryptoD.cert_tip_sig () cert = ok ts) ∧
    (wn4CryptoD.cert_tip_sig () cert' = ok ts') ∧
    (wn4CryptoD.cert_state () cert = ok stO) ∧
    (wn4CryptoD.cert_state () cert' = ok stO') ∧
    (wn4CryptoD.cert_gen () cert = ok gO) ∧
    (wn4CryptoD.cert_gen () cert' = ok gO') ∧
    AttestsLock wn4CryptoD () n q G sG bs stO gO ts ∧
    AttestsLock wn4CryptoD () n q G sG bs' stO' gO' ts' ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustVerify256 wn4CryptoD.CryptoInst () n h256 sigOfHash ∧
    RustBlockId256 wn4CryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    SymLockSigsDecoded sigOfHash sG bs' suffix' ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs' suffix' ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix') ∧
    (h + 2 * n.val < (fullChain G bs tl).length) ∧
    (h + 2 * n.val < (fullChain G bs' tl').length) ∧
    (fullChain G bs tl ≠ fullChain G bs' tl') ∧
    (∃ ev ∈ events 9, ev.honest = false ∧
      EventSignsId256 h256 (symKeyOf n.val) ev Bad ∧
      Bad ∈ fullChain G bs' tl' ∧ Bad ∉ fullChain G bs tl ∧ rented Bad.slot) ∧
    (∃ ev ∈ events 9, ev.honest = true ∧
      EventSignsId256 h256 (symKeyOf n.val) ev Good ∧
      Good ∈ fullChain G bs tl ∧ Good.slot = Bad.slot) ∧
    (min now.val now'.val + 2 ≤ (W + 2) * n.val + Δ.val ∧
      Bad.slot ∈ badSlotsIn (badLockAt n.val rosterGen rented Stolen) (W * n.val) n.val) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs' tl') h) :=
  ⟨wn4_hn, wn4_quorum, wn4_custody, wn4_budget, wn4_genesis_ok, wn4_sigOn wn4_memG,
    wn4_val, wn4_val', wn4_str, wn4_str', rfl, rfl, rfl, rfl, rfl, rfl,
    wn4_attests, wn4_attests, wn4_G256, wn4_verify256, wn4_blockId256,
    wn4_decoded wn4_sig9, wn4_decoded wn4_sig9x, wn4_held, wn4_held', wn4_inj,
    wn4_deep, wn4_deep', wn4_chains_ne, wn4_attack, wn4_honest9, wn4_counted,
    symbolic_rust_deployed_lock_agreement_dy wn4_hn wn4_quorum wn4CryptoD () 0 0 9
      wn4H256 wn4SigOfHash wn4Events
      wn4_custody wn4_budget wn4_genesis_ok (wn4_sigOn wn4_memG) wn4_val wn4_val'
      wn4_str wn4_str' rfl rfl rfl rfl rfl rfl
      wn4_attests wn4_attests wn4_G256 wn4_verify256 wn4_blockId256
      (wn4_decoded wn4_sig9) (wn4_decoded wn4_sig9x) wn4_held wn4_held' wn4_inj
      wn4_deep wn4_deep'⟩

/-! ## Lemma 3 -/

/-- Joint witness for `thm_symbolic_rust_deployed_lock_lifetime_agreement_dy` at `n = 4`
on the same run, with `R = 1` rented slot per window and `T = 0`. The last conjunct is
the conclusion, taken from the lemma itself. -/
theorem thm_symbolic_rust_deployed_lock_lifetime_agreement_dy_witness_n4 :
    let n : U64 := 4#u64
    let q : U64 := 3#u64
    let Δ : U64 := 1#u64
    let lead : U64 := 0#u64
    let rosterGen : Nat → Nat := fun _ => 0
    let rented : ByzantineSlots := fun s => s = 9
    let Stolen : Nat → Nat → Prop := fun _ _ => False
    let G := wn4G
    let now : U64 := 9#u64
    let now' : U64 := 9#u64
    let R := 1
    let T := 0
    let L := 9
    let sG := wn4H 0#u64
    let cert := wn4H 0#u64
    let cert' := wn4H 0#u64
    let suffix := wn4Sfx
    let suffix' := wn4Sfx'
    let tl := wn4Tl
    let tl' := wn4Tl'
    let bs : List (molt_petit.Block × molt_petit.Hash) := []
    let bs' : List (molt_petit.Block × molt_petit.Hash) := []
    let ts := wn4H 0#u64
    let ts' := wn4H 0#u64
    let stO := genesisState 4 wn4G
    let stO' := genesisState 4 wn4G
    let gO : U64 := 0#u64
    let gO' : U64 := 0#u64
    let gidSeed := 0
    let gRand := 0
    let h256 := wn4H256
    let sigOfHash := wn4SigOfHash
    let events := wn4Events
    let h := 1
    let u := 8
    let Bad := toModelBlock wn4B9x
    let Good := toModelBlock wn4B9
    (1 ≤ n.val) ∧
    (molt_petit.quorum n = ok q) ∧
    SymLockCustody256
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed wn4CryptoD () n G B)
      h256 n.val rosterGen events (toModelBlock G) L rented Stolen ∧
    SymLockBudgetLife256 n.val rosterGen rented Stolen R T ∧
    (cert_genesis_ok_be UB () (toBlockG G) = ok true) ∧
    SigOn wn4CryptoD.CryptoInst () n G sG ∧
    (validate_deployed_lock wn4CryptoD n now Δ lead () cert suffix = ok true) ∧
    (validate_deployed_lock wn4CryptoD n now' Δ lead () cert' suffix' = ok true) ∧
    (strip_sigs suffix = ok tl) ∧
    (strip_sigs suffix' = ok tl') ∧
    (wn4CryptoD.cert_tip_sig () cert = ok ts) ∧
    (wn4CryptoD.cert_tip_sig () cert' = ok ts') ∧
    (wn4CryptoD.cert_state () cert = ok stO) ∧
    (wn4CryptoD.cert_state () cert' = ok stO') ∧
    (wn4CryptoD.cert_gen () cert = ok gO) ∧
    (wn4CryptoD.cert_gen () cert' = ok gO') ∧
    AttestsLock wn4CryptoD () n q G sG bs stO gO ts ∧
    AttestsLock wn4CryptoD () n q G sG bs' stO' gO' ts' ∧
    (G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))) ∧
    RustVerify256 wn4CryptoD.CryptoInst () n h256 sigOfHash ∧
    RustBlockId256 wn4CryptoD () h256 sigOfHash ∧
    SymLockSigsDecoded sigOfHash sG bs suffix ∧
    SymLockSigsDecoded sigOfHash sG bs' suffix' ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix ∧
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs' suffix' ∧
    Hash256InjOn h256 (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix') ∧
    (h + n.val < (fullChain G bs tl).length) ∧
    (h + n.val < (fullChain G bs' tl').length) ∧
    (fullChain G bs tl ≠ fullChain G bs' tl') ∧
    (∃ ev ∈ events 9, ev.honest = false ∧
      EventSignsId256 h256 (symKeyOf n.val) ev Bad ∧
      Bad ∈ fullChain G bs' tl' ∧ Bad ∉ fullChain G bs tl ∧ rented Bad.slot) ∧
    (∃ ev ∈ events 9, ev.honest = true ∧
      EventSignsId256 h256 (symKeyOf n.val) ev Good ∧
      Good ∈ fullChain G bs tl ∧ Good.slot = Bad.slot) ∧
    (Bad.slot ∈ badSlotsIn rented u n.val) ∧
    (blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs' tl') h) :=
  ⟨wn4_hn, wn4_quorum, wn4_custody, wn4_budget_life, wn4_genesis_ok, wn4_sigOn wn4_memG,
    wn4_val, wn4_val', wn4_str, wn4_str', rfl, rfl, rfl, rfl, rfl, rfl,
    wn4_attests, wn4_attests, wn4_G256, wn4_verify256, wn4_blockId256,
    wn4_decoded wn4_sig9, wn4_decoded wn4_sig9x, wn4_held, wn4_held', wn4_inj,
    wn4_deep_life, wn4_deep_life', wn4_chains_ne, wn4_attack, wn4_honest9, wn4_counted_life,
    symbolic_rust_deployed_lock_lifetime_agreement_dy wn4_hn wn4_quorum wn4CryptoD () 0 0 9
      wn4H256 wn4SigOfHash wn4Events
      wn4_custody wn4_budget_life wn4_genesis_ok (wn4_sigOn wn4_memG) wn4_val wn4_val'
      wn4_str wn4_str' rfl rfl rfl rfl rfl rfl
      wn4_attests wn4_attests wn4_G256 wn4_verify256 wn4_blockId256
      (wn4_decoded wn4_sig9) (wn4_decoded wn4_sig9x) wn4_held wn4_held' wn4_inj
      wn4_deep_life wn4_deep_life'⟩

end Rust
