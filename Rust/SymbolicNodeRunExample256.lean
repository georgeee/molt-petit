import Rust.SymbolicNodeRun256

/-!
# Theorem 4 with symbolic signatures and hashes: an extra example with `n = 1`

This is an extra. The main example for Theorem 4 is `symbolic_tick_finality_joint_example`, with
`n = 4` and a rental inside a counted window. Here the theft is outside the slots that the budget
counts. What this example adds is a used certificate with a non-empty history, and chains deeper
than `n`.

`n = q = Δ = 1`, `H = 3`, `K = 10` ticks per slot, `era = 4` in mode 2. The cryptography is a table:
four hash inputs (genesis, `B1`, `B2`, and a competing block `BF`), four signatures, two
certificates (the genesis certificate and one over the history `[B1]`).

* Node `false` is the producer. It seals `B1` at tick 10 and `B2` at tick 20. Node `true` only
  receives. Both hold the chain `[G, B1, B2]` at the end.
* In slot 2 both receive `B2` under the certificate over `[B1]`, so a certificate with a non-empty
  history is really used.
* Except in mode 3, slot 1's key is stolen and the thief signs `BF`, also for slot 1, at tick 40.

The existing instance `handleCryptoD` cannot be used here: with it one signature verifies on two
blocks with different ids, which contradicts `RustVerify256`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit
open MoltPetit.Model (SymTerm SymEvent SymEventValid Derivable publishedBefore publishedBy
  genesisPreimage blockPreimage symKeyOf msgDigest256 Hash256InjOn OccPreimages256
  Hash256PreimageKnowledge EventSignsBlock256 traceLog256)

section SymbolicNodeRunExample

/-! ## 1. The tables -/

private def snId0 : Hash := ⟨10#u64, 0#u64, 0#u64, 0#u64⟩
private def snId1 : Hash := ⟨11#u64, 0#u64, 0#u64, 0#u64⟩
private def snId2 : Hash := ⟨12#u64, 0#u64, 0#u64, 0#u64⟩
private def snIdF : Hash := ⟨13#u64, 0#u64, 0#u64, 0#u64⟩
private def snJunk : Hash := ⟨99#u64, 0#u64, 0#u64, 0#u64⟩
private def snSig0 : Hash := ⟨20#u64, 0#u64, 0#u64, 0#u64⟩
private def snSig1 : Hash := ⟨21#u64, 0#u64, 0#u64, 0#u64⟩
private def snSig2 : Hash := ⟨22#u64, 0#u64, 0#u64, 0#u64⟩
private def snSigF : Hash := ⟨23#u64, 0#u64, 0#u64, 0#u64⟩
private def snCh0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
private def snCh1 : Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
private def snCh2 : Hash := ⟨2#u64, 0#u64, 0#u64, 0#u64⟩
private def snChF : Hash := ⟨3#u64, 0#u64, 0#u64, 0#u64⟩
private def snCertG : Hash := ⟨30#u64, 0#u64, 0#u64, 0#u64⟩
private def snCert1 : Hash := ⟨31#u64, 0#u64, 0#u64, 0#u64⟩
/-- The key of producer 0 at version 0. -/
private def snK : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩

private lemma snN10 : hashToNat snId0 = 10 := rfl
private lemma snN11 : hashToNat snId1 = 11 := rfl
private lemma snN12 : hashToNat snId2 = 12 := rfl
private lemma snN13 : hashToNat snIdF = 13 := rfl
private lemma snN20 : hashToNat snSig0 = 20 := rfl
private lemma snN21 : hashToNat snSig1 = 21 := rfl
private lemma snN22 : hashToNat snSig2 = 22 := rfl
private lemma snN23 : hashToNat snSigF = 23 := rfl
private lemma snN30 : hashToNat snCertG = 30 := rfl
private lemma snN31 : hashToNat snCert1 = 31 := rfl

private def snG : Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := snId0, contents_hash := snCh0,
    key_index := 0#u64 }
private def snB1 : Block :=
  { slot := 1#u64, height := 1#u64, prev := some snId0, id := snId1, contents_hash := snCh1,
    key_index := 0#u64 }
private def snB2 : Block :=
  { slot := 2#u64, height := 2#u64, prev := some snId1, id := snId2, contents_hash := snCh2,
    key_index := 0#u64 }
/-- The thief's block. -/
private def snBF : Block :=
  { slot := 1#u64, height := 1#u64, prev := some snId0, id := snIdF, contents_hash := snChF,
    key_index := 0#u64 }

private def snMG : MoltPetit.Model.Block :=
  { slot := 0, height := 0, prev := none, id := 10, contentsHash := 0, keyIndex := 0 }
private def snMB1 : MoltPetit.Model.Block :=
  { slot := 1, height := 1, prev := some 10, id := 11, contentsHash := 1, keyIndex := 0 }
private def snMB2 : MoltPetit.Model.Block :=
  { slot := 2, height := 2, prev := some 11, id := 12, contentsHash := 2, keyIndex := 0 }
private def snMBF : MoltPetit.Model.Block :=
  { slot := 1, height := 1, prev := some 10, id := 13, contentsHash := 3, keyIndex := 0 }

private lemma snMG_eq : toModelBlock snG = snMG := rfl
private lemma snMB1_eq : toModelBlock snB1 = snMB1 := rfl
private lemma snMB2_eq : toModelBlock snB2 = snMB2 := rfl
private lemma snMBF_eq : toModelBlock snBF = snMBF := rfl

private def snPG : SymTerm := genesisPreimage 0 snMG
private def snT0 : SymTerm := .sig 0 0 (.hash snPG) 0
private def snP1 : SymTerm := blockPreimage snMB1 snT0
private def snT1 : SymTerm := .sig 0 0 (.hash snP1) 0
private def snP2 : SymTerm := blockPreimage snMB2 snT1
private def snT2 : SymTerm := .sig 0 0 (.hash snP2) 0
private def snPF : SymTerm := blockPreimage snMBF snT0
private def snTF : SymTerm := .sig 0 0 (.hash snPF) 0

/-- The hash: a table on slot and contents, everything else goes to one junk value. -/
private def snH256 : SymTerm → Hash
  | .pair (.nat 0) _ => snId0
  | .pair (.nat 1) (.pair (.nat s) (.pair _ (.pair _ (.pair _ (.pair (.nat c) _))))) =>
      if s = 1 ∧ c = 1 then snId1
      else if s = 2 ∧ c = 2 then snId2
      else if s = 1 ∧ c = 3 then snIdF
      else snJunk
  | _ => snJunk

private lemma snH_PG : snH256 snPG = snId0 := by
  first | rfl | simp [snH256, snPG, genesisPreimage]
private lemma snH_P1 : snH256 snP1 = snId1 := by
  first | rfl | simp [snH256, snP1, blockPreimage, snMB1]
private lemma snH_P2 : snH256 snP2 = snId2 := by
  first | rfl | simp [snH256, snP2, blockPreimage, snMB2]
private lemma snH_PF : snH256 snPF = snIdF := by
  first | rfl | simp [snH256, snPF, blockPreimage, snMBF]

/-- The signature table. -/
private def snDecN (k : Nat) : Option SymTerm :=
  if k = 20 then some snT0
  else if k = 21 then some snT1
  else if k = 22 then some snT2
  else if k = 23 then some snTF
  else none

/-- The signature decoder: the table at the number of the hash. -/
private def snDec (h : Hash) : Option SymTerm := snDecN (hashToNat h)

private lemma snDecN_20 : snDecN 20 = some snT0 := if_pos rfl
private lemma snDecN_21 : snDecN 21 = some snT1 :=
  (if_neg (by decide)).trans (if_pos rfl)
private lemma snDecN_22 : snDecN 22 = some snT2 :=
  (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
private lemma snDecN_23 : snDecN 23 = some snTF :=
  (if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)))

private lemma snDec_20 {h : Hash} (hh : hashToNat h = 20) : snDec h = some snT0 :=
  (congrArg snDecN hh).trans snDecN_20
private lemma snDec_21 {h : Hash} (hh : hashToNat h = 21) : snDec h = some snT1 :=
  (congrArg snDecN hh).trans snDecN_21
private lemma snDec_22 {h : Hash} (hh : hashToNat h = 22) : snDec h = some snT2 :=
  (congrArg snDecN hh).trans snDecN_22
private lemma snDec_23 {h : Hash} (hh : hashToNat h = 23) : snDec h = some snTF :=
  (congrArg snDecN hh).trans snDecN_23
private lemma snDec0 : snDec snSig0 = some snT0 := snDec_20 snN20
private lemma snDec1 : snDec snSig1 = some snT1 := snDec_21 snN21

/-- The Rust id function: the hash of the fields and the decoded parent signature. -/
private def snBid (slot height : U64) (prev psig : Option Hash) (ch : Hash) (ki : U64) : Hash :=
  (psig.bind snDec).elim snJunk fun t => snH256 (blockPreimage
    { slot := slot.val, height := height.val, prev := prev.map hashToNat, id := 0,
      contentsHash := hashToNat ch, keyIndex := ki.val } t)

private lemma snBid_dec {slot height : U64} {prev : Option Hash} {ps ch : Hash} {ki : U64}
    {t : SymTerm} (h : snDec ps = some t) :
    snBid slot height prev (some ps) ch ki = snH256 (blockPreimage
      { slot := slot.val, height := height.val, prev := prev.map hashToNat, id := 0,
        contentsHash := hashToNat ch, keyIndex := ki.val } t) := by
  unfold snBid
  rw [Option.bind_some, h, Option.elim_some]

private def snSign (b : Block) : Hash :=
  if hashToNat b.id = 11 then snSig1
  else if hashToNat b.id = 12 then snSig2
  else if hashToNat b.id = 13 then snSigF
  else snSig0

private def snChk (pk : Hash) (b : Block) (s : Hash) : Bool :=
  decide (pk.a.val = 0 ∧ pk.b.val = 0 ∧
    ((hashToNat b.id = 10 ∧ hashToNat s = 20) ∨ (hashToNat b.id = 11 ∧ hashToNat s = 21) ∨
     (hashToNat b.id = 12 ∧ hashToNat s = 22) ∨ (hashToNat b.id = 13 ∧ hashToNat s = 23)))

private def snState (c : Hash) : CertStateG U64 :=
  if hashToNat c = 31 then stepState snB1 .TNil else genesisState 1 snG

private def snCrypto : Crypto Unit where
  verify := fun _ pk b s => ok (snChk pk b s)
  key_for := fun _ i j => ok ⟨i, j, 0#u64, 0#u64⟩
  sign := fun _ _ b => ok (snSign b)
  cert_verify := fun _ c => ok (decide (hashToNat c = 30 ∨ hashToNat c = 31))
  cert_claim := fun _ c => ok
    { tip_slot := (snState c).tip_slot, tip_height := (snState c).tip_height,
      tip_id := tipHashOfState (snState c), tail := .Nil }

private def snI : CryptoD Unit where
  CryptoInst := snCrypto
  block_id := fun _ slot height prev psig ch ki => ok (snBid slot height prev psig ch ki)
  cert_tip_sig := fun _ c => ok (if hashToNat c = 31 then snSig1 else snSig0)
  cert_state := fun _ c => ok (snState c)
  cert_floors_state := fun _ _ => ok (initFloors 1 0#u64)
  cert_gen := fun _ _ => ok 0#u64

private lemma snSt0 : snI.cert_state () snCertG = ok (genesisState 1 snG) := by
  show ok (snState snCertG) = _
  rw [snState, if_neg (by rw [snN30]; decide)]
private lemma snSt1 : snI.cert_state () snCert1 = ok (stepState snB1 .TNil) := by
  show ok (snState snCert1) = _
  rw [snState, if_pos snN31]
private lemma snTs0 : snI.cert_tip_sig () snCertG = ok snSig0 := by
  show ok (if hashToNat snCertG = 31 then snSig1 else snSig0) = _
  rw [if_neg (by rw [snN30]; decide)]
private lemma snTs1 : snI.cert_tip_sig () snCert1 = ok snSig1 := by
  show ok (if hashToNat snCert1 = 31 then snSig1 else snSig0) = _
  rw [if_pos snN31]
private lemma snVer0 : snI.CryptoInst.cert_verify () snCertG = ok true :=
  congrArg ok (decide_eq_true (Or.inl snN30))
private lemma snVer1 : snI.CryptoInst.cert_verify () snCert1 = ok true :=
  congrArg ok (decide_eq_true (Or.inr snN31))

/-! ## 2. Machine integers -/

private lemma sn_add_lit {x y z : U64} (h : x.val + y.val = z.val) (hz : z.val < 2 ^ 64) :
    x + y = ok z := by
  obtain ⟨w, hw, hval⟩ := Rust.u64_add_ok (x := x) (y := y) (by omega)
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma sn_sub_lit {x y z : U64} (hy : y.val ≤ x.val) (h : x.val - y.val = z.val) :
    x - y = ok z := by
  obtain ⟨w, hw, hval⟩ := Rust.u64_sub_ok hy
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma sn_div_lit {x y z : U64} (hy : y.val ≠ 0) (h : x.val / y.val = z.val) :
    x / y = ok z := by
  obtain ⟨w, hw, hval⟩ := UScalar.div_spec x hy
  have hwz : w = z := UScalar.eq_of_val_eq (hval.trans h)
  subst hwz; exact hw

private lemma sn_rem_one (x : U64) : x % 1#u64 = ok 0#u64 := by
  obtain ⟨z, hz, hzv⟩ := u64_rem_tot (x := x) (y := 1#u64) (by decide)
  have h0 : z = 0#u64 := UScalar.eq_of_val_eq (hzv.trans (Nat.mod_one x.val))
  subst h0; exact hz

private lemma snProd (s : U64) : producer_for_slot 1#u64 s = ok 0#u64 := by
  first | exact sn_rem_one s | simpa [producer_for_slot] using sn_rem_one s

private lemma snMax {k : Nat} (h : k ≤ 10) : k ≤ U64.max := by
  rw [U64.max_eq]; omega

private lemma snU0 (s : Nat) :
    u64OfNat (MoltPetit.Model.producerForSlot (1#u64 : U64).val s) = 0#u64 := by
  have h : MoltPetit.Model.producerForSlot (1#u64 : U64).val s = 0 := Nat.mod_one s
  rw [h]; exact UScalar.eq_of_val_eq (by decide)
private lemma snU1 : u64OfNat 1 = 1#u64 := UScalar.eq_of_val_eq (by decide)
private lemma snU2 : u64OfNat 2 = 2#u64 := UScalar.eq_of_val_eq (by decide)

private lemma snQ : quorum 1#u64 = ok 1#u64 := by
  have h2 : 1#u64 + 1#u64 = ok 2#u64 := sn_add_lit (by decide) (by decide)
  have h4 : 2#u64 + 2#u64 = ok 4#u64 := sn_add_lit (by decide) (by decide)
  have h1 : 4#u64 / 3#u64 = ok 1#u64 := sn_div_lit (by decide) (by decide)
  simp only [quorum, h2, h4, h1, bind_tc_ok]

/-! ## 3. Signatures and ids -/

private lemma snChk0 : snChk snK snG snSig0 = true :=
  decide_eq_true ⟨rfl, rfl, Or.inl ⟨snN10, snN20⟩⟩
private lemma snChk1 : snChk snK snB1 snSig1 = true :=
  decide_eq_true ⟨rfl, rfl, Or.inr (Or.inl ⟨snN11, snN21⟩)⟩
private lemma snChk2 : snChk snK snB2 snSig2 = true :=
  decide_eq_true ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨snN12, snN22⟩))⟩

private lemma snOn0 : SigOn snI.CryptoInst () 1#u64 snG snSig0 :=
  ⟨0#u64, snK, snProd _, rfl, congrArg ok snChk0⟩
private lemma snOn1 : SigOn snI.CryptoInst () 1#u64 snB1 snSig1 :=
  ⟨0#u64, snK, snProd _, rfl, congrArg ok snChk1⟩
private lemma snOn2 : SigOn snI.CryptoInst () 1#u64 snB2 snSig2 :=
  ⟨0#u64, snK, snProd _, rfl, congrArg ok snChk2⟩

private lemma snBid1 :
    snI.block_id () 1#u64 1#u64 (some snId0) (some snSig0) snCh1 0#u64 = ok snId1 :=
  congrArg ok ((snBid_dec snDec0).trans snH_P1)
private lemma snBid2 :
    snI.block_id () 2#u64 2#u64 (some snId1) (some snSig1) snCh2 0#u64 = ok snId2 :=
  congrArg ok ((snBid_dec snDec1).trans snH_P2)

private lemma snBlockIdSpec : RustBlockId256 snI () snH256 snDec := by
  intro b ps bid pSig hD hb
  have h : snBid b.slot b.height b.prev (some ps) b.contents_hash b.key_index = bid :=
    Result.ok.inj hb
  rw [← h, snBid_dec hD]
  refine congrArg snH256 ?_
  simp only [blockPreimage, toModelBlock]

private lemma snVerifySpec : RustVerify256 snI.CryptoInst () 1#u64 snH256 snDec := by
  intro b s pSig _ hSig
  obtain ⟨i, key, _, hk, hv⟩ := hSig
  have hkey : (⟨i, b.key_index, 0#u64, 0#u64⟩ : Hash) = key := Result.ok.inj hk
  have hv1 : snChk key b s = true := Result.ok.inj hv
  subst hkey
  have hv2 := of_decide_eq_true hv1
  obtain ⟨_, hkb, hc⟩ := hv2
  have hki : b.key_index.val = 0 := hkb
  have hsk : symKeyOf (1#u64 : U64).val (toModelBlock b) = (0, 0) := by
    show (b.slot.val % 1, b.key_index.val) = (0, 0)
    rw [hki, Nat.mod_one]
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨.hash snPG, 0, ?_, ?_⟩
    · rw [h1]; exact congrArg (fun x => Option.some (hashToNat x)) snH_PG
    · rw [hsk]; exact snDec_20 h2
  · refine ⟨.hash snP1, 0, ?_, ?_⟩
    · rw [h1]; exact congrArg (fun x => Option.some (hashToNat x)) snH_P1
    · rw [hsk]; exact snDec_21 h2
  · refine ⟨.hash snP2, 0, ?_, ?_⟩
    · rw [h1]; exact congrArg (fun x => Option.some (hashToNat x)) snH_P2
    · rw [hsk]; exact snDec_22 h2
  · refine ⟨.hash snPF, 0, ?_, ?_⟩
    · rw [h1]; exact congrArg (fun x => Option.some (hashToNat x)) snH_PF
    · rw [hsk]; exact snDec_23 h2

/-! ## 4. The certificates -/

private lemma snGenOk : cert_genesis_ok_be UB () (toBlockG snG) = ok true := by
  first
  | rfl
  | (simp only [snG, toBlockG, cert_genesis_ok_be, genesis_ok_be,
      U64Backend.Insts.Molt_petitBackendU64Bool.zero,
      U64Backend.Insts.Molt_petitBackendU64Bool.eq,
      U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
      U64Backend.Insts.Molt_petitBackendU64Bool.not,
      U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok,
      decide_eq_true_eq, Option.isSome_none, Bool.not_false, ↓reduceIte]
     rfl)

private def snHist (c : Hash) : List (Block × Hash) :=
  if hashToNat c = 31 then [(snB1, snSig1)] else []

private lemma snHist0 : snHist snCertG = [] := by
  rw [snHist, if_neg (by rw [snN30]; decide)]
private lemma snHist1 : snHist snCert1 = [(snB1, snSig1)] := by
  rw [snHist, if_pos snN31]

private lemma snAtt0 (mode : SelectMode) :
    AttestsMode snI () 1#u64 1#u64 mode snG snSig0 snCertG [] := by
  refine ⟨genesisState 1 snG, snSig0, snSt0, snTs0, ?_⟩
  cases mode with
  | Plain => exact ⟨rfl, rfl⟩
  | KeyMono => exact ⟨initFloors 1 0#u64, rfl, rfl, rfl, rfl⟩
  | Sched era => exact ⟨rfl, rfl⟩
  | Lock => exact ⟨0#u64, rfl, rfl, rfl, rfl⟩

private lemma snCore1 :
    cert_step_core_be UBK () 1#u64 1#u64 (genesisState 1 snG) (toBlockG snB1) = ok true := by
  refine cert_step_core_be_complete (by decide) (by decide) snQ (tailRepr_genesisState 1 snG)
    (by decide) (by decide) (by decide) (by decide)
    (entrySlots_initTail_bound (n := 1) (slot := snG.slot) (by decide)) rfl
    Nat.zero_lt_one rfl ?_
  intro u hlo hhi
  change 0 + 2 ≤ u + 1 at hlo
  change u + 1 ≤ 1 + 1 at hhi
  have hu : u = 1 := by omega
  subst hu
  first
  | decide
  | simp [MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow, modelClaimOf, toModelBlock,
      snG, snB1]

private lemma snTail1 :
    cert_next_tail_be UB () (genesisState 1 snG).tail snB1.slot = ok .TNil := by
  first | rfl | simp [cert_next_tail_be, genesisState, initTail]

private lemma snFloors1 :
    cert_next_floors_be UBK () 1#u64 (initFloors 1 0#u64) (toBlockG snB1) snB1.key_index =
      ok (initFloors 1 0#u64) := by
  have hrem : UBK.rem () 1#u64 1#u64 = ok 0#u64 := sn_rem_one 1#u64
  have hz : U64Backend.Insts.Molt_petitBackendU64Bool.zero () = ok 0#u64 := rfl
  have ho : U64Backend.Insts.Molt_petitBackendU64Bool.one () = ok 1#u64 := rfl
  have hadd : U64Backend.Insts.Molt_petitBackendU64Bool.add () 0#u64 1#u64 = ok 1#u64 :=
    sn_add_lit (x := 0#u64) (y := 1#u64) (by decide) (by decide)
  have heq : U64Backend.Insts.Molt_petitBackendU64Bool.eq () 0#u64 0#u64 = ok true := by
    show ok (decide ((0#u64 : U64) = 0#u64)) = ok true
    rw [decide_eq_true rfl]
  have hlt : U64Backend.Insts.Molt_petitBackendU64Bool.lt () 0#u64 0#u64 = ok false := by
    show ok (decide ((0#u64 : U64) < 0#u64)) = ok false
    rw [decide_eq_false (by decide)]
  have hsel : UBK.select () false 0#u64 0#u64 = ok 0#u64 := rfl
  have hnil : floors_bump_be UBK () .FNil 1#u64 0#u64 0#u64 = ok .FNil := by
    rw [floors_bump_be]
  have hbump : floors_bump_be UBK () (.FCons 0#u64 .FNil) 0#u64 0#u64 0#u64 =
      ok (.FCons 0#u64 .FNil) := by
    rw [floors_bump_be]
    show (do
      let me ← U64Backend.Insts.Molt_petitBackendU64Bool.eq () 0#u64 0#u64
      let raise ← U64Backend.Insts.Molt_petitBackendU64Bool.lt () 0#u64 0#u64
      let up ← U64Backend.Insts.Molt_petitBackendU64Bool.and () me raise
      let nf ← UBK.select () up 0#u64 0#u64
      let t ← U64Backend.Insts.Molt_petitBackendU64Bool.one ()
      let i1 ← U64Backend.Insts.Molt_petitBackendU64Bool.add () 0#u64 t
      let fg ← floors_bump_be UBK () .FNil i1 0#u64 0#u64
      ok (FloorsG.FCons nf fg)) = ok (.FCons 0#u64 .FNil)
    rw [heq, bind_tc_ok, hlt, bind_tc_ok, u64_backend_and, bind_tc_ok, Bool.and_false, hsel,
      bind_tc_ok, ho, bind_tc_ok, hadd, bind_tc_ok, hnil, bind_tc_ok]
  show (do
    let p ← UBK.rem () 1#u64 1#u64
    let t ← U64Backend.Insts.Molt_petitBackendU64Bool.zero ()
    floors_bump_be UBK () (.FCons 0#u64 .FNil) t p 0#u64) = ok (.FCons 0#u64 .FNil)
  rw [hrem, bind_tc_ok, hz, bind_tc_ok, hbump]

private lemma snSigHist1 :
    SigHist snI () 1#u64 snSig0 [(snB1, snSig1)] snSig1 :=
  ⟨snOn1, snBid1, rfl⟩

private lemma snAtt1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    AttestsMode snI () 1#u64 1#u64 mode snG snSig0 snCert1 [(snB1, snSig1)] := by
  refine ⟨stepState snB1 .TNil, snSig1, snSt1, snTs1, ?_⟩
  cases mode with
  | Plain => exact ⟨snSigHist1, snCore1, .TNil, snTail1, rfl⟩
  | KeyMono =>
    exact ⟨initFloors 1 0#u64, rfl, snSigHist1,
      cert_step_k_be_complete (by decide) (by decide) (by decide) rfl snCore1 (by decide),
      .TNil, initFloors 1 0#u64, snTail1, snFloors1, rfl, rfl⟩
  | Sched era =>
    have he : era = 4#u64 := hEra era rfl
    subst he
    exact ⟨snSigHist1, cert_step_sched_be_complete (by decide) snCore1 (by decide),
      .TNil, snTail1, rfl⟩
  | Lock =>
    exact ⟨0#u64, rfl, snSigHist1,
      cert_step_lock_be_complete (by decide) snCore1 (by decide) (fun _ => rfl),
      .TNil, snTail1, rfl, rfl⟩

/-! ## 5. The pairs and their chains -/

private def snSfx1 : SignedChain := .SCons snB1 snSig1 .SNil
private def snSfx2 : SignedChain := .SCons snB2 snSig2 .SNil

private lemma snStrip0 : strip_sigs .SNil = ok .Nil := by rw [strip_sigs]
private lemma snStrip (b : Block) (s : Hash) :
    strip_sigs (.SCons b s .SNil) = ok (.Cons b .Nil) := by
  rw [strip_sigs, snStrip0]; rfl

private lemma snSigsOk {b : Block} {s : Hash} (hs : SigOn snI.CryptoInst () 1#u64 b s) :
    sigs_ok snI.CryptoInst 1#u64 () (.SCons b s .SNil) = ok true := by
  have h0 : sigs_ok snI.CryptoInst 1#u64 () .SNil = ok true := by rw [sigs_ok]
  obtain ⟨i, key, hi, hkf, hv⟩ := hs
  rw [sigs_ok]
  simp only [hi, hkf, hv, ↓reduceIte, bind_tc_ok, h0]

private lemma snIdsOk {ps : Hash} {b : Block} {s : Hash}
    (hid : snI.block_id () b.slot b.height b.prev (some ps) b.contents_hash b.key_index =
      ok b.id) :
    ids_ok snI () (some ps) (.SCons b s .SNil) = ok true := by
  have h0 : ids_ok snI () (some s) .SNil = ok true := by rw [ids_ok]
  have heq : hash_eq b.id b.id = ok true := hash_eq_self b.id
  rw [ids_ok]
  simp only [hid, heq, ↓reduceIte, bind_tc_ok, h0]

private def snOut : SelectMode → Option (FloorsG U64)
  | .KeyMono => some (initFloors 1 0#u64)
  | _ => none
private def snGen : SelectMode → Option U64
  | .Lock => some 0#u64
  | _ => none

/-- A pair is well formed if its certificate attests `bs` and its suffix passes the checks. -/
private lemma snWF {mode : SelectMode} {cert : Hash} {bs : List (Block × Hash)}
    {st : CertStateG U64} {ts : Hash} {sfx : SignedChain}
    (hVer : snI.CryptoInst.cert_verify () cert = ok true)
    (hst : snI.cert_state () cert = ok st) (hts : snI.cert_tip_sig () cert = ok ts)
    (hAtt : AttestsMode snI () 1#u64 1#u64 mode snG snSig0 cert bs)
    (hSfx : SuffixNonClockOk snI () 1#u64 mode snG bs st ts (snOut mode) (snGen mode) sfx) :
    WellFormedWith snI () 1#u64 1#u64 mode snG snSig0 bs (.CC cert sfx) := by
  obtain ⟨st', ts', h1, h2, hm⟩ := hAtt
  have e1 : st' = st := Result.ok.inj (h1.symm.trans hst)
  have e2 : ts' = ts := Result.ok.inj (h2.symm.trans hts)
  rw [e1, e2] at hm
  cases mode with
  | Plain => exact ⟨cert, sfx, st, ts, none, none, rfl, hVer, hst, hts, ⟨rfl, rfl, hm⟩, hSfx⟩
  | KeyMono =>
    obtain ⟨out, ho, hk⟩ := hm
    have hout : initFloors 1 0#u64 = out := Result.ok.inj ho
    rw [← hout] at hk
    exact ⟨cert, sfx, st, ts, some (initFloors 1 0#u64), none, rfl, hVer, hst, hts,
      ⟨initFloors 1 0#u64, rfl, rfl, rfl, hk⟩, hSfx⟩
  | Sched era =>
    exact ⟨cert, sfx, st, ts, none, none, rfl, hVer, hst, hts, ⟨rfl, rfl, hm⟩, hSfx⟩
  | Lock =>
    obtain ⟨g, hg, hl⟩ := hm
    have hg0 : (0#u64 : U64) = g := Result.ok.inj hg
    rw [← hg0] at hl
    exact ⟨cert, sfx, st, ts, none, some 0#u64, rfl, hVer, hst, hts,
      ⟨0#u64, rfl, rfl, rfl, hl⟩, hSfx⟩

private lemma snWF0 (mode : SelectMode) :
    WellFormedWith snI () 1#u64 1#u64 mode snG snSig0 [] (.CC snCertG .SNil) := by
  refine snWF snVer0 snSt0 snTs0 (snAtt0 mode)
    ⟨.Nil, snStrip0, by rw [sigs_ok], by rw [ids_ok], Or.inl rfl, ?_⟩
  cases mode with
  | Plain => trivial
  | KeyMono => exact ⟨initFloors 1 0#u64, rfl, rfl⟩
  | Sched era => exact ⟨Or.inl rfl, rfl⟩
  | Lock => exact ⟨0#u64, rfl, rfl⟩

private lemma snWF1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    WellFormedWith snI () 1#u64 1#u64 mode snG snSig0 [] (.CC snCertG snSfx1) := by
  refine snWF snVer0 snSt0 snTs0 (snAtt0 mode)
    ⟨.Cons snB1 .Nil, snStrip _ _, snSigsOk snOn1, snIdsOk snBid1,
      Or.inr ⟨snB1, .Nil, snMB1, rfl, rfl, rfl, Nat.zero_lt_one, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only
    intro u hlo hhi
    change (0 : Int) + 2 - 1 ≤ (u : Int) at hlo
    change u + 1 ≤ 1 + 1 at hhi
    have hu : u = 1 := by omega
    subst hu
    first
    | decide
    | simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        modelClaimOf, toModelBlock, toModelChain, snG, snB1]
  · cases mode with
    | Plain => trivial
    | KeyMono => exact ⟨initFloors 1 0#u64, rfl, by first | rfl | decide⟩
    | Sched era =>
      have he : era = 4#u64 := hEra era rfl
      subst he
      exact ⟨Or.inr (by decide), by first | rfl | decide⟩
    | Lock => exact ⟨0#u64, rfl, by first | rfl | decide⟩

private lemma snWF2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    WellFormedWith snI () 1#u64 1#u64 mode snG snSig0 [(snB1, snSig1)] (.CC snCert1 snSfx2) := by
  refine snWF snVer1 snSt1 snTs1 (snAtt1 mode hEra)
    ⟨.Cons snB2 .Nil, snStrip _ _, snSigsOk snOn2, snIdsOk snBid2,
      Or.inr ⟨snB2, .Nil, snMB2, rfl, rfl, rfl, Nat.one_lt_two, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only
    intro u hlo hhi
    change (1 : Int) + 2 - 1 ≤ (u : Int) at hlo
    change u + 1 ≤ 2 + 1 at hhi
    have hu : u = 2 := by omega
    subst hu
    first
    | decide
    | simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        modelClaimOf, toModelBlock, toModelChain, snG, snB1, snB2]
  · cases mode with
    | Plain => trivial
    | KeyMono => exact ⟨initFloors 1 0#u64, rfl, by first | rfl | decide⟩
    | Sched era =>
      have he : era = 4#u64 := hEra era rfl
      subst he
      exact ⟨Or.inr (by decide), by first | rfl | decide⟩
    | Lock => exact ⟨0#u64, rfl, by first | rfl | decide⟩

private def snC0 : MoltPetit.Model.Chain := [snMG]
private def snC1 : MoltPetit.Model.Chain := [snMG, snMB1]
private def snC2 : MoltPetit.Model.Chain := [snMG, snMB1, snMB2]

private lemma snSF0 (mode : SelectMode) :
    StandsFor snI () 1#u64 1#u64 mode snG snSig0 (.CC snCertG .SNil) snC0 :=
  ⟨snCertG, .SNil, [], .Nil, rfl, snStrip0, snWF0 mode, rfl⟩
private lemma snSF1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    StandsFor snI () 1#u64 1#u64 mode snG snSig0 (.CC snCertG snSfx1) snC1 :=
  ⟨snCertG, snSfx1, [], .Cons snB1 .Nil, rfl, snStrip _ _, snWF1 mode hEra, rfl⟩
private lemma snSF2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    StandsFor snI () 1#u64 1#u64 mode snG snSig0 (.CC snCert1 snSfx2) snC2 :=
  ⟨snCert1, snSfx2, [(snB1, snSig1)], .Cons snB2 .Nil, rfl, snStrip _ _, snWF2 mode hEra, rfl⟩

/-- The pair a node holds after slot `s`. -/
private def snPair (s : Nat) : CertifiedChain :=
  if s = 0 then .CC snCertG .SNil
  else if s = 1 then .CC snCertG snSfx1
  else .CC snCert1 snSfx2

private lemma snPair_WF (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    (s : Nat) : WellFormed snI () 1#u64 1#u64 mode snG snSig0 (snPair s) := by
  unfold snPair
  split_ifs
  · exact ⟨[], snWF0 mode⟩
  · exact ⟨[], snWF1 mode hEra⟩
  · exact ⟨[(snB1, snSig1)], snWF2 mode hEra⟩

private lemma snPair_update (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    (s : Nat) : CertUpdate snI () 1#u64 1#u64 mode snG snSig0 (snPair s) (snPair s) :=
  ⟨snPair_WF mode hEra s, fun _ h => h⟩

/-! ## 6. Received pairs and selection -/

private def snWb1 : WireBlock :=
  { slot := 1#u64, height := 1#u64, contents_hash := snCh1, key_index := 0#u64 }
private def snWb2 : WireBlock :=
  { slot := 2#u64, height := 2#u64, contents_hash := snCh2, key_index := 0#u64 }
private def snW1 : WireSignedChain := .WCons snWb1 snSig1 .WNil
private def snW2 : WireSignedChain := .WCons snWb2 snSig2 .WNil

private def snRecvPre (_ : Bool) (_ : Nat) : WireCertifiedChainList := .WCCNil
private def snRecvPost (_ : Bool) (s : Nat) : WireCertifiedChainList :=
  if s = 1 then .WCCCons (.WCC snCertG snW1) .WCCNil
  else if s = 2 then .WCCCons (.WCC snCert1 snW2) .WCCNil
  else .WCCNil

private lemma snPre_mem {p : Bool} {s : Nat} {cand : WireCertifiedChain}
    (h : cand ∈ wireCertListToList (snRecvPre p s)) : False := by
  simp [snRecvPre, wireCertListToList] at h

private lemma snPost_mem {p : Bool} {s : Nat} {cert : Hash} {wsfx : WireSignedChain}
    (h : .WCC cert wsfx ∈ wireCertListToList (snRecvPost p s)) :
    (s = 1 ∧ cert = snCertG ∧ wsfx = snW1) ∨ (s = 2 ∧ cert = snCert1 ∧ wsfx = snW2) := by
  by_cases h1 : s = 1
  · subst h1
    have h' : WireCertifiedChain.WCC cert wsfx = .WCC snCertG snW1 := List.mem_singleton.mp h
    injection h' with hc hw
    exact Or.inl ⟨rfl, hc, hw⟩
  · by_cases h2 : s = 2
    · subst h2
      have h' : WireCertifiedChain.WCC cert wsfx = .WCC snCert1 snW2 := List.mem_singleton.mp h
      injection h' with hc hw
      exact Or.inr ⟨rfl, hc, hw⟩
    · exfalso
      simp [snRecvPost, h1, h2, wireCertListToList] at h

private lemma snBuildOne {pid psig sig id : Hash} {wb : WireBlock}
    (h : snI.block_id () wb.slot wb.height (some pid) (some psig) wb.contents_hash wb.key_index =
      ok id) :
    build_signed_chain_from snI () pid psig (.WCons wb sig .WNil) =
      ok (.SCons ⟨wb.slot, wb.height, some pid, id, wb.contents_hash, wb.key_index⟩ sig .SNil) := by
  have h0 : build_signed_chain_from snI () id sig .WNil = ok .SNil := by
    rw [build_signed_chain_from]
  rw [build_signed_chain_from]
  simp only [h, h0, bind_tc_ok]

private lemma snBuild1 : build_deployed_suffix snI () snCertG snW1 = ok snSfx1 := by
  unfold build_deployed_suffix
  rw [snSt0, bind_tc_ok, snTs0, bind_tc_ok]
  exact snBuildOne (pid := snId0) (psig := snSig0) (sig := snSig1) (id := snId1) (wb := snWb1)
    snBid1

private lemma snBuild2 : build_deployed_suffix snI () snCert1 snW2 = ok snSfx2 := by
  unfold build_deployed_suffix
  rw [snSt1, bind_tc_ok, snTs1, bind_tc_ok]
  exact snBuildOne (pid := snId1) (psig := snSig1) (sig := snSig2) (id := snId2) (wb := snWb2)
    snBid2

private lemma snIn1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    InRecvList snI () 1#u64 1#u64 mode (fun _ => 0) snG snSig0 (.WCC snCertG snW1) := by
  refine ⟨⟨snCertG, snW1, snSfx1, rfl, by simp [snW1], snBuild1, ⟨[], snWF1 mode hEra⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    show ∀ wb ∈ wireBlocks snW1, wb.key_index.val = 0
    intro wb hwb
    have hw : wb = snWb1 := List.mem_singleton.mp hwb
    subst hw; rfl
  | _ => trivial

private lemma snIn2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    InRecvList snI () 1#u64 1#u64 mode (fun _ => 0) snG snSig0 (.WCC snCert1 snW2) := by
  refine ⟨⟨snCert1, snW2, snSfx2, rfl, by simp [snW2], snBuild2,
    ⟨[(snB1, snSig1)], snWF2 mode hEra⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    show ∀ wb ∈ wireBlocks snW2, wb.key_index.val = 0
    intro wb hwb
    have hw : wb = snWb2 := List.mem_singleton.mp hwb
    subst hw; rfl
  | _ => trivial

private lemma snWireTotal : ∀ (pid psig : Hash) (wsfx : WireSignedChain),
    WireSuffixCryptoTotal snI () 1#u64 pid psig wsfx
  | _, _, .WNil => trivial
  | pid, psig, .WCons wb sig tl =>
    ⟨snBid wb.slot wb.height (some pid) (some psig) wb.contents_hash wb.key_index, rfl,
      fun i _ => ⟨⟨i, wb.key_index, 0#u64, 0#u64⟩, rfl, _, rfl⟩, snWireTotal _ sig tl⟩

private lemma snTotal (mode : SelectMode) (cand : WireCertifiedChain) :
    CryptoTotalOn snI () 1#u64 mode cand := by
  intro cert wsfx _
  exact ⟨snState cert, _, _, rfl, rfl, rfl, fun _ => ⟨0#u64, rfl⟩, snWireTotal _ _ wsfx⟩

private def snRoster : RosterList :=
  .RCons 0#u64 (.RCons 0#u64 (.RCons 0#u64 (.RCons 0#u64 .RNil)))

private lemma snLookZero (v : U64) (tl : RosterList) :
    roster_lookup (.RCons v tl) 0#u64 = ok (some v) := by
  rw [roster_lookup]
  simp only [↓reduceIte]

private lemma snLookSucc (v : U64) (tl : RosterList) {i j : U64} (hi : ¬ i = 0#u64)
    (h : i - 1#u64 = ok j) : roster_lookup (.RCons v tl) i = roster_lookup tl j := by
  rw [roster_lookup]
  simp only [if_neg hi, h, bind_tc_ok]

private lemma snLook (j : U64) (hj : j.val ≤ 3) : roster_lookup snRoster j = ok (some 0#u64) := by
  have h32 : 3#u64 - 1#u64 = ok 2#u64 := sn_sub_lit (by decide) (by decide)
  have h21 : 2#u64 - 1#u64 = ok 1#u64 := sn_sub_lit (by decide) (by decide)
  have h10 : 1#u64 - 1#u64 = ok 0#u64 := sn_sub_lit (by decide) (by decide)
  have hc : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  unfold snRoster
  rcases hc with h | h | h | h
  · have e : j = 0#u64 := UScalar.eq_of_val_eq h
    subst e; exact snLookZero _ _
  · have e : j = 1#u64 := UScalar.eq_of_val_eq h
    subst e; rw [snLookSucc _ _ (by decide) h10]; exact snLookZero _ _
  · have e : j = 2#u64 := UScalar.eq_of_val_eq h
    subst e
    rw [snLookSucc _ _ (by decide) h21, snLookSucc _ _ (by decide) h10]; exact snLookZero _ _
  · have e : j = 3#u64 := UScalar.eq_of_val_eq h
    subst e
    rw [snLookSucc _ _ (by decide) h32, snLookSucc _ _ (by decide) h21,
      snLookSucc _ _ (by decide) h10]
    exact snLookZero _ _

private lemma snOnRoster {now : U64} {wb : WireBlock} {sig : Hash} (h1 : ¬ wb.slot > now)
    (hs : wb.slot.val ≤ 3) (hk : wb.key_index = 0#u64) :
    suffix_on_roster 1#u64 now snRoster (.WCons wb sig .WNil) = ok true := by
  have hn : ¬ (1#u64 : U64) = 0#u64 := by decide
  have hdiv : wb.slot / 1#u64 = ok wb.slot := sn_div_lit (by decide) (Nat.div_one _)
  have h0 : suffix_on_roster 1#u64 now snRoster .WNil = ok true := by
    rw [suffix_on_roster, if_neg hn]
  rw [suffix_on_roster, if_neg hn]
  first
  | (simp only [if_neg h1, hdiv, snLook _ hs, hk, h0, bind_tc_ok, decide_true, ↓reduceIte]; done)
  | (simp [h1, hdiv, snLook _ hs, hk, h0]; done)

private lemma snEraPos {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    ∀ era, mode = .Sched era → 0 < era.val := by
  intro era h
  rw [hEra era h]; decide

private lemma snFilt (mode : SelectMode) {B : MoltPetit.Model.Block} (h : B.keyIndex = 0) :
    (toModelMode (1#u64 : U64).val (fun _ => 0) mode).blockFilter B := by
  cases mode with
  | Lock => exact h
  | _ => trivial

private lemma snSelNil (now : U64) (mode : SelectMode) (cur : CertifiedChain) :
    select_node_wire_list snI 1#u64 1#u64 now mode snRoster () cur .WCCNil = ok cur := by
  rw [select_node_wire_list]

/-- A node takes a received pair with a longer chain of the current slot. -/
private lemma snSelect {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    {now : U64} {cur : CertifiedChain} {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {cCur c : MoltPetit.Model.Chain} (hNow : now.val ≤ 3)
    (hCur : StandsFor snI () 1#u64 1#u64 mode snG snSig0 cur cCur)
    (hIn : InRecvList snI () 1#u64 1#u64 mode (fun _ => 0) snG snSig0 (.WCC cert wsfx))
    (hBuild : build_deployed_suffix snI () cert wsfx = ok sc)
    (hSF : StandsFor snI () 1#u64 1#u64 mode snG snSig0 (.CC cert sc) c)
    (hRos : suffix_on_roster 1#u64 now snRoster wsfx = ok true)
    (hKi : ∀ B ∈ c, B.keyIndex = 0)
    (h1 : MoltPetit.Model.tipSlotD c ≤ now.val) (h2 : now.val ≤ MoltPetit.Model.tipSlotD c + 1)
    (hLen : cCur.length < c.length) :
    select_node_wire_list snI 1#u64 1#u64 now mode snRoster () cur
      (.WCCCons (.WCC cert wsfx) .WCCNil) = ok (.CC cert sc) := by
  obtain ⟨_, _, hv, hhd, _, hchk, _⟩ :=
    standsFor_chain_props (by decide) snQ (fun _ => 0) (snEraPos hEra) snGenOk snOn0 hSF
  have hOne : (1#u64 : U64).val = 1 := rfl
  have hd : select_deployed_wire snI 1#u64 1#u64 now mode () cur (.WCC cert wsfx) =
      ok (.CC cert sc) :=
    select_deployed_wire_accepts_of_selCond (Adm := fun _ => True) (by decide)
      (snMax (by decide)) snQ (snMax (by omega)) (snEraPos hEra) snGenOk snOn0 hCur hIn rfl
      hBuild hSF
      ⟨hv, hchk, hhd, fun B hB => Or.inr ⟨trivial, snFilt mode (hKi B hB)⟩, h1, h2,
        fun h => absurd h (by decide), Or.inl hLen⟩
  have hw : select_node_wire snI 1#u64 1#u64 now mode snRoster () cur (.WCC cert wsfx) =
      ok (.CC cert sc) := by
    have hEq := select_node_wire_eq snI 1#u64 1#u64 now mode snRoster () cur (.WCC cert wsfx)
    by_cases hL : mode = .Lock
    · exact (((hEq.2 hL).2 cert wsfx rfl).1 hRos).trans hd
    · exact (hEq.1 hL).trans hd
  rw [select_node_wire_list, hw, bind_tc_ok]
  exact snSelNil now mode _

private lemma snSel1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    select_node_wire_list snI 1#u64 1#u64 1#u64 mode snRoster () (.CC snCertG .SNil)
      (.WCCCons (.WCC snCertG snW1) .WCCNil) = ok (.CC snCertG snSfx1) :=
  snSelect hEra (by decide) (snSF0 mode) (snIn1 mode hEra) snBuild1 (snSF1 mode hEra)
    (snOnRoster (by decide) (by decide) rfl) (by decide) (by decide) (by decide) (by decide)

private lemma snSel2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    select_node_wire_list snI 1#u64 1#u64 2#u64 mode snRoster () (.CC snCertG snSfx1)
      (.WCCCons (.WCC snCert1 snW2) .WCCNil) = ok (.CC snCert1 snSfx2) :=
  snSelect hEra (by decide) (snSF1 mode hEra) (snIn2 mode hEra) snBuild2 (snSF2 mode hEra)
    (snOnRoster (by decide) (by decide) rfl) (by decide) (by decide) (by decide) (by decide)

/-! ## 7. Proposing and sealing -/

private lemma snBlock_ext {b b' : Block} (h1 : b.slot = b'.slot) (h2 : b.height = b'.height)
    (h3 : b.prev = b'.prev) (h4 : b.id = b'.id) (h5 : b.contents_hash = b'.contents_hash)
    (h6 : b.key_index = b'.key_index) : b = b' := by
  rcases b with ⟨s, h, p, i, c, k⟩
  rcases b' with ⟨s', h', p', i', c', k'⟩
  simp only [molt_petit.Block.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma snProduce {c : MoltPetit.Model.Chain} {tip : MoltPetit.Model.Block}
    {slot newId ch : Nat} (hLast : c.getLast? = some tip)
    (hVal : MoltPetit.Model.validChain 1
      (c ++ [MoltPetit.Model.nextBlock slot newId ch 0 tip]) = true) :
    MoltPetit.Model.produceBlock? 1 0 slot newId ch 0 c =
      some (MoltPetit.Model.nextBlock slot newId ch 0 tip) := by
  unfold MoltPetit.Model.produceBlock?
  rw [if_pos (show MoltPetit.Model.producerForSlot 1 slot = 0 from Nat.mod_one slot), hLast]
  simp only [hVal, ↓reduceIte]

/-- `propose_block_deployed` returns block `B` when `B` extends the tip of the pair. -/
private lemma snPropose {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    {cert : Hash} {sfx : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor snI () 1#u64 1#u64 mode snG snSig0 (.CC cert sfx) c)
    (B : Block) {st : CertStateG U64} {ts tipSig tipId : Hash} {tipH : U64}
    {tip : MoltPetit.Model.Block}
    (hst : snI.cert_state () cert = ok st) (hts : snI.cert_tip_sig () cert = ok ts)
    (t1 : signed_tip_sig_from ts sfx = ok tipSig)
    (t2 : signed_tip_height_from st.tip_height sfx = ok tipH)
    (t3 : signed_tip_id_from (tipHashOfState st) sfx = ok tipId)
    (hH : B.height.val = tipH.val + 1) (hLast : c.getLast? = some tip)
    (hTH : tip.height + 1 = B.height.val) (hPrev : B.prev = some tipId)
    (hTid : tip.id = hashToNat tipId) (hK : B.key_index = 0#u64)
    (hBid : snI.block_id () B.slot B.height (some tipId) (some tipSig) B.contents_hash 0#u64 =
      ok B.id)
    (hVal : ∀ newId, MoltPetit.Model.validChain 1
      (c ++ [MoltPetit.Model.nextBlock B.slot.val newId (hashToNat B.contents_hash) 0 tip]) = true)
    (hChoose : (toModelMode (1#u64 : U64).val (fun _ => 0) mode).chooseKi (fun _ => 0)
      B.slot.val c = 0)
    (hKi : ∀ X ∈ c, X.keyIndex = 0) (hSlot : B.slot.val ≤ 3) :
    propose_block_deployed snI 1#u64 0#u64 B.slot mode 0#u64 B.contents_hash () cert sfx =
      ok (some B) := by
  have hOne : (1#u64 : U64).val = 1 := rfl
  obtain ⟨_, _, hv, _, _, hchk, _⟩ :=
    standsFor_chain_props (by decide) snQ (fun _ => 0) (snEraPos hEra) snGenOk snOn0 hSF
  obtain ⟨optB, hP, hiff, hall⟩ :=
    propose_block_deployed_equiv (me := 0#u64) (own_ki := 0#u64) (at_slot := B.slot)
      (contents_hash := B.contents_hash) (rosterGen := fun _ => 0) (kiOwn := fun _ => 0)
      (by decide) (snMax (by decide)) snQ (snMax (by omega)) (snEraPos hEra)
      (fun _ _ _ _ => _root_.le_refl _) snGenOk snOn0 hSF hv hchk
      (fun X hX => snFilt mode (hKi X hX)) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl⟩) 0
  have hprod : ∀ newId, MoltPetit.Model.produceBlock? 1 0 B.slot.val newId
      (hashToNat B.contents_hash) 0 c =
        some (MoltPetit.Model.nextBlock B.slot.val newId (hashToNat B.contents_hash) 0 tip) :=
    fun newId => snProduce hLast (hVal newId)
  obtain ⟨b, hb⟩ := hiff.mpr
    ⟨MoltPetit.Model.nextBlock B.slot.val 0 (hashToNat B.contents_hash) 0 tip, by
      rw [hChoose]; exact hprod 0⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hall b hb
  have k0 : b.key_index = 0#u64 := UScalar.eq_of_val_eq (b3.trans hChoose)
  rw [k0] at b4
  have b4' : toModelBlock b = MoltPetit.Model.nextBlock B.slot.val (hashToNat b.id)
      (hashToNat B.contents_hash) 0 tip :=
    Option.some.inj (b4.symm.trans (hprod (hashToNat b.id)))
  have bh : b.height.val = tip.height + 1 := congrArg MoltPetit.Model.Block.height b4'
  have bp : b.prev.map hashToNat = some tip.id := congrArg MoltPetit.Model.Block.prev b4'
  have hid := b5 st ts tipSig tipH tipId B.height hst hts t1 t2 t3 hH
  rw [k0] at hid
  have e4 : b.id = B.id := Result.ok.inj (hid.symm.trans hBid)
  have e2 : b.height = B.height := UScalar.eq_of_val_eq (bh.trans hTH)
  have e3 : b.prev = B.prev := by
    rw [hPrev]
    cases hq : b.prev with
    | none => rw [hq] at bp; simp at bp
    | some x =>
      rw [hq] at bp
      have hx : hashToNat x = hashToNat tipId := (Option.some.inj bp).trans hTid
      rw [hashToNat_inj hx]
  have hbB : b = B := snBlock_ext b1 e2 e3 e4 b2 (k0.trans hK.symm)
  rw [hP, hb, hbB]

private lemma snPropose1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    propose_block_deployed snI 1#u64 0#u64 1#u64 mode 0#u64 snCh1 () snCertG .SNil =
      ok (some snB1) := by
  refine snPropose hEra (snSF0 mode) snB1 (st := genesisState 1 snG) (ts := snSig0)
    (tipSig := snSig0) (tipId := snId0) (tipH := 0#u64) (tip := snMG) snSt0 snTs0
    (by rw [signed_tip_sig_from]) (by rw [signed_tip_height_from]; rfl)
    (by rw [signed_tip_id_from]; rfl) rfl rfl rfl rfl rfl rfl snBid1 ?_ ?_ (by decide) (by decide)
  · intro newId
    first
    | rfl
    | simp [MoltPetit.Model.validChain, MoltPetit.Model.genesisOk, MoltPetit.Model.linksOk,
        MoltPetit.Model.childOk, MoltPetit.Model.maturedWindowsDense, MoltPetit.Model.windowDense,
        MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow, MoltPetit.Model.quorum,
        MoltPetit.Model.nextBlock, List.range_succ, snC0, snMG, snB1]
  · cases mode with
    | Sched era =>
      have he : era = 4#u64 := hEra era rfl
      subst he; first | rfl | decide
    | _ => first | rfl | decide

private lemma snPropose2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    propose_block_deployed snI 1#u64 0#u64 2#u64 mode 0#u64 snCh2 () snCertG snSfx1 =
      ok (some snB2) := by
  refine snPropose hEra (snSF1 mode hEra) snB2 (st := genesisState 1 snG) (ts := snSig0)
    (tipSig := snSig1) (tipId := snId1) (tipH := 1#u64) (tip := snMB1) snSt0 snTs0
    (by simp only [snSfx1, signed_tip_sig_from]) (by simp only [snSfx1, signed_tip_height_from, snB1])
    (by simp only [snSfx1, signed_tip_id_from, snB1]) rfl rfl rfl rfl rfl rfl snBid2 ?_ ?_
    (by decide) (by decide)
  · intro newId
    first
    | rfl
    | simp [MoltPetit.Model.validChain, MoltPetit.Model.genesisOk, MoltPetit.Model.linksOk,
        MoltPetit.Model.childOk, MoltPetit.Model.maturedWindowsDense, MoltPetit.Model.windowDense,
        MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow, MoltPetit.Model.quorum,
        MoltPetit.Model.nextBlock, List.range_succ, snC1, snMG, snMB1, snB2]
  · cases mode with
    | Sched era =>
      have he : era = 4#u64 := hEra era rfl
      subst he; first | rfl | decide
    | _ => first | rfl | decide

private lemma snLookE (u : U64) : seal_lookup .Empty u = ok none := by rw [seal_lookup]
private lemma snLookN {sb : SignedBlock} {u : U64} (h : ¬ sb.block.slot = u) :
    seal_lookup (.Entry sb .Empty) u = ok none := by
  rw [seal_lookup]
  simp only [if_neg h, snLookE]

private def snSb1 : SignedBlock := ⟨snB1, snSig1⟩
private def snSb2 : SignedBlock := ⟨snB2, snSig2⟩
private def snStore1 : SealStore := .Entry snSb1 .Empty
private def snStore2 : SealStore := .Entry snSb2 snStore1

private lemma snSignE1 : snI.CryptoInst.sign () snK snB1 = ok snSig1 := by
  show ok (snSign snB1) = _
  rw [snSign, if_pos (show hashToNat snB1.id = 11 from snN11)]
private lemma snSignE2 : snI.CryptoInst.sign () snK snB2 = ok snSig2 := by
  show ok (snSign snB2) = _
  have h1 : ¬ hashToNat snB2.id = 11 := by
    show ¬ hashToNat snId2 = 11
    rw [snN12]; decide
  rw [snSign, if_neg h1, if_pos (show hashToNat snB2.id = 12 from snN12)]

private lemma snSeal1 :
    seal_block snI.CryptoInst 1#u64 0#u64 true (some snK) () .Empty snB1 =
      ok ⟨snStore1, some snSb1⟩ :=
  ((seal_block_empty_sign_step (I := snI.CryptoInst) (i := 0#u64) (pk := snK) (bv := true)
    (n := 1#u64) (me := 0#u64) (crypto := ()) (store := .Empty) (block := snB1) (k := snK)
    (sig := snSig1) (by decide) (by decide) (Nat.mod_one _) (snLookE _) (snProd _) snSignE1 rfl
    (congrArg ok snChk1)).1 rfl).1

private lemma snSeal2 :
    seal_block snI.CryptoInst 1#u64 0#u64 true (some snK) () snStore1 snB2 =
      ok ⟨snStore2, some snSb2⟩ :=
  ((seal_block_empty_sign_step (I := snI.CryptoInst) (i := 0#u64) (pk := snK) (bv := true)
    (n := 1#u64) (me := 0#u64) (crypto := ()) (store := snStore1) (block := snB2) (k := snK)
    (sig := snSig2) (by decide) (by decide) (Nat.mod_one _) (snLookN (by decide)) (snProd _) snSignE2 rfl
    (congrArg ok snChk2)).1 rfl).1

private def snRun1 : ProducerRun :=
  { ownKi := 0#u64, contentsHash := snCh1, stage := .afterSeal, sealTick := 10,
    windowOpen := true, sk := some snK, proposed := some snB1, sealedEntry := some snSb1,
    returned := none }
private def snRun2 : ProducerRun :=
  { ownKi := 0#u64, contentsHash := snCh2, stage := .afterSeal, sealTick := 20,
    windowOpen := true, sk := some snK, proposed := some snB2, sealedEntry := some snSb2,
    returned := none }

private def snRuns (p : Bool) (s : Nat) : List ProducerRun :=
  if p = false ∧ s = 1 then [snRun1] else if p = false ∧ s = 2 then [snRun2] else []

private def snCall1 : SealCall :=
  { slot := 1, runIdx := 0, tick := 10, windowOpen := true, sk := some snK, block := snB1,
    storeBefore := .Empty, res := ⟨snStore1, some snSb1⟩, isNewBox := false }
private def snCall2 : SealCall :=
  { slot := 2, runIdx := 0, tick := 20, windowOpen := true, sk := some snK, block := snB2,
    storeBefore := snStore1, res := ⟨snStore2, some snSb2⟩, isNewBox := false }

private def snTrace : Bool → List SealCall
  | false => [snCall1, snCall2]
  | true => []

private lemma snRuns_get {p : Bool} {s idx : Nat} {ρ : ProducerRun}
    (h : (snRuns p s)[idx]? = some ρ) :
    idx = 0 ∧ ((s = 1 ∧ ρ = snRun1) ∨ (s = 2 ∧ ρ = snRun2)) := by
  unfold snRuns at h
  split_ifs at h with h1 h2
  · cases idx with
    | zero => exact ⟨rfl, Or.inl ⟨h1.2, (Option.some.inj h).symm⟩⟩
    | succ k => simp at h
  · cases idx with
    | zero => exact ⟨rfl, Or.inr ⟨h2.2, (Option.some.inj h).symm⟩⟩
    | succ k => simp at h
  · simp at h

private lemma snRuns_mem {p : Bool} {s : Nat} {ρ : ProducerRun} (h : ρ ∈ snRuns p s) :
    (s = 1 ∧ ρ = snRun1) ∨ (s = 2 ∧ ρ = snRun2) := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  exact (snRuns_get (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)).2

private lemma snTrace_get {p : Bool} {k : Nat} {sc : SealCall}
    (h : (snTrace p)[k]? = some sc) :
    p = false ∧ ((k = 0 ∧ sc = snCall1) ∨ (k = 1 ∧ sc = snCall2)) := by
  cases p with
  | true => simp [snTrace] at h
  | false =>
    rcases k with _ | _ | k
    · exact ⟨rfl, Or.inl ⟨rfl, (Option.some.inj h).symm⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, (Option.some.inj h).symm⟩⟩
    · simp [snTrace] at h

private lemma snTrace_mem {p : Bool} {sc : SealCall} (h : sc ∈ snTrace p) :
    p = false ∧ (sc = snCall1 ∨ sc = snCall2) := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  obtain ⟨hp, hc⟩ := snTrace_get (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
  rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩
  · exact ⟨hp, Or.inl hc⟩
  · exact ⟨hp, Or.inr hc⟩

private lemma snTrace_mem1 : snCall1 ∈ snTrace false := by simp [snTrace]
private lemma snTrace_mem2 : snCall2 ∈ snTrace false := by simp [snTrace]

private lemma snBox1 : boxEntryOfTrace (snTrace false) 1 = some snSb1 := by
  first | rfl | simp [boxEntryOfTrace, snTrace, snCall1, snCall2]
private lemma snBox2 : boxEntryOfTrace (snTrace false) 2 = some snSb2 := by
  first | rfl | simp [boxEntryOfTrace, snTrace, snCall1, snCall2]

private lemma snRunOk1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    (∃ (cert : Hash) (suffix : SignedChain) (b : Block), snPair 0 = .CC cert suffix ∧
      snRun1.proposed = some b ∧
      propose_block_deployed snI 1#u64
        (u64OfNat (MoltPetit.Model.producerForSlot (1#u64 : U64).val 1)) (u64OfNat 1) mode
        snRun1.ownKi snRun1.contentsHash () cert suffix = ok (some b)) ∧
    snRun1.returned = none := by
  refine ⟨⟨snCertG, .SNil, snB1, rfl, rfl, ?_⟩, rfl⟩
  rw [snU0, snU1]; exact snPropose1 mode hEra

private lemma snRunOk2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    (∃ (cert : Hash) (suffix : SignedChain) (b : Block), snPair 1 = .CC cert suffix ∧
      snRun2.proposed = some b ∧
      propose_block_deployed snI 1#u64
        (u64OfNat (MoltPetit.Model.producerForSlot (1#u64 : U64).val 2)) (u64OfNat 2) mode
        snRun2.ownKi snRun2.contentsHash () cert suffix = ok (some b)) ∧
    snRun2.returned = none := by
  refine ⟨⟨snCertG, snSfx1, snB2, rfl, rfl, ?_⟩, rfl⟩
  rw [snU0, snU2]; exact snPropose2 mode hEra

/-! ## 8. Signing events -/

/-- Whether a key is stolen in this mode's run (in every mode but mode 3). -/
private def snThief : SelectMode → Bool
  | .Lock => false
  | _ => true

private lemma snThief_of_ne {mode : SelectMode} (h : mode ≠ .Lock) : snThief mode = true := by
  cases mode with
  | Lock => exact absurd rfl h
  | _ => rfl

private def snEv1 : SymEvent := ⟨(0, 0), .hash snP1, 0, true⟩
private def snEv2 : SymEvent := ⟨(0, 0), .hash snP2, 0, true⟩
private def snEvF : SymEvent := ⟨(0, 0), .hash snPF, 0, false⟩

private def snEvents (mode : SelectMode) (τ : Nat) : List SymEvent :=
  if τ = 10 then [snEv1] else if τ = 20 then [snEv2]
  else if τ = 40 ∧ snThief mode = true then [snEvF] else []

private def snExposed (mode : SelectMode) (s r : Nat) : Prop :=
  snThief mode = true ∧ s = 1 ∧ r = 4

private lemma snEv_mem {mode : SelectMode} {τ : Nat} {ev : SymEvent} (h : ev ∈ snEvents mode τ) :
    (τ = 10 ∧ ev = snEv1) ∨ (τ = 20 ∧ ev = snEv2) ∨
      ((τ = 40 ∧ snThief mode = true) ∧ ev = snEvF) := by
  unfold snEvents at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1, List.mem_singleton.mp h⟩
  · exact Or.inr (Or.inl ⟨h2, List.mem_singleton.mp h⟩)
  · exact Or.inr (Or.inr ⟨h3, List.mem_singleton.mp h⟩)
  · simp at h

private lemma snEv_mem1 (mode : SelectMode) : snEv1 ∈ snEvents mode 10 := by simp [snEvents]
private lemma snEv_mem2 (mode : SelectMode) : snEv2 ∈ snEvents mode 20 := by simp [snEvents]
private lemma snEv_memF {mode : SelectMode} (h : snThief mode = true) :
    snEvF ∈ snEvents mode 40 := by simp [snEvents, h]

private lemma snDer_block {pub : Set SymTerm} {B : MoltPetit.Model.Block} {v : Nat} {t : SymTerm}
    (hp : B.prev = Option.some v) (ht : Derivable pub t) :
    Derivable pub (.hash (blockPreimage B t)) := by
  have hprev : Derivable pub (MoltPetit.Model.optNatTerm B.prev) := by
    rw [hp]; exact Derivable.some (Derivable.nat v)
  exact Derivable.hash (Derivable.pair (Derivable.nat _) (Derivable.pair (Derivable.nat _)
    (Derivable.pair (Derivable.nat _) (Derivable.pair hprev
      (Derivable.pair ht (Derivable.pair (Derivable.nat _) (Derivable.nat _)))))))

private lemma snValidEv (mode : SelectMode) (τ : Nat) (k : Fin (snEvents mode τ).length) :
    SymEventValid (snEvents mode) (symKeyOf (1#u64 : U64).val) 0 0 (toModelBlock snG) τ k := by
  have key : ∀ ev ∈ snEvents mode τ,
      Derivable (publishedBefore (snEvents mode) (symKeyOf (1#u64 : U64).val) 0 0
        (toModelBlock snG) τ k.val) ev.msg := by
    intro ev hev
    rcases snEv_mem hev with ⟨_, rfl⟩ | ⟨hτ, rfl⟩ | ⟨_, rfl⟩
    · exact snDer_block (B := snMB1) (v := 10) (t := snT0) rfl
        (Derivable.pub (Or.inl (Or.inr rfl)))
    · exact snDer_block (B := snMB2) (v := 11) (t := snT1) rfl
        (Derivable.pub (Or.inr (Or.inl ⟨10, by omega, snEv1, snEv_mem1 mode, rfl⟩)))
    · exact snDer_block (B := snMBF) (v := 10) (t := snT0) rfl
        (Derivable.pub (Or.inl (Or.inr rfl)))
  exact key _ (List.getElem_mem k.isLt)

private lemma snMsg_ne_nat {mode : SelectMode} {τ v : Nat} {ev : SymEvent}
    (hev : ev ∈ snEvents mode τ) : ev.msg ≠ .nat v := by
  rcases snEv_mem hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · intro h
    have h' : SymTerm.hash snP1 = .nat v := h
    cases h'
  · intro h
    have h' : SymTerm.hash snP2 = .nat v := h
    cases h'
  · intro h
    have h' : SymTerm.hash snPF = .nat v := h
    cases h'

private lemma snPub1 {mode : SelectMode} {R : Nat} (h : 10 ≤ R) :
    Derivable (publishedBy (snEvents mode) (symKeyOf (1#u64 : U64).val) 0 0 (toModelBlock snG) R)
      snT1 :=
  Derivable.pub (Or.inr ⟨10, h, snEv1, snEv_mem1 mode, rfl⟩)
private lemma snPub2 {mode : SelectMode} {R : Nat} (h : 20 ≤ R) :
    Derivable (publishedBy (snEvents mode) (symKeyOf (1#u64 : U64).val) 0 0 (toModelBlock snG) R)
      snT2 :=
  Derivable.pub (Or.inr ⟨20, h, snEv2, snEv_mem2 mode, rfl⟩)

/-! ## 9. The hash inputs that occur -/

/-- `S` of the run. -/
private def snS (mode : SelectMode) : Set SymTerm :=
  nodeRunPreimages snI () 1#u64 1#u64 mode (fun _ => 0) 3 snG snSig0 snDec snHist 0
    (snEvents mode) snRecvPre snRecvPost

private lemma snS_G (mode : SelectMode) : snPG ∈ snS mode := Or.inl rfl
private lemma snS_1 (mode : SelectMode) : snP1 ∈ snS mode :=
  Or.inr (Or.inl ⟨10, snEv1, snEv_mem1 mode, rfl⟩)
private lemma snS_2 (mode : SelectMode) : snP2 ∈ snS mode :=
  Or.inr (Or.inl ⟨20, snEv2, snEv_mem2 mode, rfl⟩)
private lemma snS_F {mode : SelectMode} (h : snThief mode = true) : snPF ∈ snS mode :=
  Or.inr (Or.inl ⟨40, snEvF, snEv_memF h, rfl⟩)

private lemma snHashInj {a b : SymTerm} (h : SymTerm.hash a = .hash b) : b = a := by
  injection h with h'
  exact h'.symm

/-- Only four inputs occur. -/
private lemma snS_mem {mode : SelectMode} {t : SymTerm} (h : t ∈ snS mode) :
    t = snPG ∨ t = snP1 ∨ t = snP2 ∨ t = snPF := by
  rcases h with h | ⟨τ, ev, hev, hmsg⟩ | ⟨p, s, cand, _, _, hc, ht⟩
  · exact Or.inl h
  · rcases snEv_mem hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inl (snHashInj hmsg))
    · exact Or.inr (Or.inr (Or.inl (snHashInj hmsg)))
    · exact Or.inr (Or.inr (Or.inr (snHashInj hmsg)))
  · obtain ⟨cert, wsfx, hce, hor⟩ := ht
    subst hce
    rcases hc with hc | hc
    · exact (snPre_mem hc).elim
    rcases snPost_mem hc with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rcases hor with ⟨_, hh⟩ | ⟨_, sc, ts, hb, hts, hh⟩
      · rw [snHist0] at hh
        exact False.elim hh
      · have e1 : snSfx1 = sc := Result.ok.inj (snBuild1.symm.trans hb)
        have e2 : snSig0 = ts := Result.ok.inj (snTs0.symm.trans hts)
        subst e1; subst e2
        rcases hh with ⟨pSig, hd, hx⟩ | hh
        · have e3 : snT0 = pSig := Option.some.inj (snDec0.symm.trans hd)
          subst e3
          exact Or.inr (Or.inl hx)
        · exact False.elim hh
    · rcases hor with ⟨_, hh⟩ | ⟨_, sc, ts, hb, hts, hh⟩
      · rw [snHist1] at hh
        rcases hh with ⟨pSig, hd, hx⟩ | hh
        · have e3 : snT0 = pSig := Option.some.inj (snDec0.symm.trans hd)
          subst e3
          exact Or.inr (Or.inl hx)
        · exact False.elim hh
      · have e1 : snSfx2 = sc := Result.ok.inj (snBuild2.symm.trans hb)
        have e2 : snSig1 = ts := Result.ok.inj (snTs1.symm.trans hts)
        subst e1; subst e2
        rcases hh with ⟨pSig, hd, hx⟩ | hh
        · have e3 : snT1 = pSig := Option.some.inj (snDec1.symm.trans hd)
          subst e3
          exact Or.inr (Or.inr (Or.inl hx))
        · exact False.elim hh

private lemma snInj (mode : SelectMode) : Hash256InjOn snH256 (snS mode) := by
  intro t₁ t₂ h₁ h₂ hEq
  have hN := congrArg hashToNat hEq
  rcases snS_mem h₁ with rfl | rfl | rfl | rfl <;>
    rcases snS_mem h₂ with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp [snH_PG, snH_P1, snH_P2, snH_PF, snN10, snN11, snN12, snN13] at hN)

private lemma snCryptoOk (mode : SelectMode) :
    OccCrypto snI () 1#u64 snG snSig0 0 0 snH256 snDec (snS mode) where
  hGS := snS_G mode
  hG256 := ⟨rfl, snH_PG.symm⟩
  hSigGT := snDec0
  hVerify := snVerifySpec
  hBlockId := snBlockIdSpec
  h256Inj := snInj mode

private lemma snOptNat_inj {a b : Option Nat}
    (h : MoltPetit.Model.optNatTerm a = MoltPetit.Model.optNatTerm b) : a = b := by
  cases a <;> cases b <;>
    simp only [MoltPetit.Model.optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq,
      reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma snPre_eq {B B' : MoltPetit.Model.Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') (hid : B.id = B'.id) : B = B' := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hs, hh, hp, _, hc, hk⟩
  have hp' := snOptNat_inj hp
  rcases B with ⟨s, h0, p0, i, c, k⟩
  rcases B' with ⟨s', h0', p0', i', c', k'⟩
  simp only [MoltPetit.Model.Block.mk.injEq]
  exact ⟨hs, hh, hp', hid, hc, hk⟩

/-- What an event of the run signs. -/
private lemma snSigns {mode : SelectMode} {τ : Nat} {ev : SymEvent} {B : MoltPetit.Model.Block}
    (hev : ev ∈ snEvents mode τ)
    (hS : EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) ev B) :
    (τ = 10 ∧ ev = snEv1 ∧ B = snMB1) ∨ (τ = 20 ∧ ev = snEv2 ∧ B = snMB2) ∨
      ((τ = 40 ∧ snThief mode = true) ∧ ev = snEvF ∧ B = snMBF) := by
  obtain ⟨_, pSig, hPre, hId, hDig⟩ := hS
  have hB : B = snMB1 ∨ B = snMB2 ∨ B = snMBF := by
    rcases snS_mem hPre with h | h | h | h
    · exfalso
      simp [blockPreimage, snPG, genesisPreimage] at h
    · rw [h, snH_P1, snN11] at hId
      exact Or.inl (snPre_eq (p' := snT0) h hId)
    · rw [h, snH_P2, snN12] at hId
      exact Or.inr (Or.inl (snPre_eq (p' := snT1) h hId))
    · rw [h, snH_PF, snN13] at hId
      exact Or.inr (Or.inr (snPre_eq (p' := snT0) h hId))
  have d1 : msgDigest256 snH256 snEv1.msg = Option.some 11 :=
    congrArg (fun x => Option.some (hashToNat x)) snH_P1
  have d2 : msgDigest256 snH256 snEv2.msg = Option.some 12 :=
    congrArg (fun x => Option.some (hashToNat x)) snH_P2
  have dF : msgDigest256 snH256 snEvF.msg = Option.some 13 :=
    congrArg (fun x => Option.some (hashToNat x)) snH_PF
  rcases snEv_mem hev with ⟨hτ, rfl⟩ | ⟨hτ, rfl⟩ | ⟨hτ, rfl⟩
  · have hi : 11 = B.id := Option.some.inj (d1.symm.trans hDig)
    rcases hB with rfl | rfl | rfl
    · exact Or.inl ⟨hτ, rfl, rfl⟩
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · have hi : 12 = B.id := Option.some.inj (d2.symm.trans hDig)
    rcases hB with rfl | rfl | rfl
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inl ⟨hτ, rfl, rfl⟩)
    · exact absurd hi (by decide)
  · have hi : 13 = B.id := Option.some.inj (dF.symm.trans hDig)
    rcases hB with rfl | rfl | rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inr ⟨hτ, rfl, rfl⟩)

/-! ## 10. The premises that are longer than one line -/

private lemma snRosterOk : RosterMatches 1#u64 (u64OfNat 3) snRoster (fun _ => 0) := by
  intro j hj
  exact ⟨0#u64, snLook j (_root_.le_trans hj (by decide)), rfl⟩

private lemma snPostSelect (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    (p : Bool) (s : Nat) (hs1 : 1 ≤ s) (hsH : s ≤ 3) :
    select_node_wire_list snI 1#u64 1#u64 (u64OfNat s) mode snRoster () (snPair (s - 1))
      (snRecvPost p s) = ok (snPair s) := by
  have hc : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [snU1]; exact snSel1 mode hEra
  · rw [snU2]; exact snSel2 mode hEra
  · exact snSelNil (u64OfNat 3) mode (snPair 2)

private lemma snSealMatch (p : Bool) :
    (∀ sc ∈ snTrace p,
      1 ≤ sc.slot ∧ sc.slot ≤ 3 ∧ (some false : Option Bool) = some p ∧
      ∃ (ρ : ProducerRun), (snRuns p sc.slot)[sc.runIdx]? = some ρ ∧
        (ρ.stage = .afterSeal ∨ ρ.stage = .afterAttach) ∧
        ρ.proposed = some sc.block ∧ ρ.sealTick = sc.tick ∧
        ρ.windowOpen = sc.windowOpen ∧ ρ.sk = sc.sk ∧
        ρ.sealedEntry = sc.res.entry) ∧
    (∀ (s idx : Nat) (ρ : ProducerRun),
      1 ≤ s → s ≤ 3 → (some false : Option Bool) = some p →
      (snRuns p s)[idx]? = some ρ →
      (ρ.stage = .afterSeal ∨ ρ.stage = .afterAttach) →
      ∃! (k : Nat), ∃ sc : SealCall, (snTrace p)[k]? = some sc ∧ sc.slot = s ∧
        sc.runIdx = idx) := by
  refine ⟨?_, ?_⟩
  · intro sc hsc
    obtain ⟨rfl, hc⟩ := snTrace_mem hsc
    rcases hc with rfl | rfl
    · exact ⟨by decide, by decide, rfl, snRun1, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, rfl, snRun2, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro s idx ρ _ _ hown hget _
    have hp : false = p := Option.some.inj hown
    subst hp
    obtain ⟨rfl, hc⟩ := snRuns_get hget
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · refine ⟨0, ⟨snCall1, rfl, rfl, rfl⟩, ?_⟩
      rintro k ⟨sc, hsc, hs, _⟩
      rcases (snTrace_get hsc).2 with ⟨hk, _⟩ | ⟨_, rfl⟩
      · exact hk
      · exact absurd hs (by decide)
    · refine ⟨1, ⟨snCall2, rfl, rfl, rfl⟩, ?_⟩
      rintro k ⟨sc, hsc, hs, _⟩
      rcases (snTrace_get hsc).2 with ⟨_, rfl⟩ | ⟨hk, _⟩
      · exact absurd hs (by decide)
      · exact hk

/-- The certificates that are received attest their histories, known by the tick of receipt. -/
private lemma snCertPost (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    CertHistoryKnownInTime snI () 1#u64 1#u64 mode snG snSig0 snDec 0 0 (snEvents mode) snHist 3
      (fun (_ : Bool) s => s * 10 + 9) snRecvPost where
  attested := by
    intro p s cert wsfx _ _ hm _
    rcases snPost_mem hm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rw [snHist0]; exact snAtt0 mode
    · rw [snHist1]; exact snAtt1 mode hEra
  known_in_time := by
    intro p s cert wsfx _ _ hm _
    rcases snPost_mem hm with ⟨_, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · rw [snHist0]
      exact ⟨fun e he => absurd he List.not_mem_nil, trivial⟩
    · rw [snHist1]
      refine ⟨fun e he _ => ?_, trivial⟩
      have h1 : e = (snB1, snSig1) := List.mem_singleton.mp he
      subst h1
      exact ⟨snT1, snDec1, snPub1 (by show 10 ≤ s * 10 + 9; omega)⟩

private lemma snCertPre (mode : SelectMode) :
    CertHistoryKnownInTime snI () 1#u64 1#u64 mode snG snSig0 snDec 0 0 (snEvents mode) snHist 3
      (fun (_ : Bool) s => s * 10) snRecvPre where
  attested := fun _ _ _ _ _ _ hm _ => (snPre_mem hm).elim
  known_in_time := fun _ _ _ _ _ _ hm _ => (snPre_mem hm).elim

private lemma snHeldPost (mode : SelectMode) {p : Bool} {s : Nat} {cert : Hash}
    {wsfx : WireSignedChain} {sc : SignedChain}
    (hm : .WCC cert wsfx ∈ wireCertListToList (snRecvPost p s))
    (hb : build_deployed_suffix snI () cert wsfx = ok sc) :
    SymHeldRustSuffixAt snDec (1#u64 : U64).val (snEvents mode) 0 0 (toModelBlock snG)
      (s * 10 + 9) sc := by
  rcases snPost_mem hm with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
  · have e1 : snSfx1 = sc := Result.ok.inj (snBuild1.symm.trans hb)
    subst e1
    exact ⟨fun _ => ⟨snT1, snDec1, snPub1 (by omega)⟩, trivial⟩
  · have e1 : snSfx2 = sc := Result.ok.inj (snBuild2.symm.trans hb)
    subst e1
    exact ⟨fun _ => ⟨snT2, snDec_22 snN22, snPub2 (by omega)⟩, trivial⟩

private lemma snHonestSeal {mode : SelectMode} {τ : Nat} {ev : SymEvent}
    {B : MoltPetit.Model.Block} (hev : ev ∈ snEvents mode τ) (hh : ev.honest = true)
    (hS : EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) ev B) :
    ∃ (p : Bool) (sc : SealCall) (sb : SignedBlock) (ps : Hash) (t : SymTerm),
      sc ∈ snTrace p ∧ sc.tick = τ ∧ sc.res.entry = some sb ∧
      sb.block.slot.val = sc.slot ∧
      seal_lookup sc.storeBefore (u64OfNat sc.slot) = ok none ∧
      boxEntryOfTrace (snTrace p) sc.slot = some sb ∧
      snDec ps = some t ∧
      snI.block_id () sb.block.slot sb.block.height sb.block.prev (some ps)
        sb.block.contents_hash sb.block.key_index = ok sb.block.id ∧
      ev.msg = .hash (blockPreimage (toModelBlock sb.block) t) := by
  rcases snSigns hev hS with ⟨hτ, rfl, _⟩ | ⟨hτ, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact ⟨false, snCall1, snSb1, snSig0, snT0, snTrace_mem1, hτ.symm, rfl, rfl, snLookE _,
      snBox1, snDec0, snBid1, rfl⟩
  · exact ⟨false, snCall2, snSb2, snSig1, snT1, snTrace_mem2, hτ.symm, rfl, rfl,
      snLookN (by decide), snBox2, snDec1, snBid2, rfl⟩
  · exact absurd hh (by decide)

/-! ## 11. The run -/

/-- The symbolic run of the witness. -/
private noncomputable def snRun (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    SymCertNodeRun snI () 1#u64 1#u64 1#u64 mode (fun _ => 0) 3 where
  Owner := Bool
  ownerOf := fun _ => some false
  inNet := fun _ _ => True
  honestNonempty := ⟨false⟩
  G := snG
  sG := snSig0
  genCert := snCertG
  roster := snRoster
  exposed := snExposed mode
  K := 10
  σ_t := 0
  δ_t := 0
  d_net := 1
  pre := fun _ s => s * 10
  post := fun _ s => s * 10 + 9
  recvPreWire := snRecvPre
  recvPostWire := snRecvPost
  preStartPair := fun _ s => snPair (s - 1)
  prePair := fun _ s => snPair (s - 1)
  postStartPair := fun _ s => snPair (s - 1)
  postPair := fun _ s => snPair s
  signedPre := fun _ s => snPair (s - 1)
  runs := snRuns
  sealTrace := snTrace
  hn := by decide
  hnMax := snMax (by decide)
  hq := snQ
  hHMax := snMax (by decide)
  hEra := snEraPos hEra
  hRosterMono := fun _ => ⟨rfl, fun _ _ _ => _root_.le_refl _⟩
  hRosterLookup := fun _ => snRosterOk
  hT := by decide
  hPreLo := fun _ _ _ _ => _root_.le_refl _
  hPreHi := fun _ _ _ _ => _root_.le_refl _
  hPostHi := fun _ s _ _ => by
    show s * 10 + 9 + 1 ≤ (s + 1) * 10 + 0
    omega
  hRecvCryptoTotal := fun _ _ _ _ => ⟨fun cand _ => snTotal mode cand, fun cand _ => snTotal mode cand⟩
  hN1Genesis := ⟨snGenOk, rfl, snOn0, snVer0, snAtt0 mode⟩
  hN1Start := fun _ => ⟨rfl, rfl⟩
  hN6PreUpdate := fun _ s _ _ => snPair_update mode hEra (s - 1)
  hN6PreSelect := fun _ s _ _ => snSelNil (u64OfNat (s - 1)) mode (snPair (s - 1))
  hN6PostUpdate := fun _ s _ _ => snPair_update mode hEra (s - 1)
  hN6PostSelect := fun p s hs1 hsH => snPostSelect mode hEra p s hs1 hsH
  hN6StoredPre := fun _ _ _ _ _ => rfl
  hRunsSpec := fun p s ρ _ _ _ hm => by
    rcases snRuns_mem hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact snRunOk1 mode hEra
    · exact snRunOk2 mode hEra
  hRunSealMatch := snSealMatch
  hX0 := fun p k sc hget hk => by
    rcases (snTrace_get hget).2 with ⟨_, rfl⟩ | ⟨h1, rfl⟩
    · rfl
    · rcases hk with h0 | hnew
      · omega
      · exact absurd hnew (by decide)
  hX1 := fun p sc hsc => by
    obtain ⟨_, hc⟩ := snTrace_mem hsc
    rw [snU0]
    rcases hc with rfl | rfl
    · exact snSeal1
    · exact snSeal2
  hX2 := fun p k sc_prev sc hp hs _ => by
    rcases (snTrace_get hp).2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases (snTrace_get hs).2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · omega
    · rfl
    · omega
    · omega
  hX3 := fun p s ρ cc _ _ _ hm hret => by
    rcases snRuns_mem hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have h : (none : Option CertifiedChain) = some cc := hret
      cases h
    · have h : (none : Option CertifiedChain) = some cc := hret
      cases h
  hX4 := fun p sc hsc _ => by
    rcases (snTrace_mem hsc).2 with rfl | rfl
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  hX5 := fun p k sc hget hnew => by
    rcases (snTrace_get hget).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hnew (by decide)
    · exact absurd hnew (by decide)
  gidSeed := 0
  gRand := 0
  h256 := snH256
  sigOfHash := snDec
  events := snEvents mode
  hist := snHist
  hCrypto := snCryptoOk mode
  hValidEv := snValidEv mode
  h256Pre := fun _ k _ _ hMsg _ _ =>
    absurd hMsg (snMsg_ne_nat (List.getElem_mem k.isLt))
  hHeldPre := fun _ _ _ _ _ _ _ hm _ _ => (snPre_mem hm).elim
  hHeldPost := fun _ _ _ _ _ _ _ hm _ hb => snHeldPost mode hm hb
  hCertPre := snCertPre mode
  hCertPost := snCertPost mode hEra
  hForgedExposed := fun τ ev B hev hh _ _ hS _ _ => by
    rcases snSigns hev hS with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨⟨rfl, ht⟩, _, rfl⟩
    · exact absurd hh (by decide)
    · exact absurd hh (by decide)
    · exact ⟨ht, rfl, rfl⟩
  hHonestSeal := fun _ _ _ hev hh _ _ hS => snHonestSeal hev hh hS

/-! ## 12. What the run shows -/

private lemma snMem_trace {mode : SelectMode} {τ : Nat} {ev : SymEvent}
    {B : MoltPetit.Model.Block} (hev : ev ∈ snEvents mode τ)
    (hS : EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) ev B) :
    B ∈ traceLog256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) (snEvents mode) τ := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hev
  subst he
  exact (MoltPetit.Model.mem_traceLog256_iff (snInj mode)).mpr ⟨⟨i, hi⟩, hS⟩

private lemma snSigns1 (mode : SelectMode) :
    EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) snEv1 snMB1 :=
  ⟨rfl, snT0, snS_1 mode, (congrArg hashToNat snH_P1).symm,
    congrArg (fun x => Option.some (hashToNat x)) snH_P1⟩
private lemma snSigns2 (mode : SelectMode) :
    EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) snEv2 snMB2 :=
  ⟨rfl, snT1, snS_2 mode, (congrArg hashToNat snH_P2).symm,
    congrArg (fun x => Option.some (hashToNat x)) snH_P2⟩
private lemma snSignsF {mode : SelectMode} (h : snThief mode = true) :
    EventSignsBlock256 snH256 (snS mode) (symKeyOf (1#u64 : U64).val) snEvF snMBF :=
  ⟨rfl, snT0, snS_F h, (congrArg hashToNat snH_PF).symm,
    congrArg (fun x => Option.some (hashToNat x)) snH_PF⟩

private lemma snLink1 (mode : SelectMode) :
    OccLink snI () 1#u64 snG snSig0 snDec (snS mode) snB1 snSig1 :=
  OccLink.step OccLink.genesis snDec0 (snS_1 mode) rfl snBid1 snOn1
private lemma snLink2 (mode : SelectMode) :
    OccLink snI () 1#u64 snG snSig0 snDec (snS mode) snB2 snSig2 :=
  OccLink.step (snLink1 mode) snDec1 (snS_2 mode) rfl snBid2 snOn2

private lemma snLog1 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    snMB1 ∈ (snRun mode hEra).log 1 :=
  (snRun mode hEra).mem_log.mpr ⟨10, (show 10 / 10 = 1 by decide), (snRun mode hEra).mem_tickLog.mpr
    ⟨snMem_trace (snEv_mem1 mode) (snSigns1 mode), snB1, snSig1, rfl, snLink1 mode⟩⟩
private lemma snLog2 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64) :
    snMB2 ∈ (snRun mode hEra).log 2 :=
  (snRun mode hEra).mem_log.mpr ⟨20, (show 20 / 10 = 2 by decide), (snRun mode hEra).mem_tickLog.mpr
    ⟨snMem_trace (snEv_mem2 mode) (snSigns2 mode), snB2, snSig2, rfl, snLink2 mode⟩⟩

/-- Both nodes have the chain `[G, B1, B2]` after slot 3. -/
private lemma snNodeChain (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    (v : Bool) : (snRun mode hEra).NodeChain v 3 snC2 := by
  refine ⟨snSF2 mode hEra, ?_⟩
  intro B hB
  have hc : B = snMG ∨ B = snMB1 ∨ B = snMB2 := by
    simpa [snC2] using hB
  rcases hc with rfl | rfl | rfl
  · exact Or.inl snMG_eq.symm
  · exact Or.inr ⟨1, by decide, snLog1 mode hEra⟩
  · exact Or.inr ⟨2, by decide, snLog2 mode hEra⟩

private lemma snExposure (mode : SelectMode) :
    MoltPetit.Model.ExposureBounded 1 1 2
      (MoltPetit.Model.exposureUpTo (snExposed mode) 3) := by
  classical
  intro v
  refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
  intro s hs hex
  obtain ⟨r, _, h2, h3⟩ := hex
  obtain ⟨_, _, _, hs1, hr⟩ := h3
  have hv := (Finset.mem_Ico.mp hs).1
  omega

private lemma snMode3 (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 4#u64)
    (hL : mode = .Lock) :
    Mode3N7 snI () 1#u64 1#u64 (snRun mode hEra).G (fun _ => 0) (snRun mode hEra).exposed
      (snRun mode hEra).log (snRun mode hEra).K (snRun mode hEra).σ_t 3
      (fun _ _ => False) (fun _ _ => False) 0 1 2 2 where
  hSigma := Nat.zero_le _
  hPhi := by decide
  hBudget := ⟨fun W => by simp, fun j => by simp⟩
  hLookback := by decide
  hPushback := by decide
  hRotHonest := by
    intro r B _ _ _ _ hD _ _
    obtain ⟨⟨b, i, key, sig, hb, _, hk, hv⟩, _⟩ := hD
    have hkey : (⟨i, b.key_index, 0#u64, 0#u64⟩ : Hash) = key := Result.ok.inj hk
    have hv1 : snChk key b sig = true := Result.ok.inj hv
    subst hkey
    have hv2 := of_decide_eq_true hv1
    have hki : b.key_index.val = 0 := hv2.2.1
    rw [← hb]
    exact hki
  hExpLink := by
    intro s r _ _ _ hE
    have ht : snThief mode = true := hE.1
    rw [hL] at ht
    exact absurd ht (by decide)

/-- **Witness (extra, `n = 1`).** In every mode (with `era = 4` in mode 2) all premises
of the symbolic Theorem 4 hold together, with two nodes, a used
certificate, and (except in mode 3) a stolen key whose thief signs a second block for the same
slot. -/
theorem symbolic_node_run_joint_example : thm_symbolic_node_run_joint_example := by
  intro mode hEra
  refine ⟨Unit, snI, (), snRun mode hEra, fun _ _ => False, fun _ _ => False, false, true,
    snC2, snC2, snMode3 mode hEra, snExposure mode, ?_, ?_, snNodeChain mode hEra false,
    snNodeChain mode hEra true, by decide, by decide, ?_, ?_⟩
  · have hK : (snRun mode hEra).K = 10 := rfl
    have hσ : (snRun mode hEra).σ_t = 0 := rfl
    rw [hK, hσ]
    decide
  · exact fun h => Bool.noConfusion h
  · refine ⟨2, snCert1, snW2, by decide, by decide, ?_, snVer1, ?_⟩
    · show WireCertifiedChain.WCC snCert1 snW2 ∈ wireCertListToList (snRecvPost false 2)
      simp [snRecvPost, wireCertListToList]
    · have hh : (snRun mode hEra).hist = snHist := rfl
      rw [hh, snHist1]
      exact List.cons_ne_nil _ _
  · intro hne
    have ht : snThief mode = true := snThief_of_ne hne
    refine ⟨1, 40, snEvF, snMBF, snMB1, by decide, by decide, ?_, ⟨ht, rfl, (show 40 / 10 = 4 by decide)⟩, snEv_memF ht,
      rfl, rfl, snSignsF ht, ?_, rfl, by decide⟩
    · show 40 / 10 ≤ 4
      decide
    · show snMB1 ∈ snC2
      simp [snC2]

end SymbolicNodeRunExample

end Rust
