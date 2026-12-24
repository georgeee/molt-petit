import MoltPetit.Model.CrossTimeWitness
import MoltPetit.TS.AttestsBridge
import Rust.TimedResults_rust
import Rust.Deployed
import Rust.SelectBase

/-!
# Joint Non-Vacuity Witnesses for Q11 + Q7 Rust & TS-State Theorems

Provides concrete joint non-vacuity witnesses for the remaining 29 changed (Q11)
and new (Q7) theorems in `Spec/Statements.lean`:
* `rust_timed_certified_*` (4 theorems)
* `rust_deployed_{,_k_,_sched_,_sched_loss_,_lock_loss_}*` (20 theorems)
* `rust_deployed_no_early_signing` (1 theorem)
* `ts_deployed_state_*` (4 theorems)

Uses the same separation parameters (`n = 4, ℓ = 3, φ = 2, δ_s = 0, σ = 0, Δ = 2`,
two keys leaked at slots 1, 2 at `r = 500`, `R = 5` vs `R' = 1000`, and single-time
`R = 1000` with lengths 1000 vs 1001) and disjoint `wCryptoD` verifier states
`crypto = 1` vs `crypto' = 2`.
-/

open Aeneas Std Result
namespace Rust
open molt_petit

section DeployedCrossTimeWitness

def mkU64 (a : Nat) : U64 :=
  U64.ofNatCore (a % 2 ^ 64) (Nat.mod_lt a (by decide))

theorem mkU64_val {a : Nat} (ha : a < 2 ^ 64) : (mkU64 a).val = a :=
  Nat.mod_eq_of_lt ha

theorem eq_mkU64 {z : U64} {a : Nat} (hz : z.val = a) (ha : a < 2 ^ 64) : z = mkU64 a :=
  UScalar.eq_of_val_eq (hz.trans (mkU64_val ha).symm)

theorem mkU64_zero : mkU64 0 = 0#u64 := UScalar.eq_of_val_eq rfl
theorem mkU64_one : mkU64 1 = 1#u64 := UScalar.eq_of_val_eq rfl
theorem mkU64_two : mkU64 2 = 2#u64 := UScalar.eq_of_val_eq rfl

def eqHash (x y : Hash) : Bool :=
  decide (x.a = y.a) && decide (x.b = y.b) && decide (x.c = y.c) && decide (x.d = y.d)

theorem eqHash_iff (x y : Hash) : eqHash x y = true ↔ x = y := by
  cases x; cases y; simp [eqHash]

def hOf (s : Nat) : Hash := ⟨mkU64 s, 0#u64, 0#u64, 0#u64⟩

def rBlk (s : Nat) : Block :=
  { slot := mkU64 s
    height := mkU64 s
    prev := if s = 0 then none else some (hOf (s - 1))
    id := hOf s
    contents_hash := hOf 0
    key_index := mkU64 (s / 4) }

def rG : Block := rBlk 0

def rBs (m : Nat) : List Block :=
  (List.range m).map fun i => rBlk (i + 1)

def rPairs (tag m : Nat) : List (Block × Hash) :=
  (rBs m).map fun b => (b, hOf tag)

def toRustChain : MoltPetit.Model.Chain → Chain
  | [] => .Nil
  | b :: rest => .Cons (rBlk b.slot) (toRustChain rest)

def rClaimFast (m : Nat) : CertClaim :=
  { tip_id := hOf m
    tip_slot := mkU64 m
    tip_height := mkU64 m
    tail := toRustChain (MoltPetit.Model.wTail m) }

def rTailFor (m : Nat) : TailG U64 :=
  if m = 0 then .TCons 0#u64 0#u64 (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 .TNil))
  else if m = 1 then .TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 .TNil))
  else .TCons 1#u64 (mkU64 (m - 2)) (.TCons 1#u64 (mkU64 (m - 1)) (.TCons 1#u64 (mkU64 m) .TNil))

def rStateFor (m : Nat) : CertStateG U64 :=
  { tip_id := toHashG (hOf m)
    tip_slot := mkU64 m
    tip_height := mkU64 m
    tail := rTailFor m }

def rFloorVal (m i : Nat) : U64 :=
  if i ≤ m % 4 then mkU64 (m / 4)
  else if m < 4 then 0#u64 else mkU64 (m / 4 - 1)

def rFloorsFor (m : Nat) : FloorsG U64 :=
  .FCons (rFloorVal m 0) (.FCons (rFloorVal m 1) (.FCons (rFloorVal m 2) (.FCons (rFloorVal m 3) .FNil)))

def wCryptoD : CryptoD Nat :=
  { CryptoInst :=
      { verify := fun c key b sig =>
          ok (eqHash key (hOf b.key_index.val) &&
            ((decide (b.slot = 0#u64) && eqHash sig (hOf 0)) ||
             (decide (b.slot ≠ 0#u64) && (eqHash sig (hOf c) && decide (c = 1 ∨ c = 2)))))
        key_for := fun _ _ j => ok (hOf j.val)
        sign := fun c _ _ => ok (hOf c)
        cert_verify := fun c cert =>
          ok ((decide (c = 1) && (eqHash cert (hOf 4) || eqHash cert (hOf 998))) ||
              (decide (c = 2) && eqHash cert (hOf 999)))
        cert_claim := fun _ cert => ok (rClaimFast cert.a.val) }
    block_id := fun _ s _ _ _ _ _ => ok (hOf s.val)
    cert_tip_sig := fun c _ => ok (hOf c)
    cert_state := fun _ cert => ok (rStateFor cert.a.val)
    cert_floors_state := fun _ cert => ok (rFloorsFor cert.a.val)
    cert_gen := fun _ cert => ok (mkU64 (cert.a.val / 4)) }

theorem hOf_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : hOf a = hOf b) : a = b := by
  have ha0 : (hOf a).a.val = a := mkU64_val ha
  have hb0 : (hOf b).a.val = b := mkU64_val hb
  have heq : (hOf a).a.val = (hOf b).a.val := congrArg UScalar.val (congrArg Hash.a h)
  omega

theorem hashToNat_hOf {a : Nat} (ha : a < 2 ^ 64) : hashToNat (hOf a) = a := by
  simp [hashToNat, hOf, mkU64_val ha]

theorem toModelBlock_rBlk (s : Nat) (hs : s < 2 ^ 64) :
    toModelBlock (rBlk s) = MoltPetit.Model.wBlk s := by
  cases s with
  | zero =>
    simp [toModelBlock, rBlk, MoltPetit.Model.wBlk, hashToNat_hOf hs, mkU64_zero]
  | succ k =>
    have hslot : (mkU64 (k + 1)).val = k + 1 := mkU64_val hs
    have hki : (mkU64 ((k + 1) / 4)).val = (k + 1) / 4 :=
      mkU64_val ((Nat.div_le_self (k + 1) 4).trans_lt hs)
    have hk1 : (rBlk (k + 1)).prev = some (hOf k) := rfl
    simp [toModelBlock, rBlk, MoltPetit.Model.wBlk, hslot, hki,
      hashToNat_hOf (by decide : 0 < 2 ^ 64),
      hashToNat_hOf hs, hashToNat_hOf (by omega : k < 2 ^ 64)]

theorem rBs_succ (m : Nat) : rBs (m + 1) = rBs m ++ [rBlk (m + 1)] := by
  simp [rBs, List.range_succ]

theorem rPairs_fst (tag m : Nat) : (rPairs tag m).map Prod.fst = rBs m := by
  simp [rPairs, List.map_map, Function.comp_def]

theorem map_toModelBlock_rG_rBs (m : Nat) (hm : m < 2 ^ 64) :
    (rG :: rBs m).map toModelBlock = MoltPetit.Model.wChain m := by
  induction m with
  | zero =>
    simpa [rG, rBs, MoltPetit.Model.wChain, MoltPetit.Model.wG] using toModelBlock_rBlk 0 hm
  | succ m ih =>
    rw [rBs_succ, ← List.cons_append, List.map_append, ih (by omega), MoltPetit.Model.wChain_succ]
    simp [toModelBlock_rBlk (m + 1) hm]

theorem fullChain_rPairs_singleton (tag m : Nat) (hm : m + 1 < 2 ^ 64) :
    fullChain rG (rPairs tag m) (.Cons (rBlk (m + 1)) .Nil) = MoltPetit.Model.wChain (m + 1) := by
  unfold fullChain
  rw [rPairs_fst, map_toModelBlock_rG_rBs m (by omega), toModelChain, toModelChain,
    toModelBlock_rBlk (m + 1) hm, MoltPetit.Model.wChain_succ]

theorem rClaimFast_toModel (m : Nat) (hm : m < 2 ^ 64) :
    toModelClaim (rClaimFast m) = MoltPetit.Model.wClaim m := by
  rw [← MoltPetit.Model.wClaimFast_eq m]
  have hslot : (mkU64 m).val = m := mkU64_val hm
  have hTail : toModelChain (toRustChain (MoltPetit.Model.wTail m)) = MoltPetit.Model.wTail m := by
    cases m with
    | zero =>
      simp [MoltPetit.Model.wTail, toRustChain, toModelChain, MoltPetit.Model.wBlk,
        toModelBlock_rBlk 0 hm]
    | succ m1 =>
      cases m1 with
      | zero =>
        simp [MoltPetit.Model.wTail, toRustChain, toModelChain, MoltPetit.Model.wBlk,
          toModelBlock_rBlk 0 (by omega), toModelBlock_rBlk 1 hm]
      | succ k =>
        simp [MoltPetit.Model.wTail, toRustChain, toModelChain, MoltPetit.Model.wBlk,
          toModelBlock_rBlk _ (by omega : k < 2 ^ 64),
          toModelBlock_rBlk _ (by omega : k + 1 < 2 ^ 64),
          toModelBlock_rBlk _ hm]
  simp [toModelClaim, rClaimFast, hashToNat_hOf hm, hslot, hTail, MoltPetit.Model.wClaimFast]

theorem rG_cert_ok : cert_genesis_ok_be UB () (toBlockG rG) = ok true := by
  simp [rG, rBlk, hOf, mkU64_zero, toBlockG, cert_genesis_ok_be, genesis_ok_be,
    U64Backend.Insts.Molt_petitBackendU64Bool.zero,
    U64Backend.Insts.Molt_petitBackendU64Bool.eq,
    U64Backend.Insts.Molt_petitBackendU64Bool.bool_const,
    U64Backend.Insts.Molt_petitBackendU64Bool.not,
    U64Backend.Insts.Molt_petitBackendU64Bool.and, bind_tc_ok]

theorem hQuorum4 : quorum 4#u64 = ok 3#u64 := by
  rw [quorum]
  have ha : (4#u64 + 4#u64 : Result U64) = ok 8#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 4#u64) (y := 4#u64) (by change 4 + 4 < 2 ^ 64; omega)
    rw [hx]; exact congrArg ok (UScalar.eq_of_val_eq hxv)
  have hb : (8#u64 + 2#u64 : Result U64) = ok 10#u64 := by
    obtain ⟨x, hx, hxv⟩ := u64_add_ok (x := 8#u64) (y := 2#u64) (by change 8 + 2 < 2 ^ 64; omega)
    rw [hx]; exact congrArg ok (UScalar.eq_of_val_eq hxv)
  have hc : (10#u64 / 3#u64 : Result U64) = ok 3#u64 := by
    obtain ⟨z, hz, hzv⟩ := UScalar.div_spec 10#u64 (y := 3#u64) (by decide)
    rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq hzv)
  rw [ha, bind_tc_ok, hb, bind_tc_ok, hc]

theorem producer_for_slot_rBlk (s : Nat) (hs : s < 2 ^ 64) :
    producer_for_slot 4#u64 (rBlk s).slot = ok (mkU64 (s % 4)) := by
  obtain ⟨z, hz, hzv⟩ := ubk_rem (rBlk s).slot 4#u64 (by decide)
  have hrem : (rBlk s).slot % 4#u64 = ok z := hz
  have hslot : (rBlk s).slot.val = s := mkU64_val hs
  have h4 : (4#u64).val = 4 := rfl
  have hz_eq : z = mkU64 (s % 4) := eq_mkU64 (by rw [hzv, hslot, h4]) (by omega)
  subst hz_eq
  simpa [producer_for_slot] using hrem

theorem rSigOn_rBlk (c s : Nat) (hc : c = 1 ∨ c = 2) (hs : s < 2 ^ 64) :
    SigOn wCryptoD.CryptoInst c 4#u64 (rBlk s) (if s = 0 then hOf 0 else hOf c) := by
  refine ⟨mkU64 (s % 4), hOf (s / 4), producer_for_slot_rBlk s hs, ?_, ?_⟩
  · have hki : (rBlk s).key_index.val = s / 4 := mkU64_val ((Nat.div_le_self s 4).trans_lt hs)
    simp [wCryptoD, hki]
  · cases s with
    | zero =>
      dsimp [wCryptoD, rBlk]
      simp only [mkU64_zero, ok.injEq, Bool.and_eq_true, Bool.or_eq_true, eqHash_iff,
        decide_eq_true_eq]
      simp
    | succ k =>
      have hne : (rBlk (k + 1)).slot ≠ 0#u64 := by
        intro heq
        have hval := congrArg UScalar.val heq
        rw [show (rBlk (k + 1)).slot = mkU64 (k + 1) from rfl, mkU64_val hs] at hval
        exact Nat.succ_ne_zero k hval
      dsimp [wCryptoD]
      simp only [ok.injEq, Bool.and_eq_true, Bool.or_eq_true, eqHash_iff, decide_eq_true_eq]
      exact ⟨congrArg hOf (mkU64_val ((Nat.div_le_self (k + 1) 4).trans_lt hs)).symm,
        Or.inr ⟨hne, trivial, hc⟩⟩

theorem wFormedFrom_rBlk (c s : Nat) (hc : c = 1 ∨ c = 2) (hs : s < 2 ^ 64) :
    FormedFrom wCryptoD c 4#u64 rG (rBlk s) := by
  induction s with
  | zero => exact FormedFrom.genesis
  | succ k ih =>
    refine FormedFrom.step (sp := if k = 0 then hOf 0 else hOf c)
      (ih (by omega)) (rSigOn_rBlk c k hc (by omega)) rfl ?_
    simp [wCryptoD, rBlk, mkU64_val hs]

theorem rBlk_rustSigned (c s : Nat) (hc : c = 1 ∨ c = 2) (hs : s < 2 ^ 64) :
    RustSigned wCryptoD.CryptoInst c 4#u64 (MoltPetit.Model.wBlk s) := by
  obtain ⟨i, key, hi, hkf, hv⟩ := rSigOn_rBlk c s hc hs
  exact ⟨rBlk s, i, key, if s = 0 then hOf 0 else hOf c, toModelBlock_rBlk s hs, hi, hkf, hv⟩

theorem rBlk_dSigned (c s : Nat) (hc : c = 1 ∨ c = 2) (hs : s < 2 ^ 64) :
    DSigned wCryptoD c 4#u64 rG (MoltPetit.Model.wBlk s) :=
  ⟨rBlk_rustSigned c s hc hs, ⟨rBlk s, toModelBlock_rBlk s hs, wFormedFrom_rBlk c s hc hs⟩⟩

theorem sigHist_aux (c : Nat) (hc : c = 1 ∨ c = 2) :
    ∀ (len k : Nat), 1 ≤ len → k + len < 2 ^ 64 →
      SigHist wCryptoD c 4#u64 (if k = 0 then hOf 0 else hOf c)
        ((List.range len).map fun i => (rBlk (k + i + 1), hOf c)) (hOf c) := by
  intro len
  induction len with
  | zero => intro _ h1 _; omega
  | succ len ih =>
    intro k _ hbd
    cases len with
    | zero =>
      have hk1 : (rBlk (k + 0 + 1)).slot.val = k + 1 := mkU64_val hbd
      rw [show 0 + 1 = 1 from rfl, List.range_one, List.map_singleton]
      dsimp [SigHist]
      refine ⟨?_, ?_, rfl⟩
      · simpa using rSigOn_rBlk c (k + 1) hc hbd
      · dsimp [wCryptoD]; rw [hk1]; rfl
    | succ len' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def]
      have hTailEq : (List.range (len' + 1)).map (fun x => (rBlk (k + (x + 1) + 1), hOf c)) =
          (List.range (len' + 1)).map (fun i => (rBlk ((k + 1) + i + 1), hOf c)) := by
        congr 1; funext x; ring_nf
      have hk1 : (rBlk (k + 1)).slot.val = k + 1 := mkU64_val (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simpa using rSigOn_rBlk c (k + 1) hc (by omega)
      · dsimp [wCryptoD]; rw [hk1]; rfl
      · rw [hTailEq]
        have hSub := ih (k + 1) (by omega) (by omega)
        simpa using hSub

theorem sigHist_rPairs (c m : Nat) (hc : c = 1 ∨ c = 2) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 64) :
    SigHist wCryptoD c 4#u64 (hOf 0) (rPairs c m) (hOf c) := by
  have hEq : rPairs c m = (List.range m).map (fun i => (rBlk (0 + i + 1), hOf c)) := by
    simp [rPairs, rBs, List.map_map]
  rw [hEq]
  simpa using sigHist_aux c hc m 0 hm1 (by omega)

theorem tail_push_be_always_ok (t : TailG U64) (f s : U64) :
    ∃ r, tail_push_be UB.coremarkerCopyInst t f s = ok r := by
  induction t with
  | TNil =>
    rw [tail_push_be.eq_def]
    exact ⟨_, rfl⟩
  | TCons f0 s0 tl ih =>
    rw [tail_push_be.eq_def]
    obtain ⟨r, hr⟩ := ih
    simp only [hr, bind_tc_ok]
    exact ⟨_, rfl⟩

theorem cert_next_tail_be_always_ok (t : TailG U64) (s : U64) :
    ∃ r, cert_next_tail_be UB () t s = ok r := by
  cases t with
  | TNil => exact ⟨_, rfl⟩
  | TCons _ _ tl => exact tail_push_be_always_ok tl _ s

theorem cert_next_tail_be_rTail (m : Nat) (hm : m + 1 < 2 ^ 64) :
    cert_next_tail_be UB () (rTailFor m) (mkU64 (m + 1)) = ok (rTailFor (m + 1)) := by
  cases m with
  | zero =>
    simp [cert_next_tail_be, rTailFor, tail_push_be.eq_def,
      U64Backend.Insts.Molt_petitBackendU64Bool.one, mkU64_one, bind_tc_ok]
  | succ k =>
    cases k with
    | zero =>
      simp [cert_next_tail_be, rTailFor, tail_push_be.eq_def,
        U64Backend.Insts.Molt_petitBackendU64Bool.one, mkU64_zero, mkU64_one, mkU64_two, bind_tc_ok]
    | succ j =>
      simp [cert_next_tail_be, rTailFor, tail_push_be.eq_def,
        U64Backend.Insts.Molt_petitBackendU64Bool.one, bind_tc_ok]

def execTailState (st : CertStateG U64) : List Block → CertStateG U64
  | [] => st
  | b :: bs =>
    match cert_next_tail_be UB () st.tail b.slot with
    | ok t' => execTailState (stepState b t') bs
    | _ => st

theorem execTailState_append (st : CertStateG U64) (xs : List Block) (b : Block) :
    execTailState st (xs ++ [b]) =
      match cert_next_tail_be UB () (execTailState st xs).tail b.slot with
      | ok t' => stepState b t'
      | _ => execTailState st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    dsimp [execTailState]
    obtain ⟨t', ht'⟩ := cert_next_tail_be_always_ok st.tail x.slot
    rw [ht']
    exact ih (stepState x t')

theorem execTailState_rBs (m : Nat) (hm : m < 2 ^ 64) :
    execTailState (genesisState 4 rG) (rBs m) = rStateFor m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rBs_succ, execTailState_append, ih (by omega)]
    dsimp [rStateFor]
    rw [show (rBlk (m + 1)).slot = mkU64 (m + 1) from rfl, cert_next_tail_be_rTail m hm]
    rfl

theorem floors_bump_eq_of_four {a b : FloorsG U64} (ha : floorsLen a = 4) (hb : floorsLen b = 4)
    (hEq : ∀ k < 4, floorsFun a k = floorsFun b k) : a = b := by
  cases a with
  | FNil => simp [floorsLen] at ha
  | FCons a0 a1 =>
    cases a1 with
    | FNil => simp [floorsLen] at ha
    | FCons a1 a2 =>
      cases a2 with
      | FNil => simp [floorsLen] at ha
      | FCons a2 a3 =>
        cases a3 with
        | FNil => simp [floorsLen] at ha
        | FCons a3 a4 =>
          cases a4 with
          | FCons _ _ => simp [floorsLen] at ha
          | FNil =>
            cases b with
            | FNil => simp [floorsLen] at hb
            | FCons b0 b1 =>
              cases b1 with
              | FNil => simp [floorsLen] at hb
              | FCons b1 b2 =>
                cases b2 with
                | FNil => simp [floorsLen] at hb
                | FCons b2 b3 =>
                  cases b3 with
                  | FNil => simp [floorsLen] at hb
                  | FCons b3 b4 =>
                    cases b4 with
                    | FCons _ _ => simp [floorsLen] at hb
                    | FNil =>
                      have h0 : a0 = b0 := UScalar.eq_of_val_eq (hEq 0 (by omega))
                      have h1 : a1 = b1 := UScalar.eq_of_val_eq (hEq 1 (by omega))
                      have h2 : a2 = b2 := UScalar.eq_of_val_eq (hEq 2 (by omega))
                      have h3 : a3 = b3 := UScalar.eq_of_val_eq (hEq 3 (by omega))
                      subst h0 h1 h2 h3
                      rfl

theorem rFloorVal_val (m i : Nat) (hm : m < 2 ^ 64) :
    (rFloorVal m i).val = if i ≤ m % 4 then m / 4 else if m < 4 then 0 else m / 4 - 1 := by
  have hm4 : m / 4 < 2 ^ 64 := (Nat.div_le_self m 4).trans_lt hm
  have hm4' : m / 4 - 1 < 2 ^ 64 := by omega
  unfold rFloorVal
  split_ifs
  · exact mkU64_val hm4
  · rfl
  · exact mkU64_val hm4'

theorem rFloorsFor_step (m : Nat) (hm : m + 1 < 2 ^ 64)
    {fl' : FloorsG U64}
    (hstep : cert_next_floors_be UBK () 4#u64 (rFloorsFor m) (toBlockG (rBlk (m + 1))) (rBlk (m + 1)).key_index = ok fl') :
    fl' = rFloorsFor (m + 1) := by
  have hrem := producer_for_slot_rBlk (m + 1) hm
  have hrem' : U64Backend.Insts.Molt_petitBackendKU64Bool.rem () (rBlk (m + 1)).slot 4#u64 =
      ok (mkU64 ((m + 1) % 4)) := by
    simpa [producer_for_slot] using hrem
  dsimp [cert_next_floors_be] at hstep
  rw [hrem'] at hstep
  simp only [bind_tc_ok] at hstep
  dsimp [UBK, UB, U64Backend.Insts.Molt_petitBackendU64Bool.zero] at hstep
  simp only [bind_tc_ok] at hstep
  obtain ⟨hlen, hfun⟩ := floors_bump_be_corr (rFloorsFor m) 0#u64 (mkU64 ((m + 1) % 4)) (rBlk (m + 1)).key_index fl' hstep
  have hlen4 : floorsLen (rFloorsFor m) = 4 := rfl
  have hlen4' : floorsLen (rFloorsFor (m + 1)) = 4 := rfl
  refine floors_bump_eq_of_four (hlen.trans hlen4) hlen4' ?_
  intro k hk
  rw [hfun k]
  have hpv : (mkU64 ((m + 1) % 4)).val = (m + 1) % 4 := mkU64_val (by omega)
  have hki : (rBlk (m + 1)).key_index.val = (m + 1) / 4 := mkU64_val ((Nat.div_le_self (m + 1) 4).trans_lt hm)
  have hfv : ∀ j < 4, floorsFun (rFloorsFor m) j = (rFloorVal m j).val := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hfv' : ∀ j < 4, floorsFun (rFloorsFor (m + 1)) j = (rFloorVal (m + 1) j).val := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hfv' k hk, hfv k hk, hpv, hki, rFloorVal_val m k (by omega), rFloorVal_val (m + 1) k hm]
  simp only [show (0#u64).val = 0 from rfl, hlen4, Nat.zero_add, hk, and_true]
  split_ifs <;> omega

theorem foldK_range_out :
    ∀ (m k : Nat) (st : CertStateG U64) (fl out : FloorsG U64),
      k + m < 2 ^ 64 →
      fl = rFloorsFor k →
      FoldK 4#u64 3#u64 st fl ((List.range m).map fun i => rBlk (k + i + 1)) out →
      out = rFloorsFor (k + m) := by
  intro m
  induction m with
  | zero =>
    intro k st fl out _ hfl hFold
    dsimp [List.range, List.map, FoldK] at hFold
    rw [hFold, hfl]
    rfl
  | succ m ih =>
    intro k st fl out hbd hfl hFold
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hFold
    simp only [Function.comp_def] at hFold
    dsimp [FoldK] at hFold
    rcases hFold with ⟨_, t', fl', _, hfl', hrest⟩
    have hflEq : fl' = rFloorsFor (k + 1) := by
      rw [hfl] at hfl'
      exact rFloorsFor_step k (by omega) hfl'
    have hTailEq : (List.range m).map (fun x => rBlk (k + (x + 1) + 1)) =
        (List.range m).map (fun i => rBlk ((k + 1) + i + 1)) := by
      congr 1; funext x; ring_nf
    rw [hTailEq] at hrest
    have ihRes := ih (k + 1) (stepState (rBlk (k + 0 + 1)) t') fl' out (by omega) hflEq hrest
    rw [show (k + 1) + m = k + (m + 1) by omega] at ihRes
    exact ihRes

theorem foldSchedOut_of_foldSched {n q era : U64} :
    ∀ {st : CertStateG U64} {bs : List Block},
      FoldSched n q era st bs → FoldSchedOut n q era st bs (execTailState st bs) := by
  intro st bs
  induction bs generalizing st with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    rcases h with ⟨hstep, t', ht', hrest⟩
    refine ⟨hstep, t', ht', ?_⟩
    have hExec : execTailState st (b :: bs) = execTailState (stepState b t') bs := by
      simp [execTailState, ht']
    rw [hExec]
    exact ih hrest

theorem foldLockOut_of_foldLock {n q : U64} :
    ∀ {st : CertStateG U64} {g : U64} {bs : List Block},
      FoldLock n q st g bs →
      FoldLockOut n q st g bs (execTailState st bs)
        (match bs.getLast? with | none => g | some b => b.key_index) := by
  intro st g bs
  induction bs generalizing st g with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    intro h
    rcases h with ⟨hstep, t', ht', hrest⟩
    refine ⟨hstep, t', ht', ?_⟩
    have hExec : execTailState st (b :: bs) = execTailState (stepState b t') bs := by
      simp [execTailState, ht']
    rw [hExec]
    cases bs with
    | nil => simpa using ih hrest
    | cons b2 bs2 => simpa [List.getLast?_cons_cons] using ih hrest

theorem foldKOut_of_foldK {n q : U64} :
    ∀ {st : CertStateG U64} {fl : FloorsG U64} {bs : List Block} {out : FloorsG U64},
      FoldK n q st fl bs out →
      FoldKOut n q st fl bs (execTailState st bs) out := by
  intro st fl bs
  induction bs generalizing st fl with
  | nil =>
    intro out h
    exact ⟨rfl, h⟩
  | cons b bs ih =>
    intro out h
    rcases h with ⟨hstep, t', fl', ht', hfl', hrest⟩
    have hExec : execTailState st (b :: bs) = execTailState (stepState b t') bs := by
      simp [execTailState, ht']
    rw [hExec]
    exact ⟨hstep, t', fl', ht', hfl', ih hrest⟩

theorem rBs_bound (m : Nat) (hm : m < 2 ^ 62) :
    ∀ b ∈ rG :: rBs m, b.slot.val < 2 ^ 62 ∧ b.height.val < 2 ^ 62 := by
  intro b hb
  have hbM : toModelBlock b ∈ MoltPetit.Model.wChain m := by
    rw [← map_toModelBlock_rG_rBs m (by omega)]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  rcases MoltPetit.Model.wChain_mem_iff.mp hbM with ⟨s, hsm, hEq⟩
  have hsl : (toModelBlock b).slot = s := by rw [hEq]; rfl
  have hht : (toModelBlock b).height = s := by rw [hEq]; rfl
  exact ⟨by dsimp [toModelBlock] at hsl; omega, by dsimp [toModelBlock] at hht; omega⟩

theorem rAttestsK_ok (c m : Nat) (hc : c = 1 ∨ c = 2) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 62) :
    AttestsK wCryptoD c 4#u64 3#u64 rG (hOf 0) (rPairs c m) (rStateFor m) (rFloorsFor m) (hOf c) := by
  refine ⟨sigHist_rPairs c m hc hm1 (by omega), ?_⟩
  have hVk : MoltPetit.Model.validChainK (4#u64).val ((rG :: rBs m).map toModelBlock) = true := by
    rw [map_toModelBlock_rG_rBs m (by omega)]
    exact MoltPetit.Model.wChain_validChainK m
  obtain ⟨out, hFoldK⟩ := cert_fold_k_complete (n := 4#u64) (q := 3#u64) (G := rG) (bs := rBs m)
    (by decide) (by decide) hQuorum4 (rBs_bound m hm2) rG_cert_ok hVk
  have hOutEq : out = rFloorsFor m := by
    have hEq := foldK_range_out m 0 (genesisState 4 rG) (initFloors 4 rG.key_index) out (by omega) rfl
      (by simpa [rBs] using hFoldK)
    simpa using hEq
  subst hOutEq
  have hOut := foldKOut_of_foldK hFoldK
  rw [show (4#u64).val = 4 from rfl, execTailState_rBs m (by omega)] at hOut
  rw [rPairs_fst]
  exact hOut

theorem rAttestsSched_ok (c m : Nat) (hc : c = 1 ∨ c = 2) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 62) :
    AttestsSched wCryptoD c 4#u64 3#u64 4#u64 rG (hOf 0) (rPairs c m) (rStateFor m) (hOf c) := by
  refine ⟨sigHist_rPairs c m hc hm1 (by omega), ?_⟩
  have hV : MoltPetit.Model.validChain (4#u64).val ((rG :: rBs m).map toModelBlock) = true := by
    rw [map_toModelBlock_rG_rBs m (by omega)]
    exact MoltPetit.Model.wChain_validChain m
  have hPin : ∀ b ∈ rBs m, b.slot.val / (4#u64).val ≤ b.key_index.val := by
    intro b hb
    simp only [rBs, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨i, hi, rfl⟩
    simp [rBlk, mkU64_val (by omega : i + 1 < 2 ^ 64), mkU64_val (by omega : (i + 1) / 4 < 2 ^ 64)]
  have hFoldS := cert_fold_sched_complete (n := 4#u64) (q := 3#u64) (era := 4#u64) (G := rG) (bs := rBs m)
    (by decide) (by decide) hQuorum4 (by decide) (rBs_bound m hm2) rG_cert_ok hV hPin
  have hOut := foldSchedOut_of_foldSched hFoldS
  rw [show (4#u64).val = 4 from rfl, execTailState_rBs m (by omega)] at hOut
  rw [rPairs_fst]
  exact hOut

theorem rAttestsLock_ok (c m : Nat) (hc : c = 1 ∨ c = 2) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 62) :
    AttestsLock wCryptoD c 4#u64 3#u64 rG (hOf 0) (rPairs c m) (rStateFor m) (mkU64 (m / 4)) (hOf c) := by
  refine ⟨sigHist_rPairs c m hc hm1 (by omega), ?_⟩
  have hV : MoltPetit.Model.validChain (4#u64).val ((rG :: rBs m).map toModelBlock) = true := by
    rw [map_toModelBlock_rG_rBs m (by omega)]
    exact MoltPetit.Model.wChain_validChain m
  have hLock : MoltPetit.Model.lockstepOk (4#u64).val ((rG :: rBs m).map toModelBlock) = true := by
    rw [map_toModelBlock_rG_rBs m (by omega)]
    exact MoltPetit.Model.wChain_lockstepOk m
  have hFoldL := cert_fold_lock_complete (n := 4#u64) (q := 3#u64) (G := rG) (bs := rBs m)
    (by decide) (by decide) hQuorum4 (rBs_bound m hm2) rG_cert_ok hV hLock
  have hOut := foldLockOut_of_foldLock hFoldL
  have hLast : (match (rBs m).getLast? with | none => rG.key_index | some b => b.key_index) =
      mkU64 (m / 4) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [rBs_succ, List.getLast?_append]
    rfl
  rw [show (4#u64).val = 4 from rfl, execTailState_rBs m (by omega), hLast] at hOut
  rw [rPairs_fst]
  exact hOut

theorem rAttestsCore_ok (c m : Nat) (hc : c = 1 ∨ c = 2) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 62) :
    AttestsCore wCryptoD c 4#u64 3#u64 rG (hOf 0) (rPairs c m) (rStateFor m) (hOf c) :=
  attestsSched_core (rAttestsSched_ok c m hc hm1 hm2)

theorem wCryptoD_exec :
    MoltPetit.Model.SigningExecutionOn
      (fun B => DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B)
      MoltPetit.Model.wExposed MoltPetit.Model.wLog (toModelBlock rG) := by
  simpa [toModelBlock_rBlk 0 (by omega)] using MoltPetit.Model.wExec _

theorem wCryptoD_clock :
    MoltPetit.Model.HonestClockOn
      (fun B => DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B)
      0 MoltPetit.Model.wExposed MoltPetit.Model.wLog :=
  MoltPetit.Model.wClock _

theorem wCryptoD_lag :
    MoltPetit.Model.HonestLagOn
      (fun B => DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B)
      0 MoltPetit.Model.wExposed MoltPetit.Model.wLog (toModelBlock rG) := by
  simpa [toModelBlock_rBlk 0 (by omega)] using MoltPetit.Model.wLag _

/-! ## Generic Validator Checks for `m ∈ {4, 998, 999}` -/

theorem rStrip_ok (c m : Nat) :
    strip_sigs (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok (.Cons (rBlk (m + 1)) .Nil) := by
  rw [strip_sigs]
  have hnil : strip_sigs .SNil = ok .Nil := by rw [strip_sigs]
  rw [hnil, bind_tc_ok]

theorem rSigsOk_ok (c m : Nat) (hc : c = 1 ∨ c = 2) (hm : m + 1 < 2 ^ 64) :
    sigs_ok wCryptoD.CryptoInst 4#u64 c (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  rw [sigs_ok]
  obtain ⟨i, key, hProd, hKey, hVer⟩ := rSigOn_rBlk c (m + 1) hc hm
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hVer
  have hnil : sigs_ok wCryptoD.CryptoInst 4#u64 c .SNil = ok true := by rw [sigs_ok]
  simp only [hProd, hKey, hVer, ↓reduceIte, bind_tc_ok, hnil]

theorem rIdsOk_ok (c m : Nat) (hm : m + 1 < 2 ^ 64) :
    ids_ok wCryptoD c (some (hOf c)) (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  rw [ids_ok]
  have hBid : wCryptoD.block_id c (rBlk (m + 1)).slot (rBlk (m + 1)).height (rBlk (m + 1)).prev
      (some (hOf c)) (rBlk (m + 1)).contents_hash (rBlk (m + 1)).key_index = ok (rBlk (m + 1)).id := by
    dsimp [wCryptoD, rBlk]
    rw [mkU64_val hm]
  have hEq : hash_eq (rBlk (m + 1)).id (rBlk (m + 1)).id = ok true := by
    simp [hash_eq_iff]
  have hnil : ids_ok wCryptoD c (some (hOf c)) .SNil = ok true := by rw [ids_ok]
  simp only [hBid, hEq, ↓reduceIte, bind_tc_ok, hnil]

theorem rTipSlot_ok (m : Nat) (hm : m + 1 < 2 ^ 64) :
    tip_slot_from (mkU64 m) (.Cons (rBlk (m + 1)) .Nil) = ok (mkU64 (m + 1)) := by
  obtain ⟨r, hr, hrv⟩ := tip_slot_from_total (.Cons (rBlk (m + 1)) .Nil) (mkU64 m)
  have hr_eq : r = mkU64 (m + 1) := eq_mkU64 (by
    simp only [toModelChain, List.getLast?_singleton, toModelBlock_rBlk (m + 1) hm] at hrv
    exact hrv) hm
  rwa [← hr_eq]

theorem rCertVerify_ok (c m : Nat) (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999)) :
    wCryptoD.CryptoInst.cert_verify c (hOf m) = ok true := by
  rcases hSpec with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp [wCryptoD]; simp only [ok.injEq, Bool.and_eq_true, Bool.or_eq_true, eqHash_iff,
      decide_eq_true_eq]; simp)

theorem rValidateSuffix_model_ok (m : Nat) (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60)
    (cl : molt_petit.CertClaim)
    (hModel : toModelClaim cl = MoltPetit.Model.wClaim m) :
    validate_suffix 4#u64 cl (.Cons (rBlk (m + 1)) .Nil) = ok true := by
  have hm_u : m + 1 < 2 ^ 64 := by omega
  have hStripM : toModelChain (.Cons (rBlk (m + 1)) .Nil) =
      MoltPetit.Model.stripSigs (toModelSignedChain (.SCons (rBlk (m + 1)) (hOf 1) .SNil)) := by
    simp [toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs]
  have hOv : SuffixNoOverflow 4#u64 (toModelClaim cl)
      (toModelSignedChain (.SCons (rBlk (m + 1)) (hOf 1) .SNil)) := by
    rw [hModel]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc (MoltPetit.Model.wClaim m).tail.length +
            (toModelSignedChain (.SCons (rBlk (m + 1)) (hOf 1) .SNil)).length
          ≤ (MoltPetit.Model.wChain m).length + 1 :=
            Nat.add_le_add_right (List.length_filter_le _ _) 1
        _ ≤ U64.max := by rw [MoltPetit.Model.wChain_len]; scalar_tac
    · dsimp [MoltPetit.Model.wClaim]; scalar_tac
    · dsimp [MoltPetit.Model.wClaim]; scalar_tac
    · intro b hb
      dsimp [MoltPetit.Model.wClaim] at hb
      rw [List.mem_filter, MoltPetit.Model.wChain_mem_iff] at hb
      rcases hb.1 with ⟨s, hsm, rfl⟩
      dsimp [MoltPetit.Model.wBlk]
      scalar_tac
    · intro sb hsb
      simp only [toModelSignedChain, List.mem_cons, List.not_mem_nil, or_false] at hsb
      subst hsb
      rw [toModelBlock_rBlk (m + 1) hm_u]
      dsimp [MoltPetit.Model.wBlk]; scalar_tac
  have hEq := validate_suffix_eq (n := 4#u64) (by scalar_tac) (by scalar_tac) hStripM hOv
  rw [hEq, hModel]
  have hD0 : decide ((MoltPetit.Model.wBlk (m + 1)).height = (MoltPetit.Model.wClaim m).tipHeight + 1 ∧
      (MoltPetit.Model.wClaim m).tipSlot < (MoltPetit.Model.wBlk (m + 1)).slot ∧
      (MoltPetit.Model.wBlk (m + 1)).prev = some (MoltPetit.Model.wClaim m).tipId) = true := by
    simp [MoltPetit.Model.wClaim, MoltPetit.Model.wBlk]
  have hL0 : MoltPetit.Model.linksOk [MoltPetit.Model.wBlk (m + 1)] = true := rfl
  simp only [toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons, List.map_nil,
    toModelBlock_rBlk (m + 1) hm_u, ok.injEq]
  simp only [List.getLast?_singleton, hD0, hL0, Bool.true_and, List.all_eq_true, List.mem_range]
  intro d hd
  dsimp [MoltPetit.Model.wClaim, MoltPetit.Model.wBlk] at hd ⊢
  rw [show (4#u64).val = 4 from rfl] at hd ⊢
  unfold MoltPetit.Model.windowDense
  rw [decide_eq_true_eq]
  exact MoltPetit.Model.windowCount_extend_ge m _ (by omega) (by omega)

def rStateTailBlock (s : Nat) : Block :=
  { slot := mkU64 s, height := 0#u64, prev := none,
    id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
    contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }

def rStateClaim (m : Nat) : CertClaim :=
  { tip_id := hOf m
    tip_slot := mkU64 m
    tip_height := mkU64 m
    tail := .Cons (rStateTailBlock (m - 2))
      (.Cons (rStateTailBlock (m - 1)) (.Cons (rStateTailBlock m) .Nil)) }

theorem rClaimOfState_ok (m : Nat) (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) :
    claim_of_state 4#u64 (rStateFor m) = ok (rStateClaim m) := by
  have hm_u : m < 2 ^ 64 := by omega
  have hm1_u : m - 1 < 2 ^ 64 := by omega
  have hm2_u : m - 2 < 2 ^ 64 := by omega
  have hm2' : m ≠ 0 ∧ m ≠ 1 := ⟨by omega, by omega⟩
  obtain ⟨s2, hs2, hs2v⟩ := u64_add_ok (x := (rStateFor m).tip_slot) (y := 2#u64) (by
    dsimp [rStateFor]; rw [mkU64_val hm_u]; scalar_tac)
  have hs2_val : s2.val = m + 2 := by rw [hs2v]; dsimp [rStateFor]; rw [mkU64_val hm_u]; rfl
  obtain ⟨lo, hlo, hlov⟩ := u64_sub_ok (x := s2) (y := 4#u64) (by
    change 4 ≤ s2.val; rw [hs2_val]; omega)
  have hlo_val : lo.val = m - 2 := by rw [hlov, hs2_val]; rfl
  have hlo_eq : lo = mkU64 (m - 2) := eq_mkU64 hlo_val hm2_u
  subst hlo_eq
  have hNotLt : ¬ (4#u64 > s2) := by
    intro hlt
    have hlt' : s2.val < 4 := hlt
    rw [hs2_val] at hlt'
    omega
  have hTail : tail_of_buffer (rTailFor m) (mkU64 (m - 2)) =
      ok (.Cons (rStateTailBlock (m - 2))
        (.Cons (rStateTailBlock (m - 1)) (.Cons (rStateTailBlock m) .Nil))) := by
    have hLe0 : mkU64 (m - 2) ≤ mkU64 m := by
      change (mkU64 (m - 2)).val ≤ (mkU64 m).val
      rw [mkU64_val hm2_u, mkU64_val hm_u]; omega
    have hLe1 : mkU64 (m - 2) ≤ mkU64 (m - 1) := by
      change (mkU64 (m - 2)).val ≤ (mkU64 (m - 1)).val
      rw [mkU64_val hm2_u, mkU64_val hm1_u]; omega
    have h3 : tail_of_buffer (.TCons 1#u64 (mkU64 m) .TNil) (mkU64 (m - 2)) =
        ok (.Cons (rStateTailBlock m) .Nil) := by
      rw [tail_of_buffer.eq_def]
      dsimp only
      rw [show tail_of_buffer .TNil (mkU64 (m - 2)) = ok .Nil by rw [tail_of_buffer.eq_def]]
      simp [hLe0, rStateTailBlock]
    have h2 : tail_of_buffer (.TCons 1#u64 (mkU64 (m - 1)) (.TCons 1#u64 (mkU64 m) .TNil)) (mkU64 (m - 2)) =
        ok (.Cons (rStateTailBlock (m - 1)) (.Cons (rStateTailBlock m) .Nil)) := by
      rw [tail_of_buffer.eq_def]
      dsimp only
      rw [h3]
      simp [hLe1, rStateTailBlock]
    have hrT : rTailFor m = .TCons 1#u64 (mkU64 (m - 2))
        (.TCons 1#u64 (mkU64 (m - 1)) (.TCons 1#u64 (mkU64 m) .TNil)) := by
      simp [rTailFor, hm2'.1, hm2'.2]
    rw [hrT, tail_of_buffer.eq_def]
    dsimp only
    rw [h2]
    simp [rStateTailBlock]
  have hs2' : mkU64 m + 2#u64 = ok s2 := hs2
  have hSfx : suffix_lo 4#u64 (mkU64 m) = ok (mkU64 (m - 2)) := by
    rw [suffix_lo, hs2', bind_tc_ok, if_neg hNotLt, hlo]
  rw [claim_of_state]
  dsimp [rStateFor]
  rw [hSfx, bind_tc_ok, hTail, bind_tc_ok]
  rfl

theorem rValidateSuffix_state_ok (m : Nat) (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) :
    validate_suffix 4#u64 (rStateClaim m) (.Cons (rBlk (m + 1)) .Nil) = ok true := by
  have hm_u : m < 2 ^ 64 := by omega
  have hm1_u : m - 1 < 2 ^ 64 := by omega
  have hm2_u : m - 2 < 2 ^ 64 := by omega
  have hms_u : m + 1 < 2 ^ 64 := by omega
  let mTail : MoltPetit.Model.Chain :=
    [{ slot := m - 2, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 },
     { slot := m - 1, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 },
     { slot := m, height := 0, prev := none, id := 0, contentsHash := 0, keyIndex := 0 }]
  let mCl : MoltPetit.Model.CertClaim :=
    { tipId := m, tipSlot := m, tipHeight := m, tail := mTail }
  have hModel : toModelClaim (rStateClaim m) = mCl := by
    simp [rStateClaim, rStateTailBlock, toModelClaim, toModelChain, toModelBlock,
      hashToNat, hOf, mkU64_val hm_u, mkU64_val hm1_u, mkU64_val hm2_u, mCl, mTail]
  have hStripM : toModelChain (.Cons (rBlk (m + 1)) .Nil) =
      MoltPetit.Model.stripSigs (toModelSignedChain (.SCons (rBlk (m + 1)) (hOf 1) .SNil)) := by
    simp [toModelSignedChain, toModelChain, MoltPetit.Model.stripSigs]
  have hOv : SuffixNoOverflow 4#u64 (toModelClaim (rStateClaim m))
      (toModelSignedChain (.SCons (rBlk (m + 1)) (hOf 1) .SNil)) := by
    rw [hModel]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [mCl, mTail, toModelSignedChain]; scalar_tac
    · dsimp [mCl]; scalar_tac
    · dsimp [mCl]; scalar_tac
    · intro b hb
      dsimp [mCl, mTail] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> scalar_tac
    · intro sb hsb
      simp only [toModelSignedChain, List.mem_cons, List.not_mem_nil, or_false] at hsb
      subst hsb
      rw [toModelBlock_rBlk (m + 1) hms_u]
      dsimp [MoltPetit.Model.wBlk]; scalar_tac
  have hEq := validate_suffix_eq (n := 4#u64) (by scalar_tac) (by scalar_tac) hStripM hOv
  rw [hEq, hModel]
  simp only [toModelSignedChain, MoltPetit.Model.stripSigs, List.map_cons, List.map_nil,
    toModelBlock_rBlk (m + 1) hms_u, ok.injEq, MoltPetit.Model.wBlk,
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hL0 : MoltPetit.Model.linksOk
      [{ slot := m + 1, height := m + 1, prev := some m, id := m + 1, contentsHash := 0, keyIndex := (m + 1) / 4 }] = true := rfl
  have hRng : (m + 1 + 2 - (4#u64).val) - (m + 2 - (4#u64).val) = 1 := by
    rw [show (4#u64).val = 4 from rfl]; omega
  dsimp only [mCl]
  have hRange1 : List.range 1 = [0] := rfl
  simp only [List.getLast?_singleton, hL0, hRng, hRange1,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp, ?_⟩
  rw [show (4#u64).val = 4 from rfl]
  unfold MoltPetit.Model.windowDense MoltPetit.Model.windowCount
  rw [decide_eq_true_eq]
  have hQ : MoltPetit.Model.quorum 4 = 3 := by decide
  rw [hQ]
  have hm2eq : m + 2 - 4 + 0 = m - 2 := by omega
  rw [hm2eq]
  simp [mTail, MoltPetit.Model.blockInWindow,
    show m - 2 ≤ m - 1 ∧ m - 1 < m - 2 + 4 by omega,
    show m - 2 ≤ m ∧ m < m - 2 + 4 by omega]

theorem rVC_ok (c m : Nat) (hc : c = 1 ∨ c = 2)
    (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999))
    (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) :
    validate_certified_chain wCryptoD.CryptoInst 4#u64 c
      (.CC (hOf m) (.SCons (rBlk (m + 1)) (hOf c) .SNil)) = ok true := by
  rw [validate_certified_chain]
  dsimp only [wCryptoD]
  have hCv : wCryptoD.CryptoInst.cert_verify c (hOf m) = ok true := rCertVerify_ok c m hSpec
  have hSt := rStrip_ok c m
  have hSg := rSigsOk_ok c m hc (by omega)
  have hSf := rValidateSuffix_model_ok m hm2 hm60 (rClaimFast (hOf m).a.val) (by
    rw [show (hOf m).a.val = m from mkU64_val (by omega)]
    exact rClaimFast_toModel m (by omega))
  dsimp only [wCryptoD] at hCv hSg
  simp only [hSt, hCv, hSg, hSf, ↓reduceIte, bind_tc_ok]

theorem rVD_ok (c m : Nat) (nw : U64) (hc : c = 1 ∨ c = 2)
    (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999))
    (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) (hnw_lo : m + 1 ≤ nw.val) (hnw_hi : nw.val ≤ m + 3) :
    validate_deployed wCryptoD 4#u64 nw 2#u64 0#u64 c
      (hOf m) (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  have hm_u : m < 2 ^ 64 := by omega
  have hm1_u : m + 1 < 2 ^ 64 := by omega
  rw [validate_deployed]
  dsimp only [wCryptoD]
  rw [show (hOf m).a.val = m from mkU64_val hm_u]
  have hCv : wCryptoD.CryptoInst.cert_verify c (hOf m) = ok true := rCertVerify_ok c m hSpec
  dsimp only [wCryptoD] at hCv
  have hcl := rClaimOfState_ok m hm2 hm60
  have hSt := rStrip_ok c m
  have hNil : is_nil (.Cons (rBlk (m + 1)) .Nil) = ok false := by rw [is_nil]
  have hTip : tip_slot_from (rStateFor m).tip_slot (.Cons (rBlk (m + 1)) .Nil) = ok (mkU64 (m + 1)) := by
    change tip_slot_from (mkU64 m) (.Cons (rBlk (m + 1)) .Nil) = ok (mkU64 (m + 1))
    exact rTipSlot_ok m hm1_u
  have hSg := rSigsOk_ok c m hc hm1_u
  dsimp only [wCryptoD] at hSg
  have hIds := rIdsOk_ok c m hm1_u
  dsimp only [wCryptoD] at hIds
  have hFut : future_ok nw 0#u64 (mkU64 (m + 1)) = ok true := by
    have hle : (mkU64 (m + 1) : U64) ≤ nw := by
      change (mkU64 (m + 1)).val ≤ nw.val
      rw [mkU64_val hm1_u]; omega
    rw [future_ok, if_pos hle]
  have hLtc : links_to_claim
      { tip_slot := (rStateFor m).tip_slot, tip_height := (rStateFor m).tip_height,
        tip_id :=
          { a := (rStateFor m).tip_id.a, b := (rStateFor m).tip_id.b,
            c := (rStateFor m).tip_id.c, d := (rStateFor m).tip_id.d },
        tail := Chain.Nil }
      (rBlk (m + 1)) = ok true := by
    refine links_to_claim_intro ?_ ?_ ?_
    · simp [rBlk, rStateFor, toHashG]
    · obtain ⟨v, hv, hvv⟩ := u64_add_ok (x := mkU64 m) (y := 1#u64) (by
        rw [mkU64_val hm_u]; scalar_tac)
      have hv_eq : v = mkU64 (m + 1) := eq_mkU64 (by
        rw [hvv, mkU64_val hm_u]; rfl) hm1_u
      subst hv_eq
      exact hv
    · change (mkU64 m).val < (mkU64 (m + 1)).val
      rw [mkU64_val hm_u, mkU64_val hm1_u]; omega
  have hLf : links_from (rBlk (m + 1)) .Nil = ok true := by rw [links_from]
  have hSf := rValidateSuffix_state_ok m hm2 hm60
  have hRec : recent_ok nw 2#u64 (mkU64 (m + 1)) = ok true := by
    rw [recent_ok_iff]
    exact congrArg ok (decide_eq_true (by
      change nw.val ≤ (mkU64 (m + 1)).val + 2
      rw [mkU64_val hm1_u]; omega))
  simp only [hCv, hcl, hSt, hNil, hTip, hSg, hIds, hFut, hLtc, hLf, hRec,
    ↓reduceIte, bind_tc_ok]
  simp [hSf]

theorem rVDK_ok (c m : Nat) (nw : U64) (hc : c = 1 ∨ c = 2)
    (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999))
    (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) (hnw_lo : m + 1 ≤ nw.val) (hnw_hi : nw.val ≤ m + 3) :
    validate_deployed_k wCryptoD 4#u64 nw 2#u64 0#u64 c
      (hOf m) (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  have hm_u : m < 2 ^ 64 := by omega
  have hm1_u : m + 1 < 2 ^ 64 := by omega
  rw [validate_deployed_k]
  dsimp only [wCryptoD]
  have hO1 : (0#u64 + 1#u64 : Result U64) = ok 1#u64 := rfl
  have hO2 : (1#u64 + 1#u64 : Result U64) = ok 2#u64 := rfl
  have hO3 : (2#u64 + 1#u64 : Result U64) = ok 3#u64 := rfl
  have hO4 : (3#u64 + 1#u64 : Result U64) = ok 4#u64 := rfl
  have hFl : floors_of_state 0#u64 (rFloorsFor (hOf m).a.val) =
      ok (.FCons 0#u64 (rFloorVal m 0) (.FCons 1#u64 (rFloorVal m 1)
        (.FCons 2#u64 (rFloorVal m 2) (.FCons 3#u64 (rFloorVal m 3) .FNil)))) := by
    rw [show (hOf m).a.val = m from mkU64_val hm_u]
    dsimp [rFloorsFor]
    rw [floors_of_state.eq_def]; simp only [hO1, bind_tc_ok]
    rw [floors_of_state.eq_def]; simp only [hO2, bind_tc_ok]
    rw [floors_of_state.eq_def]; simp only [hO3, bind_tc_ok]
    rw [floors_of_state.eq_def]; simp only [hO4, bind_tc_ok]
    rw [floors_of_state.eq_def]; rfl
  have hSh : floors_shape_ok 4#u64 (.FCons 0#u64 (rFloorVal m 0) (.FCons 1#u64 (rFloorVal m 1)
      (.FCons 2#u64 (rFloorVal m 2) (.FCons 3#u64 (rFloorVal m 3) .FNil)))) = ok true := by
    rw [floors_shape_ok]
    rw [floors_shape_from]; simp only [hO1, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
    rw [floors_shape_from]; simp only [hO2, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
    rw [floors_shape_from]; simp only [hO3, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
    rw [floors_shape_from]; simp only [hO4, bind_tc_ok, beq_self_eq_true, ↓reduceIte]
    rw [floors_shape_from]; rfl
  have hKM : key_mono_from 4#u64 (.FCons 0#u64 (rFloorVal m 0) (.FCons 1#u64 (rFloorVal m 1)
      (.FCons 2#u64 (rFloorVal m 2) (.FCons 3#u64 (rFloorVal m 3) .FNil))))
      (.Cons (rBlk (m + 1)) .Nil) = ok true := by
    rw [key_mono_from]
    have hProd : producer_for_slot 4#u64 (rBlk (m + 1)).slot = ok (mkU64 ((m + 1) % 4)) :=
      producer_for_slot_rBlk (m + 1) hm1_u
    have hLook : ∃ f, floor_lookup (.FCons 0#u64 (rFloorVal m 0) (.FCons 1#u64 (rFloorVal m 1)
        (.FCons 2#u64 (rFloorVal m 2) (.FCons 3#u64 (rFloorVal m 3) .FNil))))
        (mkU64 ((m + 1) % 4)) = ok f ∧ f ≤ (rBlk (m + 1)).key_index := by
      have hmod4 : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3 := by omega
      have hki : (rBlk (m + 1)).key_index.val = (m + 1) / 4 :=
        mkU64_val ((Nat.div_le_self (m + 1) 4).trans_lt hm1_u)
      have h0u : mkU64 0 = 0#u64 := mkU64_zero
      have h1u : mkU64 1 = 1#u64 := mkU64_one
      have h2u : mkU64 2 = 2#u64 := mkU64_two
      have h3u : mkU64 3 = 3#u64 := UScalar.eq_of_val_eq rfl
      rcases hmod4 with hm0 | hm1 | hm2' | hm3
      · refine ⟨rFloorVal m 0, ?_, ?_⟩
        · simp [hm0, h0u, floor_lookup]
        · change (rFloorVal m 0).val ≤ (rBlk (m + 1)).key_index.val
          rw [rFloorVal_val m 0 hm_u, hki]; split_ifs <;> omega
      · refine ⟨rFloorVal m 1, ?_, ?_⟩
        · simp [hm1, h1u]; rw [floor_lookup]; simp [floor_lookup]
        · change (rFloorVal m 1).val ≤ (rBlk (m + 1)).key_index.val
          rw [rFloorVal_val m 1 hm_u, hki]; split_ifs <;> omega
      · refine ⟨rFloorVal m 2, ?_, ?_⟩
        · simp [hm2', h2u]; rw [floor_lookup]; simp; rw [floor_lookup]; simp [floor_lookup]
        · change (rFloorVal m 2).val ≤ (rBlk (m + 1)).key_index.val
          rw [rFloorVal_val m 2 hm_u, hki]; split_ifs <;> omega
      · refine ⟨rFloorVal m 3, ?_, ?_⟩
        · simp [hm3, h3u]; rw [floor_lookup]; simp; rw [floor_lookup]; simp; rw [floor_lookup]; simp [floor_lookup]
        · change (rFloorVal m 3).val ≤ (rBlk (m + 1)).key_index.val
          rw [rFloorVal_val m 3 hm_u, hki]; split_ifs <;> omega
    obtain ⟨f, hf, hfle⟩ := hLook
    obtain ⟨bumped, hbump⟩ := floor_bump_total (.FCons 0#u64 (rFloorVal m 0) (.FCons 1#u64 (rFloorVal m 1)
        (.FCons 2#u64 (rFloorVal m 2) (.FCons 3#u64 (rFloorVal m 3) .FNil))))
        (mkU64 ((m + 1) % 4)) (rBlk (m + 1)).key_index
    have hBumpNil : key_mono_from 4#u64 bumped .Nil = ok true := by
      rw [key_mono_from]
    simp only [hProd, hf, hbump, hfle, ↓reduceIte, bind_tc_ok]
    exact hBumpNil
  have hvd := rVD_ok c m nw hc hSpec hm2 hm60 hnw_lo hnw_hi
  dsimp only [wCryptoD] at hvd
  simp only [hFl, rStrip_ok c m, hvd, hSh, hKM, ↓reduceIte, bind_tc_ok]

theorem rVDS_ok (c m : Nat) (nw : U64) (hc : c = 1 ∨ c = 2)
    (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999))
    (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) (hnw_lo : m + 1 ≤ nw.val) (hnw_hi : nw.val ≤ m + 3) :
    validate_deployed_sched wCryptoD 4#u64 4#u64 nw 2#u64 0#u64 c
      (hOf m) (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  have hm1_u : m + 1 < 2 ^ 64 := by omega
  rw [validate_deployed_sched]
  have hSched : sched_pin_ok 4#u64 (.Cons (rBlk (m + 1)) .Nil) = ok true := by
    rw [sched_pin_ok_iff 4#u64 (by decide)]
    simp [MoltPetit.Model.schedPinned, toModelChain, toModelBlock_rBlk (m + 1) hm1_u, MoltPetit.Model.wBlk]
  simp only [rStrip_ok c m, rVD_ok c m nw hc hSpec hm2 hm60 hnw_lo hnw_hi, hSched, ↓reduceIte, bind_tc_ok]

theorem rVDL_ok (c m : Nat) (nw : U64) (hc : c = 1 ∨ c = 2)
    (hSpec : (c = 1 ∧ (m = 4 ∨ m = 998)) ∨ (c = 2 ∧ m = 999))
    (hm2 : 2 ≤ m) (hm60 : m < 2 ^ 60) (hnw_lo : m + 1 ≤ nw.val) (hnw_hi : nw.val ≤ m + 3) :
    validate_deployed_lock wCryptoD 4#u64 nw 2#u64 0#u64 c
      (hOf m) (.SCons (rBlk (m + 1)) (hOf c) .SNil) = ok true := by
  have hm_u : m < 2 ^ 64 := by omega
  have hm1_u : m + 1 < 2 ^ 64 := by omega
  rw [validate_deployed_lock]
  dsimp only [wCryptoD]
  have hLock : lockstep_from 4#u64 (rStateFor (hOf m).a.val).tip_slot (mkU64 ((hOf m).a.val / 4))
      (.Cons (rBlk (m + 1)) .Nil) = ok true := by
    rw [lockstep_from_iff 4#u64 (by decide)]
    rw [show (hOf m).a.val = m from mkU64_val hm_u]
    simp only [ok.injEq, MoltPetit.Model.lockstepFrom, rStateFor, toModelChain,
      toModelBlock_rBlk (m + 1) hm1_u, mkU64_val hm_u,
      mkU64_val ((Nat.div_le_self m 4).trans_lt hm_u), MoltPetit.Model.wBlk,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [show (4#u64).val = 4 from rfl]
    exact ⟨⟨Nat.div_le_div_right (by omega), id⟩, trivial⟩
  have hvd := rVD_ok c m nw hc hSpec hm2 hm60 hnw_lo hnw_hi
  dsimp only [wCryptoD] at hvd
  simp only [rStrip_ok c m, hvd, hLock, ↓reduceIte, bind_tc_ok]

theorem rVC_4 : validate_certified_chain wCryptoD.CryptoInst 4#u64 1 (.CC (hOf 4) (.SCons (rBlk 5) (hOf 1) .SNil)) = ok true :=
  rVC_ok 1 4 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) (by omega)
theorem rVC_998 : validate_certified_chain wCryptoD.CryptoInst 4#u64 1 (.CC (hOf 998) (.SCons (rBlk 999) (hOf 1) .SNil)) = ok true :=
  rVC_ok 1 998 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) (by omega)
theorem rVC_999 : validate_certified_chain wCryptoD.CryptoInst 4#u64 2 (.CC (hOf 999) (.SCons (rBlk 1000) (hOf 2) .SNil)) = ok true :=
  rVC_ok 2 999 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)

theorem rVD_4 : validate_deployed wCryptoD 4#u64 5#u64 2#u64 0#u64 1 (hOf 4) (.SCons (rBlk 5) (hOf 1) .SNil) = ok true :=
  rVD_ok 1 4 5#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVD_998 : validate_deployed wCryptoD 4#u64 1000#u64 2#u64 0#u64 1 (hOf 998) (.SCons (rBlk 999) (hOf 1) .SNil) = ok true :=
  rVD_ok 1 998 1000#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVD_999 : validate_deployed wCryptoD 4#u64 1000#u64 2#u64 0#u64 2 (hOf 999) (.SCons (rBlk 1000) (hOf 2) .SNil) = ok true :=
  rVD_ok 2 999 1000#u64 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by decide) (by decide)

theorem rVDK_4 : validate_deployed_k wCryptoD 4#u64 5#u64 2#u64 0#u64 1 (hOf 4) (.SCons (rBlk 5) (hOf 1) .SNil) = ok true :=
  rVDK_ok 1 4 5#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDK_998 : validate_deployed_k wCryptoD 4#u64 1000#u64 2#u64 0#u64 1 (hOf 998) (.SCons (rBlk 999) (hOf 1) .SNil) = ok true :=
  rVDK_ok 1 998 1000#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDK_999 : validate_deployed_k wCryptoD 4#u64 1000#u64 2#u64 0#u64 2 (hOf 999) (.SCons (rBlk 1000) (hOf 2) .SNil) = ok true :=
  rVDK_ok 2 999 1000#u64 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by decide) (by decide)

theorem rVDS_4 : validate_deployed_sched wCryptoD 4#u64 4#u64 5#u64 2#u64 0#u64 1 (hOf 4) (.SCons (rBlk 5) (hOf 1) .SNil) = ok true :=
  rVDS_ok 1 4 5#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDS_998 : validate_deployed_sched wCryptoD 4#u64 4#u64 1000#u64 2#u64 0#u64 1 (hOf 998) (.SCons (rBlk 999) (hOf 1) .SNil) = ok true :=
  rVDS_ok 1 998 1000#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDS_999 : validate_deployed_sched wCryptoD 4#u64 4#u64 1000#u64 2#u64 0#u64 2 (hOf 999) (.SCons (rBlk 1000) (hOf 2) .SNil) = ok true :=
  rVDS_ok 2 999 1000#u64 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by decide) (by decide)

theorem rVDL_4 : validate_deployed_lock wCryptoD 4#u64 5#u64 2#u64 0#u64 1 (hOf 4) (.SCons (rBlk 5) (hOf 1) .SNil) = ok true :=
  rVDL_ok 1 4 5#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDL_998 : validate_deployed_lock wCryptoD 4#u64 1000#u64 2#u64 0#u64 1 (hOf 998) (.SCons (rBlk 999) (hOf 1) .SNil) = ok true :=
  rVDL_ok 1 998 1000#u64 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) (by omega) (by decide) (by decide)
theorem rVDL_999 : validate_deployed_lock wCryptoD 4#u64 1000#u64 2#u64 0#u64 2 (hOf 999) (.SCons (rBlk 1000) (hOf 2) .SNil) = ok true :=
  rVDL_ok 2 999 1000#u64 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by decide) (by decide)

/-! ## `rust_timed_certified_*` Witnesses (4 theorems) -/

theorem rust_timed_certified_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : MoltPetit.Model.wChain 998 ++ toModelBlock (rBlk 999) :: toModelChain .Nil =
      MoltPetit.Model.wChain 999 := by
    rw [toModelChain, toModelBlock_rBlk 999 (by omega), ← MoltPetit.Model.wChain_succ]
  have hR : MoltPetit.Model.wChain 999 ++ toModelBlock (rBlk 1000) :: toModelChain .Nil =
      MoltPetit.Model.wChain 1000 := by
    rw [toModelChain, toModelBlock_rBlk 1000 (by omega), ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_timed_certified_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (by decide)
    wCryptoD.CryptoInst 1 2 (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog)
    (G := toModelBlock rG) (R := 1000) (Formed := fun _ => True)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    (fun _ => ⟨rClaimFast 998, rfl, by
      rw [hG0, rClaimFast_toModel 998 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 998 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩)⟩)
    (fun _ => ⟨rClaimFast 999, rfl, by
      rw [hG0, rClaimFast_toModel 999 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩)⟩)
    rVC_998 rVC_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (sTip := MoltPetit.Model.wBlk 999) (sTip' := MoltPetit.Model.wBlk 1000)
    (by rw [toModelChain, toModelBlock_rBlk 999 (by omega)]; rfl)
    (by rw [toModelChain, toModelBlock_rBlk 1000 (by omega)]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [MoltPetit.Model.wBlk]; omega) (by dsimp [MoltPetit.Model.wBlk]; omega)
    (cl := rClaimFast 998) (cl' := rClaimFast 999)
    (by dsimp [wCryptoD]; rw [show (hOf 998).a.val = 998 from mkU64_val (by omega)])
    (by dsimp [wCryptoD]; rw [show (hOf 999).a.val = 999 from mkU64_val (by omega)])
    (c := MoltPetit.Model.wChain 998) (c' := MoltPetit.Model.wChain 999)
    (by rw [hG0, rClaimFast_toModel 998 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 998 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩))
    (by rw [hG0, rClaimFast_toModel 999 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
    (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_timed_certified_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : MoltPetit.Model.wChain 4 ++ toModelBlock (rBlk 5) :: toModelChain .Nil =
      MoltPetit.Model.wChain 5 := by
    rw [toModelChain, toModelBlock_rBlk 5 (by omega), ← MoltPetit.Model.wChain_succ]
  have hR : MoltPetit.Model.wChain 999 ++ toModelBlock (rBlk 1000) :: toModelChain .Nil =
      MoltPetit.Model.wChain 1000 := by
    rw [toModelChain, toModelBlock_rBlk 1000 (by omega), ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_timed_certified_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (by decide)
    wCryptoD.CryptoInst 1 2 (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog)
    (G := toModelBlock rG) (R := 5) (R' := 1000) (Formed := fun _ => True)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    (fun _ => ⟨rClaimFast 4, rfl, by
      rw [hG0, rClaimFast_toModel 4 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩)⟩)
    (fun _ => ⟨rClaimFast 999, rfl, by
      rw [hG0, rClaimFast_toModel 999 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩)⟩)
    rVC_4 rVC_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (sTip := MoltPetit.Model.wBlk 5) (sTip' := MoltPetit.Model.wBlk 1000)
    (by rw [toModelChain, toModelBlock_rBlk 5 (by omega)]; rfl)
    (by rw [toModelChain, toModelBlock_rBlk 1000 (by omega)]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [MoltPetit.Model.wBlk]; omega) (by dsimp [MoltPetit.Model.wBlk]; omega)
    (cl := rClaimFast 4) (cl' := rClaimFast 999)
    (by dsimp [wCryptoD]; rw [show (hOf 4).a.val = 4 from mkU64_val (by omega)])
    (by dsimp [wCryptoD]; rw [show (hOf 999).a.val = 999 from mkU64_val (by omega)])
    (c := MoltPetit.Model.wChain 4) (c' := MoltPetit.Model.wChain 999)
    (by rw [hG0, rClaimFast_toModel 4 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩))
    (by rw [hG0, rClaimFast_toModel 999 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [MoltPetit.Model.wBlk]; omega)
    (h := 1) (by dsimp [MoltPetit.Model.wBlk]; rw [show (4#u64).val = 4 from rfl])
  rw [hL, hR] at hRes
  exact hRes

theorem rust_timed_certified_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : MoltPetit.Model.wChain 4 ++ toModelBlock (rBlk 5) :: toModelChain .Nil =
      MoltPetit.Model.wChain 5 := by
    rw [toModelChain, toModelBlock_rBlk 5 (by omega), ← MoltPetit.Model.wChain_succ]
  have hR : MoltPetit.Model.wChain 999 ++ toModelBlock (rBlk 1000) :: toModelChain .Nil =
      MoltPetit.Model.wChain 1000 := by
    rw [toModelChain, toModelBlock_rBlk 1000 (by omega), ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_timed_certified_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (by decide)
    wCryptoD.CryptoInst 1 2 (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog)
    (G := toModelBlock rG) (R := 5) (R' := 1000) (Formed := fun _ => True)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    (fun _ => ⟨rClaimFast 4, rfl, by
      rw [hG0, rClaimFast_toModel 4 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩)⟩)
    (fun _ => ⟨rClaimFast 999, rfl, by
      rw [hG0, rClaimFast_toModel 999 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩)⟩)
    rVC_4 rVC_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (sTip := MoltPetit.Model.wBlk 5) (sTip' := MoltPetit.Model.wBlk 1000)
    (by rw [toModelChain, toModelBlock_rBlk 5 (by omega)]; rfl)
    (by rw [toModelChain, toModelBlock_rBlk 1000 (by omega)]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [MoltPetit.Model.wBlk]; omega) (by dsimp [MoltPetit.Model.wBlk]; omega)
    (cl := rClaimFast 4) (cl' := rClaimFast 999)
    (by dsimp [wCryptoD]; rw [show (hOf 4).a.val = 4 from mkU64_val (by omega)])
    (by dsimp [wCryptoD]; rw [show (hOf 999).a.val = 999 from mkU64_val (by omega)])
    (c := MoltPetit.Model.wChain 4) (c' := MoltPetit.Model.wChain 999)
    (by rw [hG0, rClaimFast_toModel 4 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩))
    (by rw [hG0, rClaimFast_toModel 999 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
    (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_timed_certified_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : MoltPetit.Model.wChain 4 ++ toModelBlock (rBlk 5) :: toModelChain .Nil =
      MoltPetit.Model.wChain 5 := by
    rw [toModelChain, toModelBlock_rBlk 5 (by omega), ← MoltPetit.Model.wChain_succ]
  have hR : MoltPetit.Model.wChain 999 ++ toModelBlock (rBlk 1000) :: toModelChain .Nil =
      MoltPetit.Model.wChain 1000 := by
    rw [toModelChain, toModelBlock_rBlk 1000 (by omega), ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_timed_certified_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (by decide)
    wCryptoD.CryptoInst 1 2 (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog)
    (G := toModelBlock rG) (R := 5) (R' := 1000) (Formed := fun _ => True)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    (fun _ => ⟨rClaimFast 4, rfl, by
      rw [hG0, rClaimFast_toModel 4 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩)⟩)
    (fun _ => ⟨rClaimFast 999, rfl, by
      rw [hG0, rClaimFast_toModel 999 (by omega)]
      exact MoltPetit.Model.wChain_groundedCertBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩)⟩)
    rVC_4 rVC_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (sTip := MoltPetit.Model.wBlk 5) (sTip' := MoltPetit.Model.wBlk 1000)
    (by rw [toModelChain, toModelBlock_rBlk 5 (by omega)]; rfl)
    (by rw [toModelChain, toModelBlock_rBlk 1000 (by omega)]; rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by dsimp [MoltPetit.Model.wBlk]; omega) (by dsimp [MoltPetit.Model.wBlk]; omega)
    (cl := rClaimFast 4) (cl' := rClaimFast 999)
    (by dsimp [wCryptoD]; rw [show (hOf 4).a.val = 4 from mkU64_val (by omega)])
    (by dsimp [wCryptoD]; rw [show (hOf 999).a.val = 999 from mkU64_val (by omega)])
    (c := MoltPetit.Model.wChain 4) (c' := MoltPetit.Model.wChain 999)
    (by rw [hG0, rClaimFast_toModel 4 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 4 (fun k _ hk => ⟨rBlk_rustSigned 1 k (Or.inl rfl) (by omega), trivial⟩))
    (by rw [hG0, rClaimFast_toModel 999 (by omega)]
        exact MoltPetit.Model.wChain_groundedHistoryBounded _ 999 (fun k _ hk => ⟨rBlk_rustSigned 2 k (Or.inr rfl) (by omega), trivial⟩))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by dsimp [MoltPetit.Model.wBlk]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

/-! ## `rust_deployed_*` Core Witnesses (4 theorems) -/

theorem rust_deployed_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 998 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 1000) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 1000#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVD_998 rVD_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 998) (stO' := rStateFor 999) rfl rfl
    (rAttestsCore_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVD_4 rVD_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVD_4 rVD_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVD_4 rVD_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

/-! ## `rust_deployed_k_*` Witnesses (4 theorems) -/

theorem rust_deployed_k_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 998 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_k_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 1000) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 1000#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDK_998 rVDK_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 998) (stO' := rStateFor 999) (out := rFloorsFor 998) (out' := rFloorsFor 999)
    rfl rfl rfl rfl
    (rAttestsK_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsK_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_k_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_k_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDK_4 rVDK_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) (out := rFloorsFor 4) (out' := rFloorsFor 999)
    rfl rfl rfl rfl
    (rAttestsK_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsK_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_k_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_k_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDK_4 rVDK_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) (out := rFloorsFor 4) (out' := rFloorsFor 999)
    rfl rfl rfl rfl
    (rAttestsK_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsK_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_k_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_k_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDK_4 rVDK_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) (out := rFloorsFor 4) (out' := rFloorsFor 999)
    rfl rfl rfl rfl
    (rAttestsK_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsK_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

/-! ## `rust_deployed_sched_*` (Theft) Witnesses (4 theorems) -/

theorem wCryptoD_sched_exec :
    MoltPetit.Model.SigningExecutionOn
      (fun B => (DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B) ∧ B.slot / (4#u64).val ≤ B.keyIndex)
      (MoltPetit.Model.schedExposed (4#u64).val (fun s => s / (4#u64).val) MoltPetit.Model.wControlled MoltPetit.Model.wStolen)
      MoltPetit.Model.wLog (toModelBlock rG) := by
  simpa [toModelBlock_rBlk 0 (by omega)] using MoltPetit.Model.wSchedExec _

theorem wCryptoD_sched_clock :
    MoltPetit.Model.HonestClockOn
      (fun B => (DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B) ∧ B.slot / (4#u64).val ≤ B.keyIndex)
      0 (MoltPetit.Model.schedExposed (4#u64).val (fun s => s / (4#u64).val) MoltPetit.Model.wControlled MoltPetit.Model.wStolen)
      MoltPetit.Model.wLog :=
  MoltPetit.Model.wSchedClock _

theorem wCryptoD_sched_lag :
    MoltPetit.Model.HonestLagOn
      (fun B => (DSigned wCryptoD 1 4#u64 rG B ∨ DSigned wCryptoD 2 4#u64 rG B) ∧ B.slot / (4#u64).val ≤ B.keyIndex)
      0 (MoltPetit.Model.schedExposed (4#u64).val (fun s => s / (4#u64).val) MoltPetit.Model.wControlled MoltPetit.Model.wStolen)
      MoltPetit.Model.wLog (toModelBlock rG) := by
  simpa [toModelBlock_rBlk 0 (by omega)] using MoltPetit.Model.wSchedLag _

theorem rust_deployed_sched_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 998 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_sched_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 (by decide) wCryptoD 1 2
    (Controlled := MoltPetit.Model.wControlled) (Stolen := MoltPetit.Model.wStolen)
    (log := MoltPetit.Model.wLog) (G := rG) (R := 1000) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_sched_exec wCryptoD_sched_clock MoltPetit.Model.wSchedBounded MoltPetit.Model.wL'
    (now := 1000#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_998 rVDS_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 998) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_sched_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 (by decide) wCryptoD 1 2
    (Controlled := MoltPetit.Model.wControlled) (Stolen := MoltPetit.Model.wStolen)
    (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_sched_exec wCryptoD_sched_clock wCryptoD_sched_lag MoltPetit.Model.wLagLt
    MoltPetit.Model.wSchedBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_sched_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 (by decide) wCryptoD 1 2
    (Controlled := MoltPetit.Model.wControlled) (Stolen := MoltPetit.Model.wStolen)
    (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_sched_exec wCryptoD_sched_clock wCryptoD_sched_lag MoltPetit.Model.wLagLt
    MoltPetit.Model.wSchedBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := (rust_deployed_sched_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 (by decide) wCryptoD 1 2
    (Controlled := MoltPetit.Model.wControlled) (Stolen := MoltPetit.Model.wStolen)
    (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_sched_exec wCryptoD_sched_clock wCryptoD_sched_lag MoltPetit.Model.wLagLt
    MoltPetit.Model.wSchedBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)).1
  rw [hL, hR] at hRes
  exact hRes

/-! ## `rust_deployed_sched_loss_*` & `rust_deployed_lock_loss_*` & `no_early_signing` Witnesses (9 theorems) -/

theorem rust_deployed_sched_loss_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 998 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_sched_loss_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 1000) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 1000#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_998 rVDS_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 998) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_loss_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_sched_loss_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_loss_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_sched_loss_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_sched_loss_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_sched_loss_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (era := 4#u64) (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDS_4 rVDS_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999) rfl rfl
    (rAttestsSched_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsSched_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_lock_loss_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 998 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_lock_loss_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 1000) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 1000#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 998) (cert' := hOf 999)
    (suffix := .SCons (rBlk 999) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDL_998 rVDL_999 (rStrip_ok 1 998) (rStrip_ok 2 999)
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 998) (stO' := rStateFor 999)
    (gO := mkU64 (998 / 4)) (gO' := mkU64 (999 / 4)) rfl rfl rfl rfl
    (rAttestsLock_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsLock_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_lock_loss_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_lock_loss_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDL_4 rVDL_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999)
    (gO := mkU64 (4 / 4)) (gO' := mkU64 (999 / 4)) rfl rfl rfl rfl
    (rAttestsLock_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsLock_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_lock_loss_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_lock_loss_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDL_4 rVDL_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999)
    (gO := mkU64 (4 / 4)) (gO' := mkU64 (999 / 4)) rfl rfl rfl rfl
    (rAttestsLock_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsLock_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_lock_loss_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hR := fullChain_rPairs_singleton 2 999 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := rust_deployed_lock_loss_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    wCryptoD_exec wCryptoD_clock wCryptoD_lag MoltPetit.Model.wLagLt MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (now := 5#u64) (now' := 1000#u64) (by decide) (by decide)
    (cert := hOf 4) (cert' := hOf 999)
    (suffix := .SCons (rBlk 5) (hOf 1) .SNil) (suffix' := .SCons (rBlk 1000) (hOf 2) .SNil)
    rVDL_4 rVDL_999 (rStrip_ok 1 4) (rStrip_ok 2 999)
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (ts := hOf 1) (ts' := hOf 2)
    rfl rfl (stO := rStateFor 4) (stO' := rStateFor 999)
    (gO := mkU64 (4 / 4)) (gO' := mkU64 (999 / 4)) rfl rfl rfl rfl
    (rAttestsLock_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsLock_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (h := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem rust_deployed_no_early_signing_witness :
    (MoltPetit.Model.wBlk 5).slot ≤ 5 + 3 := by
  have hL := fullChain_rPairs_singleton 1 4 (by omega)
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hB : MoltPetit.Model.wBlk 5 ∈ fullChain rG (rPairs 1 4) (.Cons (rBlk 5) .Nil) := by
    rw [hL, MoltPetit.Model.wChain_mem_iff]
    exact ⟨5, by omega, rfl⟩
  have hBG : MoltPetit.Model.wBlk 5 ≠ toModelBlock rG := by
    intro h
    have hSlot := congrArg MoltPetit.Model.Block.slot h
    rw [hG0] at hSlot
    simp [MoltPetit.Model.wBlk, MoltPetit.Model.wG] at hSlot
  exact rust_deployed_no_early_signing (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (Δ := 2#u64) (lead := 0#u64) (by decide) hQuorum4 wCryptoD 1
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5)
    rG_cert_ok (sG := hOf 0) (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega))
    (by rw [hG0]; exact (MoltPetit.Model.wExec _).toChainOrder) (MoltPetit.Model.wClock _)
    MoltPetit.Model.wBounded MoltPetit.Model.wL MoltPetit.Model.wL'
    (now := 5#u64) (cert := hOf 4) (suffix := .SCons (rBlk 5) (hOf 1) .SNil)
    rVD_4 (rStrip_ok 1 4) (bs := rPairs 1 4) (ts := hOf 1) rfl (stO := rStateFor 4) rfl
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    hB hBG (r := 5) (by simp [MoltPetit.Model.wLog])

/-! ## `ts_deployed_state_*` Witnesses (4 theorems) -/

def wTSStateOf (c : MoltPetit.RawCertificate) : MoltPetit.CertState :=
  MoltPetit.Model.toTSCertState (rStateFor c.toNat)

theorem tsValidateDeployedState_4 :
    MoltPetit.validateDeployedState 4 5 2 0 MoltPetit.Model.wTSSigOps (MoltPetit.Model.wTSCertOps 4)
      wTSStateOf (.cc 4 (MoltPetit.Model.toTSSigned [{ block := MoltPetit.Model.wBlk 5, sig := 1 }])) = true := by
  decide

theorem tsValidateDeployedState_998 :
    MoltPetit.validateDeployedState 4 1000 2 0 MoltPetit.Model.wTSSigOps (MoltPetit.Model.wTSCertOps 998)
      wTSStateOf (.cc 998 (MoltPetit.Model.toTSSigned [{ block := MoltPetit.Model.wBlk 999, sig := 1 }])) = true := by
  decide

theorem tsValidateDeployedState_999 :
    MoltPetit.validateDeployedState 4 1000 2 0 MoltPetit.Model.wTSSigOps (MoltPetit.Model.wTSCertOps 999)
      wTSStateOf (.cc 999 (MoltPetit.Model.toTSSigned [{ block := MoltPetit.Model.wBlk 1000, sig := 2 }])) = true := by
  decide

theorem wTS_sigOn_of_rustSigOn {c : Nat} {T : Block} {sp : Hash}
    (hsig : SigOn wCryptoD.CryptoInst c 4#u64 T sp) :
    MoltPetit.Model.TSSigOn 4 MoltPetit.Model.wTSSigOps (toModelBlock T) (if T.slot = 0#u64 then 0 else 1) := by
  obtain ⟨i, key, hi, _, _⟩ := hsig
  have hMod : MoltPetit.Model.producerForSlot 4 T.slot.val = T.slot.val % 4 := rfl
  dsimp [MoltPetit.Model.TSSigOn, MoltPetit.Model.wTSSigOps, toModelBlock]
  simp only [hMod, decide_true, Bool.true_and, Nat.cast_nonneg]
  by_cases hs0 : T.slot = 0#u64
  · rw [if_pos hs0, hs0]
    decide
  · have hpos : 0 < T.slot.val := by
      rcases Nat.eq_zero_or_pos T.slot.val with h | h
      · exfalso; exact hs0 (UScalar.eq_of_val_eq h)
      · exact h
    rw [if_neg hs0]
    simp [hpos]

theorem wSameVerifier_formed {c : Nat} {b : Block}
    (hf : FormedFrom wCryptoD c 4#u64 rG b) :
    MoltPetit.Model.TSFormed 4 MoltPetit.Model.wTSSigOps (toModelBlock rG) (toModelBlock b) := by
  induction hf with
  | genesis => exact MoltPetit.Model.TSFormed.genesis
  | @step p b sp hfp hsig hp hbid ih =>
    refine MoltPetit.Model.TSFormed.step (ps := if p.slot = 0#u64 then 0 else 1) ih
      (wTS_sigOn_of_rustSigOn hsig) ?_ ?_
    · simp [toModelBlock, hp]
    · dsimp [wCryptoD] at hbid
      injection hbid with hbid
      have hid : b.id = hOf b.slot.val := hbid.symm
      simp [toModelBlock, MoltPetit.Model.wTSSigOps, hid, hashToNat_hOf b.slot.hBounds]

theorem wSameVerifier_ok (c : Nat) :
    ∀ ⦃B : MoltPetit.Model.Block⦄, DSigned wCryptoD c 4#u64 rG B →
      MoltPetit.Model.TSSigned 4 MoltPetit.Model.wTSSigOps B ∧
      MoltPetit.Model.TSFormed 4 MoltPetit.Model.wTSSigOps (toModelBlock rG) B := by
  intro B ⟨⟨b0, i, key, sig, hb0, hi, hkf, hv⟩, ⟨b, hbEq, hf⟩⟩
  subst hb0
  refine ⟨⟨if b0.slot = 0#u64 then 0 else 1, ?_⟩, ?_⟩
  · have hSigOn : SigOn wCryptoD.CryptoInst c 4#u64 b0 sig := ⟨i, key, hi, hkf, hv⟩
    exact wTS_sigOn_of_rustSigOn hSigOn
  · rw [← hbEq]
    exact wSameVerifier_formed hf

theorem wSameVerifier_tip (c : Nat) (hc : c = 1 ∨ c = 2) {m : Nat} (hm : 1 ≤ m) :
    ∀ ⦃T : Block⦄, FormedFrom wCryptoD c 4#u64 rG T →
      SigOn wCryptoD.CryptoInst c 4#u64 T (hOf c) →
      MoltPetit.Model.TSSigOn 4 MoltPetit.Model.wTSSigOps (toModelBlock T) ((MoltPetit.Model.wTSCertOps m).tipSig m) := by
  intro T _ hsig
  obtain ⟨i, key, hi, hkf, hv⟩ := hsig
  have hv' := hv
  dsimp [wCryptoD] at hv
  simp only [ok.injEq, Bool.and_eq_true, Bool.or_eq_true, eqHash_iff, decide_eq_true_eq] at hv
  have hne0 : T.slot ≠ 0#u64 := by
    intro h0
    rcases hv.2 with ⟨_, hsig0⟩ | ⟨hne, _⟩
    · have hc0 : c = 0 := hOf_inj (by rcases hc with rfl | rfl <;> omega) (by decide) hsig0
      rcases hc with rfl | rfl <;> omega
    · exact hne h0
  have hts := wTS_sigOn_of_rustSigOn ⟨i, key, hi, hkf, hv'⟩
  rw [if_neg hne0] at hts
  have hm0 : m ≠ 0 := by omega
  simpa [MoltPetit.Model.wTSCertOps, hm0] using hts

theorem wAttestState_ok (c : Nat) (hc : c = 1 ∨ c = 2) {m : Nat} (hm : 1 ≤ m) :
    0 ≤ (wTSStateOf (m : Int)).tipId ∧
    0 ≤ (wTSStateOf (m : Int)).tipSlot ∧
    0 ≤ (wTSStateOf (m : Int)).tipHeight ∧
    MoltPetit.Model.tsStateView 4 (wTSStateOf (m : Int)) = Rust.stateView 4 (rStateFor m) ∧
    (∀ ⦃T : Block⦄, FormedFrom wCryptoD c 4#u64 rG T →
      SigOn wCryptoD.CryptoInst c 4#u64 T (hOf c) →
      MoltPetit.Model.TSSigOn 4 MoltPetit.Model.wTSSigOps (toModelBlock T) ((MoltPetit.Model.wTSCertOps m).tipSig m)) := by
  refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, ?_, wSameVerifier_tip c hc hm⟩
  dsimp [wTSStateOf]
  exact MoltPetit.Model.tsStateView_toTSCertState 4 (rStateFor m)

theorem ts_deployed_state_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 999) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : (rG :: (rPairs 1 998).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 999, sig := (1 : Int) }] =
      MoltPetit.Model.wChain 999 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 998 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 999, sig := (1 : Int) }] =
          [MoltPetit.Model.wBlk 999] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hR : (rG :: (rPairs 2 999).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
      MoltPetit.Model.wChain 1000 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 999 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
          [MoltPetit.Model.wBlk 1000] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := MoltPetit.Model.ts_deployed_attests_agreement (σ := 0) (ℓ := 3) (φ := 2) (n := 4#u64) (q := 3#u64)
    (by decide) hQuorum4 wCryptoD 1 2 (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog)
    (G := rG) (R := 1000) (R' := 1000) rG_cert_ok (sG := hOf 0)
    (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    (sigOps := MoltPetit.Model.wTSSigOps)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (Δ := 2) (now := 1000) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := MoltPetit.Model.wTSCertOps 998) (certOps' := MoltPetit.Model.wTSCertOps 999)
    (stateOf := wTSStateOf) (stateOf' := wTSStateOf) (h := 998) (h' := 999)
    (sc := [{ block := MoltPetit.Model.wBlk 999, sig := 1 }])
    (sc' := [{ block := MoltPetit.Model.wBlk 1000, sig := 2 }])
    tsValidateDeployedState_998 tsValidateDeployedState_999
    (bs := rPairs 1 998) (bs' := rPairs 2 999) (stO := rStateFor 998) (stO' := rStateFor 999)
    (ts := hOf 1) (ts' := hOf 2)
    (rAttestsCore_ok 1 998 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (wAttestState_ok 1 (Or.inl rfl) (m := 998) (by omega))
    (wAttestState_ok 2 (Or.inr rfl) (m := 999) (by omega))
    (wSameVerifier_ok 1) (wSameVerifier_ok 2)
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 999) (R := 1000) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem ts_deployed_state_finality_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : (rG :: (rPairs 1 4).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
      MoltPetit.Model.wChain 5 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 4 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
          [MoltPetit.Model.wBlk 5] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hR : (rG :: (rPairs 2 999).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
      MoltPetit.Model.wChain 1000 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 999 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
          [MoltPetit.Model.wBlk 1000] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := MoltPetit.Model.ts_deployed_attests_finality (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (n := 4#u64) (q := 3#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0)
    (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    (sigOps := MoltPetit.Model.wTSSigOps)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := MoltPetit.Model.wTSCertOps 4) (certOps' := MoltPetit.Model.wTSCertOps 999)
    (stateOf := wTSStateOf) (stateOf' := wTSStateOf) (h := 4) (h' := 999)
    (sc := [{ block := MoltPetit.Model.wBlk 5, sig := 1 }])
    (sc' := [{ block := MoltPetit.Model.wBlk 1000, sig := 2 }])
    tsValidateDeployedState_4 tsValidateDeployedState_999
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (stO := rStateFor 4) (stO' := rStateFor 999)
    (ts := hOf 1) (ts' := hOf 2)
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (wAttestState_ok 1 (Or.inl rfl) (m := 4) (by omega))
    (wAttestState_ok 2 (Or.inr rfl) (m := 999) (by omega))
    (wSameVerifier_ok 1) (wSameVerifier_ok 2)
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR, MoltPetit.Model.wChain_tipHeightD 5, MoltPetit.Model.wChain_tipHeightD 1000]; omega)
    (k := 1) (by rw [hL, MoltPetit.Model.wChain_tipHeightD 5, show (4#u64).val = 4 from rfl])
  rw [hL, hR] at hRes
  exact hRes

theorem ts_deployed_state_cross_agreement_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : (rG :: (rPairs 1 4).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
      MoltPetit.Model.wChain 5 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 4 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
          [MoltPetit.Model.wBlk 5] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hR : (rG :: (rPairs 2 999).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
      MoltPetit.Model.wChain 1000 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 999 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
          [MoltPetit.Model.wBlk 1000] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := MoltPetit.Model.ts_deployed_attests_cross_agreement (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (n := 4#u64) (q := 3#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0)
    (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    (sigOps := MoltPetit.Model.wTSSigOps)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := MoltPetit.Model.wTSCertOps 4) (certOps' := MoltPetit.Model.wTSCertOps 999)
    (stateOf := wTSStateOf) (stateOf' := wTSStateOf) (h := 4) (h' := 999)
    (sc := [{ block := MoltPetit.Model.wBlk 5, sig := 1 }])
    (sc' := [{ block := MoltPetit.Model.wBlk 1000, sig := 2 }])
    tsValidateDeployedState_4 tsValidateDeployedState_999
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (stO := rStateFor 4) (stO' := rStateFor 999)
    (ts := hOf 1) (ts' := hOf 2)
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (wAttestState_ok 1 (Or.inl rfl) (m := 4) (by omega))
    (wAttestState_ok 2 (Or.inr rfl) (m := 999) (by omega))
    (wSameVerifier_ok 1) (wSameVerifier_ok 2)
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (k := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega) (by rw [hR, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

theorem ts_deployed_state_finality_slot_witness :
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 5) 1 =
    MoltPetit.Model.blockAt? (MoltPetit.Model.wChain 1000) 1 := by
  have hL : (rG :: (rPairs 1 4).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
      MoltPetit.Model.wChain 5 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 4 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 5, sig := (1 : Int) }] =
          [MoltPetit.Model.wBlk 5] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hR : (rG :: (rPairs 2 999).map Prod.fst).map toModelBlock ++
      MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
      MoltPetit.Model.wChain 1000 := by
    rw [rPairs_fst, map_toModelBlock_rG_rBs 999 (by omega),
        show MoltPetit.Model.stripSigs [{ block := MoltPetit.Model.wBlk 1000, sig := (2 : Int) }] =
          [MoltPetit.Model.wBlk 1000] by rfl,
        ← MoltPetit.Model.wChain_succ]
  have hG0 : toModelBlock rG = MoltPetit.Model.wG := toModelBlock_rBlk 0 (by omega)
  have hRes := MoltPetit.Model.ts_deployed_attests_finality_slot (σ := 0) (δ_s := 0) (ℓ := 3) (φ := 2)
    (n := 4#u64) (q := 3#u64) (by decide) hQuorum4 wCryptoD 1 2
    (exposed := MoltPetit.Model.wExposed) (log := MoltPetit.Model.wLog) (G := rG) (R := 5) (R' := 1000)
    rG_cert_ok (sG := hOf 0)
    (rSigOn_rBlk 1 0 (Or.inl rfl) (by omega)) (rSigOn_rBlk 2 0 (Or.inr rfl) (by omega))
    (sigOps := MoltPetit.Model.wTSSigOps)
    (by rw [hG0]; exact MoltPetit.Model.wExec _) (MoltPetit.Model.wClock _)
    (by rw [hG0]; exact MoltPetit.Model.wLag _) MoltPetit.Model.wLagLt
    MoltPetit.Model.wBounded MoltPetit.Model.wL'
    (Δ := 2) (now := 5) (now' := 1000) (lead := 0) (by omega) (by omega)
    (certOps := MoltPetit.Model.wTSCertOps 4) (certOps' := MoltPetit.Model.wTSCertOps 999)
    (stateOf := wTSStateOf) (stateOf' := wTSStateOf) (h := 4) (h' := 999)
    (sc := [{ block := MoltPetit.Model.wBlk 5, sig := 1 }])
    (sc' := [{ block := MoltPetit.Model.wBlk 1000, sig := 2 }])
    tsValidateDeployedState_4 tsValidateDeployedState_999
    (bs := rPairs 1 4) (bs' := rPairs 2 999) (stO := rStateFor 4) (stO' := rStateFor 999)
    (ts := hOf 1) (ts' := hOf 2)
    (rAttestsCore_ok 1 4 (Or.inl rfl) (by omega) (by omega))
    (rAttestsCore_ok 2 999 (Or.inr rfl) (by omega) (by omega))
    (wAttestState_ok 1 (Or.inl rfl) (m := 4) (by omega))
    (wAttestState_ok 2 (Or.inr rfl) (m := 999) (by omega))
    (wSameVerifier_ok 1) (wSameVerifier_ok 2)
    (by rw [hG0, hL]; exact MoltPetit.Model.wAvail (m := 5) (R := 5) (by omega))
    (by rw [hG0, hR]; exact MoltPetit.Model.wAvail (m := 1000) (R := 1000) (by omega))
    (by rw [hL, hR,
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 5) = 5 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 5, MoltPetit.Model.wBlk],
            show MoltPetit.Model.tipSlotD (MoltPetit.Model.wChain 1000) = 1000 by simp [MoltPetit.Model.tipSlotD, MoltPetit.Model.wChain_tip 1000, MoltPetit.Model.wBlk]]
        omega)
    (k := 1) (by rw [hL, MoltPetit.Model.wChain_len, show (4#u64).val = 4 from rfl]; omega)
  rw [hL, hR] at hRes
  exact hRes

end DeployedCrossTimeWitness

end Rust
