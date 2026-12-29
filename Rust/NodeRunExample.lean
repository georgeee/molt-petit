import Rust.NodeRun

/-!
# Concrete Joint Examples for Certified-Chain Node Runs

Concrete handle-based crypto context (`HandleCrypto`) and joint example theorems
`L7b_joint_example`, `L8_joint_example`, and `node_chain_joint_example` across all four
selection modes (with `era = 2` for `SelectMode.Sched`).
-/

open Aeneas Std Result

namespace Rust

open molt_petit

section JointExample

/-- Concrete handle-based certificate store: a certificate `cert : Hash` is a handle whose
    low limb `cert.a.val` indexes into `certStore : List (List (Block × Hash))` (with
    `b = c = d = 0`). Verification checks the stored block list against `(mode, n, q, G, sG)`
    using `AttestsMode`. -/
structure HandleCrypto where
  n : U64
  q : U64
  mode : SelectMode
  G : Block
  sG : Hash
  certStore : List (List (Block × Hash))

/-- Made-up `block_id` that packs `slot`, `height`, `contents_hash.a % 2^16`, and
    `key_index % 2^16` into limb `a`, copies the low limbs of `prev` and `psig` into limbs
    `b` and `c` (`0` for `none`), and sets limb `d = 1`. Injective on
    `(slot, height, contents_hash.a, key_index)` when each is `< 2^16`, but ignores higher
    limbs of `contents_hash`, `prev`, and `psig` and maps `none` and `some ⟨0, _, _, _⟩`
    to the same limb. -/
def handleBlockId (slot height : U64) (prev psig : Option Hash)
    (contents_hash : Hash) (key_index : U64) : Hash :=
  let aVal := slot.val + height.val * 65536 +
    (contents_hash.a.val % 65536) * 4294967296 + (key_index.val % 65536) * 281474976710656
  let bVal := match prev with | some p => p.a.val | none => 0
  let cVal := match psig with | some s => s.a.val | none => 0
  ⟨u64OfNat aVal, u64OfNat bVal, u64OfNat cVal, 1#u64⟩

/-- Fold `cert_state` over the handle's block list `certStore[cert.a.val]?`. -/
def handleCertState (ctx : HandleCrypto) (cert : Hash) : CertStateG U64 :=
  let tailAfter (tail : TailG U64) (s : U64) : TailG U64 :=
    match cert_next_tail_be UB () tail s with
    | .ok t' => t'
    | _ => tail
  match ctx.certStore[cert.a.val]? with
  | none => genesisState ctx.n.val ctx.G
  | some bs =>
    (bs.map Prod.fst).foldl
      (fun st b => stepState b (tailAfter st.tail b.slot))
      (genesisState ctx.n.val ctx.G)

/-- Tip signature of the handle's block list (or `ctx.sG` if empty). -/
def handleCertTipSig (ctx : HandleCrypto) (cert : Hash) : Hash :=
  match ctx.certStore[cert.a.val]? with
  | none => ctx.sG
  | some bs => bs.getLast?.map Prod.snd |>.getD ctx.sG

/-- Fold `cert_floors_state` over the handle's block list. -/
def handleCertFloorsState (ctx : HandleCrypto) (cert : Hash) : FloorsG U64 :=
  let rec updateFloors : FloorsG U64 → Nat → U64 → FloorsG U64
    | .FNil, _, _ => .FNil
    | .FCons f rest, 0, ki => .FCons (if f < ki then ki else f) rest
    | .FCons f rest, k + 1, ki => .FCons f (updateFloors rest k ki)
  match ctx.certStore[cert.a.val]? with
  | none => initFloors ctx.n.val ctx.G.key_index
  | some bs =>
    (bs.map Prod.fst).foldl
      (fun fl b => updateFloors fl (b.slot.val % ctx.n.val) b.key_index)
      (initFloors ctx.n.val ctx.G.key_index)

/-- Generation of the handle's block list (last block's `key_index`, or `ctx.G.key_index` if
    empty). -/
def handleCertGen (ctx : HandleCrypto) (cert : Hash) : U64 :=
  match ctx.certStore[cert.a.val]? with
  | none => ctx.G.key_index
  | some bs => bs.getLast?.map (fun p => p.1.key_index) |>.getD ctx.G.key_index

/-- Concrete `Crypto` instance for `HandleCrypto` (keys `(i, j)` represented as `⟨i, j, 1, 0⟩`,
    signatures as `⟨k.a, k.b, b.id.a, b.slot⟩`, and `cert_verify` checking the handle list
    block-by-block using the exact `handleCert*` getters). -/
noncomputable def handleCryptoInst : Crypto HandleCrypto where
  key_for _ i j := ok ⟨i, j, 1#u64, 0#u64⟩
  sign _ k b := ok ⟨k.a, k.b, b.id.a, b.slot⟩
  verify _ pk b sig :=
    ok (pk.c == 1#u64 && pk.d == 0#u64 &&
        sig.a == pk.a && sig.b == pk.b && sig.c == b.id.a && sig.d == b.slot)
  cert_verify ctx cert :=
    open Classical in
    if cert.b = 0#u64 ∧ cert.c = 0#u64 ∧ cert.d = 0#u64 then
      match ctx.certStore[cert.a.val]? with
      | none => ok false
      | some bs =>
        let dummyD : CryptoD HandleCrypto :=
          { CryptoInst := {
              key_for := fun _ i j => ok ⟨i, j, 1#u64, 0#u64⟩
              sign := fun _ k b => ok ⟨k.a, k.b, b.id.a, b.slot⟩
              verify := fun _ pk b sig =>
                ok (pk.c == 1#u64 && pk.d == 0#u64 &&
                    sig.a == pk.a && sig.b == pk.b && sig.c == b.id.a && sig.d == b.slot)
              cert_verify := fun _ _ => ok false
              cert_claim := fun c cert' => claim_of_state c.n (handleCertState c cert') }
            block_id := fun _ s h prev psig ch ki => ok (handleBlockId s h prev psig ch ki)
            cert_state := fun c cert' => ok (handleCertState c cert')
            cert_tip_sig := fun c cert' => ok (handleCertTipSig c cert')
            cert_floors_state := fun c cert' => ok (handleCertFloorsState c cert')
            cert_gen := fun c cert' => ok (handleCertGen c cert') }
        ok (decide (AttestsMode dummyD ctx ctx.n ctx.q ctx.mode ctx.G ctx.sG cert bs))
    else ok false
  cert_claim ctx cert := claim_of_state ctx.n (handleCertState ctx cert)

/-- Concrete `CryptoD` instance for `HandleCrypto` whose getters fold the block list behind the
    handle `cert` from `(G, sG)` (`AttestsMode` holds for every verified handle by construction). -/
noncomputable def handleCryptoD : CryptoD HandleCrypto where
  CryptoInst := handleCryptoInst
  block_id _ s h prev psig ch ki := ok (handleBlockId s h prev psig ch ki)
  cert_state ctx cert := ok (handleCertState ctx cert)
  cert_tip_sig ctx cert := ok (handleCertTipSig ctx cert)
  cert_floors_state ctx cert := ok (handleCertFloorsState ctx cert)
  cert_gen ctx cert := ok (handleCertGen ctx cert)

section ConcreteExample

private lemma handleCryptoD_key_for (ctx : HandleCrypto) (i j : U64) :
    handleCryptoD.CryptoInst.key_for ctx i j = ok ⟨i, j, 1#u64, 0#u64⟩ := rfl

private lemma handleCryptoD_sign (ctx : HandleCrypto) (k : Hash) (b : Block) :
    handleCryptoD.CryptoInst.sign ctx k b = ok ⟨k.a, k.b, b.id.a, b.slot⟩ := rfl

private lemma handleCryptoD_verify (ctx : HandleCrypto) (pk : Hash) (b : Block) (sig : Hash) :
    handleCryptoD.CryptoInst.verify ctx pk b sig =
      ok (pk.c == 1#u64 && pk.d == 0#u64 &&
          sig.a == pk.a && sig.b == pk.b && sig.c == b.id.a && sig.d == b.slot) := rfl

private lemma handleCryptoD_block_id (ctx : HandleCrypto) (s h : U64)
    (prev psig : Option Hash) (ch : Hash) (ki : U64) :
    handleCryptoD.block_id ctx s h prev psig ch ki =
      ok (handleBlockId s h prev psig ch ki) := rfl

private lemma handleCryptoD_cert_state (ctx : HandleCrypto) (cert : Hash) :
    handleCryptoD.cert_state ctx cert = ok (handleCertState ctx cert) := rfl

private lemma handleCryptoD_cert_tip_sig (ctx : HandleCrypto) (cert : Hash) :
    handleCryptoD.cert_tip_sig ctx cert = ok (handleCertTipSig ctx cert) := rfl

private lemma handleCryptoD_cert_floors_state (ctx : HandleCrypto) (cert : Hash) :
    handleCryptoD.cert_floors_state ctx cert = ok (handleCertFloorsState ctx cert) := rfl

private lemma handleCryptoD_cert_gen (ctx : HandleCrypto) (cert : Hash) :
    handleCryptoD.cert_gen ctx cert = ok (handleCertGen ctx cert) := rfl

private lemma handleCryptoD_verify_self (ctx : HandleCrypto) (i : U64) (b : Block) :
    handleCryptoD.CryptoInst.verify ctx ⟨i, b.key_index, 1#u64, 0#u64⟩ b
      ⟨i, b.key_index, b.id.a, b.slot⟩ = ok true := by
  simp [handleCryptoD_verify]

private lemma u64_add_lit {x y z : U64} (h : x.val + y.val = z.val) (hz : z.val < 2 ^ 64) :
    x + y = ok z := by
  obtain ⟨w, hw, hval⟩ := Rust.u64_add_ok (x := x) (y := y) (by omega)
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma u64_sub_lit {x y z : U64} (hy : y.val ≤ x.val) (h : x.val - y.val = z.val) :
    x - y = ok z := by
  obtain ⟨w, hw, hval⟩ := Rust.u64_sub_ok hy
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma u64_div_lit {x y z : U64} (hy : y.val ≠ 0) (h : x.val / y.val = z.val) :
    x / y = ok z := by
  obtain ⟨w, hw, hval⟩ := UScalar.div_spec x hy
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma u64_rem_lit {x y z : U64} (hy : y.val ≠ 0) (h : x.val % y.val = z.val) :
    x % y = ok z := by
  have hrem := UScalar.rem_spec x hy
  cases hxy : x % y with
  | ok w =>
    rw [hxy] at hrem
    exact congrArg ok (UScalar.eq_of_val_eq (hrem.trans h))
  | fail _ => rw [hxy] at hrem; exact False.elim hrem
  | div => rw [hxy] at hrem; exact False.elim hrem

private lemma ubk_monus_lit {x y z : U64} (h : x.val - y.val = z.val) :
    UBK.monus () x y = ok z := by
  obtain ⟨w, hw, hval⟩ := Rust.ubk_monus x y
  have hwz : w = z := UScalar.eq_of_val_eq (by omega)
  subst hwz; exact hw

private lemma ubk_select_def (c : Bool) (a b : U64) :
    UBK.select () c a b = ok (if c then a else b) := by
  cases c <;> rfl

private lemma u64_add_0_1 : 0#u64 + 1#u64 = ok 1#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_1_1 : 1#u64 + 1#u64 = ok 2#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_2_1 : 2#u64 + 1#u64 = ok 3#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_3_1 : 3#u64 + 1#u64 = ok 4#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_4_1 : 4#u64 + 1#u64 = ok 5#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_5_1 : 5#u64 + 1#u64 = ok 6#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_0_2 : 0#u64 + 2#u64 = ok 2#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_1_2 : 1#u64 + 2#u64 = ok 3#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_3_2 : 3#u64 + 2#u64 = ok 5#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_4_2 : 4#u64 + 2#u64 = ok 6#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_5_2 : 5#u64 + 2#u64 = ok 7#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_0_4 : 0#u64 + 4#u64 = ok 4#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_1_4 : 1#u64 + 4#u64 = ok 5#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_2_4 : 2#u64 + 4#u64 = ok 6#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_3_4 : 3#u64 + 4#u64 = ok 7#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_4_4 : 4#u64 + 4#u64 = ok 8#u64 := u64_add_lit (by decide) (by decide)
private lemma u64_add_5_4 : 5#u64 + 4#u64 = ok 9#u64 := u64_add_lit (by decide) (by decide)

private lemma u64_sub_1_1 : 1#u64 - 1#u64 = ok 0#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_2_1 : 2#u64 - 1#u64 = ok 1#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_3_1 : 3#u64 - 1#u64 = ok 2#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_4_1 : 4#u64 - 1#u64 = ok 3#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_5_1 : 5#u64 - 1#u64 = ok 4#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_4_3 : 4#u64 - 3#u64 = ok 1#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_5_3 : 5#u64 - 3#u64 = ok 2#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_4_4 : 4#u64 - 4#u64 = ok 0#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_5_4 : 5#u64 - 4#u64 = ok 1#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_6_4 : 6#u64 - 4#u64 = ok 2#u64 := u64_sub_lit (by decide) (by decide)
private lemma u64_sub_7_4 : 7#u64 - 4#u64 = ok 3#u64 := u64_sub_lit (by decide) (by decide)

private lemma u64_rem_0_4 : 0#u64 % 4#u64 = ok 0#u64 := u64_rem_lit (by decide) (by decide)
private lemma u64_rem_1_4 : 1#u64 % 4#u64 = ok 1#u64 := u64_rem_lit (by decide) (by decide)
private lemma u64_rem_3_4 : 3#u64 % 4#u64 = ok 3#u64 := u64_rem_lit (by decide) (by decide)
private lemma u64_rem_4_4 : 4#u64 % 4#u64 = ok 0#u64 := u64_rem_lit (by decide) (by decide)
private lemma u64_rem_5_4 : 5#u64 % 4#u64 = ok 1#u64 := u64_rem_lit (by decide) (by decide)

private lemma u64_div_0_4 : 0#u64 / 4#u64 = ok 0#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_1_4 : 1#u64 / 4#u64 = ok 0#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_3_4 : 3#u64 / 4#u64 = ok 0#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_4_4 : 4#u64 / 4#u64 = ok 1#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_5_4 : 5#u64 / 4#u64 = ok 1#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_1_2 : 1#u64 / 2#u64 = ok 0#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_3_2 : 3#u64 / 2#u64 = ok 1#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_4_2 : 4#u64 / 2#u64 = ok 2#u64 := u64_div_lit (by decide) (by decide)
private lemma u64_div_5_2 : 5#u64 / 2#u64 = ok 2#u64 := u64_div_lit (by decide) (by decide)

private lemma ubk_monus_2_4 : UBK.monus () 2#u64 4#u64 = ok 0#u64 := ubk_monus_lit (by decide)
private lemma ubk_monus_3_4 : UBK.monus () 3#u64 4#u64 = ok 0#u64 := ubk_monus_lit (by decide)
private lemma ubk_monus_5_4 : UBK.monus () 5#u64 4#u64 = ok 1#u64 := ubk_monus_lit (by decide)

private lemma ubk_rem_def (x y : U64) : UBK.rem () x y = x % y := rfl
private lemma ubk_div_def (x y : U64) : UBK.div () x y = x / y := rfl
private lemma ub_one : U64Backend.Insts.Molt_petitBackendU64Bool.one () = ok 1#u64 := rfl
private lemma ub_zero : U64Backend.Insts.Molt_petitBackendU64Bool.zero () = ok 0#u64 := rfl
private lemma ub_add (x y : U64) : U64Backend.Insts.Molt_petitBackendU64Bool.add () x y = x + y := rfl
private lemma ub_bc (b : Bool) : U64Backend.Insts.Molt_petitBackendU64Bool.bool_const () b = ok b := rfl
private lemma ub_eq (x y : U64) : U64Backend.Insts.Molt_petitBackendU64Bool.eq () x y = ok (decide (x = y)) := rfl
private lemma ub_lt (x y : U64) : U64Backend.Insts.Molt_petitBackendU64Bool.lt () x y = ok (decide (x < y)) := rfl
private lemma u64OfNat_0 : u64OfNat 0 = 0#u64 := UScalar.eq_of_val_eq (by decide)
private lemma u64OfNat_1 : u64OfNat 1 = 1#u64 := UScalar.eq_of_val_eq (by decide)
private lemma u64OfNat_2 : u64OfNat 2 = 2#u64 := UScalar.eq_of_val_eq (by decide)
private lemma u64OfNat_3 : u64OfNat 3 = 3#u64 := UScalar.eq_of_val_eq (by decide)
private lemma u64OfNat_4 : u64OfNat 4 = 4#u64 := UScalar.eq_of_val_eq (by decide)
private lemma u64OfNat_5 : u64OfNat 5 = 5#u64 := UScalar.eq_of_val_eq (by decide)

private lemma nat_div_1_4 : 1 / 4 = 0 := rfl
private lemma nat_div_3_4 : 3 / 4 = 0 := rfl
private lemma nat_div_4_4 : 4 / 4 = 1 := rfl
private lemma nat_div_5_4 : 5 / 4 = 1 := rfl
private lemma nat_div_1_2 : 1 / 2 = 0 := rfl
private lemma nat_div_3_2 : 3 / 2 = 1 := rfl
private lemma nat_div_4_2 : 4 / 2 = 2 := rfl
private lemma nat_div_5_2 : 5 / 2 = 2 := rfl

private lemma res_bind_ite {α β : Type} (c : Prop) [Decidable c]
    (t e : Result α) (k : α → Result β) :
    ((if c then t else e) >>= k) =
      if c then (t >>= k) else (e >>= k) := by
  by_cases hc : c <;> simp [hc]

private lemma res_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

private lemma res_bind_ok {α : Type} (x : Result α) : (x >>= fun a => ok a) = x := by
  cases x <;> rfl

private lemma u64_sub_max_1 :
    18446744073709551615#u64 - 1#u64 = ok 18446744073709551614#u64 :=
  u64_sub_lit (by decide) (by decide)

private lemma u64_sub_max_2 :
    18446744073709551614#u64 - 1#u64 = ok 18446744073709551613#u64 :=
  u64_sub_lit (by decide) (by decide)

private lemma u64_sub_max_5 :
    18446744073709551614#u64 - 5#u64 = ok 18446744073709551609#u64 :=
  u64_sub_lit (by decide) (by decide)

local macro "u64_res_done" : tactic =>
  `(tactic| (
    try dsimp
    try simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
      beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq]
    repeat (first
      | rfl
      | (rw [if_pos (by decide)]; try dsimp; try simp only [res_bind_assoc, res_bind_ite, res_bind_ok,
          bind_tc_ok, beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq])
      | (rw [if_neg (by decide)]; try dsimp; try simp only [res_bind_assoc, res_bind_ite, res_bind_ok,
          bind_tc_ok, beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq]))))

private lemma handleBlockId_a_mod (slot height : U64) (prev psig : Option Hash)
    (ch : Hash) (ki : U64) (hs : slot.val < 65536) :
    (handleBlockId slot height prev psig ch ki).a.val % 65536 = slot.val := by
  simp only [handleBlockId, u64OfNat]
  have h64 : (BitVec.ofNat 64 (slot.val + height.val * 65536 +
      (ch.a.val % 65536) * 4294967296 + (ki.val % 65536) * 281474976710656)).toNat =
      (slot.val + height.val * 65536 +
        (ch.a.val % 65536) * 4294967296 + (ki.val % 65536) * 281474976710656) % 2 ^ 64 := by
    simp only [BitVec.toNat_ofNat]
  change (BitVec.ofNat 64 _).toNat % 65536 = slot.val
  rw [h64]
  have hdiv : 65536 ∣ 2 ^ 64 := by norm_num
  rw [Nat.mod_mod_of_dvd _ hdiv]
  have h1 : slot.val + height.val * 65536 +
      (ch.a.val % 65536) * 4294967296 + (ki.val % 65536) * 281474976710656 =
      slot.val + 65536 * (height.val + (ch.a.val % 65536) * 65536 + (ki.val % 65536) * 4294967296) := by
    ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

private lemma hashToNat_mod (h : Hash) : hashToNat h % 65536 = h.a.val % 65536 := by
  simp only [hashToNat]
  have h64 : 2 ^ 64 = 65536 * 2 ^ 48 := by norm_num
  have h128 : 2 ^ 128 = 65536 * 2 ^ 112 := by norm_num
  have h192 : 2 ^ 192 = 65536 * 2 ^ 176 := by norm_num
  omega

private def exKi (mode : SelectMode) (s : Nat) : U64 :=
  match mode with
  | .Sched _ => u64OfNat (s / 2)
  | _ => u64OfNat (s / 4)

private def exKey (i ki : U64) : Hash := ⟨i, ki, 1#u64, 0#u64⟩
private def exSign (i : U64) (b : Block) : Hash := ⟨i, b.key_index, b.id.a, b.slot⟩

private def exG : Block :=
  let ch0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
  { slot := 0#u64
    height := 0#u64
    prev := none
    id := handleBlockId 0#u64 0#u64 none none ch0 0#u64
    contents_hash := ch0
    key_index := 0#u64 }

private def exSG : Hash := exSign 0#u64 exG
private def exGenCert : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
private def exCert1 : Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
private def exRoster : RosterList := .RCons 0#u64 (.RCons 1#u64 .RNil)

private def exCh1 : Hash := ⟨1#u64, 0#u64, 0#u64, 0#u64⟩
private def exCh1Alt : Hash := ⟨2#u64, 0#u64, 0#u64, 0#u64⟩
private def exCh3 : Hash := ⟨3#u64, 0#u64, 0#u64, 0#u64⟩
private def exCh4 : Hash := ⟨4#u64, 0#u64, 0#u64, 0#u64⟩
private def exCh5 : Hash := ⟨5#u64, 0#u64, 0#u64, 0#u64⟩

private def mkExBlock (slot height : U64) (prev psig : Option Hash) (ch : Hash) (ki : U64) : Block :=
  { slot := slot
    height := height
    prev := prev
    id := handleBlockId slot height prev psig ch ki
    contents_hash := ch
    key_index := ki }

private def exB1 (mode : SelectMode) : Block :=
  mkExBlock 1#u64 1#u64 (some exG.id) (some exSG) exCh1 (exKi mode 1)

private def exSig1 (mode : SelectMode) : Hash := exSign 1#u64 (exB1 mode)
private def exSb1 (mode : SelectMode) : SignedBlock := ⟨exB1 mode, exSig1 mode⟩

private def exB1Alt (mode : SelectMode) : Block :=
  mkExBlock 1#u64 1#u64 (some exG.id) (some exSG) exCh1Alt (exKi mode 1)

private def exB3 (mode : SelectMode) : Block :=
  mkExBlock 3#u64 2#u64 (some (exB1 mode).id) (some (exSig1 mode)) exCh3 (exKi mode 3)

private def exSig3 (mode : SelectMode) : Hash := exSign 3#u64 (exB3 mode)
private def exSb3 (mode : SelectMode) : SignedBlock := ⟨exB3 mode, exSig3 mode⟩

private def exB4 (mode : SelectMode) : Block :=
  mkExBlock 4#u64 3#u64 (some (exB3 mode).id) (some (exSig3 mode)) exCh4 (exKi mode 4)

private def exSig4 (mode : SelectMode) : Hash := exSign 0#u64 (exB4 mode)
private def exSb4 (mode : SelectMode) : SignedBlock := ⟨exB4 mode, exSig4 mode⟩

private def exB5 (mode : SelectMode) : Block :=
  mkExBlock 5#u64 4#u64 (some (exB4 mode).id) (some (exSig4 mode)) exCh5 (exKi mode 5)

private def exSig5 (mode : SelectMode) : Hash := exSign 1#u64 (exB5 mode)
private def exSb5 (mode : SelectMode) : SignedBlock := ⟨exB5 mode, exSig5 mode⟩

private def exSfx1 (mode : SelectMode) : SignedChain :=
  .SCons (exB1 mode) (exSig1 mode) .SNil

private def exSfx3 (mode : SelectMode) : SignedChain :=
  .SCons (exB1 mode) (exSig1 mode) (.SCons (exB3 mode) (exSig3 mode) .SNil)

private def exSfx4 (mode : SelectMode) : SignedChain :=
  .SCons (exB1 mode) (exSig1 mode) (.SCons (exB3 mode) (exSig3 mode)
    (.SCons (exB4 mode) (exSig4 mode) .SNil))

private def exSfx5 (mode : SelectMode) : SignedChain :=
  .SCons (exB1 mode) (exSig1 mode) (.SCons (exB3 mode) (exSig3 mode)
    (.SCons (exB4 mode) (exSig4 mode) (.SCons (exB5 mode) (exSig5 mode) .SNil)))

private def exCc0 : CertifiedChain := .CC exGenCert .SNil
private def exCc1 (mode : SelectMode) : CertifiedChain := .CC exGenCert (exSfx1 mode)
private def exCc3 (mode : SelectMode) : CertifiedChain := .CC exGenCert (exSfx3 mode)
private def exCc4 (mode : SelectMode) : CertifiedChain := .CC exGenCert (exSfx4 mode)
private def exCc4Cert (mode : SelectMode) : CertifiedChain :=
  .CC exCert1 (.SCons (exB4 mode) (exSig4 mode) .SNil)
private def exCc5 (mode : SelectMode) : CertifiedChain := .CC exGenCert (exSfx5 mode)

private def toWireBlock (b : Block) : WireBlock :=
  { slot := b.slot, height := b.height, contents_hash := b.contents_hash, key_index := b.key_index }

private def exWsfx1 (mode : SelectMode) : WireSignedChain :=
  .WCons (toWireBlock (exB1 mode)) (exSig1 mode) .WNil

private def exWsfx3 (mode : SelectMode) : WireSignedChain :=
  .WCons (toWireBlock (exB1 mode)) (exSig1 mode)
    (.WCons (toWireBlock (exB3 mode)) (exSig3 mode) .WNil)

private def exWsfx4 (mode : SelectMode) : WireSignedChain :=
  .WCons (toWireBlock (exB1 mode)) (exSig1 mode)
    (.WCons (toWireBlock (exB3 mode)) (exSig3 mode)
      (.WCons (toWireBlock (exB4 mode)) (exSig4 mode) .WNil))

private def exWsfx5 (mode : SelectMode) : WireSignedChain :=
  .WCons (toWireBlock (exB1 mode)) (exSig1 mode)
    (.WCons (toWireBlock (exB3 mode)) (exSig3 mode)
      (.WCons (toWireBlock (exB4 mode)) (exSig4 mode)
        (.WCons (toWireBlock (exB5 mode)) (exSig5 mode) .WNil)))

private def exWcc1 (mode : SelectMode) : WireCertifiedChain := .WCC exGenCert (exWsfx1 mode)
private def exWcc3 (mode : SelectMode) : WireCertifiedChain := .WCC exGenCert (exWsfx3 mode)
private def exWcc4 (mode : SelectMode) : WireCertifiedChain := .WCC exGenCert (exWsfx4 mode)
private def exWcc5 (mode : SelectMode) : WireCertifiedChain := .WCC exGenCert (exWsfx5 mode)

private def exCtxL7b (mode : SelectMode) : HandleCrypto :=
  { n := 4#u64, q := 3#u64, mode := mode, G := exG, sG := exSG, certStore := [[]] }

private def exCtxL8 (mode : SelectMode) : HandleCrypto :=
  { n := 4#u64, q := 3#u64, mode := mode, G := exG, sG := exSG
    certStore := [[], [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)]] }

private def exLog (mode : SelectMode) : MoltPetit.Model.TimedLog
  | 1 => {toModelBlock (exB1 mode)}
  | 3 => {toModelBlock (exB3 mode)}
  | 4 => {toModelBlock (exB4 mode)}
  | 5 => {toModelBlock (exB5 mode)}
  | _ => ∅

private def exRecvPostWire (mode : SelectMode) (_p : Fin 4) : Nat → WireCertifiedChainList
  | 1 => .WCCCons (exWcc1 mode) .WCCNil
  | 2 => .WCCCons (exWcc1 mode) .WCCNil
  | 3 => .WCCCons (exWcc1 mode) (.WCCCons (exWcc3 mode) .WCCNil)
  | 4 => .WCCCons (exWcc1 mode) (.WCCCons (exWcc3 mode) (.WCCCons (exWcc4 mode) .WCCNil))
  | 5 => .WCCCons (exWcc1 mode) (.WCCCons (exWcc3 mode)
          (.WCCCons (exWcc4 mode) (.WCCCons (exWcc5 mode) .WCCNil)))
  | _ => .WCCNil

private def exPairAt (mode : SelectMode) : Nat → CertifiedChain
  | 0 => exCc0
  | 1 => exCc1 mode
  | 2 => exCc1 mode
  | 3 => exCc3 mode
  | 4 => exCc4 mode
  | 5 => exCc5 mode
  | _ => exCc0

private def exPrePairAt (mode : SelectMode) (s : Nat) : CertifiedChain :=
  exPairAt mode (s - 1)

private def exPreStartL8 (mode : SelectMode) (p : Fin 4) (s : Nat) : CertifiedChain :=
  if p.val = 0 ∧ s = 5 then exCc4Cert mode else exPairAt mode (s - 1)

private def exRuns (mode : SelectMode) (p : Fin 4) (s : Nat) : List ProducerRun :=
  if p.val = 1 ∧ s = 1 then
    [ { ownKi := 0#u64, contentsHash := exCh1, stage := .afterAttach, sealTick := 10,
        windowOpen := true, sk := some (exKey 1#u64 (exKi mode 1)),
        proposed := some (exB1 mode), sealedEntry := some (exSb1 mode),
        returned := some (exCc1 mode) },
      { ownKi := 0#u64, contentsHash := exCh1Alt, stage := .afterAttach, sealTick := 10,
        windowOpen := true, sk := some (exKey 1#u64 (exKi mode 1)),
        proposed := some (exB1Alt mode), sealedEntry := some (exSb1 mode),
        returned := some (exCc1 mode) } ]
  else if p.val = 3 ∧ s = 3 then
    [ { ownKi := 0#u64, contentsHash := exCh3, stage := .afterSeal, sealTick := 30,
        windowOpen := true, sk := some (exKey 3#u64 (exKi mode 3)),
        proposed := some (exB3 mode), sealedEntry := some (exSb3 mode),
        returned := none },
      { ownKi := 0#u64, contentsHash := exCh3, stage := .afterAttach, sealTick := 30,
        windowOpen := true, sk := some (exKey 3#u64 (exKi mode 3)),
        proposed := some (exB3 mode), sealedEntry := some (exSb3 mode),
        returned := some (exCc3 mode) } ]
  else if p.val = 0 ∧ s = 4 then
    [ { ownKi := 1#u64, contentsHash := exCh4, stage := .afterAttach, sealTick := 40,
        windowOpen := true, sk := some (exKey 0#u64 (exKi mode 4)),
        proposed := some (exB4 mode), sealedEntry := some (exSb4 mode),
        returned := some (exCc4 mode) } ]
  else if p.val = 1 ∧ s = 5 then
    [ { ownKi := 1#u64, contentsHash := exCh5, stage := .afterAttach, sealTick := 50,
        windowOpen := true, sk := some (exKey 1#u64 (exKi mode 5)),
        proposed := some (exB5 mode), sealedEntry := some (exSb5 mode),
        returned := some (exCc5 mode) } ]
  else []

private def exSealTrace (mode : SelectMode) (p : Fin 4) : List SealCall :=
  let store1 : SealStore := .Entry (exSb1 mode) .Empty
  let store3 : SealStore := .Entry (exSb3 mode) .Empty
  let store4 : SealStore := .Entry (exSb4 mode) .Empty
  let store15 : SealStore := .Entry (exSb5 mode) store1
  match p.val with
  | 0 =>
    [ { slot := 4, runIdx := 0, tick := 40, windowOpen := true,
        sk := some (exKey 0#u64 (exKi mode 4)), block := exB4 mode,
        storeBefore := .Empty, res := ⟨store4, some (exSb4 mode)⟩, isNewBox := false } ]
  | 1 =>
    [ { slot := 1, runIdx := 0, tick := 10, windowOpen := true,
        sk := some (exKey 1#u64 (exKi mode 1)), block := exB1 mode,
        storeBefore := .Empty, res := ⟨store1, some (exSb1 mode)⟩, isNewBox := false },
      { slot := 1, runIdx := 1, tick := 10, windowOpen := true,
        sk := some (exKey 1#u64 (exKi mode 1)), block := exB1Alt mode,
        storeBefore := store1, res := ⟨store1, some (exSb1 mode)⟩, isNewBox := false },
      { slot := 5, runIdx := 0, tick := 50, windowOpen := true,
        sk := some (exKey 1#u64 (exKi mode 5)), block := exB5 mode,
        storeBefore := store1, res := ⟨store15, some (exSb5 mode)⟩, isNewBox := false } ]
  | 3 =>
    [ { slot := 3, runIdx := 0, tick := 30, windowOpen := true,
        sk := some (exKey 3#u64 (exKi mode 3)), block := exB3 mode,
        storeBefore := .Empty, res := ⟨store3, some (exSb3 mode)⟩, isNewBox := false },
      { slot := 3, runIdx := 1, tick := 30, windowOpen := true,
        sk := some (exKey 3#u64 (exKi mode 3)), block := exB3 mode,
        storeBefore := store3, res := ⟨store3, some (exSb3 mode)⟩, isNewBox := false } ]
  | _ => []

private lemma exSlot_lt_65536 (s : U64) (hs : s.val ≤ 5) : s.val < 65536 := by omega

private lemma exKi_lt_65536 (mode : SelectMode) (s : Nat) (hs : s ≤ 5) :
    (exKi mode s).val < 65536 := by
  cases mode <;> simp only [exKi, u64OfNat] <;>
    (change (BitVec.ofNat 64 _).toNat < 65536; simp only [BitVec.toNat_ofNat]; omega)

private lemma exModelBlock_id_mod_G :
    (toModelBlock exG).id % 65536 = 0 := by
  simp only [toModelBlock, exG, hashToNat_mod]
  exact handleBlockId_a_mod 0#u64 0#u64 none none ⟨0#u64, 0#u64, 0#u64, 0#u64⟩ 0#u64 (by decide)

private lemma exModelBlock_id_mod_B1 (mode : SelectMode) :
    (toModelBlock (exB1 mode)).id % 65536 = 1 := by
  simp only [toModelBlock, exB1, mkExBlock, hashToNat_mod]
  exact handleBlockId_a_mod 1#u64 1#u64 (some exG.id) (some exSG) exCh1 (exKi mode 1) (by decide)

private lemma exModelBlock_id_mod_B3 (mode : SelectMode) :
    (toModelBlock (exB3 mode)).id % 65536 = 3 := by
  simp only [toModelBlock, exB3, mkExBlock, hashToNat_mod]
  exact handleBlockId_a_mod 3#u64 2#u64 (some (exB1 mode).id) (some (exSig1 mode)) exCh3 (exKi mode 3) (by decide)

private lemma exModelBlock_id_mod_B4 (mode : SelectMode) :
    (toModelBlock (exB4 mode)).id % 65536 = 4 := by
  simp only [toModelBlock, exB4, mkExBlock, hashToNat_mod]
  exact handleBlockId_a_mod 4#u64 3#u64 (some (exB3 mode).id) (some (exSig3 mode)) exCh4 (exKi mode 4) (by decide)

private lemma exModelBlock_id_mod_B5 (mode : SelectMode) :
    (toModelBlock (exB5 mode)).id % 65536 = 5 := by
  simp only [toModelBlock, exB5, mkExBlock, hashToNat_mod]
  exact handleBlockId_a_mod 5#u64 4#u64 (some (exB4 mode).id) (some (exSig4 mode)) exCh5 (exKi mode 5) (by decide)

private lemma exWireSuffixCryptoTotal (ctx : HandleCrypto) (n : U64) :
    ∀ (pid psig : Hash) (wsfx : WireSignedChain),
      WireSuffixCryptoTotal handleCryptoD ctx n pid psig wsfx
  | _, _, .WNil => trivial
  | pid, psig, .WCons wb sig tl => by
    refine ⟨handleBlockId wb.slot wb.height (some pid) (some psig) wb.contents_hash wb.key_index,
      rfl, ?_, exWireSuffixCryptoTotal ctx n _ sig tl⟩
    intro i _
    exact ⟨⟨i, wb.key_index, 1#u64, 0#u64⟩, rfl, _, rfl⟩

private lemma exHandleCrypto_total (ctx : HandleCrypto) (n : U64) (mode : SelectMode)
    (cand : WireCertifiedChain) :
    CryptoTotalOn handleCryptoD ctx n mode cand := by
  intro cert wsfx hcand
  subst hcand
  refine ⟨handleCertState ctx cert, handleCertTipSig ctx cert, ?_⟩
  have hv : ∃ b : Bool, handleCryptoD.CryptoInst.cert_verify ctx cert = ok b := by
    simp only [handleCryptoD, handleCryptoInst]
    split_ifs
    · cases ctx.certStore[cert.a.val]? with
      | none => exact ⟨false, rfl⟩
      | some bs => exact ⟨_, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b, hb⟩ := hv
  exact ⟨b, rfl, rfl, hb, fun _ => ⟨handleCertGen ctx cert, rfl⟩,
    exWireSuffixCryptoTotal ctx n _ _ wsfx⟩

private lemma exCertState_genCert (ctx : HandleCrypto) (hn : ctx.n = 4#u64) (hG : ctx.G = exG)
    (h0 : ctx.certStore[0]? = some []) :
    handleCertState ctx exGenCert = genesisState 4 exG := by
  simp [handleCertState, exGenCert, h0, hn, hG]

private lemma exCertTipSig_genCert (ctx : HandleCrypto) (h0 : ctx.certStore[0]? = some [])
    (hsG : ctx.sG = exSG) :
    handleCertTipSig ctx exGenCert = exSG := by
  simp [handleCertTipSig, exGenCert, h0, hsG]

private lemma exCertFloors_genCert (ctx : HandleCrypto) (hn : ctx.n = 4#u64) (hG : ctx.G = exG)
    (h0 : ctx.certStore[0]? = some []) :
    handleCertFloorsState ctx exGenCert = initFloors 4 0#u64 := by
  simp [handleCertFloorsState, exGenCert, h0, hn, hG, exG]

private lemma exCertGen_genCert (ctx : HandleCrypto) (h0 : ctx.certStore[0]? = some [])
    (hG : ctx.G = exG) :
    handleCertGen ctx exGenCert = 0#u64 := by
  simp [handleCertGen, exGenCert, h0, hG, exG]

private lemma exAttestsMode_genCert (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG)
    (h0 : ctx.certStore[0]? = some []) :
    AttestsMode handleCryptoD ctx 4#u64 q mode exG exSG exGenCert [] := by
  refine ⟨genesisState 4 exG, exSG, ?_, ?_, ?_⟩
  · rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0]
  · rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG]
  · cases mode with
    | Plain => exact ⟨rfl, rfl⟩
    | KeyMono =>
      refine ⟨initFloors 4 0#u64, ?_, rfl, rfl, rfl⟩
      rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0]
    | Sched era => exact ⟨rfl, rfl⟩
    | Lock =>
      refine ⟨0#u64, ?_, rfl, rfl, rfl⟩
      rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG]

private lemma exCertVerify_genCert (ctx : HandleCrypto)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG)
    (h0 : ctx.certStore[0]? = some []) :
    handleCryptoD.CryptoInst.cert_verify ctx exGenCert = ok true := by
  have hatt : AttestsMode handleCryptoD ctx 4#u64 ctx.q ctx.mode exG exSG exGenCert [] :=
    exAttestsMode_genCert ctx ctx.q ctx.mode hn hG hsG h0
  simp only [handleCryptoD, handleCryptoInst, exGenCert]
  rw [if_pos (by simp)]
  have h0' : ctx.certStore[(0#u64).val]? = some [] := h0
  rw [h0']
  dsimp only
  exact congrArg ok (@decide_eq_true _ (Classical.propDecidable _) (by simpa only [hn, hG, hsG] using hatt))

private lemma exCertVerify_onlyGen (mode : SelectMode) (cert : Hash)
    (hVer : handleCryptoD.CryptoInst.cert_verify (exCtxL7b mode) cert = ok true) :
    cert = exGenCert := by
  simp only [handleCryptoD, handleCryptoInst] at hVer
  split_ifs at hVer with hbcd
  · simp only [exCtxL7b] at hVer
    rcases Nat.eq_zero_or_pos cert.a.val with ha | ha
    · cases cert
      simp only [exGenCert]
      congr 1
      · exact UScalar.eq_of_val_eq ha
      · exact hbcd.1
      · exact hbcd.2.1
      · exact hbcd.2.2
    · have hnone : (([[]] : List (List (Block × Hash)))[cert.a.val]?) = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hnone] at hVer
      simp at hVer
  · simp at hVer

private lemma cert_step_core_be_slot_lt {n q : U64} {st : CertStateG U64} {b : Block}
    (h : cert_step_core_be UBK () n q st (toBlockG b) = ok true) :
    st.tip_slot.val < b.slot.val := by
  dsimp [cert_step_core_be, UBK, U64Backend.Insts.Molt_petitBackendKU64Bool,
    U64Backend.Insts.Molt_petitBackendU64Bool,
    U64Backend.Insts.Molt_petitBackendU64Bool.and] at h
  obtain ⟨t, _, h⟩ := bind_inv h
  obtain ⟨succ, _, h⟩ := bind_inv h
  obtain ⟨h_ok, _, h⟩ := bind_inv h
  obtain ⟨slot_ok, hslot_ok, h⟩ := bind_inv h
  obtain ⟨prev_eq, _, h⟩ := bind_inv h
  obtain ⟨has, _, h⟩ := bind_inv h
  obtain ⟨prev_ok, _, h⟩ := bind_inv h
  obtain ⟨t1, ht1, h⟩ := bind_inv h
  obtain ⟨links, hlinks, h⟩ := bind_inv h
  obtain ⟨t2, _, h⟩ := bind_inv h
  obtain ⟨ts2, _, h⟩ := bind_inv h
  obtain ⟨lo, _, h⟩ := bind_inv h
  obtain ⟨base, _, h⟩ := bind_inv h
  obtain ⟨anchors, _, h⟩ := bind_inv h
  obtain ⟨t3, _, h⟩ := bind_inv h
  split at h
  · rename_i hlinks_t
    injection h with h; subst h; subst hlinks_t
    split at hlinks
    · rename_i ht1_t
      injection hlinks with hlinks; subst hlinks; subst ht1_t
      split at ht1
      · rename_i hh_t
        injection ht1 with ht1; subst ht1
        dsimp [U64Backend.Insts.Molt_petitBackendU64Bool.lt, toBlockG] at hslot_ok
        injection hslot_ok with hslot_ok
        exact of_decide_eq_true hslot_ok
      · simp at ht1
    · simp at hlinks
  · simp at h

private lemma foldCoreOut_tip_slot_le {n q : U64} :
    ∀ (bs : List Block) (st stO : CertStateG U64),
      FoldCoreOut n q st bs stO → st.tip_slot.val ≤ stO.tip_slot.val
  | [], st, stO, h => by rw [FoldCoreOut] at h; subst h; exact Nat.le_refl _
  | b :: bs, st, stO, h => by
    rcases h with ⟨hstep, t', _, hrest⟩
    exact Nat.le_trans (Nat.le_of_lt (cert_step_core_be_slot_lt hstep))
      (foldCoreOut_tip_slot_le bs (stepState b t') stO hrest)

private lemma foldKOut_tip_slot_le {n q : U64} :
    ∀ (bs : List Block) (st stO : CertStateG U64) (fl out : FloorsG U64),
      FoldKOut n q st fl bs stO out → st.tip_slot.val ≤ stO.tip_slot.val
  | [], st, stO, _, _, h => by unfold FoldKOut at h; rcases h with ⟨rfl, _⟩; exact Nat.le_refl _
  | b :: bs, st, stO, fl, out, h => by
    rcases h with ⟨hstep, t', fl', _, _, hrest⟩
    exact Nat.le_trans (Nat.le_of_lt (cert_step_core_be_slot_lt (cert_step_k_be_core hstep)))
      (foldKOut_tip_slot_le bs (stepState b t') stO fl' out hrest)

private lemma foldSchedOut_tip_slot_le {n q era : U64} :
    ∀ (bs : List Block) (st stO : CertStateG U64),
      FoldSchedOut n q era st bs stO → st.tip_slot.val ≤ stO.tip_slot.val
  | [], st, stO, h => by rw [FoldSchedOut] at h; subst h; exact Nat.le_refl _
  | b :: bs, st, stO, h => by
    rcases h with ⟨hstep, t', _, hrest⟩
    exact Nat.le_trans (Nat.le_of_lt (cert_step_core_be_slot_lt (cert_step_sched_be_core hstep)))
      (foldSchedOut_tip_slot_le bs (stepState b t') stO hrest)

private lemma foldLockOut_tip_slot_le {n q : U64} :
    ∀ (bs : List Block) (st stO : CertStateG U64) (g gO : U64),
      FoldLockOut n q st g bs stO gO → st.tip_slot.val ≤ stO.tip_slot.val
  | [], st, stO, _, _, h => by unfold FoldLockOut at h; rcases h with ⟨rfl, _⟩; exact Nat.le_refl _
  | b :: bs, st, stO, g, gO, h => by
    rcases h with ⟨hstep, t', _, hrest⟩
    exact Nat.le_trans (Nat.le_of_lt (cert_step_core_be_slot_lt (cert_step_lock_be_core hstep)))
      (foldLockOut_tip_slot_le bs (stepState b t') stO b.key_index gO hrest)

private lemma attsGenCert_bs_nil {ctx : HandleCrypto} {q : U64} {mode : SelectMode}
    {bs : List (Block × Hash)}
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (h0 : ctx.certStore[0]? = some [])
    (hAtt : AttestsMode handleCryptoD ctx 4#u64 q mode exG exSG exGenCert bs) :
    bs = [] := by
  rcases hAtt with ⟨stO, ts, hst, _, hmode⟩
  rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0] at hst
  injection hst with hst; subst hst
  have h4 : (4#u64).val = 4 := rfl
  cases bs with
  | nil => rfl
  | cons p rest =>
    cases mode with
    | Plain =>
      rcases hmode.2 with ⟨hstep, _, _, hrest⟩
      have hlt := cert_step_core_be_slot_lt hstep
      have hle := foldCoreOut_tip_slot_le _ _ _ hrest
      have h0' : (genesisState 4 exG).tip_slot.val = 0 := rfl
      simp only [stepState, h4] at hlt hle; rw [h0'] at hlt hle; omega
    | KeyMono =>
      rcases hmode with ⟨out, _, _, hfold⟩
      unfold FoldKOut at hfold
      rcases hfold with ⟨hstep, _, _, _, _, hrest⟩
      have hlt := cert_step_core_be_slot_lt (cert_step_k_be_core hstep)
      have hle := foldKOut_tip_slot_le _ _ _ _ _ hrest
      have h0' : (genesisState 4 exG).tip_slot.val = 0 := rfl
      simp only [stepState, h4] at hlt hle; rw [h0'] at hlt hle; omega
    | Sched era =>
      rcases hmode.2 with ⟨hstep, _, _, hrest⟩
      have hlt := cert_step_core_be_slot_lt (cert_step_sched_be_core hstep)
      have hle := foldSchedOut_tip_slot_le _ _ _ hrest
      have h0' : (genesisState 4 exG).tip_slot.val = 0 := rfl
      simp only [stepState, h4] at hlt hle; rw [h0'] at hlt hle; omega
    | Lock =>
      rcases hmode with ⟨gO, _, _, hfold⟩
      unfold FoldLockOut at hfold
      rcases hfold with ⟨hstep, _, _, hrest⟩
      have hlt := cert_step_core_be_slot_lt (cert_step_lock_be_core hstep)
      have hle := foldLockOut_tip_slot_le _ _ _ _ _ hrest
      have h0' : (genesisState 4 exG).tip_slot.val = 0 := rfl
      simp only [stepState, h4] at hlt hle; rw [h0'] at hlt hle; omega

private lemma exQuorum4 : quorum 4#u64 = ok 3#u64 := by
  have h8 : 4#u64 + 4#u64 = ok 8#u64 := u64_add_4_4
  have h10 : 8#u64 + 2#u64 = ok 10#u64 := u64_add_lit (by decide) (by decide)
  have h3 : 10#u64 / 3#u64 = ok 3#u64 := u64_div_lit (by decide) (by decide)
  simp only [quorum, h8, h10, h3, bind_tc_ok]

private lemma exCore1 (mode : SelectMode) :
    cert_step_core_be UBK () 4#u64 3#u64 (genesisState 4 exG) (toBlockG (exB1 mode)) = ok true := by
  refine cert_step_core_be_complete (by decide) (by decide) exQuorum4
    (tailRepr_genesisState 4 exG) (by decide) (by decide)
    (by simp [exB1, mkExBlock]) (by simp [exB1, mkExBlock])
    (entrySlots_initTail_bound (n := 4) (slot := exG.slot) (by decide))
    rfl (by simp [toModelBlock, exB1, mkExBlock]; decide) ?_ ?_
  · simp [toModelBlock, modelClaimOf, exB1, mkExBlock, exG]
  · intro u hlo hhi
    change 0 + 2 ≤ u + 4 at hlo
    change u + 4 ≤ 1 + 1 at hhi
    omega

private lemma exCertNextTail_1 :
    cert_next_tail_be UB () (genesisState 4 exG).tail 1#u64 =
      ok (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 .TNil))) := by
  simp [cert_next_tail_be, tail_push_be, genesisState, initTail, padTail, exG, ub_one, bind_tc_ok]

private lemma exCertNextTail_3 :
    cert_next_tail_be UB ()
        (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 .TNil))) 3#u64 =
      ok (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 (.TCons 1#u64 3#u64 .TNil))) := by
  simp [cert_next_tail_be, tail_push_be, ub_one, bind_tc_ok]

private lemma exCore3 (mode : SelectMode) :
    cert_step_core_be UBK () 4#u64 3#u64
      (stepState (exB1 mode) (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 .TNil))))
      (toBlockG (exB3 mode)) = ok true := by
  have hrep1 := cert_next_tail_be_repr (exB1 mode) exQuorum4 (by decide)
    (tailRepr_genesisState 4 exG) (exCore1 mode) exCertNextTail_1
  have hrest1 := entrySlots_cert_next_tail_bound (b := exB1 mode)
    (entrySlots_initTail_bound (n := 4) (slot := exG.slot) (by decide))
    (by simp [exB1, mkExBlock]) exCertNextTail_1
  refine @cert_step_core_be_complete 4#u64 3#u64
    (stepState (exB1 mode) (.TCons 0#u64 0#u64 (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 .TNil))))
    (exB3 mode) _ (by decide) (by decide) exQuorum4 hrep1
    (by simp [stepState, exB1, mkExBlock]) (by simp [stepState, exB1, mkExBlock])
    (by simp [exB3, mkExBlock]) (by simp [exB3, mkExBlock])
    hrest1 ?_ (by simp [toModelBlock, exB1, exB3, mkExBlock]) ?_ ?_
  · simp [toModelBlock, exB1, exB3, mkExBlock]
  · simp [toModelBlock, exB1, exB3, mkExBlock]
  · intro u hlo hhi
    change 1 + 2 ≤ u + 4 at hlo
    change u + 4 ≤ 3 + 1 at hhi
    have hu : u = 0 := by omega
    subst hu
    simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
      modelClaimOf, toModelBlock, exG, exB1, exB3, mkExBlock]

private lemma exCertState_cert1 (mode : SelectMode) :
    handleCertState (exCtxL8 mode) exCert1 =
      stepState (exB3 mode) (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 (.TCons 1#u64 3#u64 .TNil))) := by
  have h1v : (1#u64).val = 1 := rfl
  have h4v : (4#u64).val = 4 := rfl
  simp only [handleCertState, exCtxL8, exCert1, h1v, h4v, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    exB1, exB3, mkExBlock]
  rw [exCertNextTail_1]
  dsimp only [stepState]
  rw [exCertNextTail_3]

private lemma exAttestsMode_cert1 (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    AttestsMode handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG exCert1
      [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)] := by
  have ht1 := exCertNextTail_1
  have ht3 := exCertNextTail_3
  have hst := exCertState_cert1 mode
  have hts : handleCertTipSig (exCtxL8 mode) exCert1 = exSig3 mode := by
    simp [handleCertTipSig, exCtxL8, exCert1]
  have hSigHist : SigHist handleCryptoD (exCtxL8 mode) 4#u64 exSG
      [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)] (exSig3 mode) := by
    refine ⟨⟨1#u64, exKey 1#u64 (exKi mode 1), ?_, rfl, ?_⟩, rfl, ?_⟩
    · simp [producer_for_slot, exB1, mkExBlock, u64_rem_1_4]
    · simpa [exKey, exSig1, exSign] using
        handleCryptoD_verify_self (exCtxL8 mode) 1#u64 (exB1 mode)
    refine ⟨⟨3#u64, exKey 3#u64 (exKi mode 3), ?_, rfl, ?_⟩, rfl, rfl⟩
    · simp [producer_for_slot, exB3, mkExBlock, u64_rem_3_4]
    · simpa [exKey, exSig3, exSign] using
        handleCryptoD_verify_self (exCtxL8 mode) 3#u64 (exB3 mode)
  refine ⟨stepState (exB3 mode)
      (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 (.TCons 1#u64 3#u64 .TNil))),
    exSig3 mode, ?_, ?_, ?_⟩
  · rw [handleCryptoD_cert_state, hst]
  · rw [handleCryptoD_cert_tip_sig, hts]
  · cases mode with
    | Plain =>
      exact ⟨hSigHist, exCore1 .Plain, _, ht1, exCore3 .Plain, _, ht3, rfl⟩
    | KeyMono =>
      have hfl : handleCertFloorsState (exCtxL8 .KeyMono) exCert1 =
          .FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 .FNil))) := by
        simp [handleCertFloorsState, handleCertFloorsState.updateFloors, exCtxL8, exCert1,
          initFloors, zeroFloors, exG, exB1, exB3, mkExBlock, exKi, u64OfNat_0]
      have hlt0 : decide (0#u64 < 0#u64) = false := by decide
      have hfl1 : cert_next_floors_be UBK () 4#u64 (initFloors 4 0#u64) (toBlockG (exB1 .KeyMono)) 0#u64 =
          ok (initFloors 4 0#u64) := by
        simp only [cert_next_floors_be, floors_bump_be, toBlockG, exB1, mkExBlock, initFloors,
          zeroFloors, UBK, ubk_rem_def, u64_rem_1_4, ub_zero, ub_one, ub_add, ub_eq, ub_lt,
          hlt0, Bool.and_false, u64_backend_and, ubk_select_def,
          u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, bind_tc_ok]
        rfl
      have hfl3 : cert_next_floors_be UBK () 4#u64 (initFloors 4 0#u64) (toBlockG (exB3 .KeyMono)) 0#u64 =
          ok (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 .FNil)))) := by
        simp only [cert_next_floors_be, floors_bump_be, toBlockG, exB3, mkExBlock, initFloors,
          zeroFloors, UBK, ubk_rem_def, u64_rem_3_4, ub_zero, ub_one, ub_add, ub_eq, ub_lt,
          hlt0, Bool.and_false, u64_backend_and, ubk_select_def,
          u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, bind_tc_ok]
        rfl
      refine ⟨_, ?_, hSigHist, ?_, _, _, ht1, hfl1, ?_, _, _, ht3, hfl3, rfl, rfl⟩
      · rw [handleCryptoD_cert_floors_state, hfl]
      · exact cert_step_k_be_complete (by decide) (by decide)
          (by simp [exB1, mkExBlock]) (by decide) (exCore1 .KeyMono)
          (by simp [initFloors, zeroFloors, exB1, mkExBlock, exKi, u64OfNat_0, floorsFun, exG])
      · exact cert_step_k_be_complete (by decide) (by decide)
          (by simp [exB3, mkExBlock]) (by decide) (exCore3 .KeyMono)
          (by simp [initFloors, zeroFloors, exB3, mkExBlock, exKi, u64OfNat_0, floorsFun, exG])
    | Sched era =>
      have he : era = 2#u64 := hEra era rfl
      subst he
      refine ⟨hSigHist, ?_, _, ht1, ?_, _, ht3, rfl⟩
      · exact cert_step_sched_be_complete (by decide) (exCore1 (.Sched 2#u64)) (by
          simp [exB1, mkExBlock, exKi, u64OfNat_0])
      · exact cert_step_sched_be_complete (by decide) (exCore3 (.Sched 2#u64)) (by
          simp [exB3, mkExBlock, exKi, u64OfNat_1])
    | Lock =>
      have hg : handleCertGen (exCtxL8 .Lock) exCert1 = 0#u64 := by
        simp [handleCertGen, exCtxL8, exCert1, exB3, mkExBlock, exKi, u64OfNat_0]
      refine ⟨0#u64, ?_, hSigHist, ?_, _, ht1, ?_, _, ht3, rfl, rfl⟩
      · rw [handleCryptoD_cert_gen, hg]
      · exact cert_step_lock_be_complete (by decide) (exCore1 .Lock) (by
          simp [exG, exB1, mkExBlock, exKi, u64OfNat_0]) (by
          intro _; simp [exG, exB1, mkExBlock, exKi, u64OfNat_0])
      · exact cert_step_lock_be_complete (by decide) (exCore3 .Lock) (by
          simp [exB1, exB3, mkExBlock, exKi, u64OfNat_0]) (by
          intro _; simp [exB1, exB3, mkExBlock, exKi, u64OfNat_0])

private lemma exCertVerify_cert1 (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    handleCryptoD.CryptoInst.cert_verify (exCtxL8 mode) exCert1 = ok true := by
  have hatt := exAttestsMode_cert1 mode hEra
  simp only [handleCryptoD, handleCryptoInst, exCert1]
  rw [if_pos (by simp)]
  have h1 : (exCtxL8 mode).certStore[(1#u64).val]? =
      some [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)] := rfl
  rw [h1]
  dsimp only
  exact congrArg ok (@decide_eq_true _ (Classical.propDecidable _) hatt)

private lemma exModeSuffixOk (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    (match mode with
     | .Plain => True
     | .KeyMono => ∃ out, some (initFloors 4 0#u64) = some out ∧
         MoltPetit.Model.keyMonoFrom 4 (floorsFun out) [toModelBlock (exB1 mode)] = true
     | .Sched era => (Chain.Cons (exB1 mode) Chain.Nil = Chain.Nil ∨ 0 < era.val) ∧
         MoltPetit.Model.schedPinned (fun s => s / era.val) [toModelBlock (exB1 mode)] = true
     | .Lock => ∃ gO, some 0#u64 = some gO ∧
         MoltPetit.Model.lockstepFrom 4 0 gO.val [toModelBlock (exB1 mode)] = true) ∧
    (match mode with
     | .Plain => True
     | .KeyMono => ∃ out, some (initFloors 4 0#u64) = some out ∧
         MoltPetit.Model.keyMonoFrom 4 (floorsFun out)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode)] = true
     | .Sched era => (Chain.Cons (exB1 mode) (.Cons (exB3 mode) Chain.Nil) = Chain.Nil ∨ 0 < era.val) ∧
         MoltPetit.Model.schedPinned (fun s => s / era.val)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode)] = true
     | .Lock => ∃ gO, some 0#u64 = some gO ∧
         MoltPetit.Model.lockstepFrom 4 0 gO.val
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode)] = true) ∧
    (match mode with
     | .Plain => True
     | .KeyMono => ∃ out, some (initFloors 4 0#u64) = some out ∧
         MoltPetit.Model.keyMonoFrom 4 (floorsFun out)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode), toModelBlock (exB4 mode)] = true
     | .Sched era =>
         (Chain.Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)) = Chain.Nil ∨ 0 < era.val) ∧
         MoltPetit.Model.schedPinned (fun s => s / era.val)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode), toModelBlock (exB4 mode)] = true
     | .Lock => ∃ gO, some 0#u64 = some gO ∧
         MoltPetit.Model.lockstepFrom 4 0 gO.val
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode), toModelBlock (exB4 mode)] = true) ∧
    (match mode with
     | .Plain => True
     | .KeyMono => ∃ out, some (initFloors 4 0#u64) = some out ∧
         MoltPetit.Model.keyMonoFrom 4 (floorsFun out)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode),
            toModelBlock (exB4 mode), toModelBlock (exB5 mode)] = true
     | .Sched era =>
         (Chain.Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil))) = Chain.Nil ∨ 0 < era.val) ∧
         MoltPetit.Model.schedPinned (fun s => s / era.val)
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode),
            toModelBlock (exB4 mode), toModelBlock (exB5 mode)] = true
     | .Lock => ∃ gO, some 0#u64 = some gO ∧
         MoltPetit.Model.lockstepFrom 4 0 gO.val
           [toModelBlock (exB1 mode), toModelBlock (exB3 mode),
            toModelBlock (exB4 mode), toModelBlock (exB5 mode)] = true) := by
  cases mode with
  | Plain => exact ⟨trivial, trivial, trivial, trivial⟩
  | KeyMono =>
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;>
      (simp [initFloors, zeroFloors, floorsFun, MoltPetit.Model.keyMonoFrom,
        MoltPetit.Model.producerForSlot, toModelBlock, exB1, exB3, exB4, exB5,
        mkExBlock, exKi, u64OfNat_0, u64OfNat_1]; try decide)
  | Sched era =>
    have he : era = 2#u64 := hEra era rfl; subst he
    refine ⟨⟨Or.inr (by decide), ?_⟩, ⟨Or.inr (by decide), ?_⟩,
            ⟨Or.inr (by decide), ?_⟩, ⟨Or.inr (by decide), ?_⟩⟩ <;>
      (simp [MoltPetit.Model.schedPinned, toModelBlock, exB1, exB3, exB4, exB5,
        mkExBlock, exKi, u64OfNat_0, u64OfNat_1, u64OfNat_2]; try decide)
  | Lock =>
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;>
      (simp [MoltPetit.Model.lockstepFrom, toModelBlock, exB1, exB3, exB4, exB5,
        mkExBlock, exKi, u64OfNat_0, u64OfNat_1]; try decide)

private lemma exWellFormedWith_genCert (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (sfx : SignedChain) (s1 : Block) (tl' : Chain) (sTip : MoltPetit.Model.Block)
    (hstrip : strip_sigs sfx = ok (.Cons s1 tl'))
    (hsigs : sigs_ok handleCryptoD.CryptoInst 4#u64 ctx sfx = ok true)
    (hids : ids_ok handleCryptoD ctx (some exSG) sfx = ok true)
    (hlast : (toModelBlock s1 :: toModelChain tl').getLast? = some sTip)
    (hh : (toModelBlock s1).height = 1)
    (hs : 0 < (toModelBlock s1).slot)
    (hprev : (toModelBlock s1).prev = some (hashGToNat (genesisState 4 exG).tip_id))
    (hlinks : MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl') = true)
    (hdense : ∀ u : Nat, (0 : Int) + 2 - 4 ≤ (u : Int) → u + 4 ≤ sTip.slot + 1 →
      MoltPetit.Model.quorum 4 ≤
        MoltPetit.Model.windowCount ([toModelBlock exG] ++ toModelBlock s1 :: toModelChain tl') u 4)
    (hMode : match mode with
      | .Plain => True
      | .KeyMono => MoltPetit.Model.keyMonoFrom 4 (floorsFun (initFloors 4 0#u64))
          (toModelChain (.Cons s1 tl')) = true
      | .Sched era => 0 < era.val ∧
          MoltPetit.Model.schedPinned (fun s => s / era.val) (toModelChain (.Cons s1 tl')) = true
      | .Lock => MoltPetit.Model.lockstepFrom 4 0 0 (toModelChain (.Cons s1 tl')) = true) :
    WellFormedWith handleCryptoD ctx 4#u64 q mode exG exSG [] (.CC exGenCert sfx) := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hAtt := exAttestsMode_genCert ctx q mode hn hG hsG h0
  rcases hAtt with ⟨stO, ts, hst, hts, hmode⟩
  rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0] at hst
  rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG] at hts
  injection hst with hst; subst hst
  injection hts with hts; subst hts
  have hSfx : SuffixNonClockOk handleCryptoD ctx 4#u64 mode exG []
      (genesisState 4 exG) exSG
      (match mode with | .KeyMono => some (initFloors 4 0#u64) | _ => none)
      (match mode with | .Lock => some 0#u64 | _ => none)
      sfx := by
    refine ⟨.Cons s1 tl', hstrip, hsigs, hids,
      Or.inr ⟨s1, tl', sTip, rfl, hlast, hh, hs, hprev, hlinks, ?_⟩, ?_⟩
    · dsimp only
      intro u hlo hhi
      have htip0 : (modelClaimOf 4 (toModelBlock exG) []).tipSlot = 0 := rfl
      have htail0 : (modelClaimOf 4 (toModelBlock exG) []).tail = [toModelBlock exG] := rfl
      have h4v : (4#u64).val = 4 := rfl
      change (0 : Int) + 2 - 4 ≤ (u : Int) at hlo
      simp only [List.map_nil, h4v] at *
      rw [htail0]
      exact hdense u hlo hhi
    · cases mode with
      | Plain => trivial
      | KeyMono => exact ⟨initFloors 4 0#u64, rfl, hMode⟩
      | Sched era => exact ⟨Or.inr hMode.1, hMode.2⟩
      | Lock => exact ⟨0#u64, rfl, hMode⟩
  cases mode with
  | Plain => exact ⟨exGenCert, sfx, _, exSG, none, none, rfl, hVer,
      by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
      by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
      ⟨rfl, rfl, hmode⟩, hSfx⟩
  | KeyMono =>
    rcases hmode with ⟨out, hout, hAk⟩
    rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0] at hout
    injection hout with hout; subst hout
    exact ⟨exGenCert, sfx, _, exSG, some (initFloors 4 0#u64), none, rfl, hVer,
      by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
      by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
      ⟨_, rfl, rfl, by rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0], hAk⟩, hSfx⟩
  | Sched era =>
    exact ⟨exGenCert, sfx, _, exSG, none, none, rfl, hVer,
      by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
      by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
      ⟨rfl, rfl, hmode⟩, hSfx⟩
  | Lock =>
    rcases hmode with ⟨gO, hg, hAl⟩
    rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG] at hg
    injection hg with hg; subst hg
    exact ⟨exGenCert, sfx, _, exSG, none, some 0#u64, rfl, hVer,
      by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
      by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
      ⟨0#u64, rfl, rfl, by rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG], hAl⟩, hSfx⟩

private lemma exWellFormedWith_cc1 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    WellFormedWith handleCryptoD ctx 4#u64 q mode exG exSG [] (exCc1 mode) := by
  refine exWellFormedWith_genCert ctx q mode hn hG hsG h0 (exSfx1 mode) (exB1 mode)
    Chain.Nil (toModelBlock (exB1 mode))
    (by simp [strip_sigs, exSfx1, bind_tc_ok]) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp [sigs_ok, handleCryptoD_key_for, producer_for_slot, u64_rem_1_4,
      exSfx1, exB1, mkExBlock, exSig1, exSign, handleCryptoD_verify, bind_tc_ok]
  · simp [ids_ok, handleCryptoD_block_id, exSfx1, exB1, mkExBlock, hash_eq_self, bind_tc_ok]
  · change 0 < 1; decide
  · simp [toModelBlock, genesisState, hashGToNat, hashToNat, exB1, mkExBlock, toHashG]
  · simp [MoltPetit.Model.linksOk]
  · intro u hlo hhi
    change u + 4 ≤ 1 + 1 at hhi; omega
  · have hM := (exModeSuffixOk mode hEra).1
    cases mode with
    | Plain => trivial
    | KeyMono => rcases hM with ⟨out, hout, hm⟩; injection hout with hout; subst hout; exact hm
    | Sched era => exact ⟨by have := hEra era rfl; subst this; decide, hM.2⟩
    | Lock => rcases hM with ⟨gO, hg, hm⟩; injection hg with hg; subst hg; exact hm

private lemma exWellFormedWith_cc3 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    WellFormedWith handleCryptoD ctx 4#u64 q mode exG exSG [] (exCc3 mode) := by
  refine exWellFormedWith_genCert ctx q mode hn hG hsG h0 (exSfx3 mode) (exB1 mode)
    (.Cons (exB3 mode) Chain.Nil) (toModelBlock (exB3 mode))
    (by simp [strip_sigs, exSfx3, bind_tc_ok]) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp [sigs_ok, handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, u64_rem_3_4,
      exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3, exSign, handleCryptoD_verify, bind_tc_ok]
  · simp [ids_ok, handleCryptoD_block_id, exSfx3, exB1, exB3, mkExBlock, hash_eq_self, bind_tc_ok]
  · change 0 < 1; decide
  · simp [toModelBlock, genesisState, hashGToNat, hashToNat, exB1, mkExBlock, toHashG]
  · simp [MoltPetit.Model.linksOk, MoltPetit.Model.childOk, toModelBlock, exB1, exB3, mkExBlock]
  · intro u hlo hhi
    change u + 4 ≤ 3 + 1 at hhi
    have hu : u = 0 := by omega
    subst hu
    simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
      toModelBlock, toModelChain, exG, exB1, exB3, mkExBlock]
  · have hM := (exModeSuffixOk mode hEra).2.1
    cases mode with
    | Plain => trivial
    | KeyMono => rcases hM with ⟨out, hout, hm⟩; injection hout with hout; subst hout; exact hm
    | Sched era => exact ⟨by have := hEra era rfl; subst this; decide, hM.2⟩
    | Lock => rcases hM with ⟨gO, hg, hm⟩; injection hg with hg; subst hg; exact hm

private lemma exWellFormedWith_cc4 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    WellFormedWith handleCryptoD ctx 4#u64 q mode exG exSG [] (exCc4 mode) := by
  refine exWellFormedWith_genCert ctx q mode hn hG hsG h0 (exSfx4 mode) (exB1 mode)
    (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)) (toModelBlock (exB4 mode))
    (by simp [strip_sigs, exSfx4, bind_tc_ok]) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp [sigs_ok, handleCryptoD_key_for, producer_for_slot, u64_rem_0_4, u64_rem_1_4, u64_rem_3_4,
      u64_rem_4_4, exSfx4, exB1, exB3, exB4, mkExBlock, exSig1, exSig3, exSig4, exSign,
      handleCryptoD_verify, bind_tc_ok]
  · simp [ids_ok, handleCryptoD_block_id, exSfx4, exB1, exB3, exB4, mkExBlock, hash_eq_self, bind_tc_ok]
  · change 0 < 1; decide
  · simp [toModelBlock, genesisState, hashGToNat, hashToNat, exB1, mkExBlock, toHashG]
  · simp [MoltPetit.Model.linksOk, MoltPetit.Model.childOk, toModelBlock, exB1, exB3, exB4, mkExBlock]
  · intro u hlo hhi
    change u + 4 ≤ 4 + 1 at hhi
    have hu : u = 0 ∨ u = 1 := by omega
    rcases hu with rfl | rfl <;>
      simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        toModelBlock, toModelChain, exG, exB1, exB3, exB4, mkExBlock]
  · have hM := (exModeSuffixOk mode hEra).2.2.1
    cases mode with
    | Plain => trivial
    | KeyMono => rcases hM with ⟨out, hout, hm⟩; injection hout with hout; subst hout; exact hm
    | Sched era => exact ⟨by have := hEra era rfl; subst this; decide, hM.2⟩
    | Lock => rcases hM with ⟨gO, hg, hm⟩; injection hg with hg; subst hg; exact hm

private lemma exWellFormedWith_cc5 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    WellFormedWith handleCryptoD ctx 4#u64 q mode exG exSG [] (exCc5 mode) := by
  refine exWellFormedWith_genCert ctx q mode hn hG hsG h0 (exSfx5 mode) (exB1 mode)
    (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil))) (toModelBlock (exB5 mode))
    (by simp [strip_sigs, exSfx5, bind_tc_ok]) ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp [sigs_ok, handleCryptoD_key_for, producer_for_slot, u64_rem_0_4, u64_rem_1_4, u64_rem_3_4,
      u64_rem_4_4, u64_rem_5_4, exSfx5, exB1, exB3, exB4, exB5,
      mkExBlock, exSig1, exSig3, exSig4, exSig5, exSign, handleCryptoD_verify, bind_tc_ok]
  · simp [ids_ok, handleCryptoD_block_id, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, hash_eq_self, bind_tc_ok]
  · change 0 < 1; decide
  · simp [toModelBlock, genesisState, hashGToNat, hashToNat, exB1, mkExBlock, toHashG]
  · simp [MoltPetit.Model.linksOk, MoltPetit.Model.childOk, toModelBlock,
      exB1, exB3, exB4, exB5, mkExBlock]
  · intro u hlo hhi
    change u + 4 ≤ 5 + 1 at hhi
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu with rfl | rfl | rfl <;>
      simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
        toModelBlock, toModelChain, exG, exB1, exB3, exB4, exB5, mkExBlock]
  · have hM := (exModeSuffixOk mode hEra).2.2.2
    cases mode with
    | Plain => trivial
    | KeyMono => rcases hM with ⟨out, hout, hm⟩; injection hout with hout; subst hout; exact hm
    | Sched era => exact ⟨by have := hEra era rfl; subst this; decide, hM.2⟩
    | Lock => rcases hM with ⟨gO, hg, hm⟩; injection hg with hg; subst hg; exact hm

private lemma exSuffixNonClockOk_cc4Cert (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    SuffixNonClockOk handleCryptoD (exCtxL8 mode) 4#u64 mode exG
      [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)]
      (stepState (exB3 mode) (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 (.TCons 1#u64 3#u64 .TNil))))
      (exSig3 mode)
      (match mode with | .KeyMono => some (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 .FNil)))) | _ => none)
      (match mode with | .Lock => some 0#u64 | _ => none)
      (.SCons (exB4 mode) (exSig4 mode) .SNil) := by
  refine ⟨.Cons (exB4 mode) Chain.Nil, (by simp [strip_sigs, bind_tc_ok]), ?_, ?_,
    Or.inr ⟨exB4 mode, Chain.Nil, toModelBlock (exB4 mode), rfl, rfl, rfl,
      by simp [stepState, toModelBlock, exB3, exB4, mkExBlock], ?_, ?_, ?_⟩, ?_⟩
  · simp [sigs_ok, handleCryptoD_key_for, producer_for_slot, u64_rem_4_4,
      exB4, mkExBlock, exSig4, exSign, handleCryptoD_verify, bind_tc_ok]
  · simp [ids_ok, handleCryptoD_block_id, exB4, mkExBlock, hash_eq_self, bind_tc_ok]
  · simp [toModelBlock, stepState, hashGToNat, hashToNat, exB3, exB4, mkExBlock, toHashG]
  · simp [MoltPetit.Model.linksOk]
  · dsimp only
    intro u hlo hhi
    change (3 : Int) + 2 - 4 ≤ (u : Int) at hlo
    change u + 4 ≤ 4 + 1 at hhi
    have hu : u = 1 := by omega
    subst hu
    simp [modelClaimOf, MoltPetit.Model.quorum, MoltPetit.Model.windowCount,
      MoltPetit.Model.blockInWindow, toModelBlock, toModelChain, exG, exB1, exB3, exB4, mkExBlock]
  · cases mode with
    | Plain => trivial
    | KeyMono =>
      refine ⟨.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 .FNil))), rfl, ?_⟩
      simp [floorsFun, MoltPetit.Model.keyMonoFrom, MoltPetit.Model.producerForSlot,
        toModelChain, toModelBlock, exB4, mkExBlock, exKi, u64OfNat_1]
    | Sched era =>
      have he : era = 2#u64 := hEra era rfl; subst he
      refine ⟨Or.inr (by decide), ?_⟩
      simp [MoltPetit.Model.schedPinned, toModelChain, toModelBlock, exB4, mkExBlock, exKi, u64OfNat_2]
    | Lock =>
      refine ⟨0#u64, rfl, ?_⟩
      simp [MoltPetit.Model.lockstepFrom, stepState, toModelChain, toModelBlock, exB3, exB4, mkExBlock, exKi, u64OfNat_1]

private lemma exWellFormedWith_cc4Cert (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    WellFormedWith handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG
      [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)] (exCc4Cert mode) := by
  have hVer := exCertVerify_cert1 mode hEra
  have hAtt := exAttestsMode_cert1 mode hEra
  rcases hAtt with ⟨stO, ts, hst, hts, hmode⟩
  have hs1 := exCertState_cert1 mode
  have hst' : stO = stepState (exB3 mode)
      (.TCons 1#u64 0#u64 (.TCons 1#u64 1#u64 (.TCons 1#u64 3#u64 .TNil))) := by
    rw [handleCryptoD_cert_state, hs1] at hst; exact (Result.ok.inj hst).symm
  subst hst'
  have hts1 : handleCertTipSig (exCtxL8 mode) exCert1 = exSig3 mode := by
    simp [handleCertTipSig, exCtxL8, exCert1]
  have hts' : ts = exSig3 mode := by
    rw [handleCryptoD_cert_tip_sig, hts1] at hts; exact (Result.ok.inj hts).symm
  subst hts'
  have hSfx := exSuffixNonClockOk_cc4Cert mode hEra
  cases mode with
  | Plain => exact ⟨exCert1, _, _, exSig3 .Plain, none, none, rfl, hVer,
      by rw [handleCryptoD_cert_state, hs1], by rw [handleCryptoD_cert_tip_sig, hts1],
      ⟨rfl, rfl, hmode⟩, hSfx⟩
  | KeyMono =>
    rcases hmode with ⟨out, hout, hAk⟩
    have hfl : handleCertFloorsState (exCtxL8 .KeyMono) exCert1 =
        .FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 (.FCons 0#u64 .FNil))) := by
      simp [handleCertFloorsState, handleCertFloorsState.updateFloors, exCtxL8, exCert1,
        initFloors, zeroFloors, exG, exB1, exB3, mkExBlock, exKi, u64OfNat_0]
    rw [handleCryptoD_cert_floors_state, hfl] at hout
    injection hout with hout; subst hout
    exact ⟨exCert1, _, _, exSig3 .KeyMono, some _, none, rfl, hVer,
      by rw [handleCryptoD_cert_state, hs1], by rw [handleCryptoD_cert_tip_sig, hts1],
      ⟨_, rfl, rfl, by rw [handleCryptoD_cert_floors_state, hfl], hAk⟩, hSfx⟩
  | Sched era =>
    exact ⟨exCert1, _, _, exSig3 (.Sched era), none, none, rfl, hVer,
      by rw [handleCryptoD_cert_state, hs1], by rw [handleCryptoD_cert_tip_sig, hts1],
      ⟨rfl, rfl, hmode⟩, hSfx⟩
  | Lock =>
    rcases hmode with ⟨gO, hg, hAl⟩
    have hg1 : handleCertGen (exCtxL8 .Lock) exCert1 = 0#u64 := by
      simp [handleCertGen, exCtxL8, exCert1, exB3, mkExBlock, exKi, u64OfNat_0]
    rw [handleCryptoD_cert_gen, hg1] at hg
    injection hg with hg; subst hg
    exact ⟨exCert1, _, _, exSig3 .Lock, none, some 0#u64, rfl, hVer,
      by rw [handleCryptoD_cert_state, hs1], by rw [handleCryptoD_cert_tip_sig, hts1],
      ⟨0#u64, rfl, rfl, by rw [handleCryptoD_cert_gen, hg1], hAl⟩, hSfx⟩

private lemma exCertUpdate_cc4 (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    CertUpdate handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG
      (exCc4 mode) (exCc4Cert mode) := by
  refine ⟨⟨_, exWellFormedWith_cc4Cert mode hEra⟩, ?_⟩
  intro c hc
  rcases hc with ⟨cert, suffix, bs, tl, hcc, hstrip, hwf, hc_eq⟩
  simp only [exCc4] at hcc
  injection hcc with hcert hsfx; subst hcert; subst hsfx
  have hAtt : AttestsMode handleCryptoD (exCtxL8 mode) 4#u64 3#u64 mode exG exSG exGenCert bs := by
    rcases hwf with ⟨cert', suffix', stO, ts, outOpt, gOpt, hcc', _, hst, hts, hmode, _⟩
    injection hcc' with hc' _; subst hc'
    refine ⟨stO, ts, hst, hts, ?_⟩
    cases mode with
    | Plain => exact hmode.2.2
    | KeyMono => rcases hmode with ⟨out, _, _, hfl, hAk⟩; exact ⟨out, hfl, hAk⟩
    | Sched era => exact hmode.2.2
    | Lock => rcases hmode with ⟨gO, _, _, hg, hAl⟩; exact ⟨gO, hg, hAl⟩
  have hbs : bs = [] := attsGenCert_bs_nil rfl rfl rfl hAtt
  subst hbs
  have htl : tl = .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)) := by
    have : strip_sigs (exSfx4 mode) = ok (.Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil))) := by
      simp [strip_sigs, exSfx4, bind_tc_ok]
    rw [this] at hstrip; injection hstrip with htl'; exact htl'.symm
  subst htl
  refine ⟨exCert1, .SCons (exB4 mode) (exSig4 mode) .SNil,
    [(exB1 mode, exSig1 mode), (exB3 mode, exSig3 mode)], .Cons (exB4 mode) Chain.Nil,
    rfl, (by simp [strip_sigs, bind_tc_ok]), exWellFormedWith_cc4Cert mode hEra, ?_⟩
  rw [hc_eq]
  simp [fullChain, toModelChain]

private lemma exBuild_wcc1 (ctx : HandleCrypto) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    build_deployed_suffix handleCryptoD ctx exGenCert (exWsfx1 mode) = ok (exSfx1 mode) := by
  simp [build_deployed_suffix, build_signed_chain_from,
    handleCryptoD_cert_state, handleCryptoD_cert_tip_sig, handleCryptoD_block_id,
    exCertState_genCert ctx hn hG h0, exCertTipSig_genCert ctx h0 hsG, genesisState, toHashG,
    exWsfx1, exSfx1, toWireBlock, exB1, mkExBlock]

private lemma exBuild_wcc3 (ctx : HandleCrypto) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    build_deployed_suffix handleCryptoD ctx exGenCert (exWsfx3 mode) = ok (exSfx3 mode) := by
  simp [build_deployed_suffix, build_signed_chain_from,
    handleCryptoD_cert_state, handleCryptoD_cert_tip_sig, handleCryptoD_block_id,
    exCertState_genCert ctx hn hG h0, exCertTipSig_genCert ctx h0 hsG, genesisState, toHashG,
    exWsfx3, exSfx3, toWireBlock, exB1, exB3, mkExBlock]

private lemma exBuild_wcc4 (ctx : HandleCrypto) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    build_deployed_suffix handleCryptoD ctx exGenCert (exWsfx4 mode) = ok (exSfx4 mode) := by
  simp [build_deployed_suffix, build_signed_chain_from,
    handleCryptoD_cert_state, handleCryptoD_cert_tip_sig, handleCryptoD_block_id,
    exCertState_genCert ctx hn hG h0, exCertTipSig_genCert ctx h0 hsG, genesisState, toHashG,
    exWsfx4, exSfx4, toWireBlock, exB1, exB3, exB4, mkExBlock]

private lemma exBuild_wcc5 (ctx : HandleCrypto) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    build_deployed_suffix handleCryptoD ctx exGenCert (exWsfx5 mode) = ok (exSfx5 mode) := by
  simp [build_deployed_suffix, build_signed_chain_from,
    handleCryptoD_cert_state, handleCryptoD_cert_tip_sig, handleCryptoD_block_id,
    exCertState_genCert ctx hn hG h0, exCertTipSig_genCert ctx h0 hsG, genesisState, toHashG,
    exWsfx5, exSfx5, toWireBlock, exB1, exB3, exB4, exB5, mkExBlock]

private lemma exInRecvList_wcc1 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    InRecvList handleCryptoD ctx 4#u64 q mode (fun w => w) exG exSG (exWcc1 mode) := by
  refine ⟨⟨exGenCert, exWsfx1 mode, exSfx1 mode, rfl, by simp [exWsfx1],
    exBuild_wcc1 ctx mode hn hG hsG h0, ⟨[], exWellFormedWith_cc1 ctx q mode hEra hn hG hsG h0⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    intro wb hwb
    simp [exWcc1, exWsfx1, wireBlocks, toWireBlock, exB1, mkExBlock, exKi, u64OfNat] at hwb
    subst hwb; rfl
  | _ => trivial

private lemma exInRecvList_wcc3 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    InRecvList handleCryptoD ctx 4#u64 q mode (fun w => w) exG exSG (exWcc3 mode) := by
  refine ⟨⟨exGenCert, exWsfx3 mode, exSfx3 mode, rfl, by simp [exWsfx3],
    exBuild_wcc3 ctx mode hn hG hsG h0, ⟨[], exWellFormedWith_cc3 ctx q mode hEra hn hG hsG h0⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    intro wb hwb
    simp [exWcc3, exWsfx3, wireBlocks, toWireBlock, exB1, exB3, mkExBlock, exKi, u64OfNat] at hwb
    rcases hwb with rfl | rfl <;> rfl
  | _ => trivial

private lemma exInRecvList_wcc4 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    InRecvList handleCryptoD ctx 4#u64 q mode (fun w => w) exG exSG (exWcc4 mode) := by
  refine ⟨⟨exGenCert, exWsfx4 mode, exSfx4 mode, rfl, by simp [exWsfx4],
    exBuild_wcc4 ctx mode hn hG hsG h0, ⟨[], exWellFormedWith_cc4 ctx q mode hEra hn hG hsG h0⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    intro wb hwb
    simp [exWcc4, exWsfx4, wireBlocks, toWireBlock, exB1, exB3, exB4, mkExBlock, exKi, u64OfNat] at hwb
    rcases hwb with rfl | rfl | rfl <;> rfl
  | _ => trivial

private lemma exInRecvList_wcc5 (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    InRecvList handleCryptoD ctx 4#u64 q mode (fun w => w) exG exSG (exWcc5 mode) := by
  refine ⟨⟨exGenCert, exWsfx5 mode, exSfx5 mode, rfl, by simp [exWsfx5],
    exBuild_wcc5 ctx mode hn hG hsG h0, ⟨[], exWellFormedWith_cc5 ctx q mode hEra hn hG hsG h0⟩⟩, ?_⟩
  cases mode with
  | Lock =>
    intro wb hwb
    simp [exWcc5, exWsfx5, wireBlocks, toWireBlock, exB1, exB3, exB4, exB5, mkExBlock, exKi, u64OfNat] at hwb
    rcases hwb with rfl | rfl | rfl | rfl <;> rfl
  | _ => trivial

private lemma exClaimOfGen :
    claim_of_state 4#u64 (genesisState 4 exG) =
      ok { tip_slot := 0#u64, tip_height := 0#u64, tip_id := exG.id,
           tail := Chain.Cons
             { slot := 0#u64, height := 0#u64, prev := none,
               id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
               contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }
             Chain.Nil } := by
  simp only [claim_of_state, genesisState, exG, initTail, padTail, suffix_lo,
    u64_add_0_2, bind_tc_ok]
  rw [if_pos (by decide), if_neg (by decide)]
  simp only [bind_tc_ok]
  rw [tail_of_buffer.eq_def]; dsimp only
  rw [tail_of_buffer.eq_def]; dsimp only
  rw [tail_of_buffer.eq_def]; dsimp only
  rw [tail_of_buffer.eq_def]; dsimp only
  simp only [bind_tc_ok]
  u64_res_done

private lemma exGenesisState_tip_slot : (genesisState 4 exG).tip_slot = 0#u64 := rfl
private lemma exGenesisState_tip_height : (genesisState 4 exG).tip_height = 0#u64 := rfl
private lemma exGenesisState_tip_id : (genesisState 4 exG).tip_id = toHashG exG.id := rfl
private lemma toHashG_a (h : Hash) : (toHashG h).a = h.a := rfl
private lemma toHashG_b (h : Hash) : (toHashG h).b = h.b := rfl
private lemma toHashG_c (h : Hash) : (toHashG h).c = h.c := rfl
private lemma toHashG_d (h : Hash) : (toHashG h).d = h.d := rfl
private lemma hash_eta (h : Hash) : (⟨h.a, h.b, h.c, h.d⟩ : Hash) = h := rfl

private lemma exValidateSuffix_1_aux (id1 ch1 : Hash) (ki1 : U64) :
    validate_suffix 4#u64
      { tip_slot := 0#u64, tip_height := 0#u64, tip_id := exG.id,
        tail := Chain.Cons
          { slot := 0#u64, height := 0#u64, prev := none,
            id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
            contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }
          Chain.Nil }
      (Chain.Cons
        { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1,
          contents_hash := ch1, key_index := ki1 }
        Chain.Nil) = ok true := by
  simp only [validate_suffix, links_to_claim, links_from, hash_eq_self, u64_add_0_1,
    tip_slot_from, append_suffix_to_buffer, clone_chain, suffix_lo, u64_add_0_2,
    matured_dense, u64_add_0_4, u64_add_1_1, res_bind_ite, bind_tc_ok]
  repeat (first
    | (dsimp only; try simp only [res_bind_ite, bind_tc_ok]; split_ifs with hc <;>
        first
        | (exfalso; exact absurd hc (by decide))
        | (exfalso; exact absurd (by decide) hc)
        | try simp only [u64_add_0_1, u64_add_1_1, u64_add_0_4, u64_add_1_4, u64_add_2_4,
            res_bind_ite, bind_tc_ok])
    | (rw [anchors_dense.eq_def]; simp only [u64_add_0_1, u64_add_1_1, u64_add_1_4, u64_add_2_4,
        res_bind_ite, bind_tc_ok]))
  rfl

private lemma exValidateSuffix_3_aux (id1 ch1 id3 ch3 : Hash) (ki1 ki3 : U64) :
    validate_suffix 4#u64
      { tip_slot := 0#u64, tip_height := 0#u64, tip_id := exG.id,
        tail := Chain.Cons
          { slot := 0#u64, height := 0#u64, prev := none,
            id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
            contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }
          Chain.Nil }
      (Chain.Cons { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
        (Chain.Cons { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
          Chain.Nil)) = ok true := by
  let b1 : Block := { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
  let b3 : Block := { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
  let sig0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
  have hApp := Rust.validate_suffix_append (n := 4#u64) (at_slot := 3#u64) (tipS := 1#u64) (tipH := 1#u64)
    (suffix := .SCons b1 sig0 .SNil) (tl := .Cons b1 .Nil) (tipI := id1) (nb := b3)
    (by decide) (by decide) (by decide)
    (by simp [strip_sigs])
    (exValidateSuffix_1_aux id1 ch1 ki1)
    (by simp [tip_slot_from, b1])
    (by simp [signed_tip_height_from, b1])
    (by simp [signed_tip_id_from, b1])
    (by decide) (by decide)
    (by simp [toModelChain, toModelBlock])
    (by simp [toModelChain])
    rfl rfl u64_add_1_1 ?_
  · simpa [chain_append] using hApp
  · intro u hlo hhi
    change (1#u64).val + 2 ≤ u + (4#u64).val at hlo
    change u + (4#u64).val ≤ (3#u64).val + 1 at hhi
    have hu : u = 0 := by have h1 : (1#u64).val = 1 := rfl; have h3 : (3#u64).val = 3 := rfl; have h4 : (4#u64).val = 4 := rfl; omega
    subst hu
    simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
      toModelClaim, toModelChain, toModelBlock, b1]

private lemma exValidateSuffix_4_aux (id1 ch1 id3 ch3 id4 ch4 : Hash) (ki1 ki3 ki4 : U64) :
    validate_suffix 4#u64
      { tip_slot := 0#u64, tip_height := 0#u64, tip_id := exG.id,
        tail := Chain.Cons
          { slot := 0#u64, height := 0#u64, prev := none,
            id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
            contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }
          Chain.Nil }
      (Chain.Cons { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
        (Chain.Cons { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
          (Chain.Cons { slot := 4#u64, height := 3#u64, prev := some id3, id := id4, contents_hash := ch4, key_index := ki4 }
            Chain.Nil))) = ok true := by
  let b1 : Block := { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
  let b3 : Block := { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
  let b4 : Block := { slot := 4#u64, height := 3#u64, prev := some id3, id := id4, contents_hash := ch4, key_index := ki4 }
  let sig0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
  have hApp := Rust.validate_suffix_append (n := 4#u64) (at_slot := 4#u64) (tipS := 3#u64) (tipH := 2#u64)
    (suffix := .SCons b1 sig0 (.SCons b3 sig0 .SNil)) (tl := .Cons b1 (.Cons b3 .Nil))
    (tipI := id3) (nb := b4)
    (by decide) (by decide) (by decide)
    (by simp [strip_sigs, bind_tc_ok])
    (exValidateSuffix_3_aux id1 ch1 id3 ch3 ki1 ki3)
    (by simp [tip_slot_from, b1, b3, bind_tc_ok])
    (by simp [signed_tip_height_from, b1, b3, bind_tc_ok])
    (by simp [signed_tip_id_from, b1, b3, bind_tc_ok])
    (by decide) (by decide)
    (by simp [toModelChain, toModelBlock])
    (by simp [toModelChain])
    rfl rfl u64_add_2_1 ?_
  · simpa [chain_append, bind_tc_ok] using hApp
  · intro u hlo hhi
    change (3#u64).val + 2 ≤ u + (4#u64).val at hlo
    change u + (4#u64).val ≤ (4#u64).val + 1 at hhi
    have hu : u = 1 := by have h3 : (3#u64).val = 3 := rfl; have h4 : (4#u64).val = 4 := rfl; omega
    subst hu
    simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
      toModelClaim, toModelChain, toModelBlock, b1, b3]

private lemma exValidateSuffix_5_aux (id1 ch1 id3 ch3 id4 ch4 id5 ch5 : Hash) (ki1 ki3 ki4 ki5 : U64) :
    validate_suffix 4#u64
      { tip_slot := 0#u64, tip_height := 0#u64, tip_id := exG.id,
        tail := Chain.Cons
          { slot := 0#u64, height := 0#u64, prev := none,
            id := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩,
            contents_hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩, key_index := 0#u64 }
          Chain.Nil }
      (Chain.Cons { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
        (Chain.Cons { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
          (Chain.Cons { slot := 4#u64, height := 3#u64, prev := some id3, id := id4, contents_hash := ch4, key_index := ki4 }
            (Chain.Cons { slot := 5#u64, height := 4#u64, prev := some id4, id := id5, contents_hash := ch5, key_index := ki5 }
              Chain.Nil)))) = ok true := by
  let b1 : Block := { slot := 1#u64, height := 1#u64, prev := some exG.id, id := id1, contents_hash := ch1, key_index := ki1 }
  let b3 : Block := { slot := 3#u64, height := 2#u64, prev := some id1, id := id3, contents_hash := ch3, key_index := ki3 }
  let b4 : Block := { slot := 4#u64, height := 3#u64, prev := some id3, id := id4, contents_hash := ch4, key_index := ki4 }
  let b5 : Block := { slot := 5#u64, height := 4#u64, prev := some id4, id := id5, contents_hash := ch5, key_index := ki5 }
  let sig0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
  have hApp := Rust.validate_suffix_append (n := 4#u64) (at_slot := 5#u64) (tipS := 4#u64) (tipH := 3#u64)
    (suffix := .SCons b1 sig0 (.SCons b3 sig0 (.SCons b4 sig0 .SNil)))
    (tl := .Cons b1 (.Cons b3 (.Cons b4 .Nil))) (tipI := id4) (nb := b5)
    (by decide) (by decide) (by decide)
    (by simp [strip_sigs, bind_tc_ok])
    (exValidateSuffix_4_aux id1 ch1 id3 ch3 id4 ch4 ki1 ki3 ki4)
    (by simp [tip_slot_from, b1, b3, b4, bind_tc_ok])
    (by simp [signed_tip_height_from, b1, b3, b4, bind_tc_ok])
    (by simp [signed_tip_id_from, b1, b3, b4, bind_tc_ok])
    (by decide) (by decide)
    (by simp [toModelChain, toModelBlock])
    (by simp [toModelChain])
    rfl rfl u64_add_3_1 ?_
  · simpa [chain_append, bind_tc_ok] using hApp
  · intro u hlo hhi
    change (4#u64).val + 2 ≤ u + (4#u64).val at hlo
    change u + (4#u64).val ≤ (5#u64).val + 1 at hhi
    have hu : u = 2 := by have h4 : (4#u64).val = 4 := rfl; have h5 : (5#u64).val = 5 := rfl; omega
    subst hu
    simp [MoltPetit.Model.quorum, MoltPetit.Model.windowCount, MoltPetit.Model.blockInWindow,
      toModelClaim, toModelChain, toModelBlock, b1, b3, b4]

private lemma exValidate_wcc1 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 1#u64 ∨ now = 2#u64) :
    validate_deployed_mode handleCryptoD 4#u64 now 1#u64 0#u64 mode ctx exGenCert (exSfx1 mode) =
      ok true := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 now 1#u64 0#u64 ctx exGenCert (exSfx1 mode) = ok true := by
    rcases hnow with rfl | rfl <;>
    · simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
        handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
        handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, handleCryptoD_verify,
        handleCryptoD_block_id, hash_eq_self, future_ok, links_to_claim, links_from,
        exClaimOfGen, exSfx1, exB1, mkExBlock, exSig1, exSign,
        exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
        u64_add_0_1, u64_sub_2_1, recent_ok, beq_self_eq_true, Bool.true_and, Bool.and_true,
        res_bind_ite, bind_tc_ok]
      repeat (first
        | (dsimp; simp only [exValidateSuffix_1_aux,recent_ok, u64_sub_2_1, res_bind_ite, bind_tc_ok])
        | (dsimp; rw [if_pos (by decide)])
        | (dsimp; rw [if_neg (by decide)])
        | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
            beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
            child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, u64_sub_2_1, res_bind_ite, bind_tc_ok]))
      u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono =>
    simp only [validate_deployed_mode, validate_deployed_k]
    rw [hv]
    simp only [handleCryptoD_cert_floors_state, hfl, floors_of_state, strip_sigs, floors_shape_ok, clone_floors,
      floors_shape_from, key_mono_from, floor_lookup, floor_bump, initFloors, zeroFloors,
      exSfx1, exB1, mkExBlock, exKi, nat_div_1_4, u64OfNat_0, producer_for_slot, u64_rem_1_4,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, bind_tc_ok]
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [validate_deployed_mode, validate_deployed_sched]
    rw [hv]
    simp only [strip_sigs, sched_pin_ok, exSfx1, exB1, mkExBlock, exKi, nat_div_1_2, u64OfNat_0,
      u64_div_1_2, bind_tc_ok]
    u64_res_done
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock]
    rw [hv]
    simp only [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs,
      lockstep_from, genesisState, exG, exSfx1, exB1, mkExBlock, exKi, nat_div_1_4, u64OfNat_0,
      u64_div_0_4, u64_div_1_4, bind_tc_ok]
    u64_res_done

private lemma exValidate_wcc1_stale (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 3#u64 ∨ now = 4#u64 ∨ now = 5#u64) :
    validate_deployed_mode handleCryptoD 4#u64 now 1#u64 0#u64 mode ctx exGenCert (exSfx1 mode) =
      ok false := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 now 1#u64 0#u64 ctx exGenCert (exSfx1 mode) = ok false := by
    rcases hnow with rfl | rfl | rfl <;>
    · simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
        handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
        handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, handleCryptoD_verify,
        handleCryptoD_block_id, hash_eq_self, future_ok, links_to_claim, links_from,
        exClaimOfGen, exSfx1, exB1, mkExBlock, exSig1, exSign,
        exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
        u64_add_0_1, u64_sub_3_1, u64_sub_4_1, u64_sub_5_1, recent_ok, beq_self_eq_true,
        Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
      repeat (first
        | (dsimp; simp only [exValidateSuffix_1_aux,recent_ok, u64_sub_3_1, u64_sub_4_1, u64_sub_5_1, res_bind_ite, bind_tc_ok])
        | (dsimp; rw [if_pos (by decide)])
        | (dsimp; rw [if_neg (by decide)])
        | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
            beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
            child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, u64_sub_3_1, u64_sub_4_1, u64_sub_5_1, res_bind_ite, bind_tc_ok]))
      u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono => simp [validate_deployed_mode, validate_deployed_k, hv, bind_tc_ok]
  | Sched era =>
    simp only [validate_deployed_mode, validate_deployed_sched, hv, bind_tc_ok]
    simp [strip_sigs, exSfx1, bind_tc_ok]
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock, hv, bind_tc_ok]
    simp [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs, exSfx1,
      exB1, mkExBlock, lockstep_from, bind_tc_ok]

private lemma exValidate_wcc3 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 3#u64 ∨ now = 4#u64) :
    validate_deployed_mode handleCryptoD 4#u64 now 1#u64 0#u64 mode ctx exGenCert (exSfx3 mode) =
      ok true := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 now 1#u64 0#u64 ctx exGenCert (exSfx3 mode) = ok true := by
    rcases hnow with rfl | rfl <;>
    · simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
        handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
        handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, u64_rem_3_4, handleCryptoD_verify,
        handleCryptoD_block_id, hash_eq_self, future_ok, links_to_claim, links_from,
        exClaimOfGen, exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3, exSign,
        exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
        u64_add_0_1, u64_add_1_1, u64_sub_4_3, recent_ok, beq_self_eq_true,
        Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
      repeat (first
        | (dsimp; simp only [exValidateSuffix_3_aux,recent_ok, u64_sub_4_3, res_bind_ite, bind_tc_ok])
        | (dsimp; rw [if_pos (by decide)])
        | (dsimp; rw [if_neg (by decide)])
        | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
            beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
            child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, u64_sub_4_3, res_bind_ite, bind_tc_ok]))
      u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono =>
    simp only [validate_deployed_mode, validate_deployed_k]
    rw [hv]
    simp only [handleCryptoD_cert_floors_state, hfl, floors_of_state, strip_sigs, floors_shape_ok, clone_floors,
      floors_shape_from, key_mono_from, floor_lookup, floor_bump, initFloors, zeroFloors,
      exSfx3, exB1, exB3, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, u64OfNat_0,
      producer_for_slot, u64_rem_1_4, u64_rem_3_4,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
      res_bind_assoc, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          floor_lookup, floor_bump, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
          u64_sub_1_1, u64_sub_2_1, u64_sub_3_1]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [validate_deployed_mode, validate_deployed_sched]
    rw [hv]
    simp only [strip_sigs, sched_pin_ok, exSfx3, exB1, exB3, mkExBlock, exKi, nat_div_1_2, nat_div_3_2,
      u64OfNat_0, u64OfNat_1, u64_div_1_2, u64_div_3_2, bind_tc_ok]
    u64_res_done
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock]
    rw [hv]
    simp only [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs,
      lockstep_from, genesisState, exG, exSfx3, exB1, exB3, mkExBlock, exKi, nat_div_1_4, nat_div_3_4,
      u64OfNat_0, u64_div_0_4, u64_div_1_4, u64_div_3_4, bind_tc_ok]
    u64_res_done

private lemma exValidate_wcc3_stale (ctx : HandleCrypto) (mode : SelectMode)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    validate_deployed_mode handleCryptoD 4#u64 5#u64 1#u64 0#u64 mode ctx exGenCert (exSfx3 mode) =
      ok false := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 5#u64 1#u64 0#u64 ctx exGenCert (exSfx3 mode) = ok false := by
    simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
      handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, u64_rem_3_4, handleCryptoD_verify,
      handleCryptoD_block_id, hash_eq_self, future_ok, links_to_claim, links_from,
      exClaimOfGen, exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3, exSign,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      u64_add_0_1, u64_add_1_1, u64_sub_5_3, recent_ok, beq_self_eq_true,
      Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,recent_ok, u64_sub_5_3, res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
          child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, u64_sub_5_3, res_bind_ite, bind_tc_ok]))
    u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono => simp [validate_deployed_mode, validate_deployed_k, hv, bind_tc_ok]
  | Sched era =>
    simp only [validate_deployed_mode, validate_deployed_sched, hv, bind_tc_ok]
    simp [strip_sigs, exSfx3, bind_tc_ok]
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock, hv, bind_tc_ok]
    simp [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs, exSfx3,
      exB1, exB3, mkExBlock, lockstep_from, bind_tc_ok]

private lemma exValidate_wcc4 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 4#u64 ∨ now = 5#u64) :
    validate_deployed_mode handleCryptoD 4#u64 now 1#u64 0#u64 mode ctx exGenCert (exSfx4 mode) =
      ok true := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 now 1#u64 0#u64 ctx exGenCert (exSfx4 mode) = ok true := by
    rcases hnow with rfl | rfl <;>
    · simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
        handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
        handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4,
        handleCryptoD_verify, handleCryptoD_block_id, hash_eq_self, future_ok,
        links_to_claim, links_from, exClaimOfGen, exSfx4, exB1, exB3, exB4, mkExBlock,
        exSig1, exSig3, exSig4, exSign,
        exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
        u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_sub_5_4, recent_ok, beq_self_eq_true,
        Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
      repeat (first
        | (dsimp; simp only [exValidateSuffix_4_aux,recent_ok, u64_sub_5_4, res_bind_ite, bind_tc_ok])
        | (dsimp; rw [if_pos (by decide)])
        | (dsimp; rw [if_neg (by decide)])
        | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
            beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
            child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, u64_sub_5_4, res_bind_ite, bind_tc_ok]))
      u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono =>
    simp only [validate_deployed_mode, validate_deployed_k]
    rw [hv]
    simp only [handleCryptoD_cert_floors_state, hfl, floors_of_state, strip_sigs, floors_shape_ok, clone_floors,
      floors_shape_from, key_mono_from, floor_lookup, floor_bump, initFloors, zeroFloors,
      exSfx4, exB1, exB3, exB4, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, nat_div_4_4,
      u64OfNat_0, u64OfNat_1, producer_for_slot, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_div_4_4, res_bind_assoc, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          floor_lookup, floor_bump, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
          u64_sub_1_1, u64_sub_2_1, u64_sub_3_1]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [validate_deployed_mode, validate_deployed_sched]
    rw [hv]
    simp only [strip_sigs, sched_pin_ok, exSfx4, exB1, exB3, exB4, mkExBlock, exKi,
      nat_div_1_2, nat_div_3_2, nat_div_4_2, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_div_1_2, u64_div_3_2, u64_div_4_2, bind_tc_ok]
    u64_res_done
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock]
    rw [hv]
    simp only [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs,
      lockstep_from, genesisState, exG, exSfx4, exB1, exB3, exB4, mkExBlock, exKi,
      nat_div_1_4, nat_div_3_4, nat_div_4_4, u64OfNat_0, u64OfNat_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, bind_tc_ok]
    u64_res_done

private lemma exValidate_wcc5 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    validate_deployed_mode handleCryptoD 4#u64 5#u64 1#u64 0#u64 mode ctx exGenCert (exSfx5 mode) =
      ok true := by
  have hVer := exCertVerify_genCert ctx hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  have hv : validate_deployed handleCryptoD 4#u64 5#u64 1#u64 0#u64 ctx exGenCert (exSfx5 mode) = ok true := by
    simp only [validate_deployed, hVer, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_tip_sig, hts, strip_sigs, is_nil, tip_slot_from, sigs_ok, ids_ok,
      handleCryptoD_key_for, producer_for_slot, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
      handleCryptoD_verify, handleCryptoD_block_id, hash_eq_self, future_ok,
      links_to_claim, links_from, exClaimOfGen, exSfx5, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, exSig5, exSign,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, beq_self_eq_true,
      Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,recent_ok, res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
          child_ok, links_from, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, recent_ok, res_bind_ite, bind_tc_ok]))
    u64_res_done
  cases mode with
  | Plain => exact hv
  | KeyMono =>
    simp only [validate_deployed_mode, validate_deployed_k]
    rw [hv]
    simp only [handleCryptoD_cert_floors_state, hfl, floors_of_state, strip_sigs, floors_shape_ok, clone_floors,
      floors_shape_from, key_mono_from, floor_lookup, floor_bump, initFloors, zeroFloors,
      exSfx5, exB1, exB3, exB4, exB5, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, nat_div_4_4,
      nat_div_5_4, u64OfNat_0, u64OfNat_1, producer_for_slot, u64_rem_1_4, u64_rem_3_4,
      u64_rem_4_4, u64_rem_5_4, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, res_bind_assoc, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          floor_lookup, floor_bump, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
          u64_sub_1_1, u64_sub_2_1, u64_sub_3_1]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [validate_deployed_mode, validate_deployed_sched]
    rw [hv]
    simp only [strip_sigs, sched_pin_ok, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, exKi,
      nat_div_1_2, nat_div_3_2, nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, bind_tc_ok]
    u64_res_done
  | Lock =>
    simp only [validate_deployed_mode, validate_deployed_lock]
    rw [hv]
    simp only [handleCryptoD_cert_state, hst, handleCryptoD_cert_gen, hg, strip_sigs,
      lockstep_from, genesisState, exG, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, exKi,
      nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, u64OfNat_0, u64OfNat_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, bind_tc_ok]
    u64_res_done

private lemma exSuffixOnRoster_wcc (now : U64)
    (wsfx : WireSignedChain) (okb : Bool)
    (h : suffix_on_roster 4#u64 now exRoster wsfx = ok okb) :
    suffix_on_roster 4#u64 now exRoster wsfx = ok okb := h

private lemma exSuffixOnRoster_wcc1 (now : U64) (hnow : 1 ≤ now.val) :
    suffix_on_roster 4#u64 now exRoster (exWsfx1 .Lock) = ok true := by
  have hlt1 : ¬ (1#u64 > now) := by
    change ¬ (now.val < (1#u64).val); have : (1#u64).val = 1 := rfl; omega
  simp only [suffix_on_roster, roster_lookup, exRoster, exWsfx1, toWireBlock,
    exB1, mkExBlock, exKi, nat_div_1_4, u64OfNat_0, hlt1, ↓reduceIte,
    u64_div_0_4, u64_div_1_4, res_bind_ite, bind_tc_ok]
  u64_res_done

private lemma exSuffixOnRoster_wcc3 (now : U64) (hnow : 3 ≤ now.val) :
    suffix_on_roster 4#u64 now exRoster (exWsfx3 .Lock) = ok true := by
  have hlt1 : ¬ (1#u64 > now) := by
    change ¬ (now.val < (1#u64).val); have : (1#u64).val = 1 := rfl; omega
  have hlt3 : ¬ (3#u64 > now) := by
    change ¬ (now.val < (3#u64).val); have : (3#u64).val = 3 := rfl; omega
  simp only [suffix_on_roster, roster_lookup, exRoster, exWsfx3, toWireBlock,
    exB1, exB3, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, u64OfNat_0,
    hlt1, hlt3, ↓reduceIte, u64_div_0_4, u64_div_1_4, u64_div_3_4, res_bind_ite, bind_tc_ok]
  u64_res_done

private lemma exSuffixOnRoster_wcc4 (now : U64) (hnow : 4 ≤ now.val) :
    suffix_on_roster 4#u64 now exRoster (exWsfx4 .Lock) = ok true := by
  have hlt1 : ¬ (1#u64 > now) := by
    change ¬ (now.val < (1#u64).val); have : (1#u64).val = 1 := rfl; omega
  have hlt3 : ¬ (3#u64 > now) := by
    change ¬ (now.val < (3#u64).val); have : (3#u64).val = 3 := rfl; omega
  have hlt4 : ¬ (4#u64 > now) := by
    change ¬ (now.val < (4#u64).val); have : (4#u64).val = 4 := rfl; omega
  simp only [suffix_on_roster, roster_lookup, exRoster, exWsfx4, toWireBlock,
    exB1, exB3, exB4, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, nat_div_4_4,
    u64OfNat_0, u64OfNat_1, hlt1, hlt3, hlt4, ↓reduceIte,
    u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, res_bind_ite, bind_tc_ok]
  u64_res_done

private lemma exSuffixOnRoster_wcc5 (now : U64) (hnow : 5 ≤ now.val) :
    suffix_on_roster 4#u64 now exRoster (exWsfx5 .Lock) = ok true := by
  have hlt1 : ¬ (1#u64 > now) := by
    change ¬ (now.val < (1#u64).val); have : (1#u64).val = 1 := rfl; omega
  have hlt3 : ¬ (3#u64 > now) := by
    change ¬ (now.val < (3#u64).val); have : (3#u64).val = 3 := rfl; omega
  have hlt4 : ¬ (4#u64 > now) := by
    change ¬ (now.val < (4#u64).val); have : (4#u64).val = 4 := rfl; omega
  have hlt5 : ¬ (5#u64 > now) := by
    change ¬ (now.val < (5#u64).val); have : (5#u64).val = 5 := rfl; omega
  simp only [suffix_on_roster, roster_lookup, exRoster, exWsfx5, toWireBlock,
    exB1, exB3, exB4, exB5, mkExBlock, exKi, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4,
    u64OfNat_0, u64OfNat_1, hlt1, hlt3, hlt4, hlt5, ↓reduceIte,
    u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, res_bind_ite, bind_tc_ok]
  u64_res_done

private lemma exSelect_step_wcc1_12 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 1#u64 ∨ now = 2#u64)
    (cur : CertifiedChain) (hcur : (now = 1#u64 ∧ cur = exCc0) ∨ (now = 2#u64 ∧ cur = exCc1 mode)) :
    select_node_wire handleCryptoD 4#u64 1#u64 now mode exRoster ctx cur (exWcc1 mode) =
      ok (exCc1 mode) := by
  have hbld := exBuild_wcc1 ctx mode hn hG hsG h0
  have hv := exValidate_wcc1 ctx mode hEra hn hG hsG h0 now hnow
  have hst := exCertState_genCert ctx hn hG h0
  rcases hcur with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc1]
      rw [exSuffixOnRoster_wcc1]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc0, exCc1, exSfx1, exB1, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc1, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc0, exCc1, exSfx1, exB1, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
      u64_res_done

private lemma exSelect_step_wcc1_stale (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (hnow : now = 3#u64 ∨ now = 4#u64 ∨ now = 5#u64) (cur : CertifiedChain) :
    select_node_wire handleCryptoD 4#u64 1#u64 now mode exRoster ctx cur (exWcc1 mode) = ok cur := by
  have hbld := exBuild_wcc1 ctx mode hn hG hsG h0
  have hv := exValidate_wcc1_stale ctx mode hEra hn hG hsG h0 now hnow
  rcases hnow with rfl | rfl | rfl <;>
  · cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc1]
      rw [exSuffixOnRoster_wcc1]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc1, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, res_bind_ite, bind_tc_ok]
      u64_res_done

private lemma exSelect_step_wcc3 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (cur : CertifiedChain)
    (hMatch : (now = 3#u64 ∧ cur = exCc1 mode) ∨ (now = 4#u64 ∧ cur = exCc3 mode) ∨
              (now = 5#u64 ∧ (cur = exCc4 mode ∨ (ctx = exCtxL8 mode ∧ cur = exCc4Cert mode)))) :
    select_node_wire handleCryptoD 4#u64 1#u64 now mode exRoster ctx cur (exWcc3 mode) =
      ok (if now = 3#u64 then exCc3 mode else cur) := by
  have hbld := exBuild_wcc3 ctx mode hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
  · have hv := exValidate_wcc3 ctx mode hEra hn hG hsG h0 3#u64 (Or.inl rfl)
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc3]
      rw [exSuffixOnRoster_wcc3]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc1, exCc3, exSfx1, exSfx3, exB1, exB3, mkExBlock, genesisState, exG,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc3, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc1, exCc3, exSfx1, exSfx3, exB1, exB3, mkExBlock, genesisState, exG,
        res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hv := exValidate_wcc3 ctx mode hEra hn hG hsG h0 4#u64 (Or.inr rfl)
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc3]
      rw [exSuffixOnRoster_wcc3]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc3, exSfx3, exB1, exB3, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc3, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc3, exSfx3, exB1, exB3, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hv := exValidate_wcc3_stale ctx mode hn hG hsG h0
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc3]
      rw [exSuffixOnRoster_wcc3]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc3, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hv := exValidate_wcc3_stale (exCtxL8 mode) mode rfl rfl rfl rfl
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc3]
      rw [exSuffixOnRoster_wcc3]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc3, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, res_bind_ite, bind_tc_ok]
      u64_res_done

private lemma exSelect_step_wcc4 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (now : U64) (cur : CertifiedChain)
    (hMatch : (now = 4#u64 ∧ cur = exCc3 mode) ∨
              (now = 5#u64 ∧ (cur = exCc4 mode ∨ (ctx = exCtxL8 mode ∧ cur = exCc4Cert mode)))) :
    select_node_wire handleCryptoD 4#u64 1#u64 now mode exRoster ctx cur (exWcc4 mode) =
      ok (if now = 4#u64 then exCc4 mode else cur) := by
  have hbld := exBuild_wcc4 ctx mode hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
  · have hv := exValidate_wcc4 ctx mode hEra hn hG hsG h0 4#u64 (Or.inl rfl)
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc4]
      rw [exSuffixOnRoster_wcc4]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc3, exCc4, exSfx3, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc4, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc3, exCc4, exSfx3, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG,
        res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hv := exValidate_wcc4 ctx mode hEra hn hG hsG h0 5#u64 (Or.inr rfl)
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc4]
      rw [exSuffixOnRoster_wcc4]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc4, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc4, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc4, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG, res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hv := exValidate_wcc4 (exCtxL8 mode) mode hEra rfl rfl rfl rfl 5#u64 (Or.inr rfl)
    have hst1 := exCertState_cert1 mode
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc4]
      rw [exSuffixOnRoster_wcc4]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, hst1, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, hst1, u64_sub_4_1,
          exCc4Cert, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG, stepState,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc4, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, hst1, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc4Cert, exSfx4, exB1, exB3, exB4, mkExBlock, genesisState, exG, stepState,
        res_bind_ite, bind_tc_ok]
      u64_res_done

private lemma exSelect_step_wcc5 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some [])
    (cur : CertifiedChain) (hcur : cur = exCc4 mode ∨ (ctx = exCtxL8 mode ∧ cur = exCc4Cert mode)) :
    select_node_wire handleCryptoD 4#u64 1#u64 5#u64 mode exRoster ctx cur (exWcc5 mode) =
      ok (exCc5 mode) := by
  have hbld := exBuild_wcc5 ctx mode hn hG hsG h0
  have hv := exValidate_wcc5 ctx mode hEra hn hG hsG h0
  have hst := exCertState_genCert ctx hn hG h0
  rcases hcur with rfl | ⟨rfl, rfl⟩
  · cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc5]
      rw [exSuffixOnRoster_wcc5]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
          exCc4, exCc5, exSfx4, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, genesisState, exG,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc5, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc4, exCc5, exSfx4, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, genesisState, exG,
        res_bind_ite, bind_tc_ok]
      u64_res_done
  · have hst1 := exCertState_cert1 mode
    cases mode with
    | Lock =>
      simp only [select_node_wire, exWcc5]
      rw [exSuffixOnRoster_wcc5]
      · simp only [select_deployed_wire, select_deployed, hbld, should_select_deployed, hv,
          handleCryptoD_cert_state, hst, hst1, res_bind_ite, bind_tc_ok]
        simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, hst1, u64_sub_4_1,
          exCc4Cert, exCc5, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, genesisState, exG, stepState,
          res_bind_ite, bind_tc_ok]
        u64_res_done
      · decide
    | _ =>
      simp only [select_node_wire, exWcc5, select_deployed_wire, select_deployed, hbld,
        should_select_deployed, hv, handleCryptoD_cert_state, hst, hst1, res_bind_ite, bind_tc_ok]
      simp only [startup_ok, chain_better, signed_tip_slot_from, signed_tip_height_from,
          handleCryptoD_cert_state, hst, u64_sub_4_1,
        exCc4Cert, exCc5, exSfx5, exB1, exB3, exB4, exB5, mkExBlock, genesisState, exG, stepState,
        res_bind_ite, bind_tc_ok]
      u64_res_done

private lemma exPropose_slot1 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG)
    (ch : Hash) :
    propose_block_deployed handleCryptoD 4#u64 1#u64 1#u64 mode 0#u64 ch ctx exGenCert .SNil =
      ok (some (mkExBlock 1#u64 1#u64 (some exG.id) (some exSG) ch (exKi mode 1))) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_1_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      u64_add_0_1, u64_rem_1_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false,
      Bool.true_and, Bool.and_true, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_1_4, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_floors_state, hfl, signed_tip_slot_from, choose_key_deployed,
      key_floor_deployed, floors_of_state, floor_lookup, max_u64, signed_tip_height_from,
      signed_tip_id_from, handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from,
      handleCryptoD_block_id, strip_sigs, clone_block, append_block, suffix_and_mode_ok,
      exClaimOfGen, mode_deployed_ok, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      initFloors, zeroFloors,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4,
      u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, u64OfNat_0, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_rem_1_4,
              bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [propose_block_deployed, producer_for_slot, u64_rem_1_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      sched_pin_ok, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, u64_add_0_1, u64_div_1_2,
      exKi, u64OfNat_0, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_1_2, u64_rem_1_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_1_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      handleCryptoD_cert_gen, hg, lockstep_from, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      u64_add_0_1, u64_div_0_4, u64_div_1_4, exKi, u64OfNat_0, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_1_2, u64_rem_1_4, bind_tc_ok]))
    u64_res_done

private lemma exPropose_slot3 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    propose_block_deployed handleCryptoD 4#u64 3#u64 3#u64 mode 0#u64 exCh3 ctx exGenCert
        (exSfx1 mode) =
      ok (some (exB3 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_3_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx1, exB1, exB3, mkExBlock, exSig1,
      u64_add_0_1, u64_add_1_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_3_4, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_floors_state, hfl, signed_tip_slot_from, choose_key_deployed,
      key_floor_deployed, floors_of_state, floor_lookup, max_u64, signed_tip_height_from,
      signed_tip_id_from, handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from,
      handleCryptoD_block_id, strip_sigs, clone_block, append_block, suffix_and_mode_ok,
      exClaimOfGen, mode_deployed_ok, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      initFloors, zeroFloors, exSfx1, exB1, exB3, mkExBlock,
      exSig1, exKi, u64OfNat_0, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false,
      Bool.true_and, Bool.and_true, nat_div_1_4, nat_div_3_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [propose_block_deployed, producer_for_slot, u64_rem_3_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      sched_pin_ok, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx1, exB1, exB3, mkExBlock, exSig1,
      exKi, u64OfNat_0, u64OfNat_1, u64_add_0_1, u64_add_1_1, u64_div_1_2, u64_div_3_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_3_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      handleCryptoD_cert_gen, hg, lockstep_from, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx1, exB1, exB3, mkExBlock, exSig1, exKi, u64OfNat_0, u64_add_0_1, u64_add_1_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done

private lemma exPropose_slot4 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    propose_block_deployed handleCryptoD 4#u64 0#u64 4#u64 mode 1#u64 exCh4 ctx exGenCert
        (exSfx3 mode) =
      ok (some (exB4 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_4_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx3, exB1, exB3, exB4, mkExBlock, exSig1, exSig3,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_4_4, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_floors_state, hfl, signed_tip_slot_from, choose_key_deployed,
      key_floor_deployed, floors_of_state, floor_lookup, max_u64, signed_tip_height_from,
      signed_tip_id_from, handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from,
      handleCryptoD_block_id, strip_sigs, clone_block, append_block, suffix_and_mode_ok,
      exClaimOfGen, mode_deployed_ok, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      initFloors, zeroFloors, exSfx3, exB1, exB3, exB4,
      mkExBlock, exSig1, exSig3, exKi, u64OfNat_0, u64OfNat_1,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4,
      u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false,
      Bool.true_and, Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
              u64_div_4_4, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [propose_block_deployed, producer_for_slot, u64_rem_4_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      sched_pin_ok, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx3, exB1, exB3, exB4, mkExBlock,
      exSig1, exSig3, exKi, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_4_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      handleCryptoD_cert_gen, hg, lockstep_from, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx3, exB1, exB3, exB4, mkExBlock, exSig1, exSig3, exKi, u64OfNat_0, u64OfNat_1,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4,
      u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done

private lemma exPropose_slot5 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    propose_block_deployed handleCryptoD 4#u64 1#u64 5#u64 mode 1#u64 exCh5 ctx exGenCert
        (exSfx4 mode) =
      ok (some (exB5 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_5_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx4, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    have hck : choose_key_deployed 4#u64 5#u64 .KeyMono 1#u64 (initFloors 4 0#u64) (exSfx4 .KeyMono) =
        ok (some 1#u64) := by
      simp only [choose_key_deployed, key_floor_deployed, floors_state_get, suffix_key_floor,
        max_u64, producer_for_slot, initFloors, zeroFloors, exSfx4, exB1, exB3, exB4, mkExBlock,
        exKi, u64OfNat_0, u64OfNat_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_sub_1_1,
        nat_div_1_4, nat_div_3_4, nat_div_4_4, res_bind_assoc, res_bind_ite, bind_tc_ok]
      u64_res_done
    simp only [propose_block_deployed, producer_for_slot, u64_rem_5_4, handleCryptoD_cert_state, hst,
      handleCryptoD_cert_floors_state, hfl, hck,
      handleCryptoD_cert_tip_sig, hts, handleCryptoD_block_id,
      exGenesisState_tip_slot, exGenesisState_tip_height,
      exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      u64_sub_max_1, u64_sub_max_2, u64_sub_max_5,
      beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.and_true,
      res_bind_ite, bind_tc_ok]
    simp only [strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      handleCryptoD_cert_floors_state, hfl, floors_of_state, floor_lookup, max_u64,
      floors_shape_ok, clone_floors, floors_shape_from, key_mono_from,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
      nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4,
      signed_tip_slot_from, signed_tip_height_from, signed_tip_id_from,
      signed_tip_sig_from, initFloors, zeroFloors, exSfx4, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, exKi, u64OfNat_0, u64OfNat_1, res_bind_assoc, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux, res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen,
          floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
          max_u64, producer_for_slot, hash_eq_self, u64_add_0_1, u64_add_1_1, u64_add_2_1,
          u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, u64_rem_1_4,
          u64_rem_3_4, u64_rem_4_4, u64_rem_5_4, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
          u64_sub_4_1]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [propose_block_deployed, producer_for_slot, u64_rem_5_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      sched_pin_ok, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx4, exB1, exB3, exB4, exB5,
      mkExBlock, exSig1, exSig3, exSig4, exKi, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [propose_block_deployed, producer_for_slot, u64_rem_5_4, handleCryptoD_cert_state, hst,
      signed_tip_slot_from, choose_key_deployed, signed_tip_height_from, signed_tip_id_from,
      handleCryptoD_cert_tip_sig, hts, signed_tip_sig_from, handleCryptoD_block_id,
      strip_sigs, clone_block, append_block, suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok,
      handleCryptoD_cert_gen, hg, lockstep_from, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx4, exB1, exB3, exB4, exB5, mkExBlock, exSig1, exSig3, exSig4, exKi,
      u64OfNat_0, u64OfNat_1, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done

private lemma exAttach_slot1 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    attach_sealed_deployed handleCryptoD 4#u64 mode ctx exGenCert .SNil (exSb1 mode) =
      ok (some (exCc1 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_1_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id,
      toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSb1, exCc1, exSfx1, exB1, mkExBlock, exSig1, exSign,
      u64_add_0_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_1_2, u64_rem_1_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_1_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_floors_state, hfl,
      floors_of_state, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from, floor_lookup,
      initFloors, zeroFloors, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSb1, exCc1, exSfx1, exB1, mkExBlock, exSig1, exSign, exKi, u64OfNat_0,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4,
      u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false,
      Bool.true_and, Bool.and_true, nat_div_1_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_rem_1_4,
              bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_1_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, sched_pin_ok, append_signed,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSb1, exCc1, exSfx1, exB1, mkExBlock, exSig1, exSign,
      exKi, u64OfNat_0, u64_add_0_1, u64_div_1_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_1_2, u64_rem_1_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_1_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_gen, hg,
      lockstep_from, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSb1, exCc1, exSfx1, exB1,
      mkExBlock, exSig1, exSign, exKi, u64OfNat_0, u64_add_0_1, u64_div_0_4, u64_div_1_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_1_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_1_2, u64_rem_1_4, bind_tc_ok]))
    u64_res_done

private lemma exAttach_slot3 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    attach_sealed_deployed handleCryptoD 4#u64 mode ctx exGenCert (exSfx1 mode) (exSb3 mode) =
      ok (some (exCc3 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_3_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id,
      toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx1, exSb3, exCc3, exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3,
      exSign, u64_add_0_1, u64_add_1_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_3_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_floors_state, hfl,
      floors_of_state, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from, floor_lookup,
      initFloors, zeroFloors, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx1, exSb3, exCc3, exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3, exSign,
      exKi, u64OfNat_0, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false,
      Bool.true_and, Bool.and_true, nat_div_1_4, nat_div_3_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_3_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, sched_pin_ok, append_signed,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx1, exSb3, exCc3, exSfx3, exB1, exB3, mkExBlock,
      exSig1, exSig3, exSign, exKi, u64OfNat_0, u64OfNat_1, u64_add_0_1, u64_add_1_1,
      u64_div_1_2, u64_div_3_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_3_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_gen, hg,
      lockstep_from, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx1, exSb3, exCc3, exSfx3, exB1, exB3, mkExBlock, exSig1, exSig3, exSign,
      exKi, u64OfNat_0, u64_add_0_1, u64_add_1_1, u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_3_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_1_2, u64_div_3_2,
              u64_rem_1_4, u64_rem_3_4, bind_tc_ok]))
    u64_res_done

private lemma exAttach_slot4 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    attach_sealed_deployed handleCryptoD 4#u64 mode ctx exGenCert (exSfx3 mode) (exSb4 mode) =
      ok (some (exCc4 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_4_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id,
      toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx3, exSb4, exCc4, exSfx4, exB1, exB3, exB4, mkExBlock,
      exSig1, exSig3, exSig4, exSign, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_4_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_floors_state, hfl,
      floors_of_state, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from, floor_lookup,
      initFloors, zeroFloors, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx3, exSb4, exCc4, exSfx4, exB1, exB3, exB4, mkExBlock, exSig1, exSig3, exSig4, exSign,
      exKi, u64OfNat_0, u64OfNat_1, u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_sub_max_1, u64_sub_max_2,
      beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.and_true,
      nat_div_1_4, nat_div_3_4, nat_div_4_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
              u64_div_4_4, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_4_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, sched_pin_ok, append_signed,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx3, exSb4, exCc4, exSfx4, exB1, exB3, exB4,
      mkExBlock, exSig1, exSig3, exSig4, exSign, exKi, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_4_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_gen, hg,
      lockstep_from, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx3, exSb4, exCc4, exSfx4, exB1, exB3, exB4, mkExBlock, exSig1, exSig3, exSig4, exSign,
      exKi, u64OfNat_0, u64OfNat_1, u64_add_0_1, u64_add_1_1, u64_add_2_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_4_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_1_2,
              u64_div_3_2, u64_div_4_2, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, bind_tc_ok]))
    u64_res_done

private lemma exAttach_slot5 (ctx : HandleCrypto) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (h0 : ctx.certStore[0]? = some []) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) :
    attach_sealed_deployed handleCryptoD 4#u64 mode ctx exGenCert (exSfx4 mode) (exSb5 mode) =
      ok (some (exCc5 mode)) := by
  have hst := exCertState_genCert ctx hn hG h0
  have hts := exCertTipSig_genCert ctx h0 hsG
  have hfl := exCertFloors_genCert ctx hn hG h0
  have hg := exCertGen_genCert ctx h0 hG
  cases mode with
  | Plain =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_5_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id,
      toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx4, exSb5, exCc5, exSfx5, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, exSig5, exSign,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done
  | KeyMono =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_5_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_floors_state, hfl,
      floors_of_state, floors_shape_ok, clone_floors, floors_shape_from, key_mono_from, floor_lookup,
      initFloors, zeroFloors, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx4, exSb5, exCc5, exSfx5, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, exSig5, exSign, exKi, u64OfNat_0, u64OfNat_1,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, u64_sub_max_1, u64_sub_max_2,
      beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.and_true,
      nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floors_state_get, suffix_key_floor, clone_floors, floor_lookup, floor_bump,
              max_u64, producer_for_slot, hash_eq_self, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
              u64_sub_4_1, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4,
              u64_div_4_4, u64_div_5_4, u64_rem_1_4, u64_rem_3_4, u64_rem_4_4, u64_rem_5_4,
              bind_tc_ok]))
    u64_res_done
  | Sched era =>
    have he := hEra era rfl; subst he
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_5_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, sched_pin_ok, append_signed,
      exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc, exSfx4, exSb5, exCc5, exSfx5, exB1, exB3, exB4, exB5,
      mkExBlock, exSig1, exSig3, exSig4, exSig5, exSign, exKi, u64OfNat_0, u64OfNat_1, u64OfNat_2,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done
  | Lock =>
    simp only [attach_sealed_deployed, handleCryptoD_cert_state, hst, signed_tip_slot_from,
      signed_tip_height_from, signed_tip_id_from, handleCryptoD_cert_tip_sig, hts,
      signed_tip_sig_from, handleCryptoD_block_id, hash_eq_self, producer_for_slot, u64_rem_5_4,
      handleCryptoD_key_for, handleCryptoD_verify, strip_sigs, clone_block, append_block,
      suffix_and_mode_ok, exClaimOfGen, mode_deployed_ok, handleCryptoD_cert_gen, hg,
      lockstep_from, append_signed, exGenesisState_tip_slot, exGenesisState_tip_height, exGenesisState_tip_id, toHashG_a, toHashG_b, toHashG_c, toHashG_d, hash_eta, res_bind_assoc,
      exSfx4, exSb5, exCc5, exSfx5, exB1, exB3, exB4, exB5, mkExBlock,
      exSig1, exSig3, exSig4, exSig5, exSign, exKi, u64OfNat_0, u64OfNat_1,
      u64_add_0_1, u64_add_1_1, u64_add_2_1, u64_add_3_1,
      u64_div_0_4, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4, u64_sub_max_1, u64_sub_max_2, beq_self_eq_true, bne_self_eq_false, Bool.true_and,
      Bool.and_true, nat_div_1_4, nat_div_3_4, nat_div_4_4, nat_div_5_4, nat_div_1_2, nat_div_3_2,
      nat_div_4_2, nat_div_5_2, u64OfNat_0, u64OfNat_1, u64OfNat_2, res_bind_ite, bind_tc_ok]
    repeat (first
      | (dsimp; simp only [exValidateSuffix_5_aux,res_bind_ite, bind_tc_ok])
      | (dsimp; rw [if_pos (by decide)])
      | (dsimp; rw [if_neg (by decide)])
      | (dsimp; simp only [res_bind_assoc, res_bind_ite, res_bind_ok, bind_tc_ok,
          beq_self_eq_true, bne_self_eq_false, decide_eq_true_eq, exClaimOfGen, floor_lookup, floor_bump, hash_eq_self,
              u64_sub_1_1, u64_sub_2_1, u64_sub_3_1, u64_sub_4_1, u64_add_0_1, u64_add_1_1,
              u64_add_2_1, u64_add_3_1, u64_div_1_4, u64_div_3_4, u64_div_4_4, u64_div_5_4,
              u64_div_1_2, u64_div_3_2, u64_div_4_2, u64_div_5_2, u64_rem_1_4, u64_rem_3_4,
              u64_rem_4_4, u64_rem_5_4, bind_tc_ok]))
    u64_res_done

private lemma exBase_shared_props (ctx : HandleCrypto) (q : U64) (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hn : ctx.n = 4#u64) (hG : ctx.G = exG) (hsG : ctx.sG = exSG) (h0 : ctx.certStore[0]? = some []) :
    (∀ p : Fin 4, ∀ s, 1 ≤ s → s ≤ 5 →
      ∀ B ∈ (match s with
        | 1 => [exWcc1 mode]
        | 2 => [exWcc1 mode]
        | 3 => [exWcc1 mode, exWcc3 mode]
        | 4 => [exWcc1 mode, exWcc3 mode, exWcc4 mode]
        | 5 => [exWcc1 mode, exWcc3 mode, exWcc4 mode, exWcc5 mode]
        | _ => []),
        CryptoTotalOn handleCryptoD ctx 4#u64 mode B) := fun _ _ _ _ B _ =>
  exHandleCrypto_total ctx 4#u64 mode B

private def exOwnerOf : Nat → Option (Fin 4) :=
  fun i => if h : i < 4 then some ⟨i, h⟩ else none

private def exBase (ctx : HandleCrypto) (mode : SelectMode) (isL8 : Bool)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hctx : (isL8 = false ∧ ctx = exCtxL7b mode) ∨ (isL8 = true ∧ ctx = exCtxL8 mode)) :
    CertifiedNodeRunBase handleCryptoD ctx 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  have hn : ctx.n = 4#u64 := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hG : ctx.G = exG := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hsG : ctx.sG = exSG := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have h0 : ctx.certStore[0]? = some [] := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  { Owner := Fin 4
    ownerOf := exOwnerOf
    inNet := fun _ _ => True
    honestNonempty := ⟨0⟩
    G := exG
    sG := exSG
    genCert := exGenCert
    roster := exRoster
    exposed := fun _ _ => False
    log := exLog mode
    K := 10
    σ_t := 0
    δ_t := 0
    d_net := 1
    pre := fun _ s => 10 * s
    post := fun _ s => 10 * s + 9
    recvPreWire := fun _ _ => .WCCNil
    recvPostWire := exRecvPostWire mode
    preStartPair := fun p s => if isL8 then exPreStartL8 mode p s else exPrePairAt mode s
    prePair := fun p s => if isL8 then exPreStartL8 mode p s else exPrePairAt mode s
    postStartPair := fun p s => if isL8 then exPreStartL8 mode p s else exPrePairAt mode s
    postPair := fun _ s => exPairAt mode s
    signedPre := fun _ s => exPrePairAt mode s
    runs := exRuns mode
    sealTrace := exSealTrace mode
    hn := by decide
    hnMax := by scalar_tac
    hq := exQuorum4
    hHMax := by scalar_tac
    hEra := fun era hm => by have := hEra era hm; subst this; decide
    hRosterMono := fun _ => ⟨rfl, fun _ _ hij => hij⟩
    hRosterLookup := fun _ j hj => by
      have hj' : j.val = 0 ∨ j.val = 1 := by
        have h5 : (u64OfNat 5).val / (4#u64).val = 1 := rfl
        rw [h5] at hj; omega
      rcases hj' with h | h
      · have hj0 : j = 0#u64 := UScalar.eq_of_val_eq h
        subst hj0; exact ⟨0#u64, (by simp [roster_lookup, exRoster, bind_tc_ok]), rfl⟩
      · have hj1 : j = 1#u64 := UScalar.eq_of_val_eq h
        subst hj1; exact ⟨1#u64, (by simp [roster_lookup, exRoster, u64_sub_1_1, bind_tc_ok]), rfl⟩
    hT := by decide
    hPreLo := fun _ _ _ _ => by omega
    hPreHi := fun _ _ _ _ => by omega
    hPostHi := fun _ _ _ _ => by omega
    hIdInj := fun {B B'} hA hA' _ _ hId => by
      have hMem : ∀ {X}, MoltPetit.Model.AvailableAt (exLog mode) (toModelBlock exG) X 6 →
          (X = toModelBlock exG ∧ X.id % 65536 = 0) ∨
          (X = toModelBlock (exB1 mode) ∧ X.id % 65536 = 1) ∨
          (X = toModelBlock (exB3 mode) ∧ X.id % 65536 = 3) ∨
          (X = toModelBlock (exB4 mode) ∧ X.id % 65536 = 4) ∨
          (X = toModelBlock (exB5 mode) ∧ X.id % 65536 = 5) := by
        intro X hX
        rcases hX with rfl | ⟨r, _, hr⟩
        · exact Or.inl ⟨rfl, exModelBlock_id_mod_G⟩
        · rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr1
          · have hr' : r = 0 := by omega
            subst hr'; simp [exLog] at hr
          · simp [exLog] at hr; subst hr; exact Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B1 mode⟩)
          · rcases Nat.lt_trichotomy r 3 with hr2 | rfl | hr3
            · have hr' : r = 2 := by omega
              subst hr'; simp [exLog] at hr
            · simp [exLog] at hr; subst hr; exact Or.inr (Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B3 mode⟩))
            · rcases Nat.lt_trichotomy r 4 with hr4 | rfl | hr5
              · omega
              · simp [exLog] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B4 mode⟩)))
              · by_cases h5 : r = 5
                · subst h5; simp [exLog] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, exModelBlock_id_mod_B5 mode⟩)))
                · have hr' : r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := by omega
                  simp [exLog, hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2] at hr
      have hmA := hMem hA
      have hmA' := hMem hA'
      rcases hmA with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases hmA' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        try rfl
      all_goals (exfalso; have := congrArg (· % 65536) hId; omega)
    hChainOrder := fun {r B C} hr hB _ _ hC _ hPrev => by
      have hC_cases :
          (C = toModelBlock exG ∧ C.id % 65536 = 0) ∨
          (C = toModelBlock (exB1 mode) ∧ C.id % 65536 = 1) ∨
          (C = toModelBlock (exB3 mode) ∧ C.id % 65536 = 3) ∨
          (C = toModelBlock (exB4 mode) ∧ C.id % 65536 = 4) ∨
          (C = toModelBlock (exB5 mode) ∧ C.id % 65536 = 5) := by
        rcases hC with rfl | ⟨r', _, hr'⟩
        · exact Or.inl ⟨rfl, exModelBlock_id_mod_G⟩
        · by_cases h1 : r' = 1; · subst h1; simp [exLog] at hr'; subst hr'; exact Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B1 mode⟩)
          by_cases h3 : r' = 3; · subst h3; simp [exLog] at hr'; subst hr'; exact Or.inr (Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B3 mode⟩))
          by_cases h4 : r' = 4; · subst h4; simp [exLog] at hr'; subst hr'; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, exModelBlock_id_mod_B4 mode⟩)))
          by_cases h5 : r' = 5; · subst h5; simp [exLog] at hr'; subst hr'; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, exModelBlock_id_mod_B5 mode⟩)))
          simp [exLog, h1, h3, h4, h5] at hr'
      by_cases h1 : r = 1
      · subst h1; simp [exLog] at hB; subst hB
        have hp : (toModelBlock (exB1 mode)).prev = some (toModelBlock exG).id := rfl
        rw [hp] at hPrev; injection hPrev with hid
        have hmod : C.id % 65536 = (toModelBlock exG).id % 65536 := congrArg (· % 65536) hid.symm
        rw [exModelBlock_id_mod_G] at hmod
        rcases hC_cases with ⟨rfl, _⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
        · exact Or.inl rfl
        all_goals omega
      by_cases h3 : r = 3
      · subst h3; simp [exLog] at hB; subst hB
        have hp : (toModelBlock (exB3 mode)).prev = some (toModelBlock (exB1 mode)).id := rfl
        rw [hp] at hPrev; injection hPrev with hid
        have hmod : C.id % 65536 = (toModelBlock (exB1 mode)).id % 65536 := congrArg (· % 65536) hid.symm
        rw [exModelBlock_id_mod_B1] at hmod
        rcases hC_cases with ⟨rfl, hm⟩ | ⟨rfl, _⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
        · have := exModelBlock_id_mod_G; omega
        · exact Or.inr ⟨1, by decide, by simp [exLog]⟩
        all_goals omega
      by_cases h4 : r = 4
      · subst h4; simp [exLog] at hB; subst hB
        have hp : (toModelBlock (exB4 mode)).prev = some (toModelBlock (exB3 mode)).id := rfl
        rw [hp] at hPrev; injection hPrev with hid
        have hmod : C.id % 65536 = (toModelBlock (exB3 mode)).id % 65536 := congrArg (· % 65536) hid.symm
        rw [exModelBlock_id_mod_B3] at hmod
        rcases hC_cases with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, _⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
        · have := exModelBlock_id_mod_G; omega
        · have := exModelBlock_id_mod_B1 mode; omega
        · exact Or.inr ⟨3, by decide, by simp [exLog]⟩
        all_goals omega
      by_cases h5 : r = 5
      · subst h5; simp [exLog] at hB; subst hB
        have hp : (toModelBlock (exB5 mode)).prev = some (toModelBlock (exB4 mode)).id := rfl
        rw [hp] at hPrev; injection hPrev with hid
        have hmod : C.id % 65536 = (toModelBlock (exB4 mode)).id % 65536 := congrArg (· % 65536) hid.symm
        rw [exModelBlock_id_mod_B4] at hmod
        rcases hC_cases with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, _⟩ | ⟨rfl, hm⟩
        · have := exModelBlock_id_mod_G; omega
        · have := exModelBlock_id_mod_B1 mode; omega
        · have := exModelBlock_id_mod_B3 mode; omega
        · exact Or.inr ⟨4, by decide, by simp [exLog]⟩
        · omega
      simp [exLog, h1, h3, h4, h5] at hB
    hRecvCryptoTotal := fun p s hs1 hsH => by
      refine ⟨fun cand hc => by simp [filterRosterCands, wireCertListToList] at hc; cases mode <;> simp at hc,
              fun cand _ => exHandleCrypto_total ctx 4#u64 mode cand⟩
    hRecvPreSuffixAvail := fun p s cand _ _ hc => by simp [wireCertListToList] at hc
    hRecvPostSuffixAvail := fun p s cand hs1 hsH hc _ cert wsfx sc tl hcand hbld hstrip B hB => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      have hk : (cand = exWcc1 mode ∧ 1 ≤ s) ∨ (cand = exWcc3 mode ∧ 3 ≤ s) ∨
                (cand = exWcc4 mode ∧ 4 ≤ s) ∨ (cand = exWcc5 mode ∧ 5 ≤ s) := by
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRecvPostWire, wireCertListToList] at hc
        · exact Or.inl ⟨hc, by omega⟩
        · exact Or.inl ⟨hc, by omega⟩
        · rcases hc with rfl | rfl
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · rcases hc with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
        · rcases hc with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
      have hdiv : (10 * s + 9) / 10 = s := by omega
      rw [hdiv]
      rcases hk with ⟨rfl, h1s⟩ | ⟨rfl, h3s⟩ | ⟨rfl, h4s⟩ | ⟨rfl, h5s⟩
      · have h1 := exBuild_wcc1 ctx mode hn hG hsG h0
        simp only [exWcc1] at hcand; injection hcand.symm with hce hwe; subst hce; subst hwe
        rw [h1] at hbld; injection hbld with hsc; subst hsc
        have htl : tl = .Cons (exB1 mode) Chain.Nil := by
          have : strip_sigs (exSfx1 mode) = ok (.Cons (exB1 mode) Chain.Nil) := by
            simp [strip_sigs, exSfx1, bind_tc_ok]
          rw [this] at hstrip; injection hstrip with htl'; exact htl'.symm
        subst htl; simp [toModelChain] at hB; subst hB
        exact Or.inr ⟨1, h1s, by simp [exLog]⟩
      · have h3 := exBuild_wcc3 ctx mode hn hG hsG h0
        simp only [exWcc3] at hcand; injection hcand.symm with hce hwe; subst hce; subst hwe
        rw [h3] at hbld; injection hbld with hsc; subst hsc
        have htl : tl = .Cons (exB1 mode) (.Cons (exB3 mode) Chain.Nil) := by
          have : strip_sigs (exSfx3 mode) = ok (.Cons (exB1 mode) (.Cons (exB3 mode) Chain.Nil)) := by
            simp [strip_sigs, exSfx3, bind_tc_ok]
          rw [this] at hstrip; injection hstrip with htl'; exact htl'.symm
        subst htl; simp [toModelChain] at hB
        rcases hB with rfl | rfl
        · exact Or.inr ⟨1, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨3, h3s, by simp [exLog]⟩
      · have h4 := exBuild_wcc4 ctx mode hn hG hsG h0
        simp only [exWcc4] at hcand; injection hcand.symm with hce hwe; subst hce; subst hwe
        rw [h4] at hbld; injection hbld with hsc; subst hsc
        have htl : tl = .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)) := by
          have : strip_sigs (exSfx4 mode) = ok (.Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil))) := by
            simp [strip_sigs, exSfx4, bind_tc_ok]
          rw [this] at hstrip; injection hstrip with htl'; exact htl'.symm
        subst htl; simp [toModelChain] at hB
        rcases hB with rfl | rfl | rfl
        · exact Or.inr ⟨1, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨3, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨4, h4s, by simp [exLog]⟩
      · have h5 := exBuild_wcc5 ctx mode hn hG hsG h0
        simp only [exWcc5] at hcand; injection hcand.symm with hce hwe; subst hce; subst hwe
        rw [h5] at hbld; injection hbld with hsc; subst hsc
        have htl : tl = .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil))) := by
          have : strip_sigs (exSfx5 mode) = ok (.Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil)))) := by
            simp [strip_sigs, exSfx5, bind_tc_ok]
          rw [this] at hstrip; injection hstrip with htl'; exact htl'.symm
        subst htl; simp [toModelChain] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨1, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨3, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨4, by omega, by simp [exLog]⟩
        · exact Or.inr ⟨5, h5s, by simp [exLog]⟩
    hN1Genesis := by
      refine ⟨?_, rfl, ⟨0#u64, exKey 0#u64 0#u64, rfl, rfl, ?_⟩,
        exCertVerify_genCert ctx hn hG hsG h0, exAttestsMode_genCert ctx 3#u64 mode hn hG hsG h0⟩
      · simp [cert_genesis_ok_be, UB, toBlockG, exG, ub_eq, ub_bc, ub_zero,
          u64_backend_and, bind_tc_ok]
        u64_res_done
      · simpa [exKey, exSG, exSign] using handleCryptoD_verify_self ctx 0#u64 exG
    hN1Start := fun _ =>
      ⟨by cases isL8 <;> simp [exPreStartL8, exPrePairAt, exPairAt, exCc0],
       by cases isL8 <;> simp [exPreStartL8, exPrePairAt, exPairAt, exCc0]⟩
    hN3 := fun {r B} hr _ _ hB _ _ _ => by
      by_cases h1 : r = 1
      · subst h1; simp [exLog] at hB; subst hB
        refine ⟨by simp [toModelBlock, exB1, mkExBlock], ⟨1, by decide⟩, exSb1 mode, 10, rfl, rfl, rfl,
          ⟨_, by simp [exSealTrace]; exact Or.inl rfl, rfl, rfl,
            by simp [seal_lookup], rfl, rfl⟩⟩
      by_cases h3 : r = 3
      · subst h3; simp [exLog] at hB; subst hB
        refine ⟨by simp [toModelBlock, exB3, mkExBlock], ⟨3, by decide⟩, exSb3 mode, 30, rfl, rfl, rfl,
          ⟨_, by simp [exSealTrace]; exact Or.inl rfl, rfl, rfl,
            by simp [seal_lookup], rfl, rfl⟩⟩
      by_cases h4 : r = 4
      · subst h4; simp [exLog] at hB; subst hB
        refine ⟨by simp [toModelBlock, exB4, mkExBlock], ⟨0, by decide⟩, exSb4 mode, 40,
          by simp [MoltPetit.Model.producerForSlot, exOwnerOf, toModelBlock, exB4, mkExBlock],
          by simp [toModelBlock, exB4, mkExBlock]; rfl,
          by simp [exSb4, exB4],
          ⟨_, by simp [exSealTrace]; rfl, rfl, rfl,
            by simp [seal_lookup], rfl, rfl⟩⟩
      by_cases h5 : r = 5
      · subst h5; simp [exLog] at hB; subst hB
        refine ⟨by simp [toModelBlock, exB5, mkExBlock], ⟨1, by decide⟩, exSb5 mode, 50,
          by simp [MoltPetit.Model.producerForSlot, exOwnerOf, toModelBlock, exB5, mkExBlock],
          by simp [toModelBlock, exB5, mkExBlock]; rfl,
          by simp [exSb5, exB5],
          ⟨_, by simp [exSealTrace]; exact Or.inr (Or.inr rfl), rfl, rfl,
            by simp [seal_lookup, toModelBlock, exSb1, exB1, exB5, mkExBlock, u64OfNat_5], rfl, rfl⟩⟩
      simp [exLog, h1, h3, h4, h5] at hB
    hN6PreUpdate := fun p s hs1 hsH => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      have hWF0 : WellFormed handleCryptoD ctx 4#u64 3#u64 mode exG exSG exCc0 :=
        ⟨[], ⟨exGenCert, .SNil, _, exSG,
          match mode with | .KeyMono => some (initFloors 4 0#u64) | _ => none,
          match mode with | .Lock => some 0#u64 | _ => none,
          rfl, exCertVerify_genCert ctx hn hG hsG h0,
          by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
          by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
          by
            have hA := exAttestsMode_genCert ctx 3#u64 mode hn hG hsG h0
            rcases hA with ⟨stO, ts, hst, hts, hm⟩
            rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0] at hst
            rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG] at hts
            injection hst with hst; subst hst; injection hts with hts; subst hts
            cases mode with
            | Plain => exact ⟨rfl, rfl, hm⟩
            | KeyMono =>
              rcases hm with ⟨out, hout, hAk⟩
              rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0] at hout
              injection hout with hout; subst hout
              exact ⟨_, rfl, rfl, by rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0], hAk⟩
            | Sched era => exact ⟨rfl, rfl, hm⟩
            | Lock =>
              rcases hm with ⟨gO, hg, hAl⟩
              rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG] at hg
              injection hg with hg; subst hg
              exact ⟨0#u64, rfl, rfl, by rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG], hAl⟩,
          ⟨Chain.Nil, (by simp [strip_sigs]), by simp [sigs_ok], by simp [ids_ok], Or.inl rfl, by
            cases mode with
            | Plain => trivial
            | KeyMono => exact ⟨_, rfl, rfl⟩
            | Sched era => exact ⟨Or.inl rfl, rfl⟩
            | Lock => exact ⟨0#u64, rfl, rfl⟩⟩⟩⟩
      have hSelf : ∀ cc, WellFormed handleCryptoD ctx 4#u64 3#u64 mode exG exSG cc →
          CertUpdate handleCryptoD ctx 4#u64 3#u64 mode exG exSG cc cc :=
        fun cc hwf => ⟨hwf, fun _ h => h⟩
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · simpa [exPairAt, exPrePairAt, exPreStartL8] using hSelf exCc0 hWF0
      · simpa [exPairAt, exPrePairAt, exPreStartL8] using
          hSelf (exCc1 mode) ⟨[], exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · simpa [exPairAt, exPrePairAt, exPreStartL8] using
          hSelf (exCc1 mode) ⟨[], exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · simpa [exPairAt, exPrePairAt, exPreStartL8] using
          hSelf (exCc3 mode) ⟨[], exWellFormedWith_cc3 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · by_cases hL : isL8 = true ∧ p.val = 0
        · rcases hL with ⟨rfl, hp0⟩
          rcases hctx with ⟨hF, _⟩ | ⟨_, rfl⟩
          · contradiction
          · simp only [exPairAt, exPreStartL8, hp0, and_self, ↓reduceIte]
            exact exCertUpdate_cc4 mode hEra
        · have : (if isL8 then exPreStartL8 mode p 5 else exPrePairAt mode 5) = exCc4 mode := by
            cases isL8
            · simp [exPreStartL8, exPrePairAt, exPairAt]
            · simp [exPreStartL8, exPairAt]
              intro hp0; exact absurd (congrArg Fin.val hp0) (fun h => hL ⟨rfl, h⟩)
          rw [this]
          simp only [exPairAt]
          exact hSelf (exCc4 mode) ⟨[], exWellFormedWith_cc4 ctx 3#u64 mode hEra hn hG hsG h0⟩
    hN6PreSelect := fun p s _ _ => by simp [select_node_wire_list]
    hN6PostUpdate := fun p s hs1 hsH => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      have hSelf : ∀ cc, WellFormed handleCryptoD ctx 4#u64 3#u64 mode exG exSG cc →
          CertUpdate handleCryptoD ctx 4#u64 3#u64 mode exG exSG cc cc :=
        fun cc hwf => ⟨hwf, fun _ h => h⟩
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · simp [exPreStartL8, exPrePairAt, exPairAt]
        exact hSelf exCc0 ⟨[], ⟨exGenCert, .SNil, _, exSG,
          match mode with | .KeyMono => some (initFloors 4 0#u64) | _ => none,
          match mode with | .Lock => some 0#u64 | _ => none,
          rfl, exCertVerify_genCert ctx hn hG hsG h0,
          by rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0],
          by rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG],
          by
            have hA := exAttestsMode_genCert ctx 3#u64 mode hn hG hsG h0
            rcases hA with ⟨stO, ts, hst, hts, hm⟩
            rw [handleCryptoD_cert_state, exCertState_genCert ctx hn hG h0] at hst
            rw [handleCryptoD_cert_tip_sig, exCertTipSig_genCert ctx h0 hsG] at hts
            injection hst with hst; subst hst; injection hts with hts; subst hts
            cases mode with
            | Plain => exact ⟨rfl, rfl, hm⟩
            | KeyMono =>
              rcases hm with ⟨out, hout, hAk⟩
              rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0] at hout
              injection hout with hout; subst hout
              exact ⟨_, rfl, rfl, by rw [handleCryptoD_cert_floors_state, exCertFloors_genCert ctx hn hG h0], hAk⟩
            | Sched era => exact ⟨rfl, rfl, hm⟩
            | Lock =>
              rcases hm with ⟨gO, hg, hAl⟩
              rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG] at hg
              injection hg with hg; subst hg
              exact ⟨0#u64, rfl, rfl, by rw [handleCryptoD_cert_gen, exCertGen_genCert ctx h0 hG], hAl⟩,
          ⟨Chain.Nil, (by simp [strip_sigs]), by simp [sigs_ok], by simp [ids_ok], Or.inl rfl, by
            cases mode with
            | Plain => trivial
            | KeyMono => exact ⟨_, rfl, rfl⟩
            | Sched era => exact ⟨Or.inl rfl, rfl⟩
            | Lock => exact ⟨0#u64, rfl, rfl⟩⟩⟩⟩
      · simp [exPreStartL8, exPrePairAt, exPairAt]
        exact hSelf (exCc1 mode) ⟨[], exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · simp [exPreStartL8, exPrePairAt, exPairAt]
        exact hSelf (exCc1 mode) ⟨[], exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · simp [exPreStartL8, exPrePairAt, exPairAt]
        exact hSelf (exCc3 mode) ⟨[], exWellFormedWith_cc3 ctx 3#u64 mode hEra hn hG hsG h0⟩
      · by_cases hL : isL8 = true ∧ p.val = 0
        · rcases hL with ⟨rfl, hp0⟩
          rcases hctx with ⟨hF, _⟩ | ⟨_, rfl⟩
          · contradiction
          · simp only [exPreStartL8, hp0, and_self, ↓reduceIte]
            exact hSelf (exCc4Cert mode) ⟨_, exWellFormedWith_cc4Cert mode hEra⟩
        · have : (if isL8 then exPreStartL8 mode p 5 else exPrePairAt mode 5) = exCc4 mode := by
            cases isL8
            · simp [exPreStartL8, exPrePairAt, exPairAt]
            · simp [exPreStartL8, exPairAt]
              intro hp0; exact absurd (congrArg Fin.val hp0) (fun h => hL ⟨rfl, h⟩)
          rw [this]
          exact hSelf (exCc4 mode) ⟨[], exWellFormedWith_cc4 ctx 3#u64 mode hEra hn hG hsG h0⟩
    hN6PostSelect := fun p s hs1 hsH => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · simp [select_node_wire_list, exRecvPostWire, exPreStartL8, exPrePairAt, exPairAt,
          u64OfNat_1, res_bind_ok, bind_tc_ok]
        exact exSelect_step_wcc1_12 ctx mode hEra hn hG hsG h0 1#u64 (Or.inl rfl) exCc0 (Or.inl ⟨rfl, rfl⟩)
      · simp [select_node_wire_list, exRecvPostWire, exPreStartL8, exPrePairAt, exPairAt,
          u64OfNat_2, res_bind_ok, bind_tc_ok]
        exact exSelect_step_wcc1_12 ctx mode hEra hn hG hsG h0 2#u64 (Or.inr rfl) (exCc1 mode) (Or.inr ⟨rfl, rfl⟩)
      · simp [select_node_wire_list, exRecvPostWire, exPreStartL8, exPrePairAt, exPairAt,
          u64OfNat_3, res_bind_ok, bind_tc_ok]
        rw [exSelect_step_wcc1_stale ctx mode hEra hn hG hsG h0 3#u64 (Or.inl rfl) (exCc1 mode)]
        simp only [bind_tc_ok]
        exact exSelect_step_wcc3 ctx mode hEra hn hG hsG h0 3#u64 (exCc1 mode) (Or.inl ⟨rfl, rfl⟩)
      · simp [select_node_wire_list, exRecvPostWire, exPreStartL8, exPrePairAt, exPairAt,
          u64OfNat_4, res_bind_ok, bind_tc_ok]
        rw [exSelect_step_wcc1_stale ctx mode hEra hn hG hsG h0 4#u64 (Or.inr (Or.inl rfl)) (exCc3 mode)]
        simp only [bind_tc_ok]
        have hw3 := exSelect_step_wcc3 ctx mode hEra hn hG hsG h0 4#u64 (exCc3 mode)
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
        simp at hw3
        rw [hw3]
        simp only [bind_tc_ok]
        have hw4 := exSelect_step_wcc4 ctx mode hEra hn hG hsG h0 4#u64 (exCc3 mode) (Or.inl ⟨rfl, rfl⟩)
        simpa using hw4
      · by_cases hL : isL8 = true ∧ p.val = 0
        · rcases hL with ⟨rfl, hp0⟩
          rcases hctx with ⟨hF, _⟩ | ⟨_, rfl⟩
          · contradiction
          · simp [select_node_wire_list, exRecvPostWire, exPreStartL8, hp0, exPairAt,
              u64OfNat_5, res_bind_ok, bind_tc_ok]
            rw [exSelect_step_wcc1_stale (exCtxL8 mode) mode hEra rfl rfl rfl rfl 5#u64 (Or.inr (Or.inr rfl)) (exCc4Cert mode)]
            simp only [bind_tc_ok]
            have hw3 := exSelect_step_wcc3 (exCtxL8 mode) mode hEra rfl rfl rfl rfl 5#u64 (exCc4Cert mode)
              (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
            simp at hw3
            rw [hw3]
            simp only [bind_tc_ok]
            have hw4 := exSelect_step_wcc4 (exCtxL8 mode) mode hEra rfl rfl rfl rfl 5#u64 (exCc4Cert mode)
              (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp at hw4
            rw [hw4]
            simp only [bind_tc_ok]
            exact exSelect_step_wcc5 (exCtxL8 mode) mode hEra rfl rfl rfl rfl (exCc4Cert mode) (Or.inr ⟨rfl, rfl⟩)
        · have : (if isL8 then exPreStartL8 mode p 5 else exPrePairAt mode 5) = exCc4 mode := by
            cases isL8
            · simp [exPreStartL8, exPrePairAt, exPairAt]
            · simp [exPreStartL8, exPairAt]
              intro hp0; exact absurd (congrArg Fin.val hp0) (fun h => hL ⟨rfl, h⟩)
          simp only [select_node_wire_list, exRecvPostWire, this, exPairAt,
            u64OfNat_5, res_bind_ok, bind_tc_ok]
          rw [exSelect_step_wcc1_stale ctx mode hEra hn hG hsG h0 5#u64 (Or.inr (Or.inr rfl)) (exCc4 mode)]
          simp only [bind_tc_ok]
          have hw3 := exSelect_step_wcc3 ctx mode hEra hn hG hsG h0 5#u64 (exCc4 mode)
            (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
          simp at hw3
          rw [hw3]
          simp only [bind_tc_ok]
          have hw4 := exSelect_step_wcc4 ctx mode hEra hn hG hsG h0 5#u64 (exCc4 mode)
            (Or.inr ⟨rfl, Or.inl rfl⟩)
          simp at hw4
          rw [hw4]
          simp only [bind_tc_ok]
          exact exSelect_step_wcc5 ctx mode hEra hn hG hsG h0 (exCc4 mode) (Or.inl rfl)
    hN6StoredPre := fun p s hs1 hsH hown => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · simp [exPreStartL8, exPrePairAt]
      · simp [exPreStartL8, exPrePairAt]
      · simp [exPreStartL8, exPrePairAt]
      · simp [exPreStartL8, exPrePairAt]
      · have hp1 : p.val = 1 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown
          cases hown; rfl
        cases isL8 <;> simp [exPreStartL8, exPrePairAt, hp1]
    hRunsSpec := fun p s ρ hs1 hsH hown hmem => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · have hp1 : p.val = 1 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; cases hown; rfl
        simp [exRuns, hp1] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨exGenCert, .SNil, exB1 mode, rfl, rfl, ?_, ?_⟩
          · simpa [u64OfNat, MoltPetit.Model.producerForSlot, exB1] using
              exPropose_slot1 ctx mode hEra hn h0 hG hsG exCh1
          · simpa using exAttach_slot1 ctx mode hEra hn h0 hG hsG
        · refine ⟨exGenCert, .SNil, exB1Alt mode, rfl, rfl, ?_, ?_⟩
          · simpa [u64OfNat, MoltPetit.Model.producerForSlot, exB1Alt] using
              exPropose_slot1 ctx mode hEra hn h0 hG hsG exCh1Alt
          · simpa using exAttach_slot1 ctx mode hEra hn h0 hG hsG
      · have hp2 : p.val = 2 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; cases hown; rfl
        simp [exRuns, hp2] at hmem
      · have hp3 : p.val = 3 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; cases hown; rfl
        simp [exRuns, hp3] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨⟨exGenCert, exSfx1 mode, exB3 mode, rfl, rfl, ?_⟩, rfl⟩
          simpa [u64OfNat, MoltPetit.Model.producerForSlot, exPrePairAt, exPairAt] using
            exPropose_slot3 ctx mode hEra hn h0 hG hsG
        · refine ⟨exGenCert, exSfx1 mode, exB3 mode, rfl, rfl, ?_, ?_⟩
          · simpa [u64OfNat, MoltPetit.Model.producerForSlot, exPrePairAt, exPairAt] using
              exPropose_slot3 ctx mode hEra hn h0 hG hsG
          · simpa using exAttach_slot3 ctx mode hEra hn h0 hG hsG
      · have hp0 : p.val = 0 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; cases hown; rfl
        simp [exRuns, hp0] at hmem
        subst hmem
        refine ⟨exGenCert, exSfx3 mode, exB4 mode, rfl, rfl, ?_, ?_⟩
        · simpa [u64OfNat, MoltPetit.Model.producerForSlot, exPrePairAt, exPairAt] using
            exPropose_slot4 ctx mode hEra hn h0 hG hsG
        · simpa using exAttach_slot4 ctx mode hEra hn h0 hG hsG
      · have hp1 : p.val = 1 := by
          simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; cases hown; rfl
        simp [exRuns, hp1] at hmem
        subst hmem
        refine ⟨exGenCert, exSfx4 mode, exB5 mode, rfl, rfl, ?_, ?_⟩
        · simpa [u64OfNat, MoltPetit.Model.producerForSlot, exPrePairAt, exPairAt] using
            exPropose_slot5 ctx mode hEra hn h0 hG hsG
        · simpa using exAttach_slot5 ctx mode hEra hn h0 hG hsG
    hRunSealMatch := fun p => by
      fin_cases p
      · refine ⟨fun sc hsc => ?_, fun s idx ρ hs1 hsH hown hget hst => ?_⟩
        · simp [exSealTrace] at hsc; subst hsc
          exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
            _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hs4 : s = 4 := by
            have h4 : (4#u64).val = 4 := rfl
            simp [MoltPetit.Model.producerForSlot, exOwnerOf, h4] at hown; omega
          subst hs4
          have hidx0 : idx = 0 := by
            simp [exRuns] at hget
            cases idx with | zero => rfl | succ k => simp at hget
          subst hidx0
          refine ⟨0, ⟨_, rfl, rfl, rfl⟩, ?_⟩
          rintro k ⟨sc, hsc, hslot, hidx⟩
          cases k with | zero => rfl | succ k => simp [exSealTrace] at hsc
      · refine ⟨fun sc hsc => ?_, fun s idx ρ hs1 hsH hown hget hst => ?_⟩
        · simp [exSealTrace] at hsc
          rcases hsc with rfl | rfl | rfl
          · exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
              _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
          · exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
              _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
          · exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
              _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hs15 : s = 1 ∨ s = 5 := by
            have h4 : (4#u64).val = 4 := rfl
            simp [MoltPetit.Model.producerForSlot, exOwnerOf, h4] at hown; omega
          rcases hs15 with rfl | rfl
          · rcases idx with _ | _ | k
            · refine ⟨0, ⟨_, rfl, rfl, rfl⟩, ?_⟩
              rintro k ⟨sc, hsc, hs, hi⟩
              rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hsc
              · rfl
              · subst hsc; simp at hi
              · subst hsc; simp at hs
            · refine ⟨1, ⟨_, rfl, rfl, rfl⟩, ?_⟩
              rintro k ⟨sc, hsc, hs, hi⟩
              rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hsc
              · subst hsc; simp at hi
              · rfl
              · subst hsc; simp at hs
            · simp [exRuns] at hget
          · rcases idx with _ | k
            · refine ⟨2, ⟨_, rfl, rfl, rfl⟩, ?_⟩
              rintro k ⟨sc, hsc, hs, hi⟩
              rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hsc
              · subst hsc; simp at hs
              · subst hsc; simp at hs
              · rfl
            · simp [exRuns] at hget
      · refine ⟨fun sc hsc => by simp [exSealTrace] at hsc, fun s idx ρ hs1 hsH hown hget hst => ?_⟩
        have hs2 : s = 2 := by
          have h4 : (4#u64).val = 4 := rfl
          simp [MoltPetit.Model.producerForSlot, exOwnerOf, h4] at hown
          rcases hown with ⟨_, hfin⟩
          have hval := congrArg Fin.val hfin
          dsimp at hval; omega
        subst hs2; simp [exRuns] at hget
      · refine ⟨fun sc hsc => ?_, fun s idx ρ hs1 hsH hown hget hst => ?_⟩
        · simp [exSealTrace] at hsc
          rcases hsc with rfl | rfl
          · exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
              _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
          · exact ⟨by simp, by simp, by simp [MoltPetit.Model.producerForSlot, exOwnerOf],
              _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hs3 : s = 3 := by
            have h4 : (4#u64).val = 4 := rfl
            simp [MoltPetit.Model.producerForSlot, exOwnerOf, h4] at hown
            rcases hown with ⟨_, hfin⟩
            have hval := congrArg Fin.val hfin
            dsimp at hval; omega
          subst hs3
          rcases idx with _ | _ | k
          · refine ⟨0, ⟨_, rfl, rfl, rfl⟩, ?_⟩
            rintro k ⟨sc, hsc, hs, hi⟩
            rcases k with _ | _ | k <;> simp [exSealTrace] at hsc
            · rfl
            · subst hsc; simp at hi
          · refine ⟨1, ⟨_, rfl, rfl, rfl⟩, ?_⟩
            rintro k ⟨sc, hsc, hs, hi⟩
            rcases k with _ | _ | k <;> simp [exSealTrace] at hsc
            · subst hsc; simp at hi
            · rfl
          · simp [exRuns] at hget
    hX0 := fun p k sc hget hk => by
      fin_cases p <;> rcases hk with rfl | hnew
      · simp [exSealTrace] at hget; subst hget; rfl
      · cases k with
        | zero => simp [exSealTrace] at hget; subst hget; simp at hnew
        | succ k => simp [exSealTrace] at hget
      · simp [exSealTrace] at hget; subst hget; rfl
      · rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hget <;> subst hget <;> simp at hnew
      · simp [exSealTrace] at hget
      · simp [exSealTrace] at hget
      · simp [exSealTrace] at hget; subst hget; rfl
      · rcases k with _ | _ | k <;> simp [exSealTrace] at hget <;> subst hget <;> simp at hnew
    hX1 := fun p sc hsc => by
      fin_cases p <;> simp [exSealTrace] at hsc
      · subst hsc
        simp [seal_block, seal_lookup, seal_with, clone_signed_block, clone_block,
          producer_for_slot, u64_rem_4_4, u64OfNat_0, MoltPetit.Model.producerForSlot,
          handleCryptoD_sign, handleCryptoD_key_for, handleCryptoD_verify,
          exSb4, exB4, mkExBlock, exKey, exSig4, exSign, bind_tc_ok]
      · rcases hsc with rfl | rfl | rfl
        · simp [seal_block, seal_lookup, seal_with, clone_signed_block, clone_block,
            producer_for_slot, u64_rem_1_4, u64OfNat_1, MoltPetit.Model.producerForSlot,
            handleCryptoD_sign, handleCryptoD_key_for, handleCryptoD_verify,
            exSb1, exB1, mkExBlock, exKey, exSig1, exSign, bind_tc_ok]
        · simp [seal_block, seal_lookup, clone_signed_block, clone_block,
            exSb1, exB1, exB1Alt, mkExBlock, bind_tc_ok]
        · simp [seal_block, seal_lookup, seal_with, clone_signed_block, clone_block,
            producer_for_slot, u64_rem_5_4, u64OfNat_1, MoltPetit.Model.producerForSlot,
            handleCryptoD_sign, handleCryptoD_key_for, handleCryptoD_verify,
            exSb5, exSb1, exB5, exB1, mkExBlock, exKey, exSig5, exSign, bind_tc_ok]
          u64_res_done
      · rcases hsc with rfl | rfl
        · simp [seal_block, seal_lookup, seal_with, clone_signed_block, clone_block,
            producer_for_slot, u64_rem_3_4, u64OfNat_3, MoltPetit.Model.producerForSlot,
            handleCryptoD_sign, handleCryptoD_key_for, handleCryptoD_verify,
            exSb3, exB3, mkExBlock, exKey, exSig3, exSign, bind_tc_ok]
        · simp [seal_block, seal_lookup, clone_signed_block, clone_block,
            exSb3, exB3, mkExBlock, bind_tc_ok]
    hX2 := fun p k sc_prev sc hp hs hnew => by
      fin_cases p
      · cases k <;> simp [exSealTrace] at hp hs
      · rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hp hs
        · subst hp; subst hs; rfl
        · subst hp; subst hs; rfl
      · simp [exSealTrace] at hp
      · rcases k with _ | _ | k <;> simp [exSealTrace] at hp hs
        · subst hp; subst hs; rfl
    hX3 := fun p s ρ cc_ret hs1 hsH hown hmem hret => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · have hp1 : p.val = 1 := by simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; omega
        have hp1' : p = 1 := Fin.ext hp1; subst hp1'
        simp [exRuns] at hmem
        rcases hmem with rfl | rfl <;> exact ⟨exSb1 mode, rfl, by simp [boxEntryOfTrace, exSealTrace]⟩
      · have hp2 : p.val = 2 := by simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; omega
        have hp2' : p = 2 := Fin.ext hp2; subst hp2'
        simp [exRuns] at hmem
      · have hp3 : p.val = 3 := by simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; omega
        have hp3' : p = 3 := Fin.ext hp3; subst hp3'
        simp [exRuns] at hmem
        rcases hmem with rfl | rfl
        · simp at hret
        · exact ⟨exSb3 mode, rfl, by simp [boxEntryOfTrace, exSealTrace]⟩
      · have hp0 : p.val = 0 := by simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; omega
        have hp0' : p = 0 := Fin.ext hp0; subst hp0'
        simp [exRuns] at hmem; subst hmem
        exact ⟨exSb4 mode, rfl, by simp [boxEntryOfTrace, exSealTrace]⟩
      · have hp1 : p.val = 1 := by simp [MoltPetit.Model.producerForSlot, exOwnerOf] at hown; omega
        have hp1' : p = 1 := Fin.ext hp1; subst hp1'
        simp [exRuns] at hmem; subst hmem
        exact ⟨exSb5 mode, rfl, by simp [boxEntryOfTrace, exSealTrace, exB1, exB5, mkExBlock]⟩
    hX4 := fun p sc hsc _ => by
      fin_cases p <;> simp [exSealTrace] at hsc
      · subst hsc; refine ⟨by simp, by simp, by simp⟩
      · rcases hsc with rfl | rfl | rfl <;> refine ⟨by simp, by simp, by simp⟩
      · rcases hsc with rfl | rfl <;> refine ⟨by simp, by simp, by simp⟩
    hX5 := fun p k sc hget hnew => by
      fin_cases p <;> simp [exSealTrace] at hget
      · cases k with
        | zero => simp [exSealTrace] at hget; subst hget; simp at hnew
        | succ k => simp [exSealTrace] at hget
      · rcases k with _ | _ | _ | k <;> simp [exSealTrace] at hget <;> subst hget <;> simp at hnew
      · rcases k with _ | _ | k <;> simp [exSealTrace] at hget <;> subst hget <;> simp at hnew }

private def exFullChainL7b (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    FullChainNodeRun handleCryptoD (exCtxL7b mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  { exBase (exCtxL7b mode) mode false hEra (Or.inl ⟨rfl, rfl⟩) with
    hOnlyGenCert := fun cert hVer => exCertVerify_onlyGen mode cert hVer }

private def exCertRunL8 (mode : SelectMode)
    (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    CertifiedNodeRun handleCryptoD (exCtxL8 mode) 4#u64 3#u64 1#u64 mode (fun w => w) 5 :=
  { exBase (exCtxL8 mode) mode true hEra (Or.inr ⟨rfl, rfl⟩) with
    hN0RecvPre := fun p s cert wsfx hs1 hsH hmem hVer => by
      simp [exBase, wireCertListToList] at hmem
    hN0RecvPost := fun p s cert wsfx hs1 hsH hmem hVer => by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      have hcert : cert = exGenCert := by
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;>
          simp [exBase, exRecvPostWire, wireCertListToList, exWcc1, exWcc3, exWcc4, exWcc5] at hmem <;>
          rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      subst hcert
      exact ⟨[], exAttestsMode_genCert (exCtxL8 mode) 3#u64 mode rfl rfl rfl rfl,
        fun _ B hB => by simp at hB; subst hB; exact Or.inl rfl⟩ }

private lemma exDeliveredInTime_of_base
    {ctx : HandleCrypto} {mode : SelectMode} {isL8 : Bool}
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hctx : (isL8 = false ∧ ctx = exCtxL7b mode) ∨ (isL8 = true ∧ ctx = exCtxL8 mode))
    (r : CertifiedNodeRun handleCryptoD ctx 4#u64 3#u64 1#u64 mode (fun w => w) 5)
    (hbase : r.toCertifiedNodeRunBase = exBase ctx mode isL8 hEra hctx)
    {p : r.Owner} {s : Nat}
    (hown : r.ownerOf (MoltPetit.Model.producerForSlot 4 s) = some p)
    (hs : s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5) :
    r.deliveredInTime p s := by
  have hn : ctx.n = 4#u64 := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hG : ctx.G = exG := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hsG : ctx.sG = exSG := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have h0 : ctx.certStore[0]? = some [] := by rcases hctx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  cases r with | mk rb hpre hpost =>
  dsimp at hbase; subst hbase
  rcases hs with rfl | rfl | rfl | rfl
  · have hp : p = ⟨1, by decide⟩ := by
      simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp
    refine ⟨_, exCc1 mode, [toModelBlock exG, toModelBlock (exB1 mode)],
      (by simp [exBase, exRuns]; exact Or.inl rfl), rfl, ?_, ?_, ?_⟩
    · exact ⟨exGenCert, exSfx1 mode, [], .Cons (exB1 mode) Chain.Nil, rfl,
        (by simp [strip_sigs, exSfx1, bind_tc_ok]),
        exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0, by simp [exBase, fullChain, toModelChain]⟩
    · intro B hB hlt
      simp at hB; rcases hB with rfl | rfl
      · exact Or.inl rfl
      · exact absurd hlt (by simp [toModelBlock, exB1, mkExBlock])
    · intro v s' hs' _ htime
      simp [exBase] at htime
      have hs'_cases : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 := by omega
      refine ⟨exWcc1 mode, exGenCert, exWsfx1 mode, exSfx1 mode, [], .Cons (exB1 mode) Chain.Nil,
        ?_, rfl, by simp [exWsfx1], exInRecvList_wcc1 ctx 3#u64 mode hEra hn hG hsG h0,
        exBuild_wcc1 ctx mode hn hG hsG h0, (by simp [strip_sigs, exSfx1, bind_tc_ok]),
        exWellFormedWith_cc1 ctx 3#u64 mode hEra hn hG hsG h0,
        fun B hB => by simp at hB; subst hB; exact Or.inl rfl,
        by simp [exBase, fullChain, toModelChain]⟩
      rcases hs'_cases with rfl | rfl | rfl | rfl | rfl <;>
        simp [exBase, exRecvPostWire, wireCertListToList]
  · have hp : p = ⟨3, by decide⟩ := by
      simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp
    refine ⟨_, exCc3 mode, [toModelBlock exG, toModelBlock (exB1 mode), toModelBlock (exB3 mode)],
      (by simp [exBase, exRuns]; exact Or.inr rfl), rfl, ?_, ?_, ?_⟩
    · exact ⟨exGenCert, exSfx3 mode, [], .Cons (exB1 mode) (.Cons (exB3 mode) Chain.Nil), rfl,
        (by simp [strip_sigs, exSfx3, bind_tc_ok]),
        exWellFormedWith_cc3 ctx 3#u64 mode hEra hn hG hsG h0, by simp [exBase, fullChain, toModelChain]⟩
    · intro B hB hlt
      simp at hB; rcases hB with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨1, by decide, by simp [exBase, exLog]⟩
      · exact absurd hlt (by simp [toModelBlock, exB3, mkExBlock])
    · intro v s' hs' _ htime
      simp [exBase] at htime
      have hs'_cases : s' = 3 ∨ s' = 4 ∨ s' = 5 := by omega
      refine ⟨exWcc3 mode, exGenCert, exWsfx3 mode, exSfx3 mode, [],
        .Cons (exB1 mode) (.Cons (exB3 mode) Chain.Nil),
        ?_, rfl, by simp [exWsfx3], exInRecvList_wcc3 ctx 3#u64 mode hEra hn hG hsG h0,
        exBuild_wcc3 ctx mode hn hG hsG h0, (by simp [strip_sigs, exSfx3, bind_tc_ok]),
        exWellFormedWith_cc3 ctx 3#u64 mode hEra hn hG hsG h0,
        fun B hB => by simp at hB; subst hB; exact Or.inl rfl,
        by simp [exBase, fullChain, toModelChain]⟩
      rcases hs'_cases with rfl | rfl | rfl <;>
        simp [exBase, exRecvPostWire, wireCertListToList]
  · have hp : p = ⟨0, by decide⟩ := by
      simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp
    refine ⟨_, exCc4 mode,
      [toModelBlock exG, toModelBlock (exB1 mode), toModelBlock (exB3 mode), toModelBlock (exB4 mode)],
      (by simp [exBase, exRuns]; rfl), rfl, ?_, ?_, ?_⟩
    · exact ⟨exGenCert, exSfx4 mode, [],
        .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)), rfl,
        (by simp [strip_sigs, exSfx4, bind_tc_ok]),
        exWellFormedWith_cc4 ctx 3#u64 mode hEra hn hG hsG h0, by simp [exBase, fullChain, toModelChain]⟩
    · intro B hB hlt
      simp at hB; rcases hB with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨1, by decide, by simp [exBase, exLog]⟩
      · exact Or.inr ⟨3, by decide, by simp [exBase, exLog]⟩
      · exact absurd hlt (by simp [toModelBlock, exB4, mkExBlock])
    · intro v s' hs' _ htime
      simp [exBase] at htime
      have hs'_cases : s' = 4 ∨ s' = 5 := by omega
      refine ⟨exWcc4 mode, exGenCert, exWsfx4 mode, exSfx4 mode, [],
        .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) Chain.Nil)),
        ?_, rfl, by simp [exWsfx4], exInRecvList_wcc4 ctx 3#u64 mode hEra hn hG hsG h0,
        exBuild_wcc4 ctx mode hn hG hsG h0, (by simp [strip_sigs, exSfx4, bind_tc_ok]),
        exWellFormedWith_cc4 ctx 3#u64 mode hEra hn hG hsG h0,
        fun B hB => by simp at hB; subst hB; exact Or.inl rfl,
        by simp [exBase, fullChain, toModelChain]⟩
      rcases hs'_cases with rfl | rfl <;>
        simp [exBase, exRecvPostWire, wireCertListToList]
  · have hp : p = ⟨1, by decide⟩ := by
      simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
      rcases hown with ⟨_, rfl⟩; rfl
    subst hp
    refine ⟨_, exCc5 mode,
      [toModelBlock exG, toModelBlock (exB1 mode), toModelBlock (exB3 mode),
       toModelBlock (exB4 mode), toModelBlock (exB5 mode)],
      (by simp [exBase, exRuns]; rfl), rfl, ?_, ?_, ?_⟩
    · exact ⟨exGenCert, exSfx5 mode, [],
        .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil))), rfl,
        (by simp [strip_sigs, exSfx5, bind_tc_ok]),
        exWellFormedWith_cc5 ctx 3#u64 mode hEra hn hG hsG h0, by simp [exBase, fullChain, toModelChain]⟩
    · intro B hB hlt
      simp at hB; rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨1, by decide, by simp [exBase, exLog]⟩
      · exact Or.inr ⟨3, by decide, by simp [exBase, exLog]⟩
      · exact Or.inr ⟨4, by decide, by simp [exBase, exLog]⟩
      · exact absurd hlt (by simp [toModelBlock, exB5, mkExBlock])
    · intro v s' hs' _ htime
      simp [exBase] at htime
      have hs'_5 : s' = 5 := by omega
      subst hs'_5
      refine ⟨exWcc5 mode, exGenCert, exWsfx5 mode, exSfx5 mode, [],
        .Cons (exB1 mode) (.Cons (exB3 mode) (.Cons (exB4 mode) (.Cons (exB5 mode) Chain.Nil))),
        by simp [exBase, exRecvPostWire, wireCertListToList],
        rfl, by simp [exWsfx5], exInRecvList_wcc5 ctx 3#u64 mode hEra hn hG hsG h0,
        exBuild_wcc5 ctx mode hn hG hsG h0, (by simp [strip_sigs, exSfx5, bind_tc_ok]),
        exWellFormedWith_cc5 ctx 3#u64 mode hEra hn hG hsG h0,
        fun B hB => by simp at hB; subst hB; exact Or.inl rfl,
        by simp [exBase, fullChain, toModelChain]⟩

private lemma exBadUpTo_subset_two
    {ctx : HandleCrypto} {mode : SelectMode} {isL8 : Bool}
    (hEra : ∀ era, mode = .Sched era → era = 2#u64)
    (hctx : (isL8 = false ∧ ctx = exCtxL7b mode) ∨ (isL8 = true ∧ ctx = exCtxL8 mode))
    (r : CertifiedNodeRun handleCryptoD ctx 4#u64 3#u64 1#u64 mode (fun w => w) 5)
    (hbase : r.toCertifiedNodeRunBase = exBase ctx mode isL8 hEra hctx)
    (hDeliv : ∀ {p : r.Owner} {s : Nat},
      1 ≤ s → s ≤ 5 → r.ownerOf (MoltPetit.Model.producerForSlot 4 s) = some p →
      (s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5) → r.deliveredInTime p s) :
    ∀ s, MoltPetit.Model.badUpTo (r.badSlots (fun _ => False) (fun _ => False)) 5 s → s = 2 := by
  intro s ⟨hs5, hbad⟩
  rcases hbad with hF | hF | hoff | hout
  · exact absurd hF id
  · exact absurd hF id
  · simp only [CertifiedNodeRun.offlineSlot] at hoff
    split_ifs at hoff with hs15
    · have hp_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      cases r with | mk rb _ _ =>
      dsimp at hbase; subst hbase
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl
      · simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf, CertifiedNodeRun.isOffline,
          CertifiedNodeRun.boxEntry, boxEntryOfTrace, exSealTrace] at hoff
      · rfl
      · simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf, CertifiedNodeRun.isOffline,
          CertifiedNodeRun.boxEntry, boxEntryOfTrace, exSealTrace] at hoff
      · simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf, CertifiedNodeRun.isOffline,
          CertifiedNodeRun.boxEntry, boxEntryOfTrace, exSealTrace] at hoff
      · simp [exBase, MoltPetit.Model.producerForSlot, exOwnerOf, CertifiedNodeRun.isOffline,
          CertifiedNodeRun.boxEntry, boxEntryOfTrace, exSealTrace, exB1, exB5, mkExBlock] at hoff
    · omega
  · simp only [CertifiedNodeRun.outOfTSlot] at hout
    split_ifs at hout with hs15
    · have hp_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl
      · cases hown : r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val 1) with
        | none => rw [hown] at hout; cases hout
        | some p =>
          rw [hown] at hout
          exact absurd (hDeliv (by decide) (by decide) (by simpa using hown) (Or.inl rfl)) hout.2
      · rfl
      · cases hown : r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val 3) with
        | none => rw [hown] at hout; cases hout
        | some p =>
          rw [hown] at hout
          exact absurd (hDeliv (by decide) (by decide) (by simpa using hown) (Or.inr (Or.inl rfl))) hout.2
      · cases hown : r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val 4) with
        | none => rw [hown] at hout; cases hout
        | some p =>
          rw [hown] at hout
          exact absurd (hDeliv (by decide) (by decide) (by simpa using hown) (Or.inr (Or.inr (Or.inl rfl)))) hout.2
      · cases hown : r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val 5) with
        | none => rw [hown] at hout; cases hout
        | some p =>
          rw [hown] at hout
          exact absurd (hDeliv (by decide) (by decide) (by simpa using hown) (Or.inr (Or.inr (Or.inr rfl)))) hout.2

private lemma exBudget_of_bad_eq_two {bad : MoltPetit.Model.ByzantineSlots}
    (hbad : ∀ s, bad s → s = 2) :
    MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget 4) 4 bad := by
  intro u
  have hsub : MoltPetit.Model.badSlotsIn bad u 4 ⊆ {2} := by
    intro s hs
    simp only [MoltPetit.Model.badSlotsIn, Finset.mem_filter, Finset.mem_Ico] at hs
    simp [hbad s hs.2]
  have hcard : (MoltPetit.Model.badSlotsIn bad u 4).card ≤ ({2} : Finset Nat).card :=
    Finset.card_le_card hsub
  have hl : MoltPetit.Model.livenessBudget 4 = 1 := by decide
  rw [hl]
  simpa using hcard

end ConcreteExample

/-- Concrete full-chain run (`n = 4`, `delta = 1`, `H = 5`, `era = 2` in `Sched` mode,
    where only `genCert` verifies) meeting all liveness and finality premises of
    `full_chains_liveness`, `full_chains_finality`, and `full_chains_finality_cross` without
    certificate-soundness or mode-3 theft-budget assumptions, with a sealed slot (slot `1`),
    an offline slot (slot `2`), and no exposure, theft, or rental. -/
theorem L7b_joint_example (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (fr : FullChainNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (rented advBad : MoltPetit.Model.ByzantineSlots),
      ctx.n = 4#u64 ∧ ctx.q = q ∧ ctx.mode = mode ∧
      fr.toCertifiedNodeRun.N4RosterInput ∧
      4 ≤ (4#u64).val ∧
      (1#u64).val + 1 ≤ MoltPetit.Model.c_max (4#u64).val ∧
      (∀ s, 1 ≤ s → s ≤ 5 → ¬ fr.toCertifiedNodeRun.badSlots rented advBad s →
        ∃ p : fr.Owner, fr.ownerOf (MoltPetit.Model.producerForSlot 4 s) = some p ∧ fr.inNet p s ∧
          (let g := MoltPetit.Model.lastHonest (fr.toCertifiedNodeRun.badSlots rented advBad) (s - 1)
           1 ≤ g → fr.inNet p g)) ∧
      (∀ (p : fr.Owner) (s : Nat), 1 ≤ s → s ≤ 5 →
        (s + 1) * fr.K ≤ fr.post p s + fr.σ_t + 1) ∧
      (∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ 6 → B.slot ≤ 5 →
        ModeAdm handleCryptoD ctx 4#u64 mode fr.G B →
        (toModelMode 4 (fun w => w) mode).blockFilter B →
        B ≠ toModelBlock fr.G → fr.exposed B.slot r_sig →
        (rented r_sig ∧ r_sig % 4 = B.slot % 4) ∨ advBad B.slot) ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget 4) 4
        (MoltPetit.Model.badUpTo (fr.toCertifiedNodeRun.badSlots rented advBad) 5) ∧
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded 4 7 2 (MoltPetit.Model.exposureUpTo fr.exposed 5) ∧
      4 + MoltPetit.Model.maxByzantine 4 + (fr.σ_t + fr.K - 1) / fr.K + 1 ≤
        MoltPetit.Model.quorum 4 + 7 ∧
      (∃ p₁, fr.ownerOf (MoltPetit.Model.producerForSlot 4 1) = some p₁ ∧
        fr.toCertifiedNodeRun.isSealed p₁ 1) ∧
      (∃ p₂, fr.ownerOf (MoltPetit.Model.producerForSlot 4 2) = some p₂ ∧
        fr.toCertifiedNodeRun.isOffline p₂ 2) := by
  let ctx := exCtxL7b mode
  let fr := exFullChainL7b mode hEra
  refine ⟨ctx, 3#u64, fr, (fun _ => False), (fun _ => False),
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ p s ρ hs1 hsH hown hmem
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase,
          MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨2, by decide⟩ := by
        simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase,
          MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem
    · have hp : p = ⟨3, by decide⟩ := by
        simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase,
          MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨0, by decide⟩ := by
        simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase,
          MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem
      subst hmem; rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase,
          MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem
      subst hmem; rfl
  · decide
  · decide
  · intro s _ _ _
    have h4 : (4#u64).val = 4 := rfl
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    exact ⟨⟨s % 4, hlt⟩,
      by simp [fr, exFullChainL7b, exBase, MoltPetit.Model.producerForSlot, exOwnerOf, h4, hlt],
      trivial, fun _ => trivial⟩
  · intro _ s _ _; simp [fr, exFullChainL7b, exBase]; omega
  · intro _ _ _ _ _ _ _ hexp; exact absurd hexp id
  · refine exBudget_of_bad_eq_two (exBadUpTo_subset_two hEra (Or.inl ⟨rfl, rfl⟩) fr.toCertifiedNodeRun rfl ?_)
    intro p s hs1 hsH hown hs
    exact exDeliveredInTime_of_base hEra (Or.inl ⟨rfl, rfl⟩) fr.toCertifiedNodeRun rfl hown hs
  · decide
  · intro v; simp [MoltPetit.Model.exposureUpTo, fr, exFullChainL7b, exBase]
  · simp [fr, exFullChainL7b, exBase]; decide
  · refine ⟨⟨1, by decide⟩, rfl, ?_⟩
    simp [CertifiedNodeRun.isSealed, CertifiedNodeRun.boxEntry, boxEntryOfTrace,
      fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exSealTrace]
  · refine ⟨⟨2, by decide⟩, rfl, ?_, ?_⟩
    · simp [CertifiedNodeRun.boxEntry, boxEntryOfTrace,
        fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exSealTrace]
    · intro ρ hmem
      simp [fr, exFullChainL7b, FullChainNodeRun.toCertifiedNodeRun, exBase, exRuns] at hmem

/-- Concrete certified-chain run across all four selection modes (`n = 4`, `delta = 1`,
    `H = 5`, `rosterGen w = w`, and `era = 2` in `Sched` mode) using `HandleCrypto`, meeting
    all run-level premises of `certified_liveness_of_N7`, `certified_finality_of_N7`,
    `certified_finality_cross_of_N7`, `CertifiedNodeRun.node_chain_exists_unique`, and
    `CertifiedNodeRun.propose_returns` together (with no exposure, theft, or rental).
    The statement also exhibits:
    1. two competing runs in slot `1` with different contents hashes returning the same pair;
    2. one offline slot at slot `2` (`isOffline` and `offlineSlot`);
    3. a run that stops after sealing in slot `3` (`afterSeal`, `returned = none`) alongside
       a second run that finishes (`afterAttach`, `returned = some cc₃`);
    4. a local certificate update before slot `5` (`postPair p₄ 4 ≠ preStartPair p₄ 5` with
       a non-genesis certificate `cert₁ ≠ r.genCert`). -/
theorem L8_joint_example (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (rented advBad : MoltPetit.Model.ByzantineSlots)
      (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ_N7 p_N7 φ_N7 : Nat),
      ctx.n = 4#u64 ∧ ctx.q = q ∧ ctx.mode = mode ∧
      -- All liveness premises
      r.Mode3PrefixDuty ∧
      (mode = .Lock →
        Mode3N7 handleCryptoD ctx 4#u64 1#u64 r.G (fun w => w) r.exposed r.log r.K r.σ_t 5
          rentedAt Stolen σ ℓ_N7 p_N7 φ_N7) ∧
      r.N4RosterInput ∧
      4 ≤ (4#u64).val ∧
      (1#u64).val + 1 ≤ MoltPetit.Model.c_max (4#u64).val ∧
      (∀ s, 1 ≤ s → s ≤ 5 → ¬ r.badSlots rented advBad s →
        ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot 4 s) = some p ∧ r.inNet p s ∧
          (let g := MoltPetit.Model.lastHonest (r.badSlots rented advBad) (s - 1)
           1 ≤ g → r.inNet p g)) ∧
      (∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ 5 →
        (s + 1) * r.K ≤ r.post p s + r.σ_t + 1) ∧
      (∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ 6 → B.slot ≤ 5 →
        ModeAdm handleCryptoD ctx 4#u64 mode r.G B →
        (toModelMode 4 (fun w => w) mode).blockFilter B →
        B ≠ toModelBlock r.G → r.exposed B.slot r_sig →
        (rented r_sig ∧ r_sig % 4 = B.slot % 4) ∨ advBad B.slot) ∧
      MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget 4) 4
        (MoltPetit.Model.badUpTo (r.badSlots rented advBad) 5) ∧
      -- `N2` (for `propose_returns`; not a premise of liveness)
      r.N2HashOk ∧
      -- All finality premises
      (1#u64).val + 1 ≤ 2 ∧
      MoltPetit.Model.ExposureBounded 4 7 2 (MoltPetit.Model.exposureUpTo r.exposed 5) ∧
      4 + MoltPetit.Model.maxByzantine 4 + (r.σ_t + r.K - 1) / r.K + 1 ≤
        MoltPetit.Model.quorum 4 + 7 ∧
      -- Concrete scenario features
      (∃ p₁, r.ownerOf (MoltPetit.Model.producerForSlot 4 1) = some p₁ ∧
        (r.runs p₁ 1).length = 2 ∧
        ∃ ρ₁ ρ₂ cc₁, r.runs p₁ 1 = [ρ₁, ρ₂] ∧
          ρ₁.contentsHash ≠ ρ₂.contentsHash ∧
          ρ₁.returned = some cc₁ ∧ ρ₂.returned = some cc₁) ∧
      (∃ p₂, r.ownerOf (MoltPetit.Model.producerForSlot 4 2) = some p₂ ∧
        r.isOffline p₂ 2 ∧ r.offlineSlot 2) ∧
      (∃ p₃, r.ownerOf (MoltPetit.Model.producerForSlot 4 3) = some p₃ ∧
        ∃ ρ₁ ρ₂ sb cc₃, r.runs p₃ 3 = [ρ₁, ρ₂] ∧
          ρ₁.stage = .afterSeal ∧ ρ₁.sealedEntry = some sb ∧ ρ₁.returned = none ∧
          ρ₂.stage = .afterAttach ∧ ρ₂.returned = some cc₃) ∧
      (∃ p₄ cert₁ sfx₁,
        r.postPair p₄ 4 ≠ r.preStartPair p₄ 5 ∧
        r.preStartPair p₄ 5 = .CC cert₁ sfx₁ ∧
        cert₁ ≠ r.genCert) := by
  let ctx := exCtxL8 mode
  let r := exCertRunL8 mode hEra
  refine ⟨ctx, 3#u64, r, (fun _ => False), (fun _ => False), (fun _ _ => False), (fun _ _ => False),
    0, 7, 5, 2, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm p s isPost hs1 hsH now r_slot cands wsfx hmem cert wsfx_tail sc bs hcand_eq hbld hval_ok hAtt hAvail
    subst hm hcand_eq
    have hcert : cert = exGenCert := by
      cases isPost
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands, wireCertListToList] at hmem
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands] at hmem
        have hmem' := hmem.1
        have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRecvPostWire, wireCertListToList, exWcc1, exWcc3, exWcc4, exWcc5] at hmem'
        · exact hmem'.1
        · exact hmem'.1
        · rcases hmem' with h | h <;> exact h.1
        · rcases hmem' with h | h | h <;> exact h.1
        · rcases hmem' with h | h | h | h <;> exact h.1
    subst hcert
    have hbs : bs = [] := attsGenCert_bs_nil rfl rfl rfl hAtt
    subst hbs
    intro B hB
    simp at hB; subst hB
    simp [r, exCertRunL8, exBase, toModelBlock, exG]
  · intro hm
    refine ⟨by simp [r, exCertRunL8, exBase], by simp [r, exCertRunL8, exBase],
      ⟨fun W => by simp, fun j => by simp⟩,
      by simp [r, exCertRunL8, exBase], by simp [r, exCertRunL8, exBase], ?_, ?_⟩
    · intro r' B hr' hBslot hBneG hBmem _ _ _
      subst hm
      by_cases h1 : r' = 1
      · subst h1; simp [r, exCertRunL8, exBase, exLog] at hBmem; subst hBmem; rfl
      by_cases h3 : r' = 3
      · subst h3; simp [r, exCertRunL8, exBase, exLog] at hBmem; subst hBmem; rfl
      by_cases h4 : r' = 4
      · subst h4; simp [r, exCertRunL8, exBase, exLog] at hBmem; subst hBmem; rfl
      by_cases h5 : r' = 5
      · subst h5; simp [r, exCertRunL8, exBase, exLog] at hBmem; subst hBmem; rfl
      simp [r, exCertRunL8, exBase, exLog, h1, h3, h4, h5] at hBmem
    · intro s r' _ _ _ hexp; exact absurd hexp id
  · intro _ p s ρ hs1 hsH hown hmem
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨2, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
    · have hp : p = ⟨3, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem
      rcases hmem with rfl | rfl <;> rfl
    · have hp : p = ⟨0, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl
    · have hp : p = ⟨1, by decide⟩ := by
        simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf] at hown
        rcases hown with ⟨_, rfl⟩; rfl
      subst hp; simp [r, exCertRunL8, exBase, exRuns] at hmem; subst hmem; rfl
  · decide
  · decide
  · intro s _ _ _
    have h4 : (4#u64).val = 4 := rfl
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    exact ⟨⟨s % 4, hlt⟩,
      by simp [r, exCertRunL8, exBase, MoltPetit.Model.producerForSlot, exOwnerOf, h4, hlt],
      trivial, fun _ => trivial⟩
  · intro _ s _ _; simp [r, exCertRunL8, exBase]; omega
  · intro _ _ _ _ _ _ _ hexp; exact absurd hexp id
  · refine exBudget_of_bad_eq_two (exBadUpTo_subset_two hEra (Or.inr ⟨rfl, rfl⟩) r rfl ?_)
    intro p s hs1 hsH hown hs
    exact exDeliveredInTime_of_base hEra (Or.inr ⟨rfl, rfl⟩) r rfl hown hs
  · intro p s cert suffix stO ts tipSig tipH tipH1 k tipId ch _ _ _ _ _ _ _ _ _ _
    exact ⟨_, handleCryptoD_block_id _ _ _ _ _ _ _⟩
  · decide
  · intro v; simp [MoltPetit.Model.exposureUpTo, r, exCertRunL8, exBase]
  · simp [r, exCertRunL8, exBase]; decide
  · refine ⟨⟨1, by decide⟩, rfl, rfl, _, _, exCc1 mode, rfl, ?_, rfl, rfl⟩
    intro h
    have ha : exCh1.a.val = exCh1Alt.a.val := congrArg (fun x => x.a.val) h
    revert ha; decide
  · refine ⟨⟨2, by decide⟩, rfl, ⟨?_, ?_⟩, ?_⟩
    · simp [CertifiedNodeRun.boxEntry, boxEntryOfTrace, r, exCertRunL8, exBase, exSealTrace]
    · intro ρ hmem; simp [r, exCertRunL8, exBase, exRuns] at hmem
    · simp [CertifiedNodeRun.offlineSlot, r, exCertRunL8, exBase,
        MoltPetit.Model.producerForSlot, exOwnerOf, CertifiedNodeRun.isOffline,
        CertifiedNodeRun.boxEntry, boxEntryOfTrace, exSealTrace, exRuns]
  · refine ⟨⟨3, by decide⟩, rfl, _, _, exSb3 mode, exCc3 mode, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨⟨0, by decide⟩, exCert1, .SCons (exB4 mode) (exSig4 mode) .SNil, ?_, rfl, ?_⟩
    · intro h
      have h01 : exGenCert = exCert1 :=
        congrArg (fun cc => match cc with | .CC c _ => c | .Invalid => exGenCert) h
      have ha : exGenCert.a.val = 0 := rfl
      have ha1 : exCert1.a.val = 1 := rfl
      rw [h01] at ha; omega
    · intro h'
      have ha : exCert1.a.val = 1 := rfl
      have ha0 : r.genCert.a.val = 0 := rfl
      rw [h'] at ha; omega

/-- Concrete certified-chain run (`n = 4`, `delta = 1`, `H = 5`, `era = 2` in `Sched` mode)
    meeting all premises of `CertifiedNodeRun.node_chain_exists_unique` across all four
    modes, whose node chain after some slot `t ≤ 5` has at least one block after genesis
    (`1 < c.length`). -/
theorem node_chain_joint_example
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ctx.n = 4#u64 ∧ ctx.q = q ∧ ctx.mode = mode ∧
      r.Mode3PrefixDuty ∧
      ∃ (v : r.Owner) (t : Nat) (c : MoltPetit.Model.Chain),
        t ≤ 5 ∧ r.NodeChain v t c ∧ 1 < c.length := by
  let ctx := exCtxL8 mode
  let r := exCertRunL8 mode hEra
  refine ⟨ctx, 3#u64, r, rfl, rfl, rfl, ?_, ⟨0, by decide⟩, 1,
    [toModelBlock exG, toModelBlock (exB1 mode)], by decide, ⟨?_, ?_⟩, by simp⟩
  · intro hm p s isPost hs1 hsH now r_slot cands wsfx hmem cert wsfx_tail sc bs hcand_eq hbld hval_ok hAtt hAvail
    subst hm hcand_eq
    have hcert : cert = exGenCert := by
      cases isPost
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands, wireCertListToList] at hmem
      · simp [cands, r, exCertRunL8, exBase, filterRosterCands] at hmem
        have hmem' := hmem.1
        have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRecvPostWire, wireCertListToList, exWcc1, exWcc3, exWcc4, exWcc5] at hmem'
        · exact hmem'.1
        · exact hmem'.1
        · rcases hmem' with h | h <;> exact h.1
        · rcases hmem' with h | h | h <;> exact h.1
        · rcases hmem' with h | h | h | h <;> exact h.1
    subst hcert
    have hbs : bs = [] := attsGenCert_bs_nil rfl rfl rfl hAtt
    subst hbs
    intro B hB
    simp at hB; subst hB
    simp [r, exCertRunL8, exBase, toModelBlock, exG]
  · exact ⟨exGenCert, exSfx1 mode, [], .Cons (exB1 mode) Chain.Nil, rfl,
      (by simp [strip_sigs, exSfx1, bind_tc_ok]),
      exWellFormedWith_cc1 ctx 3#u64 mode hEra rfl rfl rfl rfl,
      by simp [fullChain, toModelChain, r, exCertRunL8, exBase]⟩
  · intro B hB
    simp at hB; rcases hB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by decide, by simp [r, exCertRunL8, exBase, exLog]⟩

private theorem exSmoke_certified_liveness_of_N7
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ t ≤ 5, ∀ v : r.Owner, ∃ c : MoltPetit.Model.Chain, r.NodeChain v t c := by
  rcases L8_joint_example mode hEra with
    ⟨ctx, q, r, rented, advBad, _, _, _, _, _, _, _, _, _,
      _, hN7, hN4, hn4, hΔ, hHonest, hPostLo, hExpDecomp, hBudget, _, _, _, _, _⟩
  refine ⟨ctx, q, r, fun t ht v => ?_⟩
  rcases (certified_liveness_of_N7 r hN7 hN4 hn4 hΔ rented advBad hHonest hPostLo
    hExpDecomp hBudget t ht).2 v with ⟨c, hNC, _⟩
  exact ⟨c, hNC⟩

private theorem exSmoke_certified_finality_of_N7
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ (v : r.Owner) {t t' : Nat}, t ≤ t' → t' ≤ 5 →
        ∀ {c_t c_t' : MoltPetit.Model.Chain}, r.NodeChain v t c_t → r.NodeChain v t' c_t' →
          ∀ {k : Nat}, k + (4#u64).val < c_t.length →
            MoltPetit.Model.blockAt? c_t k = MoltPetit.Model.blockAt? c_t' k := by
  rcases L8_joint_example mode hEra with
    ⟨ctx, q, r, _, _, _, _, _, _, _, _, _, _, _, _, hN7, _, _, _, _, _, _, _, _, hφ, hExpB, hL', _⟩
  exact ⟨ctx, q, r, fun v {_ _} ht ht' {_ _} hNC hNC' {_} hDeep =>
    certified_finality_of_N7 r hN7 hφ hExpB hL' v ht ht' hNC hNC' hDeep⟩

private theorem exSmoke_certified_finality_cross_of_N7
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ (v v' : r.Owner) (t t' : Nat), t ≤ 5 → t' ≤ 5 →
        ∀ {c c' : MoltPetit.Model.Chain}, r.NodeChain v t c → r.NodeChain v' t' c' →
          ∀ {k : Nat}, k + (4#u64).val < c.length → k + (4#u64).val < c'.length →
            MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k := by
  rcases L8_joint_example mode hEra with
    ⟨ctx, q, r, _, _, _, _, _, _, _, _, _, _, _, _, hN7, _, _, _, _, _, _, _, _, hφ, hExpB, hL', _⟩
  exact ⟨ctx, q, r, fun v v' t t' ht ht' {_ _} hNC hNC' {_} hDeep hDeep' =>
    certified_finality_cross_of_N7 r hN7 hφ hExpB hL' v v' t t' ht ht' hNC hNC' hDeep hDeep'⟩

private theorem exSmoke_propose_returns
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ {p : r.Owner} {s : Nat}, 1 ≤ s → s ≤ 5 →
        r.ownerOf (MoltPetit.Model.producerForSlot (4#u64).val s) = some p →
        ∀ (ownKi : U64) (ch : Hash), ∃ cert suffix opt,
          r.signedPre p s = .CC cert suffix ∧
          propose_block_deployed handleCryptoD 4#u64
            (u64OfNat (MoltPetit.Model.producerForSlot (4#u64).val s))
            (u64OfNat s) mode ownKi ch ctx cert suffix = ok opt := by
  rcases L8_joint_example mode hEra with
    ⟨ctx, q, r, _, _, _, _, _, _, _, _, _, _, _, hPrefix, _, _, _, _, _, _, _, _, hN2, _⟩
  exact ⟨ctx, q, r, fun {_ _} hs1 hsH hOwn ownKi ch =>
    r.propose_returns hPrefix hN2 hs1 hsH hOwn ownKi ch⟩

private theorem exSmoke_node_chain_exists_unique
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (r : CertifiedNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5)
      (v : r.Owner) (t : Nat) (c : MoltPetit.Model.Chain),
      t ≤ 5 ∧ r.NodeChain v t c ∧ 1 < c.length ∧
      (∃! c' : MoltPetit.Model.Chain, r.NodeChain v t c') := by
  rcases node_chain_joint_example mode hEra with
    ⟨ctx, q, r, _, _, _, hPrefix, v, t, c, ht, hNC, hLen⟩
  exact ⟨ctx, q, r, v, t, c, ht, hNC, hLen, r.node_chain_exists_unique hPrefix v ht⟩

private theorem exSmoke_full_chains_liveness
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (fr : FullChainNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ t ≤ 5, ∀ v : fr.Owner, ∃ c : MoltPetit.Model.Chain, fr.toCertifiedNodeRun.NodeChain v t c := by
  rcases L7b_joint_example mode hEra with
    ⟨ctx, q, fr, rented, advBad, _, _, _, hN4, hn4, hΔ, hHonest, hPostLo,
      hExpDecomp, hBudget, _, _, _, _, _⟩
  refine ⟨ctx, q, fr, fun t ht v => ?_⟩
  rcases (full_chains_liveness fr hN4 hn4 hΔ rented advBad hHonest hPostLo
    hExpDecomp hBudget t ht).2 v with ⟨c, hNC, _⟩
  exact ⟨c, hNC⟩

private theorem exSmoke_full_chains_finality
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (fr : FullChainNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ (v : fr.Owner) {t t' : Nat}, t ≤ t' → t' ≤ 5 →
        ∀ {c_t c_t' : MoltPetit.Model.Chain},
          fr.toCertifiedNodeRun.NodeChain v t c_t → fr.toCertifiedNodeRun.NodeChain v t' c_t' →
          ∀ {k : Nat}, k + (4#u64).val < c_t.length →
            MoltPetit.Model.blockAt? c_t k = MoltPetit.Model.blockAt? c_t' k := by
  rcases L7b_joint_example mode hEra with
    ⟨ctx, q, fr, _, _, _, _, _, _, _, _, _, _, _, _, hφ, hExpB, hL', _⟩
  exact ⟨ctx, q, fr, fun v {_ _} ht ht' {_ _} hNC hNC' {_} hDeep =>
    full_chains_finality fr hφ hExpB hL' v ht ht' hNC hNC' hDeep⟩

private theorem exSmoke_full_chains_finality_cross
    (mode : SelectMode) (hEra : ∀ era, mode = .Sched era → era = 2#u64) :
    ∃ (ctx : HandleCrypto) (q : U64)
      (fr : FullChainNodeRun handleCryptoD ctx 4#u64 q 1#u64 mode (fun w => w) 5),
      ∀ (v v' : fr.Owner) (t t' : Nat), t ≤ 5 → t' ≤ 5 →
        ∀ {c c' : MoltPetit.Model.Chain},
          fr.toCertifiedNodeRun.NodeChain v t c → fr.toCertifiedNodeRun.NodeChain v' t' c' →
          ∀ {k : Nat}, k + (4#u64).val < c.length → k + (4#u64).val < c'.length →
            MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k := by
  rcases L7b_joint_example mode hEra with
    ⟨ctx, q, fr, _, _, _, _, _, _, _, _, _, _, _, _, hφ, hExpB, hL', _⟩
  exact ⟨ctx, q, fr, fun v v' t t' ht ht' {_ _} hNC hNC' {_} hDeep hDeep' =>
    full_chains_finality_cross fr hφ hExpB hL' v v' t t' ht ht' hNC hNC' hDeep hDeep'⟩

end JointExample

end Rust
