import Rust.Deployed

/-!
# Helper & Completeness Lemmas for Rust Chain Selection

Projections, arithmetic/comparison helper equivalences, and validator
completeness/equivalence lemmas used by `Rust.Select`.
-/

open Aeneas Std Result

namespace Rust

theorem u64_div_tot {x y : U64} (hy : 0 < y.val) :
    ∃ z : U64, x / y = ok z ∧ z.val = x.val / y.val :=
  UScalar.div_spec x (by omega)

theorem u64_rem_tot {x y : U64} (hy : 0 < y.val) :
    ∃ z : U64, x % y = ok z ∧ z.val = x.val % y.val :=
  molt_petit.spec_ok_exists (UScalar.rem_spec x (by omega))

/-! ## Projections and Overflow Bounds -/

def toModelSignedChain : molt_petit.SignedChain → MoltPetit.Model.SignedChain molt_petit.Hash
  | .SNil => []
  | .SCons b sig tl => { block := toModelBlock b, sig := sig } :: toModelSignedChain tl

def toModelMode (n : Nat) (rosterGen : Nat → Nat) : molt_petit.SelectMode → MoltPetit.Model.ModeSpec n
  | .Plain => MoltPetit.Model.ModeSpec.plain n
  | .KeyMono => MoltPetit.Model.ModeSpec.mode1 n
  | .Sched era => MoltPetit.Model.ModeSpec.mode2 n (fun s => s / era.val)
  | .Lock => MoltPetit.Model.ModeSpec.mode3 n rosterGen

def toChainList : molt_petit.ChainList → List molt_petit.Chain
  | .CNil => []
  | .CCons c rest => c :: toChainList rest

def ChainNoOverflow (n : U64) (c : MoltPetit.Model.Chain) : Prop :=
  c.length ≤ U64.max ∧
  ∀ b ∈ c, b.slot + 1 + n.val ≤ U64.max ∧ b.height + 1 ≤ U64.max

def SuffixNoOverflow (n : U64) (cl : MoltPetit.Model.CertClaim)
    (sfx : MoltPetit.Model.SignedChain molt_petit.Hash) : Prop :=
  cl.tail.length + sfx.length ≤ U64.max ∧
  cl.tipSlot + 2 ≤ U64.max ∧
  cl.tipHeight + 1 ≤ U64.max ∧
  (∀ b ∈ cl.tail, b.slot + 1 + n.val ≤ U64.max) ∧
  (∀ sb ∈ sfx, sb.block.slot + 1 + n.val ≤ U64.max ∧ sb.block.height + 1 ≤ U64.max)

/-! ## Basic Helper Equivalences -/

theorem hash_eq_iff (x y : molt_petit.Hash) :
    molt_petit.hash_eq x y = ok (decide (hashToNat x = hashToNat y)) := by
  have hinj : hashToNat x = hashToNat y ↔ x = y := by
    constructor
    · intro h; exact hashToNat_inj h
    · intro h; subst h; rfl
  rw [molt_petit.hash_eq]
  by_cases h : x = y
  · subst h
    simp [hinj]
  · have hne : ¬ (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d) := by
      intro ⟨ha, hb, hc, hd⟩
      apply h
      cases x; cases y
      simp only at ha hb hc hd
      subst ha hb hc hd
      rfl
    have hnd : decide (hashToNat x = hashToNat y) = false := by
      rw [decide_eq_false_iff_not, hinj]; exact h
    rw [hnd]
    by_cases ha : x.a = y.a
    · by_cases hb : x.b = y.b
      · by_cases hc : x.c = y.c
        · have hd : x.d ≠ y.d := fun hd => hne ⟨ha, hb, hc, hd⟩
          simp [ha, hb, hc, hd]
        · simp [ha, hb, hc]
      · simp [ha, hb]
    · simp [ha]

theorem opt_hash_eq_iff (x y : Option molt_petit.Hash) :
    molt_petit.opt_hash_eq x y = ok (decide (x.map hashToNat = y.map hashToNat)) := by
  cases x with
  | none =>
    cases y with
    | none => simp [molt_petit.opt_hash_eq]
    | some yh => simp [molt_petit.opt_hash_eq]
  | some xh =>
    cases y with
    | none => simp [molt_petit.opt_hash_eq]
    | some yh =>
      rw [molt_petit.opt_hash_eq]
      simp only [Option.map_some, Option.some.injEq]
      exact hash_eq_iff xh yh

theorem block_eq_iff (a b : molt_petit.Block) :
    molt_petit.block_eq a b = ok (decide (toModelBlock a = toModelBlock b)) := by
  have heq : toModelBlock a = toModelBlock b ↔
      a.slot = b.slot ∧ a.height = b.height ∧
      a.prev.map hashToNat = b.prev.map hashToNat ∧
      hashToNat a.id = hashToNat b.id ∧
      hashToNat a.contents_hash = hashToNat b.contents_hash ∧
      a.key_index = b.key_index := by
    constructor
    · intro h
      have h1 := congrArg MoltPetit.Model.Block.slot h
      have h2 := congrArg MoltPetit.Model.Block.height h
      have h3 := congrArg MoltPetit.Model.Block.prev h
      have h4 := congrArg MoltPetit.Model.Block.id h
      have h5 := congrArg MoltPetit.Model.Block.contentsHash h
      have h6 := congrArg MoltPetit.Model.Block.keyIndex h
      exact ⟨UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, h3, h4, h5, UScalar.eq_of_val_eq h6⟩
    · intro ⟨h1, h2, h3, h4, h5, h6⟩
      cases a; cases b
      simp only [toModelBlock] at *
      simp [h1, h2, h3, h4, h5, h6]
  rw [molt_petit.block_eq]
  simp only [opt_hash_eq_iff, hash_eq_iff, bind_tc_ok]
  by_cases hs : a.slot = b.slot
  · by_cases hh : a.height = b.height
    · by_cases hp : a.prev.map hashToNat = b.prev.map hashToNat
      · by_cases hi : hashToNat a.id = hashToNat b.id
        · by_cases hc : hashToNat a.contents_hash = hashToNat b.contents_hash
          · by_cases hk : a.key_index = b.key_index
            · have hbm : toModelBlock a = toModelBlock b := heq.mpr ⟨hs, hh, hp, hi, hc, hk⟩
              simp [hs, hh, hp, hi, hc, hk, hbm]
            · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hk (heq.mp h).2.2.2.2.2
              simp [hs, hh, hp, hi, hc, hk, hbm]
          · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hc (heq.mp h).2.2.2.2.1
            simp [hs, hh, hp, hi, hc, hbm]
        · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hi (heq.mp h).2.2.2.1
          simp [hs, hh, hp, hi, hbm]
      · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hp (heq.mp h).2.2.1
        simp [hs, hh, hp, hbm]
    · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hh (heq.mp h).2.1
      simp [hs, hh, hbm]
  · have hbm : toModelBlock a ≠ toModelBlock b := fun h => hs (heq.mp h).1
    simp [hs, hbm]

theorem head_eq_iff (c : molt_petit.Chain) (g : molt_petit.Block) :
    molt_petit.head_eq c g = ok (decide ((toModelChain c).head? = some (toModelBlock g))) := by
  cases c with
  | Nil => simp [molt_petit.head_eq, toModelChain]
  | Cons b tl =>
    rw [molt_petit.head_eq]
    simp only [toModelChain, List.head?_cons, Option.some.injEq]
    exact block_eq_iff b g

theorem chain_len_eq : ∀ (c : molt_petit.Chain),
    (toModelChain c).length ≤ U64.max →
    ∃ r : U64, molt_petit.chain_len c = ok r ∧ r.val = (toModelChain c).length
  | .Nil, _ => ⟨0#u64, by rw [molt_petit.chain_len], by simp [toModelChain]⟩
  | .Cons b tl, hc => by
    have htl_len : (toModelChain tl).length ≤ U64.max := by
      simp [toModelChain] at hc; omega
    obtain ⟨r, hr, hrv⟩ := chain_len_eq tl htl_len
    have hadd : (1#u64 : U64).val + r.val < 2 ^ 64 := by
      have h1 : (1#u64 : U64).val = 1 := rfl
      simp [toModelChain] at hc
      scalar_tac
    obtain ⟨r', hr', hr'v⟩ := u64_add_ok (x := 1#u64) (y := r) hadd
    refine ⟨r', ?_, ?_⟩
    · rw [molt_petit.chain_len]
      simp only [bind_tc_ok, hr, hr']
    · have h1 : (1#u64 : U64).val = 1 := rfl
      rw [hr'v, h1, hrv]
      simp [toModelChain, Nat.add_comm]

theorem tip_slot_from_total : ∀ (c : molt_petit.Chain) (cur : U64),
    ∃ r : U64, molt_petit.tip_slot_from cur c = ok r ∧
      r.val = match (toModelChain c).getLast? with
              | none => cur.val
              | some b => b.slot
  | .Nil, cur => ⟨cur, by rw [molt_petit.tip_slot_from], by simp [toModelChain]⟩
  | .Cons b tl, cur => by
    obtain ⟨r, hr, hrv⟩ := tip_slot_from_total tl b.slot
    refine ⟨r, ?_, ?_⟩
    · rw [molt_petit.tip_slot_from]; exact hr
    · rw [hrv, toModelChain_cons]
      cases htl : toModelChain tl with
      | nil => simp [toModelBlock]
      | cons x xs =>
        simp only [List.getLast?_cons_cons]
        cases hlast : (x :: xs).getLast? with
        | none => simp at hlast
        | some _ => rfl

theorem tip_slot_from_zero (c : molt_petit.Chain) :
    ∃ r : U64, molt_petit.tip_slot_from 0#u64 c = ok r ∧
      r.val = MoltPetit.Model.tipSlotD (toModelChain c) := by
  obtain ⟨r, hr, hrv⟩ := tip_slot_from_total c 0#u64
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  cases h : toModelChain c with
  | nil => rfl
  | cons b tl =>
    simp only [MoltPetit.Model.tipSlotD]
    cases hlast : (b :: tl).getLast? with
    | none => simp at hlast
    | some x => rfl

theorem signed_tip_slot_from_total : ∀ (sc : molt_petit.SignedChain) (cur : U64),
    ∃ r : U64, molt_petit.signed_tip_slot_from cur sc = ok r ∧
      r.val = ((toModelSignedChain sc).getLast?.map (·.block.slot)).getD cur.val
  | .SNil, cur => ⟨cur, by rw [molt_petit.signed_tip_slot_from], by simp [toModelSignedChain]⟩
  | .SCons b sig tl, cur => by
    obtain ⟨r, hr, hrv⟩ := signed_tip_slot_from_total tl b.slot
    refine ⟨r, ?_, ?_⟩
    · rw [molt_petit.signed_tip_slot_from]; exact hr
    · rw [hrv, toModelSignedChain]
      cases htl : toModelSignedChain tl with
      | nil => simp [toModelBlock]
      | cons x xs =>
        simp only [List.getLast?_cons_cons]
        cases hlast : (x :: xs).getLast? with
        | none => simp at hlast
        | some _ => rfl

theorem signed_tip_height_from_total : ∀ (sc : molt_petit.SignedChain) (cur : U64),
    ∃ r : U64, molt_petit.signed_tip_height_from cur sc = ok r ∧
      r.val = ((toModelSignedChain sc).getLast?.map (·.block.height)).getD cur.val
  | .SNil, cur => ⟨cur, by rw [molt_petit.signed_tip_height_from], by simp [toModelSignedChain]⟩
  | .SCons b sig tl, cur => by
    obtain ⟨r, hr, hrv⟩ := signed_tip_height_from_total tl b.height
    refine ⟨r, ?_, ?_⟩
    · rw [molt_petit.signed_tip_height_from]; exact hr
    · rw [hrv, toModelSignedChain]
      cases htl : toModelSignedChain tl with
      | nil => simp [toModelBlock]
      | cons x xs =>
        simp only [List.getLast?_cons_cons]
        cases hlast : (x :: xs).getLast? with
        | none => simp at hlast
        | some _ => rfl

theorem chain_better_iff (curR curS candR candS : U64) :
    molt_petit.chain_better curR curS candR candS =
      ok (decide (candR.val > curR.val ∨ (candR.val = curR.val ∧ candS.val > curS.val))) := by
  rw [molt_petit.chain_better]
  by_cases h1 : candR > curR
  · have h1' : candR.val > curR.val := by scalar_tac
    simp [h1, h1']
  · have h1' : ¬ (candR.val > curR.val) := by scalar_tac
    by_cases h2 : candR = curR
    · have h2' : candR.val = curR.val := congrArg UScalar.val h2
      by_cases h3 : candS > curS
      · have h3' : candS.val > curS.val := by scalar_tac
        simp [h1, h2, h3, h1', h2', h3']
      · have h3' : ¬ (candS.val > curS.val) := by scalar_tac
        simp [h1, h2, h3, h1', h2', h3']
    · have h2' : candR.val ≠ curR.val := fun h => h2 (UScalar.eq_of_val_eq h)
      simp [h1, h2, h1', h2']

theorem startup_ok_iff (n delta now tip : U64) :
    molt_petit.startup_ok n delta now tip =
      ok (decide (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ tip.val)) := by
  rw [molt_petit.startup_ok]
  split_ifs with h1 h2 h3
  · have h1v : (1#u64 : U64).val = 1 := rfl
    obtain ⟨nm1, hnm1, hnm1v⟩ := u64_sub_ok (x := n) (y := 1#u64) (by
      have : 1 ≤ n.val := by scalar_tac
      omega)
    rw [hnm1, bind_tc_ok]
    have hnm1_eq : nm1.val = n.val - 1 := by rw [hnm1v, h1v]
    have hd : 3 ≤ delta.val + 1 := by scalar_tac
    have hn : n.val ≤ now.val := by scalar_tac
    by_cases hle : nm1 ≤ tip
    · have hle' : n.val - 1 ≤ tip.val := by rw [← hnm1_eq]; scalar_tac
      have hge : tip ≥ nm1 := hle
      simp [hge, hle']
    · have hle' : ¬ (n.val - 1 ≤ tip.val) := by rw [← hnm1_eq]; scalar_tac
      have hnge : ¬ (tip ≥ nm1) := hle
      simp [hnge, hd, hn, hle']
  · exact congrArg ok (symm (decide_eq_true (by
      have : n.val = 0 := by scalar_tac
      omega)))
  · exact congrArg ok (symm (decide_eq_true (by
      have : ¬ (n.val ≤ now.val) := by scalar_tac
      omega)))
  · exact congrArg ok (symm (decide_eq_true (by
      have : ¬ (3 ≤ delta.val + 1) := by scalar_tac
      omega)))

theorem recent_ok_iff (now delta tip : U64) :
    molt_petit.recent_ok now delta tip =
      ok (decide (now.val ≤ tip.val + delta.val)) := by
  rw [molt_petit.recent_ok]
  split_ifs with h1
  · have hle : now.val ≤ tip.val + delta.val := by scalar_tac
    simp [hle]
  · obtain ⟨d, hd, hdv⟩ := u64_sub_ok (x := now) (y := tip) (by scalar_tac)
    rw [hd, bind_tc_ok]
    by_cases hle : d ≤ delta
    · have hle' : now.val ≤ tip.val + delta.val := by
        have : d.val ≤ delta.val := by scalar_tac
        rw [hdv] at this; scalar_tac
      simp [hle, hle']
    · have hle' : ¬ (now.val ≤ tip.val + delta.val) := by
        have : ¬ (d.val ≤ delta.val) := by scalar_tac
        rw [hdv] at this; scalar_tac
      simp [hle, hle']

/-! ## Validator Completeness & Equivalence -/

theorem strip_sigs_eq : ∀ (sc : molt_petit.SignedChain),
    ∃ c, molt_petit.strip_sigs sc = ok c ∧
      toModelChain c = MoltPetit.Model.stripSigs (toModelSignedChain sc)
  | .SNil => ⟨.Nil, by rw [molt_petit.strip_sigs], rfl⟩
  | .SCons b sig tl => by
    obtain ⟨c, hc, hcm⟩ := strip_sigs_eq tl
    rw [molt_petit.strip_sigs]
    simp only [bind_tc_ok, hc]
    exact ⟨_, rfl, by simp [toModelChain, toModelSignedChain, MoltPetit.Model.stripSigs, toModelBlock, hcm]⟩

theorem genesis_ok_iff (b : molt_petit.Block) :
    molt_petit.genesis_ok b = ok (MoltPetit.Model.genesisOk (toModelBlock b)) := by
  rw [molt_petit.genesis_ok, MoltPetit.Model.genesisOk]
  cases hp : b.prev with
  | none =>
    simp only [toModelBlock, hp, Option.map_none]
    by_cases hh : b.height = 0#u64
    · simp [hh]
    · have hh' : b.height.val ≠ 0 := fun h => hh (UScalar.eq_of_val_eq h)
      simp [hh, hh']
  | some p =>
    simp [toModelBlock, hp]

theorem child_ok_iff (p c : molt_petit.Block)
    (hpOv : p.height.val + 1 ≤ U64.max) :
    molt_petit.child_ok p c =
      ok (decide (c.height.val = p.height.val + 1 ∧ p.slot.val < c.slot.val ∧
                  c.prev.map hashToNat = some (hashToNat p.id))) := by
  have h1v : (1#u64 : U64).val = 1 := rfl
  obtain ⟨h1, hh1, hh1v⟩ := u64_add_ok (x := p.height) (y := 1#u64) (by scalar_tac)
  have hh1_eq : h1.val = p.height.val + 1 := by rw [hh1v, h1v]
  rw [molt_petit.child_ok]
  cases hcprev : c.prev with
  | none =>
    by_cases hlt : p.slot < c.slot
    · simp [hcprev, hlt, hh1]
    · have hlt' : ¬ (p.slot.val < c.slot.val) := by scalar_tac
      simp [hcprev, hlt, hlt']
  | some pv =>
    simp [hash_eq_iff]
    by_cases hlt : p.slot < c.slot
    · have hlt' : p.slot.val < c.slot.val := by scalar_tac
      simp [hlt, hlt', hh1]
      by_cases hid : hashToNat pv = hashToNat p.id
      · simp only [hid, decide_true]
        by_cases heq : c.height = h1
        · simp [heq, hh1_eq]
        · have heq' : c.height.val ≠ p.height.val + 1 := fun h =>
            heq (UScalar.eq_of_val_eq (by rw [hh1_eq]; exact h))
          simp [heq, heq']
      · simp [hid]
    · have hlt' : ¬ (p.slot.val < c.slot.val) := by scalar_tac
      simp [hlt']

theorem child_ok_iff_guarded (p c : molt_petit.Block)
    (hp : p.height.val ≤ p.slot.val) :
    molt_petit.child_ok p c =
      ok (decide (c.height.val = p.height.val + 1 ∧ p.slot.val < c.slot.val ∧
                  c.prev.map hashToNat = some (hashToNat p.id))) := by
  by_cases hlt : p.slot < c.slot
  · have hltv : p.slot.val < c.slot.val := by scalar_tac
    exact child_ok_iff p c (by scalar_tac)
  · have hltv : ¬ (p.slot.val < c.slot.val) := by scalar_tac
    have hdec : decide (c.height.val = p.height.val + 1 ∧ p.slot.val < c.slot.val ∧
        c.prev.map hashToNat = some (hashToNat p.id)) = false := by
      rw [decide_eq_false_iff_not]; tauto
    rw [hdec, molt_petit.child_ok]
    cases hcprev : c.prev with
    | none => simp [hltv]
    | some pv => simp [hash_eq_iff, hltv]

theorem links_from_iff : ∀ (c : molt_petit.Chain) (prev : molt_petit.Block),
    prev.height.val + 1 ≤ U64.max →
    (∀ b ∈ toModelChain c, b.height + 1 ≤ U64.max) →
    molt_petit.links_from prev c =
      ok (MoltPetit.Model.linksOk (toModelBlock prev :: toModelChain c))
  | .Nil, prev, _, _ => by
    rw [molt_petit.links_from]; simp [toModelChain, MoltPetit.Model.linksOk]
  | .Cons b tl, prev, hpOv, hOv => by
    rw [molt_petit.links_from]
    have hchild := child_ok_iff prev b hpOv
    have hbOv : b.height.val + 1 ≤ U64.max := hOv (toModelBlock b) (by simp [toModelChain])
    have htlOv : ∀ x ∈ toModelChain tl, x.height + 1 ≤ U64.max := by
      intro x hx; exact hOv x (by simp [toModelChain, hx])
    have htl := links_from_iff tl b hbOv htlOv
    simp only [bind_tc_ok, hchild]
    rw [toModelChain_cons, MoltPetit.Model.linksOk]
    by_cases hc : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) = true
    · have hc' : decide (b.height.val = prev.height.val + 1 ∧ prev.slot.val < b.slot.val ∧
          b.prev.map hashToNat = some (hashToNat prev.id)) = true := hc
      simp only [hc', ite_true, htl, hc, Bool.true_and]
    · have hcf : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) = false := by
        cases h : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) <;> simp_all
      have hc' : decide (b.height.val = prev.height.val + 1 ∧ prev.slot.val < b.slot.val ∧
          b.prev.map hashToNat = some (hashToNat prev.id)) = false := hcf
      simp only [hc', Bool.false_eq_true, ite_false, hcf, Bool.false_and]

theorem links_ok_iff (c : molt_petit.Chain)
    (hOv : ∀ b ∈ toModelChain c, b.height + 1 ≤ U64.max) :
    molt_petit.links_ok c = ok (MoltPetit.Model.linksOk (toModelChain c)) := by
  cases c with
  | Nil => rw [molt_petit.links_ok]; rfl
  | Cons b tl =>
    rw [molt_petit.links_ok]
    have hbOv : b.height.val + 1 ≤ U64.max := hOv (toModelBlock b) (by simp [toModelChain])
    have htlOv : ∀ x ∈ toModelChain tl, x.height + 1 ≤ U64.max := by
      intro x hx; exact hOv x (by simp [toModelChain, hx])
    exact links_from_iff tl b hbOv htlOv

theorem links_from_iff_guarded : ∀ (c : molt_petit.Chain) (prev : molt_petit.Block),
    prev.height.val ≤ prev.slot.val →
    molt_petit.links_from prev c =
      ok (MoltPetit.Model.linksOk (toModelBlock prev :: toModelChain c))
  | .Nil, prev, _ => by
    rw [molt_petit.links_from]; simp [toModelChain, MoltPetit.Model.linksOk]
  | .Cons b tl, prev, hp => by
    rw [molt_petit.links_from]
    have hchild := child_ok_iff_guarded prev b hp
    simp only [bind_tc_ok, hchild]
    rw [toModelChain_cons, MoltPetit.Model.linksOk]
    by_cases hc : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) = true
    · have hc' : decide (b.height.val = prev.height.val + 1 ∧ prev.slot.val < b.slot.val ∧
          b.prev.map hashToNat = some (hashToNat prev.id)) = true := hc
      have hb_le : b.height.val ≤ b.slot.val := by
        have hcm := MoltPetit.Model.childOk_iff.mp hc
        have hbh : b.height.val = prev.height.val + 1 := hcm.1
        have hbs : prev.slot.val < b.slot.val := hcm.2.1
        omega
      have htl := links_from_iff_guarded tl b hb_le
      simp only [hc', ite_true, htl, hc, Bool.true_and]
    · have hcf : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) = false := by
        cases h : MoltPetit.Model.childOk (toModelBlock prev) (toModelBlock b) <;> simp_all
      have hc' : decide (b.height.val = prev.height.val + 1 ∧ prev.slot.val < b.slot.val ∧
          b.prev.map hashToNat = some (hashToNat prev.id)) = false := hcf
      simp only [hc', Bool.false_eq_true, ite_false, hcf, Bool.false_and]

theorem window_dense_iff {c : molt_petit.Chain} {u n : U64}
    (h_u_n : u.val + n.val ≤ U64.max)
    (h_len : (toModelChain c).length ≤ U64.max)
    (hnMax : 2 * n.val + 2 ≤ U64.max) :
    molt_petit.window_dense n c u =
      ok (decide (MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain c) u.val n.val)) := by
  obtain ⟨q, hq, hqv⟩ := molt_petit.spec_ok_exists (quorum_corr n hnMax)
  have hwc_lt : MoltPetit.Model.windowCount (toModelChain c) u.val n.val < 2 ^ 64 := by
    have := windowCount_le_length (toModelChain c) u.val n.val
    scalar_tac
  obtain ⟨w, hw, hwv⟩ := window_count_complete c u n (by scalar_tac) hwc_lt
  rw [molt_petit.window_dense]
  simp only [bind_tc_ok, hq, hw]
  by_cases hle : q ≤ w
  · have hle' : MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain c) u.val n.val := by
      rw [← hqv, ← hwv]; scalar_tac
    simp [hle, hle']
  · have hle' : ¬ (MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain c) u.val n.val) := by
      rw [← hqv, ← hwv]; scalar_tac
    simp [hle, hle']

theorem anchors_dense_complete_u64 : ∀ (all rest : molt_petit.Chain) (lo t n : U64),
    (∀ b ∈ toModelChain rest, b.slot + 1 + n.val ≤ U64.max) →
    (toModelChain all).length ≤ U64.max →
    2 * n.val + 2 ≤ U64.max →
    (∀ u', lo.val ≤ u' → u' + n.val ≤ t.val + 1 →
      MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain all) u' n.val) →
    t.val + 1 ≤ U64.max →
    molt_petit.anchors_dense all rest lo t n = ok true
  | all, .Nil, lo, t, n, _, _, _, _, _ => by rw [molt_petit.anchors_dense]
  | all, .Cons b tl, lo, t, n, hrest, hallLen, hnMax, hdense, ht1 => by
    have hbOv : b.slot.val + 1 + n.val ≤ U64.max := hrest (toModelBlock b) (by simp [toModelChain])
    have htlOv : ∀ x ∈ toModelChain tl, x.slot + 1 + n.val ≤ U64.max := by
      intro x hx; exact hrest x (by simp [toModelChain, hx])
    have h1v : (1#u64 : U64).val = 1 := rfl
    obtain ⟨u, hu, huv⟩ := u64_add_ok (x := b.slot) (y := 1#u64) (by scalar_tac)
    obtain ⟨upn, hupn, hupnv⟩ := u64_add_ok (x := u) (y := n) (by scalar_tac)
    obtain ⟨t11, ht11, ht11v⟩ := u64_add_ok (x := t) (y := 1#u64) (by scalar_tac)
    have htl := anchors_dense_complete_u64 all tl lo t n htlOv hallLen hnMax hdense ht1
    rw [molt_petit.anchors_dense]
    simp only [bind_tc_ok, hu]
    split
    · rename_i hlo_u
      simp only [bind_tc_ok, hupn, ht11]
      split
      · rename_i hupn_t11
        have h1_le : lo.val ≤ u.val := by scalar_tac
        have h2_le : u.val + n.val ≤ t.val + 1 := by
          have : upn.val ≤ t11.val := by scalar_tac
          rw [hupnv, ht11v, h1v] at this; exact this
        have hwd := window_dense_iff (c := all) (u := u) (n := n) (by scalar_tac) hallLen hnMax
        have hd := hdense u.val h1_le h2_le
        simp only [hd, decide_true] at hwd
        simp only [bind_tc_ok, hwd]
        exact htl
      · exact htl
    · exact htl

theorem matured_dense_complete_u64 {c : molt_petit.Chain} {lo t n : U64}
    (hbound : ∀ b ∈ toModelChain c, b.slot + 1 + n.val ≤ U64.max)
    (hlen : (toModelChain c).length ≤ U64.max)
    (hlo : lo.val + n.val ≤ U64.max)
    (ht : t.val + 1 ≤ U64.max)
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    (hdense : ∀ u, lo.val ≤ u → u + n.val ≤ t.val + 1 →
      MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain c) u n.val) :
    molt_petit.matured_dense c lo t n = ok true := by
  have h1v : (1#u64 : U64).val = 1 := rfl
  obtain ⟨lpn, hlpn, hlpnv⟩ := u64_add_ok (x := lo) (y := n) (by scalar_tac)
  obtain ⟨t11, ht11, ht11v⟩ := u64_add_ok (x := t) (y := 1#u64) (by scalar_tac)
  have hanch := anchors_dense_complete_u64 c c lo t n hbound hlen hnMax hdense ht
  rw [molt_petit.matured_dense]
  simp only [bind_tc_ok, hlpn, ht11]
  split
  · rename_i hlpn_t11
    have hle : lo.val + n.val ≤ t.val + 1 := by
      have : lpn.val ≤ t11.val := by scalar_tac
      rw [hlpnv, ht11v, h1v] at this; exact this
    have hwd := window_dense_iff (c := c) (u := lo) (n := n) hlo hlen hnMax
    have hd := hdense lo.val (_root_.le_refl _) hle
    simp only [hd, decide_true] at hwd
    simp only [bind_tc_ok, hwd, ite_true]
    exact hanch
  · simp only [bind_tc_ok, ite_true]
    exact hanch

theorem valid_chain_complete {n : U64} {c : molt_petit.Chain}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    (hOv : ChainNoOverflow n (toModelChain c))
    (hm : MoltPetit.Model.validChain n.val (toModelChain c) = true) :
    molt_petit.valid_chain n c = ok true := by
  cases c with
  | Nil => rw [molt_petit.valid_chain]
  | Cons g tl =>
    rw [toModelChain_cons, MoltPetit.Model.validChain] at hm
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨hgen, hlinks⟩, hdens⟩ := hm
    have hgen_ok := genesis_ok_iff g
    rw [hgen] at hgen_ok
    have hlinks_ok := links_ok_iff (.Cons g tl) (fun b hb => (hOv.2 b hb).2)
    rw [toModelChain_cons, hlinks] at hlinks_ok
    obtain ⟨ts, hts, _⟩ := tip_slot_from_total tl g.slot
    obtain ⟨tip, htip, htipv⟩ := tip_slot_from_eq_getLast tl g.slot (toModelBlock g) rfl hts
    rw [htip] at hdens
    simp only [MoltPetit.Model.maturedWindowsDense, List.all_eq_true, List.mem_range,
      MoltPetit.Model.windowDense, decide_eq_true_eq] at hdens
    have htip_mem : tip ∈ toModelChain (.Cons g tl) := by
      rw [toModelChain_cons]; exact List.mem_of_getLast? htip
    have htipOv : ts.val + 1 ≤ U64.max := by
      have := (hOv.2 tip htip_mem).1; rw [← htipv]; omega
    have hmat := matured_dense_complete_u64 (c := .Cons g tl) (lo := 0#u64) (t := ts) (n := n)
      (fun b hb => (hOv.2 b hb).1) hOv.1 (by scalar_tac) htipOv hnMax
      (fun u _ hu => by apply hdens u; omega)
    rw [molt_petit.valid_chain]
    simp only [bind_tc_ok, hgen_ok, ite_true, hlinks_ok, hts]
    exact hmat

theorem anchors_dense_tot (all : molt_petit.Chain) (lo t n : U64)
    (hallLen : (toModelChain all).length ≤ U64.max)
    (hnMax : 2 * n.val + 2 ≤ U64.max)
    (ht1 : t.val + 1 ≤ U64.max) :
    ∀ (rest : molt_petit.Chain),
      (∀ b ∈ toModelChain rest, b.slot + 1 + n.val ≤ U64.max) →
      ∃ b : Bool, molt_petit.anchors_dense all rest lo t n = ok b
  | .Nil, _ => ⟨true, by rw [molt_petit.anchors_dense]⟩
  | .Cons bb btl, hrest => by
    have hbOv : bb.slot.val + 1 + n.val ≤ U64.max := hrest (toModelBlock bb) (by simp [toModelChain])
    obtain ⟨rbtl, hrbtl⟩ := anchors_dense_tot all lo t n hallLen hnMax ht1 btl
      (fun x hx => hrest x (by simp [toModelChain, hx]))
    have h1v : (1#u64 : U64).val = 1 := rfl
    obtain ⟨u, hu, huv⟩ := u64_add_ok (x := bb.slot) (y := 1#u64) (by scalar_tac)
    obtain ⟨upn, hupn, _⟩ := u64_add_ok (x := u) (y := n) (by
      have : u.val = bb.slot.val + 1 := by rw [huv, h1v]
      scalar_tac)
    obtain ⟨t11, ht11, _⟩ := u64_add_ok (x := t) (y := 1#u64) (by scalar_tac)
    rw [molt_petit.anchors_dense]
    simp only [bind_tc_ok, hu]
    split
    · simp only [bind_tc_ok, hupn, ht11]
      split
      · have hwd := window_dense_iff (c := all) (u := u) (n := n) (by
          have : u.val = bb.slot.val + 1 := by rw [huv, h1v]
          omega) hallLen hnMax
        rw [hwd]
        by_cases hcond : MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain all) u.val n.val
        · simp [hcond, hrbtl]
        · simp [hcond]
      · exact ⟨rbtl, hrbtl⟩
    · exact ⟨rbtl, hrbtl⟩

theorem matured_dense_tot (c : molt_petit.Chain) (lo t n : U64)
    (hbound : ∀ b ∈ toModelChain c, b.slot + 1 + n.val ≤ U64.max)
    (hlen : (toModelChain c).length ≤ U64.max)
    (hlo : lo.val + n.val ≤ U64.max)
    (ht1 : t.val + 1 ≤ U64.max)
    (hnMax : 2 * n.val + 2 ≤ U64.max) :
    ∃ b : Bool, molt_petit.matured_dense c lo t n = ok b := by
  have h1v : (1#u64 : U64).val = 1 := rfl
  obtain ⟨lpn, hlpn, _⟩ := u64_add_ok (x := lo) (y := n) (by scalar_tac)
  obtain ⟨t11, ht11, _⟩ := u64_add_ok (x := t) (y := 1#u64) (by scalar_tac)
  obtain ⟨ra, hra⟩ := anchors_dense_tot c lo t n hlen hnMax ht1 c hbound
  rw [molt_petit.matured_dense]
  simp only [bind_tc_ok, hlpn, ht11]
  split
  · have hwd := window_dense_iff (c := c) (u := lo) (n := n) hlo hlen hnMax
    rw [hwd]
    by_cases hcond : MoltPetit.Model.quorum n.val ≤ MoltPetit.Model.windowCount (toModelChain c) lo.val n.val
    · simp [hcond, hra]
    · simp [hcond]
  · exact ⟨ra, hra⟩

theorem valid_chain_iff {n : U64} {c : molt_petit.Chain}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    (hOv : ChainNoOverflow n (toModelChain c)) :
    molt_petit.valid_chain n c = ok (MoltPetit.Model.validChain n.val (toModelChain c)) := by
  cases hm : MoltPetit.Model.validChain n.val (toModelChain c) with
  | true => exact valid_chain_complete hn hnMax hOv hm
  | false =>
    cases c with
    | Nil => simp [MoltPetit.Model.validChain, toModelChain] at hm
    | Cons g tl =>
      have hgen_ok := genesis_ok_iff g
      have hlinks_ok := links_ok_iff (.Cons g tl) (fun b hb => (hOv.2 b hb).2)
      obtain ⟨ts, hts, _⟩ := tip_slot_from_total tl g.slot
      rw [molt_petit.valid_chain]
      simp only [bind_tc_ok, hgen_ok]
      split
      · rename_i hgent
        simp only [bind_tc_ok, hlinks_ok]
        split
        · rename_i hlinkt
          rw [hts]
          simp only [bind_tc_ok]
          obtain ⟨tip, htip, htipv⟩ := tip_slot_from_eq_getLast tl g.slot (toModelBlock g) rfl hts
          have htip_mem : tip ∈ toModelChain (.Cons g tl) := by
            rw [toModelChain_cons]; exact List.mem_of_getLast? htip
          have htipOv : ts.val + 1 ≤ U64.max := by
            have := (hOv.2 tip htip_mem).1; rw [← htipv]; omega
          obtain ⟨res, hres⟩ := matured_dense_tot (.Cons g tl) 0#u64 ts n
            (fun b hb => (hOv.2 b hb).1) hOv.1 (by show 0 + n.val ≤ U64.max; omega) htipOv hnMax
          rw [hres]
          cases res with
          | false => rfl
          | true =>
            exfalso
            have hvc : molt_petit.valid_chain n (.Cons g tl) = ok true := by
              rw [molt_petit.valid_chain]
              simp only [bind_tc_ok, hgen_ok, hgent, ite_true, hlinks_ok, hlinkt, hts, hres]
            have hms := valid_chain_sound hvc
            rw [hm] at hms
            simp at hms
        · rfl
      · rfl

theorem linksOk_length_and_bounds : ∀ (tl : List MoltPetit.Model.Block) (a : MoltPetit.Model.Block),
    MoltPetit.Model.linksOk (a :: tl) = true →
    (∀ x ∈ a :: tl, a.slot ≤ x.slot ∧ x.slot ≤ MoltPetit.Model.tipSlotD (a :: tl)) ∧
    (∀ x ∈ a :: tl, a.height ≤ x.height ∧ x.height - a.height ≤ x.slot - a.slot) ∧
    (a :: tl).length ≤ MoltPetit.Model.tipSlotD (a :: tl) - a.slot + 1
  | [], a, _ => by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      simp [MoltPetit.Model.tipSlotD]
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨Nat.le_refl _, by omega⟩
    · simp [MoltPetit.Model.tipSlotD]
  | b :: rest, a, h => by
    rw [MoltPetit.Model.linksOk, Bool.and_eq_true] at h
    obtain ⟨hchild, hrest⟩ := h
    have hcm := MoltPetit.Model.childOk_iff.mp hchild
    have ih := linksOk_length_and_bounds rest b hrest
    have htip_eq : MoltPetit.Model.tipSlotD (a :: b :: rest) =
        MoltPetit.Model.tipSlotD (b :: rest) := by
      simp [MoltPetit.Model.tipSlotD]
    have hb_tip : b.slot ≤ MoltPetit.Model.tipSlotD (b :: rest) :=
      (ih.1 b (by simp)).2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [htip_eq]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.le_refl _, Nat.le_trans (Nat.le_of_lt hcm.2.1) hb_tip⟩
      · have hx1 := ih.1 x (List.mem_cons.mpr hx)
        exact ⟨Nat.le_trans (Nat.le_of_lt hcm.2.1) hx1.1, hx1.2⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.le_refl _, by omega⟩
      · have hxih := ih.2.1 x (List.mem_cons.mpr hx)
        have hbx := (ih.1 x (List.mem_cons.mpr hx)).1
        omega
    · rw [htip_eq]
      have := ih.2.2
      simp only [List.length_cons] at *
      omega

theorem chainNoOverflow_of_validChain_tip_le
    {n now : U64} {c : MoltPetit.Model.Chain}
    (hNow : now.val + 1 + n.val ≤ U64.max)
    (hGen : match c with | [] => True | g :: _ => g.height = 0)
    (hLinks : MoltPetit.Model.linksOk c = true)
    (hTip : MoltPetit.Model.tipSlotD c ≤ now.val) :
    ChainNoOverflow n c := by
  cases c with
  | nil => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  | cons g tl =>
    have hg0 : g.height = 0 := hGen
    obtain ⟨hSlots, hHts, hLen⟩ := linksOk_length_and_bounds tl g hLinks
    refine ⟨by omega, fun b hb => ?_⟩
    have hbs := (hSlots b hb).2
    have hbh := hHts b hb
    omega

theorem chain_len_le_of_validChain_tip_le
    {n : Nat} {now : U64} {c : MoltPetit.Model.Chain}
    (hNow : now.val + 1 ≤ U64.max)
    (hValid : MoltPetit.Model.validChain n c = true)
    (hTip : MoltPetit.Model.tipSlotD c ≤ now.val) :
    c.length ≤ U64.max := by
  cases c with
  | nil => exact Nat.zero_le _
  | cons g tl =>
    rw [MoltPetit.Model.validChain] at hValid
    simp only [Bool.and_eq_true] at hValid
    have hg0 : g.height = 0 := (MoltPetit.Model.genesisOk_iff.mp hValid.1.1).1
    obtain ⟨_, _, hLen⟩ := linksOk_length_and_bounds tl g hValid.1.2
    omega

theorem valid_chain_iff_of_tip_le {n now : U64} {c : molt_petit.Chain}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    (hTip : MoltPetit.Model.tipSlotD (toModelChain c) ≤ now.val) :
    molt_petit.valid_chain n c = ok (MoltPetit.Model.validChain n.val (toModelChain c)) := by
  cases c with
  | Nil => rw [molt_petit.valid_chain]; rfl
  | Cons g tl =>
    have hgen_ok := genesis_ok_iff g
    cases hgen : MoltPetit.Model.genesisOk (toModelBlock g) with
    | false =>
      rw [molt_petit.valid_chain]
      simp [hgen_ok, hgen, MoltPetit.Model.validChain, toModelChain_cons]
    | true =>
      have hg_ht : g.height.val = 0 := (MoltPetit.Model.genesisOk_iff.mp hgen).1
      have hlinks_from := links_from_iff_guarded tl g (by omega)
      have hlinks_ok : molt_petit.links_ok (.Cons g tl) =
          ok (MoltPetit.Model.linksOk (toModelChain (.Cons g tl))) := by
        rw [molt_petit.links_ok]
        exact hlinks_from
      cases hlinks : MoltPetit.Model.linksOk (toModelChain (.Cons g tl)) with
      | false =>
        rw [toModelChain_cons] at hlinks
        rw [molt_petit.valid_chain]
        simp [hgen_ok, hgen, hlinks_ok, hlinks, MoltPetit.Model.validChain, toModelChain_cons]
      | true =>
        exact valid_chain_iff hn hnMax (chainNoOverflow_of_validChain_tip_le hNow hg_ht hlinks hTip)

/-! ## Mode-Specific Completeness & Equivalence -/

theorem key_mono_against_iff (n : U64) (hn : 0 < n.val) (slot ki : U64) :
    ∀ (c : molt_petit.Chain),
      molt_petit.key_mono_against n slot ki c =
        ok ((toModelChain c).all fun x =>
          decide (MoltPetit.Model.producerForSlot n.val slot.val =
            MoltPetit.Model.producerForSlot n.val x.slot →
            ki.val ≤ x.keyIndex))
  | .Nil => by rw [molt_petit.key_mono_against]; rfl
  | .Cons x tl => by
    rw [molt_petit.key_mono_against]
    obtain ⟨pb, hpb, hpbv⟩ := u64_rem_tot (x := slot) (y := n) (by omega)
    obtain ⟨px, hpx, hpxv⟩ := u64_rem_tot (x := x.slot) (y := n) (by omega)
    have hpb' : molt_petit.producer_for_slot n slot = ok pb := by
      rw [molt_petit.producer_for_slot]; exact hpb
    have hpx' : molt_petit.producer_for_slot n x.slot = ok px := by
      rw [molt_petit.producer_for_slot]; exact hpx
    simp only [bind_tc_ok, hpb', hpx']
    have ihtl := key_mono_against_iff n hn slot ki tl
    rw [toModelChain_cons, List.all_cons]
    have hprod_eq : (pb = px) ↔
        (MoltPetit.Model.producerForSlot n.val slot.val =
         MoltPetit.Model.producerForSlot n.val (toModelBlock x).slot) := by
      simp only [MoltPetit.Model.producerForSlot, toModelBlock]
      rw [← hpxv, ← hpbv]
      constructor
      · intro h; subst h; rfl
      · intro h; exact UScalar.eq_of_val_eq h
    by_cases hpeq : pb = px
    · have hpeq_m := hprod_eq.mp hpeq
      by_cases hle : ki ≤ x.key_index
      · have hle_m : ki.val ≤ (toModelBlock x).keyIndex := by
          simp only [toModelBlock]; scalar_tac
        have hhd : decide (MoltPetit.Model.producerForSlot n.val slot.val =
            MoltPetit.Model.producerForSlot n.val (toModelBlock x).slot →
            ki.val ≤ (toModelBlock x).keyIndex) = true := by
          simp [hpeq_m, hle_m]
        simp only [hpeq, ite_true, hle, hhd, Bool.true_and]
        exact ihtl
      · have hle_m : ¬ (ki.val ≤ (toModelBlock x).keyIndex) := by
          simp only [toModelBlock]; scalar_tac
        have hhd : decide (MoltPetit.Model.producerForSlot n.val slot.val =
            MoltPetit.Model.producerForSlot n.val (toModelBlock x).slot →
            ki.val ≤ (toModelBlock x).keyIndex) = false := by
          simp [hpeq_m, hle_m]
        simp [hpeq, hle, hhd]
    · have hpeq_m : ¬ (MoltPetit.Model.producerForSlot n.val slot.val =
          MoltPetit.Model.producerForSlot n.val (toModelBlock x).slot) := fun h => hpeq (hprod_eq.mpr h)
      have hhd : decide (MoltPetit.Model.producerForSlot n.val slot.val =
          MoltPetit.Model.producerForSlot n.val (toModelBlock x).slot →
          ki.val ≤ (toModelBlock x).keyIndex) = true := by
        simp [hpeq_m]
      simp only [hpeq, ite_false, ite_true, hhd, Bool.true_and]
      exact ihtl

theorem key_mono_ok_iff (n : U64) (hn : 0 < n.val) :
    ∀ (c : molt_petit.Chain),
      molt_petit.key_mono_ok n c = ok (MoltPetit.Model.keyMonoOk n.val (toModelChain c))
  | .Nil => by rw [molt_petit.key_mono_ok]; rfl
  | .Cons b tl => by
    rw [molt_petit.key_mono_ok]
    have hka := key_mono_against_iff n hn b.slot b.key_index tl
    have htl := key_mono_ok_iff n hn tl
    simp only [bind_tc_ok, hka]
    rw [toModelChain_cons, MoltPetit.Model.keyMonoOk]
    change (if (List.all (toModelChain tl) fun x =>
        decide (MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot =
          MoltPetit.Model.producerForSlot n.val x.slot →
          (toModelBlock b).keyIndex ≤ x.keyIndex)) = true
      then molt_petit.key_mono_ok n tl else ok false) =
      ok ((List.all (toModelChain tl) fun b' =>
        decide (MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot =
          MoltPetit.Model.producerForSlot n.val b'.slot →
          (toModelBlock b).keyIndex ≤ b'.keyIndex)) &&
        MoltPetit.Model.keyMonoOk n.val (toModelChain tl))
    cases h : List.all (toModelChain tl) fun b' =>
        decide (MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot =
          MoltPetit.Model.producerForSlot n.val b'.slot →
          (toModelBlock b).keyIndex ≤ b'.keyIndex) with
    | false => simp
    | true => simp [htl]

theorem sched_pin_ok_iff (era : U64) (hera : 0 < era.val) :
    ∀ (c : molt_petit.Chain),
      molt_petit.sched_pin_ok era c =
        ok (MoltPetit.Model.schedPinned (fun s => s / era.val) (toModelChain c))
  | .Nil => by rw [molt_petit.sched_pin_ok]; rfl
  | .Cons b tl => by
    rw [molt_petit.sched_pin_ok]
    have hgt : era > 0#u64 := by scalar_tac
    simp only [hgt, ite_true]
    obtain ⟨q, hq, hqv⟩ := u64_div_tot (x := b.slot) (y := era) (by omega)
    simp only [bind_tc_ok, hq]
    have htl := sched_pin_ok_iff era hera tl
    rw [toModelChain_cons, MoltPetit.Model.schedPinned, List.all_cons]
    by_cases hle : q ≤ b.key_index
    · have hle_m : (toModelBlock b).slot / era.val ≤ (toModelBlock b).keyIndex := by
        simp only [toModelBlock]; rw [← hqv]; scalar_tac
      simp [hle, hle_m, htl, MoltPetit.Model.schedPinned]
    · have hle_m : ¬ ((toModelBlock b).slot / era.val ≤ (toModelBlock b).keyIndex) := by
        simp only [toModelBlock]; rw [← hqv]; scalar_tac
      simp [hle, hle_m]

theorem lockstep_from_iff (n : U64) (hn : 0 < n.val) :
    ∀ (ts g : U64) (c : molt_petit.Chain),
      molt_petit.lockstep_from n ts g c =
        ok (MoltPetit.Model.lockstepFrom n.val ts.val g.val (toModelChain c))
  | _, _, .Nil => by rw [molt_petit.lockstep_from]; rfl
  | ts, g, .Cons b tl => by
    rw [molt_petit.lockstep_from]
    obtain ⟨i, hi, hiv⟩ := u64_div_tot (x := ts) (y := n) (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := u64_div_tot (x := b.slot) (y := n) (by omega)
    simp only [bind_tc_ok, hi, hi1]
    have htl := lockstep_from_iff n hn b.slot b.key_index tl
    rw [toModelChain_cons, MoltPetit.Model.lockstepFrom]
    have hg_iff : g ≤ b.key_index ↔ g.val ≤ (toModelBlock b).keyIndex := by
      simp only [toModelBlock]; constructor <;> intro h <;> scalar_tac
    have heq_iff : i = i1 ↔ ts.val / n.val = (toModelBlock b).slot / n.val := by
      simp only [toModelBlock]; rw [← hiv, ← hi1v]
      constructor
      · intro h; subst h; rfl
      · intro h; exact UScalar.eq_of_val_eq h
    by_cases hgle : g ≤ b.key_index
    · have hgle_m := hg_iff.mp hgle
      simp only [hgle, ite_true, hgle_m]
      by_cases hieq : i = i1
      · have hieq_m := heq_iff.mp hieq
        simp only [hieq, ite_true, hieq_m]
        by_cases hkey : g = b.key_index
        · simp only [bind_tc_ok, hkey, ite_true, htl]
          exact congrArg ok (by simp only [toModelBlock, decide_true, Bool.true_and]; rfl)
        · have hkey_m : g.val ≠ (toModelBlock b).keyIndex := by
            simp only [toModelBlock]; intro h; apply hkey; exact UScalar.eq_of_val_eq h
          simp [hkey, hkey_m]
      · have hieq_m := mt heq_iff.mpr hieq
        simp [hieq, hieq_m]
        rw [htl]
        rfl
    · have hgle_m := mt hg_iff.mpr hgle
      simp [hgle, hgle_m]

theorem linksOk_slot_lt : ∀ (b : MoltPetit.Model.Block) (tl : MoltPetit.Model.Chain),
    MoltPetit.Model.linksOk (b :: tl) = true → ∀ x ∈ tl, b.slot < x.slot
  | _, [], _ => fun _ hx => by simp at hx
  | b, y :: ys, hlinks => by
    intro x hx
    rw [MoltPetit.Model.linksOk, Bool.and_eq_true] at hlinks
    have hc := hlinks.1
    simp only [MoltPetit.Model.childOk, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc.2.1
    · exact Nat.lt_trans hc.2.1 (linksOk_slot_lt y ys hlinks.2 x hx)

theorem lockstepFrom_eq_lockstepOk_aux (n : Nat) (hn : 0 < n) :
    ∀ (c : MoltPetit.Model.Chain) (b : MoltPetit.Model.Block),
      MoltPetit.Model.linksOk (b :: c) = true →
      MoltPetit.Model.lockstepFrom n b.slot b.keyIndex c =
        MoltPetit.Model.lockstepOk n (b :: c)
  | [], b, _ => by simp [MoltPetit.Model.lockstepFrom, MoltPetit.Model.lockstepOk]
  | b1 :: tl, b, hlinks => by
    rw [MoltPetit.Model.linksOk, Bool.and_eq_true] at hlinks
    have hchild := hlinks.1
    simp only [MoltPetit.Model.childOk, decide_eq_true_eq] at hchild
    have ih := lockstepFrom_eq_lockstepOk_aux n hn tl b1 hlinks.2
    rw [MoltPetit.Model.lockstepFrom, MoltPetit.Model.lockstepOk, List.all_cons]
    have hslot := linksOk_slot_lt b1 tl hlinks.2
    by_cases hb1 : b.keyIndex ≤ b1.keyIndex ∧ (b.slot / n = b1.slot / n → b.keyIndex = b1.keyIndex)
    · have hb1_rev : (b.slot / n = b1.slot / n → b.keyIndex = b1.keyIndex) ∧ b.keyIndex ≤ b1.keyIndex :=
        ⟨hb1.2, hb1.1⟩
      rw [decide_eq_true hb1, decide_eq_true hb1_rev, Bool.true_and, ih]
      cases hok : MoltPetit.Model.lockstepOk n (b1 :: tl) with
      | false => simp
      | true =>
        simp only [Bool.and_true]
        have hall : (tl.all fun b' =>
            decide ((b.slot / n = b'.slot / n → b.keyIndex = b'.keyIndex) ∧
              b.keyIndex ≤ b'.keyIndex)) = true := by
          rw [List.all_eq_true]
          intro x hx
          rw [decide_eq_true_eq]
          have hlt_b1_x : b1.slot < x.slot := hslot x hx
          rw [MoltPetit.Model.lockstepOk, Bool.and_eq_true, List.all_eq_true] at hok
          have hx_ok := hok.1 x hx
          rw [decide_eq_true_eq] at hx_ok
          refine ⟨?_, Nat.le_trans hb1.1 hx_ok.2⟩
          intro hdiv
          have hmono1 : b.slot / n ≤ b1.slot / n := Nat.div_le_div_right (c := n) (Nat.le_of_lt hchild.2.1)
          have hmono2 : b1.slot / n ≤ x.slot / n := Nat.div_le_div_right (c := n) (Nat.le_of_lt hlt_b1_x)
          have hdiv1 : b.slot / n = b1.slot / n := by omega
          have hdiv2 : b1.slot / n = x.slot / n := by omega
          exact (hb1.2 hdiv1).trans (hx_ok.1 hdiv2)
        rw [hall, Bool.and_true]
    · have hb1_rev : ¬ ((b.slot / n = b1.slot / n → b.keyIndex = b1.keyIndex) ∧ b.keyIndex ≤ b1.keyIndex) :=
        fun ⟨h1, h2⟩ => hb1 ⟨h2, h1⟩
      simp [hb1, hb1_rev]

theorem lockstep_ok_iff (n : U64) (hn : 0 < n.val) (c : molt_petit.Chain)
    (hlinks : MoltPetit.Model.linksOk (toModelChain c) = true) :
    molt_petit.lockstep_ok n c = ok (MoltPetit.Model.lockstepOk n.val (toModelChain c)) := by
  cases c with
  | Nil => rw [molt_petit.lockstep_ok]; rfl
  | Cons b tl =>
    rw [molt_petit.lockstep_ok]
    rw [lockstep_from_iff n hn b.slot b.key_index tl]
    rw [toModelChain_cons] at hlinks ⊢
    exact congrArg ok (lockstepFrom_eq_lockstepOk_aux n.val hn (toModelChain tl) (toModelBlock b) hlinks)

theorem mode_chain_ok_total (n : U64) (hn : 0 < n.val) (mode : molt_petit.SelectMode)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val) (c : molt_petit.Chain) :
    ∃ b : Bool, molt_petit.mode_chain_ok n mode c = ok b := by
  cases mode with
  | Plain => rw [molt_petit.mode_chain_ok]; exact ⟨true, rfl⟩
  | KeyMono => rw [molt_petit.mode_chain_ok, key_mono_ok_iff n hn c]; exact ⟨_, rfl⟩
  | Sched era => rw [molt_petit.mode_chain_ok, sched_pin_ok_iff era (hEra era rfl) c]; exact ⟨_, rfl⟩
  | Lock =>
    rw [molt_petit.mode_chain_ok, key_mono_ok_iff n hn c, bind_tc_ok]
    cases hkm : MoltPetit.Model.keyMonoOk n.val (toModelChain c)
    · exact ⟨false, rfl⟩
    · simp only [ite_true]
      cases c with
      | Nil => rw [molt_petit.lockstep_ok]; exact ⟨true, rfl⟩
      | Cons b tl => rw [molt_petit.lockstep_ok, lockstep_from_iff n hn b.slot b.key_index tl]; exact ⟨_, rfl⟩

theorem mode_chain_ok_iff (n : U64) (hn : 0 < n.val) (mode : molt_petit.SelectMode)
    (rosterGen : Nat → Nat)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (c : molt_petit.Chain)
    (hlinks : MoltPetit.Model.linksOk (toModelChain c) = true) :
    molt_petit.mode_chain_ok n mode c =
      ok ((toModelMode n.val rosterGen mode).chainCheck (toModelChain c)) := by
  cases mode with
  | Plain => rw [molt_petit.mode_chain_ok]; rfl
  | KeyMono =>
    rw [molt_petit.mode_chain_ok]
    exact key_mono_ok_iff n hn c
  | Sched era =>
    rw [molt_petit.mode_chain_ok]
    exact sched_pin_ok_iff era (hEra era rfl) c
  | Lock =>
    rw [molt_petit.mode_chain_ok]
    rw [key_mono_ok_iff n hn c]
    simp only [bind_tc_ok]
    rw [lockstep_ok_iff n hn c hlinks]
    simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3]
    cases MoltPetit.Model.keyMonoOk n.val (toModelChain c) <;>
    cases MoltPetit.Model.lockstepOk n.val (toModelChain c) <;> rfl

/-! ## Certified Chain Validation Equivalence -/

theorem sigs_ok_iff {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
                            (toModelBlock b) s))
    {n : U64} (hn : 0 < n.val) :
    ∀ (sc : molt_petit.SignedChain),
      molt_petit.sigs_ok I n crypto sc =
        ok (MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
  | .SNil => by rw [molt_petit.sigs_ok]; rfl
  | .SCons b s tl => by
    obtain ⟨i, key, hi, hkey, hverify⟩ := hSig n b s hn
    have htl := sigs_ok_iff I crypto sigOps registry hSig hn tl
    rw [molt_petit.sigs_ok]
    simp only [bind_tc_ok, hi, hkey, hverify]
    rw [toModelSignedChain, MoltPetit.Model.sigsOk, List.all_cons, MoltPetit.Model.sigOk]
    cases h : sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
        (toModelBlock b) s with
    | false =>
      have h' : sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot)
          (toModelBlock b).keyIndex) (toModelBlock b) s = false := h
      simp [h']
    | true =>
      have h' : sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot)
          (toModelBlock b).keyIndex) (toModelBlock b) s = true := h
      simp [h', htl, MoltPetit.Model.sigsOk]

theorem links_to_claim_iff (cl : molt_petit.CertClaim) (s1 : molt_petit.Block)
    (hclOv : cl.tip_height.val + 1 ≤ U64.max) :
    molt_petit.links_to_claim cl s1 =
      ok (decide (s1.height.val = cl.tip_height.val + 1 ∧
                  cl.tip_slot.val < s1.slot.val ∧
                  s1.prev.map hashToNat = some (hashToNat cl.tip_id))) := by
  have h1v : (1#u64 : U64).val = 1 := rfl
  obtain ⟨h1, hh1, hh1v⟩ := u64_add_ok (x := cl.tip_height) (y := 1#u64) (by scalar_tac)
  have hh1_eq : h1.val = cl.tip_height.val + 1 := by rw [hh1v, h1v]
  rw [molt_petit.links_to_claim]
  cases hprev : s1.prev with
  | none =>
    by_cases hlt : cl.tip_slot < s1.slot
    · simp [hprev, hlt, hh1]
    · have hlt' : ¬ (cl.tip_slot.val < s1.slot.val) := by scalar_tac
      simp [hprev, hlt, hlt']
  | some pv =>
    simp [hash_eq_iff]
    by_cases hlt : cl.tip_slot < s1.slot
    · have hlt' : cl.tip_slot.val < s1.slot.val := by scalar_tac
      simp [hlt, hlt', hh1]
      by_cases hid : hashToNat pv = hashToNat cl.tip_id
      · simp only [hid, decide_true]
        by_cases heq : s1.height = h1
        · simp [heq, hh1_eq]
        · have heq' : s1.height.val ≠ cl.tip_height.val + 1 := fun h =>
            heq (UScalar.eq_of_val_eq (by rw [hh1_eq]; exact h))
          simp [heq, heq']
      · simp [hid]
    · have hlt' : ¬ (cl.tip_slot.val < s1.slot.val) := by scalar_tac
      simp [hlt, hlt']

theorem validate_suffix_eq {n : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {cl : molt_petit.CertClaim} {sfx : molt_petit.SignedChain} {stripped : molt_petit.Chain}
    (hstrip : toModelChain stripped = MoltPetit.Model.stripSigs (toModelSignedChain sfx))
    (hOv : SuffixNoOverflow n (toModelClaim cl) (toModelSignedChain sfx)) :
    molt_petit.validate_suffix n cl stripped =
      ok (match MoltPetit.Model.stripSigs (toModelSignedChain sfx) with
          | [] => true
          | first :: rest =>
            let c := toModelClaim cl
            decide (first.height = c.tipHeight + 1 ∧
                    c.tipSlot < first.slot ∧
                    first.prev = some c.tipId) &&
            MoltPetit.Model.linksOk (first :: rest) &&
            (match (first :: rest).getLast? with
             | none => true
             | some t =>
               let buf := c.tail ++ (first :: rest)
               let lo := c.tipSlot + 2 - n.val
               let hi := t.slot + 2 - n.val
               (List.range (hi - lo)).all fun d => MoltPetit.Model.windowDense n.val buf (lo + d))) := by
  cases stripped with
  | Nil =>
    rw [molt_petit.validate_suffix]
    simp [← hstrip, toModelChain]
  | Cons s1 tl =>
    have hstrip_cons : MoltPetit.Model.stripSigs (toModelSignedChain sfx) =
        toModelBlock s1 :: toModelChain tl := by
      rw [← hstrip, toModelChain_cons]
    rw [hstrip_cons]
    have hOv_sfx : ∀ b ∈ toModelBlock s1 :: toModelChain tl,
        b.slot + 1 + n.val ≤ U64.max ∧ b.height + 1 ≤ U64.max := by
      intro b hb
      rw [← hstrip_cons] at hb
      simp only [MoltPetit.Model.stripSigs, List.mem_map] at hb
      obtain ⟨sb, hsb, rfl⟩ := hb
      exact hOv.2.2.2.2 sb hsb
    have hclH : cl.tip_height.val + 1 ≤ U64.max := hOv.2.2.1
    have hlink := links_to_claim_iff cl s1 hclH
    have hlinks := links_from_iff tl s1 (hOv_sfx (toModelBlock s1) (by simp)).2
      (fun x hx => (hOv_sfx x (by simp [hx])).2)
    obtain ⟨ts, hts, _⟩ := tip_slot_from_total tl s1.slot
    obtain ⟨tip, htip, htipv⟩ := tip_slot_from_eq_getLast tl s1.slot (toModelBlock s1) rfl hts
    obtain ⟨buf, hbuf⟩ := append_suffix_to_buffer_total cl.tail (.Cons s1 tl)
    have hbufm := append_suffix_corr cl.tail (.Cons s1 tl) hbuf
    rw [toModelChain_cons] at hbufm
    have h2v : (2#u64 : U64).val = 2 := rfl
    obtain ⟨cl2, hcl2, hcl2v⟩ := u64_add_ok (x := cl.tip_slot) (y := 2#u64) (by
      have hts2 : cl.tip_slot.val + 2 ≤ U64.max := hOv.2.1
      scalar_tac)
    have hcl2_eq : cl2.val = cl.tip_slot.val + 2 := by rw [hcl2v, h2v]
    have hlo_tot : ∃ lo : U64,
        molt_petit.suffix_lo n cl.tip_slot = ok lo ∧
        lo.val = cl.tip_slot.val + 2 - n.val := by
      rw [molt_petit.suffix_lo]
      simp only [bind_tc_ok, hcl2]
      by_cases hle : n > cl2
      · refine ⟨0#u64, by simp [hle], ?_⟩
        have h0 : (0#u64 : U64).val = 0 := rfl
        have : cl.tip_slot.val + 2 < n.val := by rw [← hcl2_eq]; scalar_tac
        rw [h0]; omega
      · obtain ⟨lo, hlo, hlov⟩ := u64_sub_ok (x := cl2) (y := n) (by scalar_tac)
        refine ⟨lo, by simp [hle, hlo], ?_⟩
        rw [hlov, hcl2_eq]
    obtain ⟨lo, hlo, hlov⟩ := hlo_tot
    have hbuf_len : (toModelChain buf).length ≤ U64.max := by
      rw [hbufm, List.length_append, ← hstrip_cons, MoltPetit.Model.stripSigs, List.length_map]
      exact hOv.1
    have hbuf_slot : ∀ b ∈ toModelChain buf, b.slot + 1 + n.val ≤ U64.max := by
      intro b hb
      rw [hbufm, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hOv.2.2.2.1 b hb
      · exact (hOv_sfx b hb).1
    have hlo_n : lo.val + n.val ≤ U64.max := by
      have hts2 : cl.tip_slot.val + 2 ≤ U64.max := hOv.2.1
      have := n.hBounds
      rw [hlov]; omega
    have htip_mem : tip ∈ toModelBlock s1 :: toModelChain tl := List.mem_of_getLast? htip
    have hts_1 : ts.val + 1 ≤ U64.max := by
      have := (hOv_sfx tip htip_mem).1
      rw [← htipv]
      omega
    obtain ⟨md, hmd⟩ := matured_dense_tot buf lo ts n hbuf_slot hbuf_len hlo_n hts_1 hnMax
    rw [molt_petit.validate_suffix]
    simp only [bind_tc_ok, hlink]
    rw [htip]
    have hlink_eq : decide (s1.height.val = cl.tip_height.val + 1 ∧ cl.tip_slot.val < s1.slot.val ∧
        s1.prev.map hashToNat = some (hashToNat cl.tip_id)) =
        decide ((toModelBlock s1).height = (toModelClaim cl).tipHeight + 1 ∧
        (toModelClaim cl).tipSlot < (toModelBlock s1).slot ∧
        (toModelBlock s1).prev = some (toModelClaim cl).tipId) := rfl
    rw [hlink_eq]
    by_cases h1 : (toModelBlock s1).height = (toModelClaim cl).tipHeight + 1 ∧
        (toModelClaim cl).tipSlot < (toModelBlock s1).slot ∧
        (toModelBlock s1).prev = some (toModelClaim cl).tipId
    · simp only [h1, and_self, decide_true, ite_true, bind_tc_ok, hlinks]
      by_cases h2 : MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl) = true
      · simp only [h2, ite_true, hts, hbuf, hlo, hmd, bind_tc_ok]
        cases md with
        | true =>
          apply congrArg ok
          symm
          simp only [and_self, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
            MoltPetit.Model.windowDense, decide_eq_true_eq]
          intro d hd
          have hvs : molt_petit.validate_suffix n cl (.Cons s1 tl) = ok true := by
            rw [molt_petit.validate_suffix]
            simp only [bind_tc_ok, hlink, hlink_eq, h1, and_self, decide_true,
              ite_true, hlinks, h2, hts, hbuf, hlo, hmd]
          obtain ⟨_, _, hdense⟩ := validate_suffix_sound htip hvs
          apply hdense ((toModelClaim cl).tipSlot + 2 - n.val + d)
          · omega
          · rw [htipv]; omega
        | false =>
          apply congrArg ok
          symm
          simp only [and_self, decide_true, Bool.true_and]
          by_contra hne
          have hrhs : (List.range (tip.slot + 2 - n.val - ((toModelClaim cl).tipSlot + 2 - n.val))).all
              (fun d => MoltPetit.Model.windowDense n.val
                ((toModelClaim cl).tail ++ toModelBlock s1 :: toModelChain tl)
                ((toModelClaim cl).tipSlot + 2 - n.val + d)) = true := by
            cases h : (List.range (tip.slot + 2 - n.val - ((toModelClaim cl).tipSlot + 2 - n.val))).all
              (fun d => MoltPetit.Model.windowDense n.val
                ((toModelClaim cl).tail ++ toModelBlock s1 :: toModelChain tl)
                ((toModelClaim cl).tipSlot + 2 - n.val + d)) with
            | true => rfl
            | false => simp [h] at hne
          simp only [List.all_eq_true, List.mem_range, MoltPetit.Model.windowDense, decide_eq_true_eq] at hrhs
          have hcomp := matured_dense_complete_u64 (c := buf) (lo := lo) (t := ts) (n := n)
            hbuf_slot hbuf_len hlo_n hts_1 hnMax (fun u hlo_u hu_ts => by
              rw [hbufm]
              have hd : u - ((toModelClaim cl).tipSlot + 2 - n.val) <
                  tip.slot + 2 - n.val - ((toModelClaim cl).tipSlot + 2 - n.val) := by
                have : lo.val = (toModelClaim cl).tipSlot + 2 - n.val := hlov
                have : tip.slot = ts.val := htipv
                omega
              have := hrhs _ hd
              have hsub : (toModelClaim cl).tipSlot + 2 - n.val +
                  (u - ((toModelClaim cl).tipSlot + 2 - n.val)) = u := by
                have : lo.val = (toModelClaim cl).tipSlot + 2 - n.val := hlov
                omega
              rw [hsub] at this
              exact this)
          rw [hcomp] at hmd
          cases hmd
      · have h2f : MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl) = false := by
          cases h : MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl) <;> simp_all
        simp [h2f]
    · simp [h1]

end Rust
