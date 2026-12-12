import MoltPetit.Model.LivenessSync
import MoltPetit.Results.Results
import MoltPetit.Model.KeyRotationLiveness

/-!
# A synchronous execution exists: the `_sync` liveness results are not vacuous

The synchronous liveness results (`liveness_global_sync`, `production_liveness_sync` and
the other `_sync` forms) all assume a `SyncExecution n bad`. If no such execution existed,
they would hold vacuously, and no build or axiom check would notice.

This file builds one: `W : SyncExecution 4 (fun _ => False)`. It has a single honest node,
and one block in every slot. The chain at the end of slot `t` is `blk 0, …, blk t`, where
`blk 0` is the genesis block and `blk (k + 1)` is the honest successor of `blk k` in slot
`k + 1`. Then `production_liveness_sync_nonvacuous` applies `production_liveness_sync` at
`W`, slot 1, so its hypotheses `hn`, `exec`, `hBudget`, `hSlot`, `hHon`, `hp`, `hChain`,
`hTipEq` and `hMine` hold together.

The side hypotheses of the signed, key-rotation, schedule and lockstep `_sync` forms
(`hSig`, `hValid`, `hValidK`, `hFloor`, `hSched`, `hGen`) are instantiated too, at slot 1,
together with `hChain` (the `_nonvacuous` theorems at the end of this file). They use a
correct-only signature scheme (`verify` is always true; `SigCorrect` has no unforgeability
field), and every key index is 0, so key rotation is not exercised.
-/

namespace MoltPetit.Model
namespace LivenessSyncWitness

/-- The witness blocks: the genesis block in slot 0, then one block per slot. -/
def blk : Nat → Block
  | 0 => genesisBlock 0
  | k + 1 => nextBlock (k + 1) (k + 1) 0 0 (blk k)

theorem blk_slot : ∀ k, (blk k).slot = k
  | 0 => rfl
  | _ + 1 => rfl

theorem blk_id : ∀ k, (blk k).id = k
  | 0 => rfl
  | _ + 1 => rfl

theorem blk_height : ∀ k, (blk k).height = k
  | 0 => rfl
  | k + 1 => by
    change (blk k).height + 1 = k + 1
    rw [blk_height k]

theorem blk_prev_succ (k : Nat) : (blk (k + 1)).prev = some k := by
  change some (blk k).id = some k
  rw [blk_id k]

theorem childOk_blk (m : Nat) : childOk (blk m) (blk (m + 1)) = true := by
  simp [childOk, blk_height, blk_slot, blk_prev_succ, blk_id]

/-- `seg m k` is `blk m, …, blk (m + k - 1)`. -/
def seg : Nat → Nat → List Block
  | _, 0 => []
  | m, k + 1 => blk m :: seg (m + 1) k

/-- The honest chain at the end of slot `t`: `blk 0, …, blk t`. -/
def chainOf (t : Nat) : Chain := seg 0 (t + 1)

/-- The honest chain at the start of slot `t`: the chain at the end of slot `t - 1`. -/
def preC : Nat → Chain
  | 0 => chainOf 0
  | t + 1 => chainOf t

/-- The slot record: slot `s` holds exactly `blk s`. -/
def wRecord : SlotRecord := fun s => {blk s}

theorem seg_length : ∀ k m, (seg m k).length = k
  | 0, _ => rfl
  | k + 1, m => by
    change (seg (m + 1) k).length + 1 = k + 1
    rw [seg_length k (m + 1)]

theorem seg_succ : ∀ k m, seg m (k + 1) = seg m k ++ [blk (m + k)]
  | 0, _ => rfl
  | k + 1, m => by
    change blk m :: seg (m + 1) (k + 1) = blk m :: (seg (m + 1) k ++ [blk (m + (k + 1))])
    rw [seg_succ k (m + 1), show m + 1 + k = m + (k + 1) by omega]

theorem mem_seg : ∀ k m (B : Block), B ∈ seg m k → ∃ j, B = blk j
  | 0, _, _, h => by simp [seg] at h
  | k + 1, m, B, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨m, h⟩
    · exact mem_seg k (m + 1) B h

theorem links_seg : ∀ k m, linksOk (seg m k) = true
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, m => by
    change (childOk (blk m) (blk (m + 1)) && linksOk (seg (m + 1) (k + 1))) = true
    rw [links_seg (k + 1) (m + 1), childOk_blk]
    rfl

/-- Lower bound on the blocks of `seg m k` in the window `[u, u + 4)`. -/
theorem seg_count (u : Nat) : ∀ k m,
    min (m + k) (u + 4) - max m u ≤ ((seg m k).filter (blockInWindow u 4)).length
  | 0, m => by omega
  | k + 1, m => by
    have ih := seg_count u k (m + 1)
    change min (m + (k + 1)) (u + 4) - max m u
      ≤ ((blk m :: seg (m + 1) k).filter (blockInWindow u 4)).length
    rw [List.filter_cons]
    by_cases h : u ≤ m ∧ m < u + 4
    · have hb : blockInWindow u 4 (blk m) = true := by
        simp only [blockInWindow, blk_slot, decide_eq_true_eq]
        exact h
      rw [if_pos hb, List.length_cons]
      omega
    · have hb : blockInWindow u 4 (blk m) = false := by
        simp only [blockInWindow, blk_slot, decide_eq_false_iff_not]
        exact h
      rw [if_neg (by rw [hb]; decide)]
      omega

theorem chainOf_length (t : Nat) : (chainOf t).length = t + 1 := seg_length (t + 1) 0

theorem chainOf_length_pos (t : Nat) : 1 ≤ (chainOf t).length := by
  rw [chainOf_length]
  omega

theorem chainOf_succ (r : Nat) : chainOf (r + 1) = chainOf r ++ [blk (r + 1)] := by
  change seg 0 (r + 1 + 1) = seg 0 (r + 1) ++ [blk (r + 1)]
  rw [seg_succ (r + 1) 0, Nat.zero_add]

theorem chainOf_getLast (t : Nat) : (chainOf t).getLast? = some (blk t) := by
  change (seg 0 (t + 1)).getLast? = some (blk t)
  rw [seg_succ t 0]
  simp

theorem chainOf_tip (t : Nat) : tipSlotD (chainOf t) = t := by
  simp [tipSlotD, chainOf_getLast, blk_slot]

theorem chainOf_dense (t : Nat) : maturedWindowsDense 4 (chainOf t) t = true := by
  unfold maturedWindowsDense
  rw [List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  show windowDense 4 (chainOf t) u = true
  have hc := seg_count u (t + 1) 0
  unfold windowDense windowCount
  rw [decide_eq_true_eq]
  change 3 ≤ ((seg 0 (t + 1)).filter (blockInWindow u 4)).length
  omega

theorem validChain_of (n : Nat) (g : Block) (rest : List Block) (tip : Block)
    (hlast : (g :: rest).getLast? = some tip)
    (h1 : genesisOk g = true) (h2 : linksOk (g :: rest) = true)
    (h3 : maturedWindowsDense n (g :: rest) tip.slot = true) :
    validChain n (g :: rest) = true := by
  simp only [validChain, hlast, h1, h2, h3, Bool.and_self]

/-- Lemma V: every witness chain passes the validator. -/
theorem chainOf_valid (t : Nat) : validChain 4 (chainOf t) = true :=
  validChain_of 4 (blk 0) (seg 1 t) (blk t) (chainOf_getLast t) rfl (links_seg (t + 1) 0)
    (by rw [blk_slot]; exact chainOf_dense t)

theorem chainOf_inRec (t : Nat) : ChainInRecord wRecord (chainOf t) := by
  intro k B h
  obtain ⟨j, rfl⟩ := mem_seg (t + 1) 0 B (List.mem_iff_getElem?.mpr ⟨k, h⟩)
  rw [blk_slot]
  exact Finset.mem_singleton_self (blk j)

theorem preC_length_lt : ∀ s, 1 ≤ s → (preC s).length < (chainOf s).length
  | 0, h => absurd h (by decide)
  | s + 1, _ => by
    change (chainOf s).length < (chainOf (s + 1)).length
    rw [chainOf_length, chainOf_length]
    omega

theorem delivery (s : Nat) (hs : 1 ≤ s) (b : Block) :
    (chainOf s).length = (preC s ++ [b]).length ∧ s ≤ tipSlotD (chainOf s) := by
  refine ⟨?_, (chainOf_tip s).ge⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  change (chainOf (r + 1)).length = (chainOf r ++ [b]).length
  simp [chainOf_length]

/-- The minimum honest chain length at the end of slot `s` is `s + 1`. -/
theorem minHonestHeight_W (s : Nat) :
    @minHonestHeight Unit ⟨()⟩ (fun _ t => chainOf t) s = s + 1 := by
  have hset : { h : Nat | ∃ _ : Unit, (chainOf s).length = h } = {s + 1} := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, chainOf_length]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨(), rfl⟩
  change sInf { h : Nat | ∃ _ : Unit, (chainOf s).length = h } = s + 1
  rw [hset, csInf_singleton]

theorem height_inv (s : Nat) (B : Block) (hB : B ∈ wRecord s) :
    B.height + 1 ≤ @minHonestHeight Unit ⟨()⟩ (fun _ t => chainOf t) s := by
  have hB' : B = blk s := Finset.mem_singleton.mp hB
  subst hB'
  exact le_of_eq (by rw [minHonestHeight_W, blk_height])

theorem record_from_pre (s : Nat) (hs : 1 ≤ s) (B : Block) (hB : B ∈ wRecord s) :
    ∃ newId ch ki, produceBlock? 4 (producerForSlot 4 s) s newId ch ki (preC s) = some B := by
  have hB' : B = blk s := Finset.mem_singleton.mp hB
  subst hB'
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  refine ⟨r + 1, 0, 0, ?_⟩
  change produceBlock? 4 (producerForSlot 4 (r + 1)) (r + 1) (r + 1) 0 0 (chainOf r)
    = some (blk (r + 1))
  unfold produceBlock?
  rw [if_pos rfl, chainOf_getLast r]
  change (if validChain 4 (chainOf r ++ [blk (r + 1)]) = true then some (blk (r + 1)) else none)
    = some (blk (r + 1))
  rw [← chainOf_succ r, if_pos (chainOf_valid (r + 1))]

/-- The witness synchronous execution: `n = 4`, no Byzantine slot, one honest node. -/
def W : SyncExecution 4 (fun _ => False) where
  Honest := Unit
  honestNonempty := ⟨()⟩
  honestOf := fun _ => some ()
  honest_mapped := fun _ _ _ => ⟨(), rfl⟩
  genesisId := 0
  preChain := fun _ t => preC t
  postChain := fun _ t => chainOf t
  record := wRecord
  init_post := fun _ =>
    ⟨chainOf_valid 0, (chainOf_tip 0).le, chainOf_length_pos 0, chainOf_inRec 0⟩
  genesis_rec := Finset.mem_singleton_self (blk 0)
  head_genesis := fun _ _ => ⟨rfl, rfl⟩
  post_valid := fun _ t => ⟨chainOf_valid t, (chainOf_tip t).le, chainOf_inRec t⟩
  pre_step := fun _ t =>
    ⟨chainOf_valid t, (chainOf_tip t).le.trans (Nat.le_succ t), chainOf_inRec t,
      Or.inr ⟨rfl, le_refl _⟩⟩
  pre_to_post := fun _ s hs => Or.inl (preC_length_lt s hs)
  honest_delivery := fun s _ b _ _ _ hs _ _ _ _ => Or.inr (delivery s hs b)
  honest_height_invariant := fun s _ B hB => height_inv s B hB
  honestSlotsUnique := by
    intro s _ B B' hB hB'
    exact (Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hB').symm
  idInjective := by
    intro s t B B' hB hB' hid
    have h1 : B = blk s := Finset.mem_singleton.mp hB
    have h2 : B' = blk t := Finset.mem_singleton.mp hB'
    subst h1
    subst h2
    rw [blk_id, blk_id] at hid
    subst hid
    rfl
  pre_honest_strict := fun _ t _ => (chainOf_tip t).le
  honest_record_from_pre := fun s _ B hs _ _ hB => record_from_pre s hs B hB

/-- No Byzantine slot, so the liveness budget holds. -/
theorem budgetW : ByzantineBoundedG (livenessBudget 4) 4 (fun _ => False) := by
  intro u
  simp [badSlotsIn]

/-- `production_liveness_sync` applies at `W`, slot 1: its hypotheses can hold together. -/
theorem production_liveness_sync_nonvacuous :
    produceBlock? 4 1 1 1 0 0 [blk 0] = some (nextBlock 1 1 0 0 (blk 0)) :=
  production_liveness_sync (n := 4) (me := 1) (slot := 1) (newId := 1) (contentsHash := 0)
    (keyIndex := 0) (bad := fun _ => False) (c := [blk 0]) (tip := blk 0)
    (by decide) W budgetW (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl

/-- A correct-only signature scheme: `verify` always accepts. -/
def opsT : SigOps Unit Unit Unit where
  sign _ _ := ()
  verify _ _ _ := true

/-- The witness key registry: every public key is `()`. -/
def regT : KeyRegistry Unit := fun _ _ => ()

/-- The witness key pairs: every secret key is `()`. -/
def kpT : Nat → Nat → Unit := fun _ _ => ()

/-- `opsT` is correct for `regT` and `kpT`, outright. -/
def sigCorrectT : SigCorrect 4 opsT regT kpT := ⟨fun _ _ _ _ _ => rfl⟩

/-- The signed chain before slot 1: `blk 0` with the unit signature. -/
def sc0 : SignedChain Unit := [⟨blk 0, ()⟩]

/-- `liveness_produce_blockK_sync` applies at `W`, slot 1, key index 0. -/
theorem liveness_produce_blockK_sync_nonvacuous :
    produceBlock? 4 1 1 1 0 0 [blk 0] = some (nextBlock 1 1 0 0 (blk 0)) ∧
    validChainK 4 ([blk 0] ++ [nextBlock 1 1 0 0 (blk 0)]) = true :=
  liveness_produce_blockK_sync (n := 4) (me := 1) (slot := 1) (newId := 1) (contentsHash := 0)
    (keyIndex := 0) (bad := fun _ => False) (c := [blk 0]) (tip := blk 0)
    (by decide) W budgetW
    (by
      rw [validChainK, Bool.and_eq_true]
      exact ⟨chainOf_valid 0, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl (by decide)

/-- `liveness_produce_signed_blockK_sync` applies at `W`, slot 1, with `opsT`. -/
theorem liveness_produce_signed_blockK_sync_nonvacuous :
    produceSignedBlock? 4 1 1 1 0 0 opsT regT (kpT 1 0) sc0 =
      some ⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩ ∧
    validSignedChainK 4 opsT regT
      (sc0 ++ [⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩])
        = true :=
  liveness_produce_signed_blockK_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (ops := opsT) (registry := regT) (keyPair := kpT)
    (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W sigCorrectT budgetW
    (by
      rw [validSignedChainK, Bool.and_eq_true, validChainK, Bool.and_eq_true]
      exact ⟨rfl, chainOf_valid 0, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl (by decide)

/-- `sched_liveness_produce_block_sync` applies at `W`, slot 1, schedule 0. -/
theorem sched_liveness_produce_block_sync_nonvacuous :
    produceBlock? 4 1 1 1 0 0 (stripSigs sc0) = some (nextBlock 1 1 0 0 (blk 0)) ∧
    validSignedChainSched 4 (fun _ => 0) opsT regT
      (sc0 ++ [⟨nextBlock 1 1 0 0 (blk 0), ()⟩]) = true :=
  sched_liveness_produce_block_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (schedule := fun _ => 0) (ops := opsT)
    (registry := regT) (sig := ()) (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W budgetW
    (by
      rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨rfl, chainOf_valid 0⟩, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl (le_refl 0) rfl

/-- `sched_liveness_produce_signed_block_sync` applies at `W`, slot 1, schedule 0. -/
theorem sched_liveness_produce_signed_block_sync_nonvacuous :
    produceSignedBlock? 4 1 1 1 0 0 opsT regT (kpT 1 0) sc0 =
      some ⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩ ∧
    validSignedChainSched 4 (fun _ => 0) opsT regT
      (sc0 ++ [⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩])
        = true :=
  sched_liveness_produce_signed_block_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (schedule := fun _ => 0) (ops := opsT)
    (registry := regT) (keyPair := kpT) (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W sigCorrectT budgetW
    (by
      rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨rfl, chainOf_valid 0⟩, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl (le_refl 0)

/-- `lockstep_liveness_produce_block_sync` applies at `W`, slot 1, key index 0. -/
theorem lockstep_liveness_produce_block_sync_nonvacuous :
    produceBlock? 4 1 1 1 0 0 (stripSigs sc0) = some (nextBlock 1 1 0 0 (blk 0)) ∧
    validSignedChainLock 4 opsT regT (sc0 ++ [⟨nextBlock 1 1 0 0 (blk 0), ()⟩]) = true :=
  lockstep_liveness_produce_block_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (ops := opsT) (registry := regT) (sig := ())
    (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W budgetW
    (by
      rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true, validChainK, Bool.and_eq_true]
      exact ⟨⟨rfl, chainOf_valid 0, rfl⟩, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl
    (fun b hb => by
      simp only [sc0, stripSigs, List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact ⟨le_refl 0, fun _ => rfl⟩)
    rfl

/-- `lockstep_liveness_produce_signed_block_sync` applies at `W`, slot 1, with `opsT`. -/
theorem lockstep_liveness_produce_signed_block_sync_nonvacuous :
    produceSignedBlock? 4 1 1 1 0 0 opsT regT (kpT 1 0) sc0 =
      some ⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩ ∧
    validSignedChainLock 4 opsT regT
      (sc0 ++ [⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩])
        = true :=
  lockstep_liveness_produce_signed_block_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (ops := opsT) (registry := regT) (keyPair := kpT)
    (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W sigCorrectT budgetW
    (by
      rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true, validChainK, Bool.and_eq_true]
      exact ⟨⟨rfl, chainOf_valid 0, rfl⟩, rfl⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl
    (fun b hb => by
      simp only [sc0, stripSigs, List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact ⟨le_refl 0, fun _ => rfl⟩)

/-- `liveness_produce_signed_block_sync` applies at `W`, slot 1, with `opsT`. -/
theorem liveness_produce_signed_block_sync_nonvacuous :
    produceSignedBlock? 4 1 1 1 0 0 opsT regT (kpT 1 0) sc0 =
      some ⟨nextBlock 1 1 0 0 (blk 0), opsT.sign (kpT 1 0) (nextBlock 1 1 0 0 (blk 0))⟩ :=
  liveness_produce_signed_block_sync (n := 4) (me := 1) (slot := 1) (newId := 1)
    (contentsHash := 0) (keyIndex := 0) (ops := opsT) (registry := regT) (keyPair := kpT)
    (bad := fun _ => False) (sc := sc0) (tip := blk 0)
    (by decide) W sigCorrectT budgetW
    (by
      rw [validSignedChain, Bool.and_eq_true]
      exact ⟨rfl, chainOf_valid 0⟩)
    (le_refl 1) (fun h => h) (p := ()) rfl rfl rfl rfl

end LivenessSyncWitness
end MoltPetit.Model
