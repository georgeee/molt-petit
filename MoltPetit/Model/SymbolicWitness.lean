import Spec.SymbolicCrypto
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.LivenessSyncRun

/-!
# Non-Vacuity Witnesses for the Symbolic Crypto Layer (`WP4`)

Provides both non-vacuity witnesses from the symbolic-crypto design:
1. `symTwoBlockExec`: minimal 2-block `SymbolicExecution` over `H`-image ids,
   witnessing `toSigningExecutionOn`, `toChainOrder`, `sym_hbridge_nonGen`,
   `symbolic_exposure_agreement_on`, and `symbolic_no_early_signing`.
2. `symWitnessPlain`: full `SymbolicSyncRun 4 (ModeSpec.plain 4) 2` lifting
   `RunWitness.witnessPlain` (`n = 4, K = 4, σ_t = δ_t = d_net = 1, Δ = 2`,
   Byzantine slots `s % 4 = 3`) to `H`-image block identifiers, discharging every
   symbolic premise (`hAdmFormed`, `hValidEv`, `hRecvPreSigned`, `hRecvPostSigned`,
   `hCustody`, `hHonestProd`, and all `TimedSyncRun` pass-through fields) and
   composing via `toTimedSyncRun` into `TimedSyncRun 4 (ModeSpec.plain 4) 2` and
   `symbolic_sync_run_nonvacuous`.
-/

namespace MoltPetit.Model

/-! ## Shared Dolev-Yao Preimage Derivability Helper -/

private lemma derivable_optNatTerm (pub : Set SymTerm) (o : Option Nat) :
    Derivable pub (optNatTerm o) := by
  cases o with
  | none => exact Derivable.none
  | some v => exact Derivable.some (Derivable.nat v)

private lemma derivable_blockPreimage_hash {pub : Set SymTerm} (B : Block) {s : SymTerm}
    (hs : s ∈ pub) : Derivable pub (.hash (blockPreimage B s)) := by
  refine Derivable.hash (Derivable.pair (Derivable.nat 1)
    (Derivable.pair (Derivable.nat B.slot)
      (Derivable.pair (Derivable.nat B.height)
        (Derivable.pair (derivable_optNatTerm pub B.prev)
          (Derivable.pair (Derivable.pub hs)
            (Derivable.pair (Derivable.nat B.contentsHash) (Derivable.nat B.keyIndex)))))))

private lemma blockPreimage_with_id (B : Block) (n : Nat) (s : SymTerm) :
    blockPreimage { B with id := n } s = blockPreimage B s := rfl

/-! ## Witness 1: Minimal Two-Block `SymbolicExecution` + `hbridge` (`symTwoBlockExec`) -/

section TwoBlockWitness

def twoG : Block := genesisBlock (mkGenesisId 0)

def twoSigG : SymTerm :=
  .sig (symKeyOf 1 twoG).1 (symKeyOf 1 twoG).2
    (.hash (genesisPreimage 0 twoG)) 0

private def twoRawB1 : Block :=
  { slot := 1, height := 1, prev := some twoG.id, id := 0, contentsHash := 0, keyIndex := 0 }

def twoIdT1 : SymTerm := .hash (blockPreimage twoRawB1 twoSigG)

def twoB1 : Block := { twoRawB1 with id := termToNat twoIdT1 }

def twoSig1 : SymTerm :=
  .sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2 twoIdT1 0

private def twoRawB2 : Block :=
  { slot := 2, height := 2, prev := some twoB1.id, id := 0, contentsHash := 0, keyIndex := 0 }

def twoIdT2 : SymTerm := .hash (blockPreimage twoRawB2 twoSig1)

def twoB2 : Block := { twoRawB2 with id := termToNat twoIdT2 }

def twoEv1 : SymEvent :=
  { key := symKeyOf 1 twoB1, msg := twoIdT1, rand := 0, honest := true }

def twoEv2 : SymEvent :=
  { key := symKeyOf 1 twoB2, msg := twoIdT2, rand := 0, honest := true }

def twoEvents : Nat → List SymEvent
  | 1 => [twoEv1]
  | 2 => [twoEv2]
  | _ => []

def twoAdm : Block → Prop := fun B => B = twoB1 ∨ B = twoB2

private lemma twoB1_idTerm_eq :
    SymTerm.hash (blockPreimage twoB1 twoSigG) = twoIdT1 :=
  congrArg SymTerm.hash (blockPreimage_with_id twoRawB1 (termToNat twoIdT1) twoSigG)

private lemma twoB2_idTerm_eq :
    SymTerm.hash (blockPreimage twoB2 twoSig1) = twoIdT2 :=
  congrArg SymTerm.hash (blockPreimage_with_id twoRawB2 (termToNat twoIdT2) twoSig1)

lemma twoB1_id_eq :
    twoB1.id = termToNat (SymTerm.hash (blockPreimage twoB1 twoSigG)) := by
  simp only [twoB1]
  exact congrArg termToNat twoB1_idTerm_eq.symm

lemma twoB2_id_eq :
    twoB2.id = termToNat (SymTerm.hash (blockPreimage twoB2 twoSig1)) := by
  simp only [twoB2]
  exact congrArg termToNat twoB2_idTerm_eq.symm

private lemma twoIdT1_def : twoIdT1 = .hash (blockPreimage twoRawB1 twoSigG) := rfl
private lemma twoIdT2_def : twoIdT2 = .hash (blockPreimage twoRawB2 twoSig1) := rfl
private lemma msgDigest_hash_w (t : SymTerm) :
    msgDigest (.hash t) = Option.some (termToNat (.hash t)) := rfl

lemma twoB1_id_val : twoB1.id = termToNat twoIdT1 := by simp only [twoB1]
lemma twoB2_id_val : twoB2.id = termToNat twoIdT2 := by simp only [twoB2]

lemma msgDigest_twoIdT1 : msgDigest twoIdT1 = Option.some twoB1.id := by
  rw [twoB1_id_val, twoIdT1_def, msgDigest_hash_w]

lemma msgDigest_twoIdT2 : msgDigest twoIdT2 = Option.some twoB2.id := by
  rw [twoB2_id_val, twoIdT2_def, msgDigest_hash_w]

private lemma twoB1_formed : SymFormedTerm (symKeyOf 1) 0 twoG twoB1 twoIdT1 := by
  have hG := SymFormedTerm.genesis (keyOf := symKeyOf 1) (gidSeed := 0) (G := twoG) rfl rfl
  have hDig : msgDigest (.hash (genesisPreimage 0 twoG)) = Option.some twoG.id := rfl
  have hPrev : twoB1.prev = Option.some twoG.id := rfl
  have hSigG : twoSigG =
      SymTerm.sig (symKeyOf 1 twoG).1 (symKeyOf 1 twoG).2
        (.hash (genesisPreimage 0 twoG)) 0 := rfl
  have hId : twoB1.id = termToNat (SymTerm.hash (blockPreimage twoB1
      (SymTerm.sig (symKeyOf 1 twoG).1 (symKeyOf 1 twoG).2
        (.hash (genesisPreimage 0 twoG)) 0))) := by
    rw [← hSigG]
    exact twoB1_id_eq
  rw [← twoB1_idTerm_eq]
  exact SymFormedTerm.step hG hDig hPrev hId

private lemma twoB2_formed : SymFormedTerm (symKeyOf 1) 0 twoG twoB2 twoIdT2 := by
  have hDig : msgDigest twoIdT1 = Option.some twoB1.id := rfl
  have hPrev : twoB2.prev = Option.some twoB1.id := rfl
  have hSig1 : twoSig1 =
      SymTerm.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2 twoIdT1 0 := rfl
  have hId : twoB2.id = termToNat (SymTerm.hash (blockPreimage twoB2
      (SymTerm.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2 twoIdT1 0))) := by
    rw [← hSig1]
    exact twoB2_id_eq
  rw [← twoB2_idTerm_eq]
  exact SymFormedTerm.step twoB1_formed hDig hPrev hId

private lemma twoEvents_get_1 (k : Fin (twoEvents 1).length) :
    k.val = 0 ∧ (twoEvents 1)[k] = twoEv1 := by
  rcases k with ⟨k, hkLt⟩
  have hk : k = 0 := Nat.lt_one_iff.mp hkLt
  subst hk
  exact ⟨rfl, rfl⟩

private lemma twoEvents_get_2 (k : Fin (twoEvents 2).length) :
    k.val = 0 ∧ (twoEvents 2)[k] = twoEv2 := by
  rcases k with ⟨k, hkLt⟩
  have hk : k = 0 := Nat.lt_one_iff.mp hkLt
  subst hk
  exact ⟨rfl, rfl⟩

-- Prop-field proofs kept separate so ids are never evaluated.
private lemma twoExec_hGFormed :
    twoG.prev = Option.none ∧
    twoG.id = termToNat (SymTerm.hash (genesisPreimage 0 twoG)) :=
  ⟨rfl, rfl⟩

private lemma twoExec_hAdm :
    ∀ ⦃B : Block⦄, twoAdm B → SymFormed (symKeyOf 1) 0 twoG B := by
  rintro B (rfl | rfl)
  · exact ⟨twoIdT1, twoB1_formed⟩
  · exact ⟨twoIdT2, twoB2_formed⟩

private lemma twoSig1_eq_ev1 : twoSig1 = twoEv1.sigTerm := rfl

private lemma block_eq_of_fields_w {a b : Block}
    (h1 : a.slot = b.slot) (h2 : a.height = b.height) (h3 : a.prev = b.prev)
    (h4 : a.id = b.id) (h5 : a.contentsHash = b.contentsHash) (h6 : a.keyIndex = b.keyIndex) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma optNatTerm_inj_w : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_eq_w {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_inj_w hPrev, hp, hCh, hKi⟩

private lemma twoEv1_signs_iff (B : Block) :
    EventSignsBlock (symKeyOf 1) twoEv1 B ↔ B = twoB1 := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    change msgDigest twoIdT1 = Option.some B.id at hDig
    rw [msgDigest_twoIdT1, Option.some.injEq] at hDig
    have hIdEq : B.id = twoB1.id := hDig.symm
    have hPreEq := SymTerm.hash.inj (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB1_id_eq)))
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_w hPreEq
    exact block_eq_of_fields_w h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    exact ⟨rfl, twoSigG, twoB1_id_eq, msgDigest_twoIdT1⟩

private lemma twoEv2_signs_iff (B : Block) :
    EventSignsBlock (symKeyOf 1) twoEv2 B ↔ B = twoB2 := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    change msgDigest twoIdT2 = Option.some B.id at hDig
    rw [msgDigest_twoIdT2, Option.some.injEq] at hDig
    have hIdEq : B.id = twoB2.id := hDig.symm
    have hPreEq := SymTerm.hash.inj (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB2_id_eq)))
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_w hPreEq
    exact block_eq_of_fields_w h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    exact ⟨rfl, twoSig1, twoB2_id_eq, msgDigest_twoIdT2⟩

private lemma twoExec_hValidEv :
    ∀ (r : Nat) (k : Fin (twoEvents r).length),
      SymEventValid twoEvents (symKeyOf 1) 0 0 twoG r k := by
  intro r k
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    obtain ⟨hk, hEv⟩ := twoEvents_get_1 k
    dsimp only [SymEventValid]
    rw [hEv, hk]
    have hs : twoSigG ∈ publishedBefore twoEvents (symKeyOf 1) 0 0 twoG 1 0 :=
      Or.inl (Or.inr rfl)
    exact derivable_blockPreimage_hash twoRawB1 hs
  | 2 =>
    obtain ⟨hk, hEv⟩ := twoEvents_get_2 k
    dsimp only [SymEventValid]
    rw [hEv, hk]
    have hEvMem : twoEv1 ∈ twoEvents 1 := List.mem_singleton.mpr rfl
    have hs : twoSig1 ∈ publishedBefore twoEvents (symKeyOf 1) 0 0 twoG 2 0 :=
      Or.inr (Or.inl ⟨1, by omega, twoEv1, hEvMem, twoSig1_eq_ev1⟩)
    exact derivable_blockPreimage_hash twoRawB2 hs
  | _ + 3 => exact Fin.elim0 k

private lemma twoExec_hPreKnow :
    HashPreimageKnowledge twoAdm twoEvents (symKeyOf 1) 0 0 twoG := by
  intro r k v t hm
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_1 k
    rw [hEv] at hm
    cases hm
  | 2 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_2 k
    rw [hEv] at hm
    cases hm
  | _ + 3 => exact Fin.elim0 k

private lemma twoExec_hCustody :
    ∀ (r : Nat) (k : Fin (twoEvents r).length) (B : Block),
      let ev := (twoEvents r)[k]
      EventSignsBlock (symKeyOf 1) ev B → twoAdm B →
        (ev.honest = true ∧ ¬ (fun _ _ => False) B.slot r) ∨
        (ev.honest = false ∧ (fun _ _ => False) B.slot r) := by
  intro r k B
  dsimp only
  intro _ _
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_1 k
    rw [hEv]
    exact Or.inl ⟨rfl, not_false⟩
  | 2 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_2 k
    rw [hEv]
    exact Or.inl ⟨rfl, not_false⟩
  | _ + 3 => exact Fin.elim0 k

private lemma twoExec_hHonOnce :
    ∀ (r r' : Nat) (k : Fin (twoEvents r).length) (k' : Fin (twoEvents r').length) (B B' : Block),
      let e₁ := (twoEvents r)[k]
      let e₂ := (twoEvents r')[k']
      EventSignsBlock (symKeyOf 1) e₁ B → EventSignsBlock (symKeyOf 1) e₂ B' →
      twoAdm B → twoAdm B' →
      e₁.honest = true → e₂.honest = true →
      B.slot = B'.slot → B = B' := by
  intro r r' k k' B B'
  dsimp only
  intro hS1 hS2 _ _ _ _ hSlot
  match r, r' with
  | 0, _ => exact Fin.elim0 k
  | _ + 3, _ => exact Fin.elim0 k
  | _, 0 => exact Fin.elim0 k'
  | _, _ + 3 => exact Fin.elim0 k'
  | 1, 1 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_1 k
    obtain ⟨_, hEv'⟩ := twoEvents_get_1 k'
    rw [hEv] at hS1; rw [hEv'] at hS2
    rw [(twoEv1_signs_iff B).mp hS1, (twoEv1_signs_iff B').mp hS2]
  | 2, 2 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_2 k
    obtain ⟨_, hEv'⟩ := twoEvents_get_2 k'
    rw [hEv] at hS1; rw [hEv'] at hS2
    rw [(twoEv2_signs_iff B).mp hS1, (twoEv2_signs_iff B').mp hS2]
  | 1, 2 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_1 k
    obtain ⟨_, hEv'⟩ := twoEvents_get_2 k'
    rw [hEv] at hS1; rw [hEv'] at hS2
    rw [(twoEv1_signs_iff B).mp hS1, (twoEv2_signs_iff B').mp hS2] at hSlot
    have h1 : twoB1.slot = 1 := rfl
    have h2 : twoB2.slot = 2 := rfl
    rw [h1, h2] at hSlot
    omega
  | 2, 1 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_2 k
    obtain ⟨_, hEv'⟩ := twoEvents_get_1 k'
    rw [hEv] at hS1; rw [hEv'] at hS2
    rw [(twoEv2_signs_iff B).mp hS1, (twoEv1_signs_iff B').mp hS2] at hSlot
    have h1 : twoB1.slot = 1 := rfl
    have h2 : twoB2.slot = 2 := rfl
    rw [h2, h1] at hSlot
    omega

/-- Minimal 2-block `SymbolicExecution` over `H`-image block identifiers. -/
def symTwoBlockExec : SymbolicExecution twoAdm (fun _ _ => False) twoG where
  gidSeed := 0
  gRand := 0
  keyOf := symKeyOf 1
  events := twoEvents
  hGFormed := twoExec_hGFormed
  hAdm := twoExec_hAdm
  hValidEv := twoExec_hValidEv
  hPreKnow := twoExec_hPreKnow
  hCustody := twoExec_hCustody
  hHonOnce := twoExec_hHonOnce

/-- Derived `SigningExecutionOn` from `symTwoBlockExec`. -/
noncomputable def symTwoBlockSigningExec :
    SigningExecutionOn twoAdm (fun _ _ => False) (traceLog (symKeyOf 1) twoEvents) twoG :=
  symTwoBlockExec.toSigningExecutionOn

/-- Derived `ChainOrderOn` from `symTwoBlockExec`. -/
noncomputable def symTwoBlockChainOrder :
    ChainOrderOn twoAdm (traceLog (symKeyOf 1) twoEvents) twoG :=
  symTwoBlockExec.toChainOrder

/-- Derived `hbridge` check on `symTwoBlockExec` at `R = 2` for `twoB2`. -/
theorem symTwoBlock_hbridge : ∃ r ≤ 2, twoB2 ∈ traceLog (symKeyOf 1) twoEvents r := by
  refine sym_hbridge_nonGen (gRand := 0) symTwoBlockExec.hGFormed.2 ?_
  have hMem2 : twoEv2 ∈ twoEvents 2 := by unfold twoEvents; exact List.mem_singleton.mpr rfl
  refine ⟨?_, twoSig1, twoIdT2, 0, twoB2_id_eq, msgDigest_twoIdT2, ?_⟩
  · intro h
    have hSlot := congrArg Block.slot h
    simp [twoB2, twoRawB2, twoG, genesisBlock] at hSlot
  · exact Derivable.pub (Or.inr ⟨2, le_rfl, twoEv2, hMem2, rfl⟩)

private def twoChain : Chain := [twoG, twoB1, twoB2]

private lemma twoG_slot : twoG.slot = 0 := rfl
private lemma twoG_height : twoG.height = 0 := rfl
private lemma twoG_prev : twoG.prev = none := rfl
private lemma twoB1_slot : twoB1.slot = 1 := rfl
private lemma twoB1_height : twoB1.height = 1 := rfl
private lemma twoB1_prev : twoB1.prev = some twoG.id := rfl
private lemma twoB2_slot : twoB2.slot = 2 := rfl
private lemma twoB2_height : twoB2.height = 2 := rfl
private lemma twoB2_prev : twoB2.prev = some twoB1.id := rfl

private lemma twoChain_valid : ValidChain 1 twoChain := by
  apply validChain_sound
  have hGen : genesisOk twoG = true := by
    simp only [genesisOk, twoG_height, twoG_prev, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hLinks : linksOk twoChain = true := by
    simp only [twoChain, linksOk, childOk, twoG_slot, twoG_height, twoB1_slot, twoB1_height,
      twoB1_prev, twoB2_slot, twoB2_height, twoB2_prev, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by omega, trivial⟩, ⟨trivial, by omega, trivial⟩, trivial⟩
  have hDense : maturedWindowsDense 1 twoChain twoB2.slot = true := by
    rw [twoB2_slot]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense
    rw [decide_eq_true_eq]
    have huCases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases huCases with rfl | rfl | rfl <;>
      simp [quorum, windowCount, twoChain, blockInWindow, twoG_slot, twoB1_slot, twoB2_slot]
  have hValEq : validChain 1 twoChain =
      (genesisOk twoG && linksOk twoChain && maturedWindowsDense 1 twoChain twoB2.slot) := rfl
  rw [hValEq, hGen, hLinks, hDense]
  rfl

private lemma twoChain_signed :
    ∀ B ∈ twoChain, B ≠ twoG → SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B := by
  intro B hB hne
  simp only [twoChain, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have hMem1 : twoEv1 ∈ twoEvents 1 := by simp [twoEvents]
    refine ⟨hne, twoSigG, twoIdT1, 0, twoB1_id_eq, msgDigest_twoIdT1, ?_⟩
    exact Derivable.pub (Or.inr ⟨1, by omega, twoEv1, hMem1, rfl⟩)
  · have hMem2 : twoEv2 ∈ twoEvents 2 := by simp [twoEvents]
    refine ⟨hne, twoSig1, twoIdT2, 0, twoB2_id_eq, msgDigest_twoIdT2, ?_⟩
    exact Derivable.pub (Or.inr ⟨2, by omega, twoEv2, hMem2, rfl⟩)

private lemma twoChain_adm : ∀ B ∈ twoChain, B ≠ twoG → twoAdm B := by
  intro B hB hne
  simp only [twoChain, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma twoExec_honestClock :
    HonestClockOn twoAdm 0 (fun _ _ => False) (traceLog (symKeyOf 1) twoEvents) := by
  intro r B hLog _ _
  obtain ⟨k, hkSigns⟩ := mem_traceLog_iff.mp hLog
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_1 k
    rw [hEv] at hkSigns
    rw [(twoEv1_signs_iff B).mp hkSigns]
    simp [twoB1, twoRawB1]
  | 2 =>
    obtain ⟨_, hEv⟩ := twoEvents_get_2 k
    rw [hEv] at hkSigns
    rw [(twoEv2_signs_iff B).mp hkSigns]
    simp [twoB2, twoRawB2]
  | _ + 3 => exact Fin.elim0 k

private lemma twoExec_exposureBounded :
    ExposureBounded 1 1 0 (fun _ _ => False) := by
  intro v
  simp

/-- Non-vacuity of `symbolic_exposure_agreement_on` and `symbolic_no_early_signing`
    via `symTwoBlockExec`. -/
theorem symTwoBlock_safety_nonvacuous :
    (∀ {h : Nat}, h + 1 < twoChain.length → blockAt? twoChain h = blockAt? twoChain h) ∧
    (twoB2.slot ≤ 2 + 1) := by
  have hAgree : ∀ {h : Nat}, h + 1 < twoChain.length →
      blockAt? twoChain h = blockAt? twoChain h := fun hDeep =>
    symbolic_exposure_agreement_on (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
      symTwoBlockExec twoExec_honestClock twoExec_exposureBounded
      (by simp [maxByzantine, quorum])
      twoChain_valid twoChain_valid rfl rfl twoChain_adm twoChain_adm
      twoChain_signed twoChain_signed
      (tip := twoB2) (tip' := twoB2) (by simp [twoChain]) (by simp [twoChain])
      (by simp [twoB2, twoRawB2]) (by simp [twoB2, twoRawB2])
      hDeep hDeep
  have hNoEarly : twoB2.slot ≤ 2 + 1 :=
    symbolic_no_early_signing (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
      symTwoBlockExec twoExec_honestClock twoExec_exposureBounded
      (by decide) (by simp [maxByzantine, quorum])
      twoChain_valid rfl twoChain_adm twoChain_signed
      (by simp [twoChain]) (by
        intro h
        have hSlot := congrArg Block.slot h
        simp [twoB2, twoRawB2, twoG, genesisBlock] at hSlot)
      ((mem_traceLog_iff (r := 2)).mpr
        ⟨⟨0, by dsimp only [symTwoBlockExec]; simp [twoEvents]⟩,
          (twoEv2_signs_iff twoB2).mpr rfl⟩)
  exact ⟨hAgree, hNoEarly⟩

/-- Two distinct signature randomizations `ρ₁ ≠ ρ₂` on the same block produce distinct
signature terms and distinct child block identifiers (`termToNat (.hash ...)`). -/
theorem randomized_sigs_distinct_child_ids {i j : Nat} {msg : SymTerm}
    {ρ₁ ρ₂ : Nat} (hNe : ρ₁ ≠ ρ₂) (child : Block) :
    let s₁ := SymTerm.sig i j msg ρ₁
    let s₂ := SymTerm.sig i j msg ρ₂
    s₁ ≠ s₂ ∧
    termToNat (.hash (blockPreimage child s₁)) ≠
      termToNat (.hash (blockPreimage child s₂)) := by
  refine ⟨fun h => hNe (SymTerm.sig.inj h).2.2.2, fun h => ?_⟩
  have hPre := SymTerm.hash.inj (termToNat_injective h)
  have hsEq := (blockPreimage_eq_w hPre).2.2.2.1
  exact hNe (SymTerm.sig.inj hsEq).2.2.2

/-- Exposed thief witness: when producer `(0, 0)` is exposed, an adversary event
may sign either arbitrary raw bytes (`.nat 42`, allowed directly by `SymEventValid`)
or a privately computed hash (`.hash (.nat 99)`, derivable from published terms via `Derivable.hash`),
satisfying `SymEventValid` and `HashPreimageKnowledge`. -/
theorem thief_arbitrary_bytes_and_private_hash_valid :
    let thiefEvents : Nat → List SymEvent := fun
      | 1 => [ { key := (0, 0), msg := .nat 42, rand := 7, honest := false }
             , { key := (0, 0), msg := .hash (.nat 99), rand := 8, honest := false } ]
      | _ => []
    (∀ (r : Nat) (k : Fin (thiefEvents r).length),
      SymEventValid thiefEvents (symKeyOf 1) 0 0 twoG r k) ∧
    HashPreimageKnowledge twoAdm thiefEvents (symKeyOf 1) 0 0 twoG := by
  intro thiefEvents
  refine ⟨fun r k => ?_, fun r k v t hMsg _ hv => ?_⟩
  · match r with
    | 0 => exact Fin.elim0 k
    | 1 =>
      rcases k with ⟨k, hk⟩
      have hkCases : k = 0 ∨ k = 1 := by simp [thiefEvents] at hk; omega
      rcases hkCases with rfl | rfl
      · simp only [thiefEvents, SymEventValid]
        exact Derivable.nat 42
      · simp only [thiefEvents, SymEventValid]
        exact Derivable.hash (Derivable.nat 99)
    | _ + 2 => exact Fin.elim0 k
  · match r with
    | 0 => exact Fin.elim0 k
    | 1 =>
      rcases k with ⟨k, hk⟩
      have hkCases : k = 0 ∨ k = 1 := by simp [thiefEvents] at hk; omega
      rcases hkCases with rfl | rfl
      · simp only [thiefEvents, Fin.getElem_fin, List.getElem_cons_zero, SymTerm.nat.injEq] at hMsg
        subst hMsg
        exfalso
        simp only [termToNat, Nat.pair] at hv
        split_ifs at hv
        · rcases Nat.lt_or_ge (termToNat t) 7 with h7 | h7
          · have : termToNat t = 5 ∨ termToNat t = 6 := by omega
            rcases this with h5 | h6
            · rw [h5] at hv; omega
            · rw [h6] at hv; omega
          · have hSq : 7 * 7 ≤ termToNat t * termToNat t := Nat.mul_le_mul h7 h7
            omega
        · omega
      · simp [thiefEvents] at hMsg
    | _ + 2 => exact Fin.elim0 k

end TwoBlockWitness

/-! ## Witness 2: Preferred Full `SymbolicSyncRun 4 (ModeSpec.plain 4) 2` (`symWitnessPlain`) -/

section SymWitnessPlain

def symG : Block := genesisBlock (mkGenesisId 0)

def symGSig : SymTerm :=
  .sig (symKeyOf 4 symG).1 (symKeyOf 4 symG).2 (.hash (genesisPreimage 0 symG)) 0

def symParentSlot (s : Nat) : Nat :=
  if s % 4 = 0 then s - 2 else s - 1

/-- Structural pair recursion storing `((blk s, sig s), (blk (s - 1), sig (s - 1)))`
    so `symWBlk`/`symWSig` reduce structurally without `WellFounded.fix`. -/
def symWPair : Nat → (Block × SymTerm) × (Block × SymTerm)
  | 0 => ((symG, symGSig), (symG, symGSig))
  | s + 1 =>
    let cur := symWPair s
    let parent := if (s + 1) % 4 = 0 then cur.2 else cur.1
    let rawB : Block :=
      { slot := s + 1
      , height := (s + 1) - (s + 1) / 4
      , prev := Option.some parent.1.id
      , id := 0
      , contentsHash := 0
      , keyIndex := (s + 1) / 4 }
    let idT := SymTerm.hash (blockPreimage rawB parent.2)
    let B : Block := { rawB with id := termToNat idT }
    let sigT := SymTerm.sig (symKeyOf 4 B).1 (symKeyOf 4 B).2 idT 0
    ((B, sigT), cur.1)

def symWBlk (s : Nat) : Block := (symWPair s).1.1
def symWSig (s : Nat) : SymTerm := (symWPair s).1.2

def symWIdT : Nat → SymTerm
  | 0 => .hash (genesisPreimage 0 symG)
  | s + 1 => .hash (blockPreimage (symWBlk (s + 1)) (symWSig (symParentSlot (s + 1))))

private lemma symWPair_parent (s : Nat) :
    (if (s + 1) % 4 = 0 then (symWPair s).2 else (symWPair s).1) =
      (symWBlk (symParentSlot (s + 1)), symWSig (symParentSlot (s + 1))) := by
  by_cases h4 : (s + 1) % 4 = 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    subst hm
    have hps : symParentSlot (m + 1 + 1) = m := by simp [symParentSlot, h4]
    rw [if_pos h4, hps]
    rfl
  · have hps : symParentSlot (s + 1) = s := by simp [symParentSlot, h4]
    rw [if_neg h4, hps]
    rfl

private lemma symWBlk_zero : symWBlk 0 = symG := rfl

private lemma symWBlk_slot (s : Nat) : (symWBlk s).slot = s := by
  cases s <;> rfl

private lemma symWBlk_height (s : Nat) : (symWBlk s).height = s - s / 4 := by
  cases s <;> rfl

private lemma symWBlk_keyIndex (s : Nat) : (symWBlk s).keyIndex = s / 4 := by
  cases s <;> rfl

private lemma symWBlk_contentsHash (s : Nat) : (symWBlk s).contentsHash = 0 := by
  cases s <;> rfl

private lemma symWBlk_prev (s : Nat) (hs : 1 ≤ s) :
    (symWBlk s).prev = Option.some (symWBlk (symParentSlot s)).id := by
  cases s with
  | zero => omega
  | succ k =>
    change Option.some (if (k + 1) % 4 = 0 then (symWPair k).2 else (symWPair k).1).1.id = _
    rw [symWPair_parent]

private lemma symWBlk_id (s : Nat) : (symWBlk s).id = termToNat (symWIdT s) := by
  cases s with
  | zero => rfl
  | succ k =>
    simp only [symWBlk, symWPair, symWIdT]
    apply congrArg termToNat
    apply congrArg SymTerm.hash
    rw [symWPair_parent]
    simp only [blockPreimage]

private lemma symWSig_eq (s : Nat) :
    symWSig s =
      SymTerm.sig (symKeyOf 4 (symWBlk s)).1 (symKeyOf 4 (symWBlk s)).2 (symWIdT s) 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    change SymTerm.sig (symKeyOf 4 (symWBlk (k + 1))).1 (symKeyOf 4 (symWBlk (k + 1))).2
        (SymTerm.hash (blockPreimage _
          (if (k + 1) % 4 = 0 then (symWPair k).2 else (symWPair k).1).2)) 0 = _
    apply congrArg (fun t => SymTerm.sig _ _ t 0)
    apply congrArg SymTerm.hash
    rw [symWPair_parent]
    dsimp only
    simp only [symWIdT, blockPreimage, symWBlk_slot, symWBlk_height,
      symWBlk_prev (k + 1) (Nat.succ_pos k), symWBlk_contentsHash, symWBlk_keyIndex]

def symWChain : Nat → Chain
  | 0 => [symWBlk 0]
  | t + 1 => if (t + 1) % 4 = 3 then symWChain t else symWChain t ++ [symWBlk (t + 1)]

private lemma symWChain_head (t : Nat) : (symWChain t).head? = some symG := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · exact ih
    · cases hc : symWChain t with
      | nil => simp [hc] at ih
      | cons hd tl =>
        simp only [List.cons_append, List.head?_cons]
        simpa [hc] using ih

private lemma symWChain_getLast (t : Nat) :
    (symWChain t).getLast? = some (symWBlk (if t % 4 = 3 then t - 1 else t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · rename_i h3
      have ht : t % 4 ≠ 3 := by omega
      simp only [if_neg ht] at ih
      simpa [h3] using ih
    · simp

private lemma symWChain_tipSlot (t : Nat) :
    tipSlotD (symWChain t) = if t % 4 = 3 then t - 1 else t := by
  simp [tipSlotD, symWChain_getLast, symWBlk_slot]

private lemma symWChain_tipSlot_mono {k t : Nat} (h : k ≤ t) :
    tipSlotD (symWChain k) ≤ tipSlotD (symWChain t) := by
  rw [symWChain_tipSlot, symWChain_tipSlot]
  split_ifs <;> omega

private lemma symWChain_mem_iff {t : Nat} {B : Block} :
    B ∈ symWChain t ↔ ∃ j ≤ t, j % 4 ≠ 3 ∧ B = symWBlk j := by
  induction t with
  | zero =>
    constructor
    · intro h
      simp only [symWChain, List.mem_singleton] at h
      exact ⟨0, le_rfl, by omega, h⟩
    · rintro ⟨j, hj, _, rfl⟩
      have : j = 0 := by omega
      subst this
      simp [symWChain]
  | succ t ih =>
    unfold symWChain
    split
    · rename_i h3
      rw [ih]
      constructor
      · rintro ⟨j, hj, hne, rfl⟩
        exact ⟨j, by omega, hne, rfl⟩
      · rintro ⟨j, hj, hne, rfl⟩
        exact ⟨j, by omega, hne, rfl⟩
    · rename_i hne
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨j, hj, hjne, rfl⟩ | rfl)
        · exact ⟨j, by omega, hjne, rfl⟩
        · exact ⟨t + 1, le_rfl, hne, rfl⟩
      · rintro ⟨j, hj, hjne, rfl⟩
        by_cases hlt : j ≤ t
        · exact Or.inl ⟨j, hlt, hjne, rfl⟩
        · have heq : j = t + 1 := by omega
          subst heq
          exact Or.inr rfl

private lemma symWChain_length (t : Nat) : (symWChain t).length = t + 1 - (t + 1) / 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · rw [ih]; omega
    · rw [List.length_append, List.length_singleton, ih]; omega

private lemma symWChain_length_mono {k t : Nat} (h : k ≤ t) :
    (symWChain k).length ≤ (symWChain t).length := by
  rw [symWChain_length, symWChain_length]
  omega

private lemma symWChain_length_lt {k t : Nat} (h : k < t) (hGood : t % 4 ≠ 3) :
    (symWChain k).length < (symWChain t).length := by
  rw [symWChain_length, symWChain_length]
  omega

private lemma symLinksOk_append_singleton {c : Chain} {tip b : Block}
    (hl : linksOk c = true) (hlast : c.getLast? = some tip) (hch : childOk tip b = true) :
    linksOk (c ++ [b]) = true := by
  induction c with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [linksOk, hch]
    | cons d tl =>
      simp only [linksOk, Bool.and_eq_true] at hl
      simp only [List.getLast?_cons_cons] at hlast
      have hrec := ih hl.2 hlast
      simp only [List.cons_append, linksOk, Bool.and_eq_true]
      exact ⟨hl.1, hrec⟩

private lemma symWChain_linksOk (t : Nat) : linksOk (symWChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · exact ih
    · refine symLinksOk_append_singleton ih (symWChain_getLast t) ?_
      have hPrevIdx : (if t % 4 = 3 then t - 1 else t) = symParentSlot (t + 1) := by
        simp only [symParentSlot]
        split_ifs <;> omega
      rw [hPrevIdx]
      simp only [childOk, decide_eq_true_eq, symWBlk_height, symWBlk_slot,
        symWBlk_prev (t + 1) (Nat.succ_pos t)]
      refine ⟨?_, ?_, trivial⟩
      · simp only [symParentSlot]; split_ifs <;> omega
      · simp only [symParentSlot]; split_ifs <;> omega

private lemma symWChain_windowCount_eq (t u : Nat) :
    windowCount (symWChain t) u 4 =
      ((Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4)).card := by
  induction t with
  | zero =>
    by_cases hu : u = 0
    · subst hu
      simp [windowCount, symWChain, blockInWindow, symWBlk_slot, Finset.filter_singleton]
    · have h0 : ¬ u ≤ 0 := by omega
      simp [windowCount, symWChain, blockInWindow, symWBlk_slot, Finset.filter_singleton, h0]
  | succ t ih =>
    have hnotmem : t + 1 ∉ (Finset.range (t + 1)).filter
        (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4) := by
      simp [Finset.mem_filter, Finset.mem_range]
    rw [Finset.range_add_one, Finset.filter_insert]
    unfold symWChain
    split
    · rename_i h3
      have hpred : ¬ ((t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4) := by omega
      rw [if_neg hpred]
      exact ih
    · rename_i hne
      unfold windowCount at ih ⊢
      rw [List.filter_append, List.length_append, ih]
      by_cases hw : u ≤ t + 1 ∧ t + 1 < u + 4
      · have hpred : (t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4 := ⟨hne, hw⟩
        have hb : blockInWindow u 4 (symWBlk (t + 1)) = true := by
          simp [blockInWindow, symWBlk_slot, hw]
        rw [if_pos hpred, Finset.card_insert_of_notMem hnotmem]
        simp [hb]
      · have hpred : ¬ ((t + 1) % 4 ≠ 3 ∧ u ≤ t + 1 ∧ t + 1 < u + 4) := by tauto
        have hb : blockInWindow u 4 (symWBlk (t + 1)) = false := by
          simp only [blockInWindow, symWBlk_slot, decide_eq_false_iff_not]
          exact hw
        rw [if_neg hpred]
        simp [hb]

private lemma symWChain_windowCount (t u : Nat) (hu : u + 4 ≤ tipSlotD (symWChain t) + 1) :
    3 ≤ windowCount (symWChain t) u 4 := by
  rw [symWChain_tipSlot] at hu
  have hut : u + 4 ≤ t + 1 := by split at hu <;> omega
  rw [symWChain_windowCount_eq]
  have hmem : u + (3 - u % 4) ∈ Finset.Ico u (u + 4) := by
    rw [Finset.mem_Ico]; omega
  have hsub : (Finset.Ico u (u + 4)).erase (u + (3 - u % 4)) ⊆
      (Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4) := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  have hcard : ((Finset.Ico u (u + 4)).erase (u + (3 - u % 4))).card = 3 := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Ico]; omega
  calc 3 = ((Finset.Ico u (u + 4)).erase (u + (3 - u % 4))).card := hcard.symm
    _ ≤ ((Finset.range (t + 1)).filter (fun j => j % 4 ≠ 3 ∧ u ≤ j ∧ j < u + 4)).card :=
        Finset.card_le_card hsub

private lemma symWChain_valid (t : Nat) : validChain 4 (symWChain t) = true := by
  have hhead := symWChain_head t
  cases hc : symWChain t with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlinks : linksOk (symG :: rest) = true := by
      simpa [hc] using symWChain_linksOk t
    have hlast : (symG :: rest).getLast? =
        some (symWBlk (if t % 4 = 3 then t - 1 else t)) := by
      simpa [hc] using symWChain_getLast t
    have hgen : genesisOk symG = true := rfl
    have hdense : maturedWindowsDense 4 (symG :: rest)
        (symWBlk (if t % 4 = 3 then t - 1 else t)).slot = true := by
      unfold maturedWindowsDense
      rw [List.all_eq_true]
      intro u hu
      rw [List.mem_range] at hu
      unfold windowDense
      rw [decide_eq_true_eq]
      have hwc : 3 ≤ windowCount (symWChain t) u 4 := by
        apply symWChain_windowCount t u
        rw [symWChain_tipSlot]
        rw [symWBlk_slot] at hu
        omega
      simpa [hc, quorum] using hwc
    simp only [validChain, hgen, hlinks, hlast, hdense, Bool.and_self]

private lemma block_ext {a b : Block}
    (h1 : a.slot = b.slot) (h2 : a.height = b.height) (h3 : a.prev = b.prev)
    (h4 : a.id = b.id) (h5 : a.contentsHash = b.contentsHash) (h6 : a.keyIndex = b.keyIndex) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma symWChain_produce (s : Nat) (hs : 1 ≤ s) (hGood : s % 4 ≠ 3) :
    produceBlock? 4 (s % 4) s (symWBlk s).id 0 (s / 4) (symWChain (s - 1)) = some (symWBlk s) := by
  unfold produceBlock?
  have hprod : producerForSlot 4 s = s % 4 := rfl
  rw [if_pos hprod, symWChain_getLast (s - 1)]
  dsimp only
  have hPrevIdx : (if (s - 1) % 4 = 3 then s - 1 - 1 else s - 1) = symParentSlot s := by
    simp only [symParentSlot]
    split_ifs <;> omega
  rw [hPrevIdx]
  have hnext : nextBlock s (symWBlk s).id 0 (s / 4) (symWBlk (symParentSlot s)) = symWBlk s := by
    unfold nextBlock
    apply block_ext
    · exact (symWBlk_slot s).symm
    · rw [symWBlk_height, symWBlk_height]
      simp only [symParentSlot]
      split_ifs <;> omega
    · exact (symWBlk_prev s hs).symm
    · rfl
    · exact (symWBlk_contentsHash s).symm
    · exact (symWBlk_keyIndex s).symm
  rw [hnext]
  have hchain : symWChain (s - 1) ++ [symWBlk s] = symWChain s := by
    cases s with
    | zero => omega
    | succ k =>
      change symWChain k ++ [symWBlk (k + 1)] =
        if (k + 1) % 4 = 3 then symWChain k else symWChain k ++ [symWBlk (k + 1)]
      rw [if_neg hGood]
  rw [hchain, symWChain_valid s]
  rfl

private lemma symWBlk_formed (s : Nat) (hs : s % 4 ≠ 3) :
    SymFormedTerm (symKeyOf 4) 0 symG (symWBlk s) (symWIdT s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero =>
      exact SymFormedTerm.genesis rfl rfl
    | succ k =>
      let ps := symParentSlot (k + 1)
      have hpsLt : ps < k + 1 := by
        simp only [ps, symParentSlot]
        split_ifs <;> omega
      have hpsGood : ps % 4 ≠ 3 := by
        simp only [ps, symParentSlot]
        split_ifs <;> omega
      have hParent := ih ps hpsLt hpsGood
      have hDig : msgDigest (symWIdT ps) = Option.some (symWBlk ps).id := by
        rw [symWBlk_id ps]
        cases ps <;> rfl
      have hStep := SymFormedTerm.step (ρP := 0) hParent hDig
        (symWBlk_prev (k + 1) (Nat.succ_pos k))
      have hSigEq := symWSig_eq ps
      have hIdEq : (symWBlk (k + 1)).id =
          termToNat (.hash (blockPreimage (symWBlk (k + 1))
            (.sig (symKeyOf 4 (symWBlk ps)).1 (symKeyOf 4 (symWBlk ps)).2
              (symWIdT ps) 0))) := by
        rw [← hSigEq]
        exact symWBlk_id (k + 1)
      simpa only [← hSigEq] using hStep hIdEq

def symWEv (r : Nat) : SymEvent :=
  { key := symKeyOf 4 (symWBlk r)
  , msg := symWIdT r
  , rand := 0
  , honest := true }

def symWEvents (r : Nat) : List SymEvent :=
  if 1 ≤ r ∧ r % 4 ≠ 3 then [symWEv r] else []

def symWAdm : Block → Prop :=
  fun B => ∃ s, s % 4 ≠ 3 ∧ B = symWBlk s

private lemma symWIdT_isHash (s : Nat) : ∃ pre, symWIdT s = .hash pre := by
  cases s with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, rfl⟩

private lemma symWEv_signs_iff (r : Nat) (hr : 1 ≤ r) (B : Block) :
    EventSignsBlock (symKeyOf 4) (symWEv r) B ↔ B = symWBlk r := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    obtain ⟨pre, hPre⟩ := symWIdT_isHash r
    change msgDigest (symWIdT r) = Option.some B.id at hDig
    rw [hPre, msgDigest, Option.some.injEq] at hDig
    have hIdEq : B.id = (symWBlk r).id := by
      rw [symWBlk_id r, hPre, hDig]
    have hPreEq : blockPreimage B pSig = pre :=
      SymTerm.hash.inj (termToNat_injective (by rw [← hBId, ← hDig]))
    cases r with
    | zero => omega
    | succ k =>
      simp only [symWIdT, SymTerm.hash.injEq] at hPre
      rw [← hPre] at hPreEq
      obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_w hPreEq
      exact block_eq_of_fields_w h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    cases r with
    | zero => omega
    | succ k =>
      exact ⟨rfl, symWSig (symParentSlot (k + 1)), symWBlk_id (k + 1), by
        dsimp only [symWEv]
        rw [symWBlk_id (k + 1)]
        rfl⟩

private lemma symWLog_mem_iff (r : Nat) (B : Block) :
    B ∈ traceLog (symKeyOf 4) symWEvents r ↔ 1 ≤ r ∧ r % 4 ≠ 3 ∧ B = symWBlk r := by
  rw [mem_traceLog_iff]
  by_cases hr : 1 ≤ r ∧ r % 4 ≠ 3
  · constructor
    · rintro ⟨k, hk⟩
      have hEv : symWEvents r = [symWEv r] := if_pos hr
      have hk0 : k.val = 0 := by
        have hkLt : k.val < [symWEv r].length := hEv ▸ k.isLt
        simp at hkLt
        exact hkLt
      have hEq : (symWEvents r)[k] = symWEv r := by
        simp only [Fin.getElem_fin, hEv, hk0, List.getElem_cons_zero]
      rw [hEq] at hk
      exact ⟨hr.1, hr.2, (symWEv_signs_iff r hr.1 B).mp hk⟩
    · rintro ⟨_, _, rfl⟩
      have hEv : symWEvents r = [symWEv r] := if_pos hr
      refine ⟨⟨0, by rw [hEv]; simp⟩, ?_⟩
      simp only [Fin.getElem_fin, hEv, List.getElem_cons_zero]
      exact (symWEv_signs_iff r hr.1 (symWBlk r)).mpr rfl
  · constructor
    · rintro ⟨k, _⟩
      have hkLt := k.isLt
      simp [symWEvents, hr] at hkLt
    · rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ hr

private lemma symWEv_sigTerm (r : Nat) :
    (symWEv r).sigTerm = symWSig r := by
  rw [symWSig_eq r]
  rfl

private lemma symWEvents_get_eq {r : Nat} (hr : 1 ≤ r ∧ r % 4 ≠ 3)
    (k : Fin (symWEvents r).length) :
    k.val = 0 ∧ (symWEvents r)[k] = symWEv r := by
  have hList : symWEvents r = [symWEv r] := if_pos hr
  rcases k with ⟨k, hkLt⟩
  have hk0 : k = 0 := by
    rw [hList] at hkLt
    exact Nat.lt_one_iff.mp hkLt
  subst hk0
  refine ⟨rfl, ?_⟩
  simp only [Fin.getElem_fin, hList, List.getElem_cons_zero]

private lemma symWEvents_valid (r : Nat) (k : Fin (symWEvents r).length) :
    SymEventValid symWEvents (symKeyOf 4) 0 0 symG r k := by
  by_cases hr : 1 ≤ r ∧ r % 4 ≠ 3
  · obtain ⟨hk0, hEv⟩ := symWEvents_get_eq hr k
    dsimp only [SymEventValid]
    rw [hEv, hk0]
    let ps := symParentSlot r
    have hSigPub : symWSig ps ∈ publishedBefore symWEvents (symKeyOf 4) 0 0 symG r 0 := by
      by_cases hps0 : ps = 0
      · rw [hps0]
        exact Or.inl (Or.inr rfl)
      · have hpsLt : ps < r := by
          simp only [ps, symParentSlot]
          split_ifs <;> omega
        have hpsGood : ps % 4 ≠ 3 := by
          simp only [ps, symParentSlot]
          split_ifs <;> omega
        have hpsPos : 1 ≤ ps := by omega
        have hEvMem : symWEv ps ∈ symWEvents ps := by
          simp [symWEvents, hpsPos, hpsGood]
        have hPubMem : symWSig ps ∈ eventPub (symWEv ps) :=
          (symWEv_sigTerm ps).symm
        exact Or.inr (Or.inl ⟨ps, hpsLt, symWEv ps, hEvMem, hPubMem⟩)
    have hDeriv := derivable_blockPreimage_hash (symWBlk r) hSigPub
    cases r with
    | zero => exact absurd hr.1 (by omega)
    | succ m =>
      exact hDeriv
  · exfalso
    have hkLt := k.isLt
    simp [symWEvents, hr] at hkLt

private lemma symW_preKnow :
    HashPreimageKnowledge symWAdm symWEvents (symKeyOf 4) 0 0 symG := by
  intro r k v t hm
  by_cases hr : 1 ≤ r ∧ r % 4 ≠ 3
  · obtain ⟨_, hEv⟩ := symWEvents_get_eq hr k
    rw [hEv] at hm
    obtain ⟨pre, hPre⟩ := symWIdT_isHash r
    change symWIdT r = .nat v at hm
    rw [hPre] at hm
    cases hm
  · exfalso
    have hkLt := k.isLt
    simp [symWEvents, hr] at hkLt

private lemma foldl_sel_symWChain_keep
    {Adm : Block → Prop} {t now : Nat}
    (ks : List Nat) (hLe : ∀ k ∈ ks, k ≤ t) :
    (ks.map symWChain).foldl
      (sel 4 2 now (ModeSpec.plain 4) symG Adm) (symWChain t) = symWChain t := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hkLe : k ≤ t := hLe k (by simp)
    have hStep :
        sel 4 2 now (ModeSpec.plain 4) symG Adm (symWChain t) (symWChain k) = symWChain t := by
      unfold sel selCond
      split_ifs with hC
      · exfalso
        have hLenLe := symWChain_length_mono hkLe
        have hTipLe := symWChain_tipSlot_mono hkLe
        rcases hC.2.2.2.2.2.2.2 with hGt | ⟨_, hTipGt⟩ <;> omega
      · rfl
    rw [hStep]
    exact ih (fun x hx => hLe x (by simp [hx]))

private lemma symWitness_postChain_eq (t : Nat) :
    symWChain (t + 1) =
      let preC := ([] : List Chain).foldl
        (sel 4 2 t (ModeSpec.plain 4) symG symWAdm) (symWChain t)
      ((List.range (t + 2)).map symWChain).foldl
        (sel 4 2 (t + 1) (ModeSpec.plain 4) symG symWAdm) preC := by
  simp only [List.foldl_nil]
  rw [List.range_succ, List.map_append, List.foldl_append]
  have hKeep :
      ((List.range (t + 1)).map symWChain).foldl
        (sel 4 2 (t + 1) (ModeSpec.plain 4) symG symWAdm) (symWChain t) = symWChain t :=
    foldl_sel_symWChain_keep (List.range (t + 1)) (fun k hk => by
      rw [List.mem_range] at hk
      omega)
  change symWChain (t + 1) =
    (((List.range (t + 1)).map symWChain).foldl
      (sel 4 2 (t + 1) (ModeSpec.plain 4) symG symWAdm) (symWChain t) |> fun c =>
        ([symWChain (t + 1)]).foldl
          (sel 4 2 (t + 1) (ModeSpec.plain 4) symG symWAdm) c)
  rw [hKeep]
  simp only [List.foldl_cons, List.foldl_nil]
  symm
  by_cases hSkip : (t + 1) % 4 = 3
  · have hEqW : symWChain (t + 1) = symWChain t := by simp [symWChain, hSkip]
    rw [hEqW]
    unfold sel selCond
    split_ifs <;> rfl
  · unfold sel selCond
    rw [if_pos]
    have hTip : tipSlotD (symWChain (t + 1)) = t + 1 := by
      rw [symWChain_tipSlot]
      simp [hSkip]
    refine ⟨symWChain_valid (t + 1), rfl, symWChain_head (t + 1), ?_,
      by omega, by omega, fun _ h4 => by omega,
      Or.inl (symWChain_length_lt (Nat.lt_succ_self t) hSkip)⟩
    intro B hB
    obtain ⟨j, _hjLe, hjGood, rfl⟩ := symWChain_mem_iff.mp hB
    by_cases hj0 : j = 0
    · left
      subst hj0
      exact symWBlk_zero
    · right
      exact ⟨⟨j, hjGood, rfl⟩, trivial⟩

private lemma symWitness_produced_iff (p : Fin 3) (s : Nat) (b : Block) :
    safetyProduced 4 2 (ModeSpec.plain 4) symG symWAdm (fun _ => False)
      (fun i => if h : i < 3 then some ⟨i, h⟩ else none)
      (fun _ u => (symWBlk u).id) (fun _ _ => 0) (fun _ u => u / 4)
      (fun _ _ => []) (fun _ => symWChain) p s = some b ↔
      1 ≤ s ∧ s % 4 ≠ 3 ∧ p.val = s % 4 ∧ b = symWBlk s := by
  constructor
  · intro hProd
    unfold safetyProduced at hProd
    split_ifs at hProd with hCond
    obtain ⟨hs, _hOff, hOwn⟩ := hCond
    simp only [producerForSlot] at hOwn
    by_cases hLt : s % 4 < 3
    · rw [dif_pos hLt] at hOwn
      cases hOwn
      have hGood : s % 4 ≠ 3 := by omega
      cases s with
      | zero => omega
      | succ k =>
        have hPre : safetyPreChain 4 2 (ModeSpec.plain 4) symG symWAdm
            (fun _ _ => []) (fun _ => symWChain) (⟨(k + 1) % 4, hLt⟩ : Fin 3) (k + 1) =
            symWChain k := by
          simp [safetyPreChain]
        rw [hPre] at hProd
        simp only [ModeSpec.plain, producerForSlot] at hProd
        have hWP := symWChain_produce (k + 1) (Nat.succ_pos k) hGood
        simp only [Nat.add_sub_cancel] at hWP
        rw [hWP] at hProd
        cases hProd
        exact ⟨Nat.succ_pos k, hGood, rfl, rfl⟩
    · rw [dif_neg hLt] at hOwn
      cases hOwn
  · rintro ⟨hs, hGood, hPval, rfl⟩
    cases s with
    | zero => omega
    | succ k =>
      have hLt : (k + 1) % 4 < 3 := by omega
      have hPeq : p = ⟨(k + 1) % 4, hLt⟩ := Fin.ext hPval
      subst hPeq
      have hOwn : (if h : producerForSlot 4 (k + 1) < 3 then
            some (⟨producerForSlot 4 (k + 1), h⟩ : Fin 3)
          else none) = some (⟨(k + 1) % 4, hLt⟩ : Fin 3) := by
        simp [producerForSlot, hLt]
      unfold safetyProduced
      rw [if_pos ⟨Nat.succ_pos k, not_false, hOwn⟩]
      have hPre : safetyPreChain 4 2 (ModeSpec.plain 4) symG symWAdm
          (fun _ _ => []) (fun _ => symWChain) (⟨(k + 1) % 4, hLt⟩ : Fin 3) (k + 1) =
          symWChain k := by
        simp [safetyPreChain]
      rw [hPre]
      simp only [ModeSpec.plain, producerForSlot]
      have hWP := symWChain_produce (k + 1) (Nat.succ_pos k) hGood
      simpa only [Nat.add_sub_cancel] using hWP

/-- Preferred full `SymbolicSyncRun 4 (ModeSpec.plain 4) 2` witness over `H`-image ids. -/
def symWitnessPlain : SymbolicSyncRun 4 (ModeSpec.plain 4) 2 where
  Owner := Fin 3
  ownerOf := fun i => if h : i < 3 then some ⟨i, h⟩ else none
  gidSeed := 0
  gRand := 0
  Adm := symWAdm
  exposed := fun s _ => RunWitness.wBad s
  offline := fun _ => False
  events := symWEvents
  K := 4
  σ_t := 1
  δ_t := 1
  d_net := 1
  pre := fun _ s => 4 * s
  post := fun _ s => 4 * s + 3
  newId := fun _ s => (symWBlk s).id
  ch := fun _ _ => 0
  kiOwn := fun _ s => s / 4
  recvPre := fun _ _ => []
  recvPost := fun _ s => (List.range (s + 1)).map symWChain
  postChain := fun _ t => symWChain t
  hPostZero := fun _ => rfl
  hPostSucc := fun _ t => symWitness_postChain_eq t
  hAdmFormed := by
    rintro B ⟨s, hsGood, rfl⟩
    exact ⟨symWIdT s, symWBlk_formed s hsGood⟩
  hValidEv := symWEvents_valid
  hPreKnow := symW_preKnow
  hT := by decide
  hPreLo := fun _ s _ => by omega
  hPreHi := fun _ s _ => by omega
  hPostHi := fun _ s _ => by omega
  hRecvPreSigned := fun _ _ _ _ hMem => by simp at hMem
  hRecvPostSigned := by
    intro p s c _ hMem B hB hNeG
    simp only [List.mem_map, List.mem_range] at hMem
    obtain ⟨k, hkLt, rfl⟩ := hMem
    obtain ⟨j, hjLe, hjGood, rfl⟩ := symWChain_mem_iff.mp hB
    by_cases hj0 : j = 0
    · subst hj0
      exact False.elim (hNeG symWBlk_zero)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hjLeS : m + 1 ≤ (4 * s + 3) / 4 := by omega
      have hEvMem : symWEv (m + 1) ∈ symWEvents (m + 1) := by
        simp [symWEvents, hjGood]
      have hSigDer :
          Derivable (publishedBy symWEvents (symKeyOf 4) 0 0 symG ((4 * s + 3) / 4))
            (symWSig (m + 1)) := by
        rw [← symWEv_sigTerm (m + 1)]
        exact Derivable.pub (Or.inr ⟨m + 1, hjLeS, symWEv (m + 1), hEvMem, rfl⟩)
      rw [symWSig_eq (m + 1)] at hSigDer
      have hDig : msgDigest (symWIdT (m + 1)) = Option.some (symWBlk (m + 1)).id := by
        rw [symWBlk_id (m + 1)]
        rfl
      refine ⟨hNeG, symWSig (symParentSlot (m + 1)),
        symWIdT (m + 1), 0, symWBlk_id (m + 1), hDig, hSigDer⟩
  hCustody := by
    intro r k B
    dsimp only
    intro hSigns _ _ _
    by_cases hr : 1 ≤ r ∧ r % 4 ≠ 3
    · obtain ⟨_, hEv⟩ := symWEvents_get_eq hr k
      rw [hEv] at hSigns ⊢
      have hBEq := (symWEv_signs_iff r hr.1 B).mp hSigns
      subst hBEq
      left
      refine ⟨rfl, ?_⟩
      simp [symWBlk_slot, RunWitness.wBad, hr.2]
    · exfalso
      have hkLt := k.isLt
      simp [symWEvents, hr] at hkLt
  hHonestProd := by
    intro r k B
    dsimp only
    intro hSigns _ _ _ _
    by_cases hr : 1 ≤ r ∧ r % 4 ≠ 3
    · obtain ⟨_, hEv⟩ := symWEvents_get_eq hr k
      rw [hEv] at hSigns
      have hBEq := (symWEv_signs_iff r hr.1 B).mp hSigns
      subst hBEq
      have hLt : r % 4 < 3 := by omega
      refine ⟨⟨r % 4, hLt⟩, r, 4 * r, ?_, le_rfl, Nat.le_add_right _ _, by omega⟩
      exact (symWitness_produced_iff ⟨r % 4, hLt⟩ r (symWBlk r)).mpr ⟨hr.1, hr.2, rfl, rfl⟩
    · exfalso
      have hkLt := k.isLt
      simp [symWEvents, hr] at hkLt
  inNet := fun _ _ => True
  honestNonempty := ⟨⟨0, by decide⟩⟩
  rented := fun _ => False
  advBad := RunWitness.wBad
  outOfT := fun _ => False
  honest_mapped := by
    intro s _ hGood
    have hNotW : ¬ RunWitness.wBad s := fun hW => hGood (Or.inr (Or.inl hW))
    have hLt : producerForSlot 4 s < 3 := by
      simp only [RunWitness.wBad] at hNotW
      simp only [producerForSlot]
      omega
    exact ⟨⟨producerForSlot 4 s, hLt⟩, by simp [hLt], trivial, fun _ => trivial⟩
  hMode := ModeSpec.plain_ok 4
  hPostLo := fun _ s _ => by omega
  hHonAdm := by
    intro p s b hProd
    obtain ⟨_, hGood, _, rfl⟩ := (symWitness_produced_iff p s b).mp hProd
    exact ⟨s, hGood, rfl⟩
  hExpDecomp := fun _ _ _ _ _ h => Or.inr h
  hNet := by
    intro p s b hs _ hProd v s' _ hTime
    obtain ⟨_, hGood, _, rfl⟩ := (symWitness_produced_iff p s b).mp hProd
    cases s with
    | zero => omega
    | succ k =>
      have hPre : safetyPreChain 4 2 (ModeSpec.plain 4) (genesisBlock (mkGenesisId 0)) symWAdm
          (fun _ _ => []) (fun _ t => symWChain t) p (k + 1) = symWChain k := by
        simp [safetyPreChain]
      rw [hPre]
      have hChainEq : symWChain k ++ [symWBlk (k + 1)] = symWChain (k + 1) := by
        simp [symWChain, hGood]
      rw [hChainEq]
      exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩

/-- Composed `TimedSyncRun 4 (ModeSpec.plain 4) 2` obtained from `symWitnessPlain`. -/
noncomputable def symWitnessPlainTimed : TimedSyncRun 4 (ModeSpec.plain 4) 2 :=
  symWitnessPlain.toTimedSyncRun

/-- Budget discharge on `symWitnessPlain.bad` (`livenessBudget 4 = 1`). -/
theorem symWitnessPlain_bad_budget :
    ByzantineBoundedG (livenessBudget 4) 4 symWitnessPlain.bad := by
  intro u
  have hEqFin :
      badSlotsIn symWitnessPlain.bad u 4 =
      badSlotsIn RunWitness.wBad u 4 := by
    ext s
    simp only [badSlotsIn, Finset.mem_filter, SymbolicSyncRun.bad, symWitnessPlain]
    tauto
  rw [hEqFin]
  exact RunWitness.wBad_budget u

/-- Non-vacuity of `symbolic_liveness_global_timed` via `symWitnessPlain`. -/
theorem symWitnessPlain_liveness_nonvacuous :
    (0 < symWitnessPlain.σ_t ∧ 0 < symWitnessPlain.δ_t ∧ 2 + 1 = c_max 4) ∧
    (∀ t (v : symWitnessPlain.Owner),
      validChain 4 (symWitnessPlain.postChain v t) = true ∧
      (symWitnessPlain.postChain v t).length ≥ 1 + honestSlotsIn symWitnessPlain.bad 1 t) := by
  have h4 : (4 : Nat) ≤ 4 := le_rfl
  have hΔ : (2 : Nat) + 1 ≤ cmax 4 := by decide
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro t v
  have h := (symbolic_liveness_global_timed symWitnessPlain h4 hΔ symWitnessPlain_bad_budget t).2 v
  exact ⟨h.1, h.2.2 (fun _ => trivial)⟩

/-- Non-vacuity of `MoltPaper.thm_symbolic_sync_run_nonvacuous` via `symWitnessPlain`. -/
theorem symbolic_sync_run_nonvacuous : MoltPaper.thm_symbolic_sync_run_nonvacuous :=
  ⟨symWitnessPlain, le_rfl, by decide, symWitnessPlain_bad_budget⟩

end SymWitnessPlain

end MoltPetit.Model
