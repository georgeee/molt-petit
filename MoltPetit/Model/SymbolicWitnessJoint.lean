import MoltPetit.Model.SymbolicWitnessExt
import MoltPetit.TS.SymbolicTSBridge

/-!
# Joint Non-Vacuity Witnesses for Symbolic Crypto Theorems

Constructs one full joint witness (`<name>_witness`) for each of the 27
extended symbolic-crypto theorems in `Spec/Statements.lean` not already
directly invoked in `MoltPetit/Model/SymbolicWitnessExt.lean` (i.e., all
31 theorems except #7, #26, #27, #28), plus the 2 `f9c013e` headline joint
witnesses (`symbolic_exposure_certified_agreement_on_witness`,
`symbolic_timed_safety_finality_witness`) and 2 concrete `h = 1` witnesses
(`symbolic_exposure_agreement_on_h1_witness`,
`symbolic_sched_exposure_certified_agreement_h1_witness`).

Three shared data sets:
1. **Group A (#1–#6, #29–#31):** `symTwoBlockExec` / `symTwoBlockTSExec` /
   `symTwoBlockSchedExec` with `twoSc` and `twoTsSc` (`n = 1`, depth `k = 1` / `h = 1`).
2. **Group B (#21–#25):** `symWitnessMode1` / `symWitnessMode2` / `symWitnessMode3`
   (`n = 4`, `φ = 3`, `ℓ = 4`, `t = 6 ≤ t' = 8`, `k = 1`).
3. **Group C (#8–#20):** Mode-3 (`n = 4`, `rosterGen := id`, `now = 14`, `Δ = 2`)
   over `symWChain 12` (10 blocks) and `symWChain 13` (11 blocks), using
   `traceSymSigOps` (plain `symSigOps.verify` over `TraceSig`, no block whitelist)
   and non-empty `Stolen := fun i j => i = 1 ∧ j = 0` (`stolenAt := fun i j r => i = 1 ∧ j = 0 ∧ r = 1`)
   with stolen-key fork events `mode3ForkEv` (signing `lockForkBlk`'s preimage hash)
   and `mode3ForkRawEv` (signing `lockForkBlk.id` as raw bytes) in `mode3Events 1`.
-/

namespace MoltPetit.Model

/-! ## Group A: Joint Witnesses on `symTwoBlockExec` / `twoSc` / `twoTsSc` (#1–#6, #29–#31) -/

section GroupA

private lemma twoG_slot_j : twoG.slot = 0 := rfl
private lemma twoG_height_j : twoG.height = 0 := rfl
private lemma twoG_prev_j : twoG.prev = Option.none := rfl
private lemma twoG_ki_j : twoG.keyIndex = 0 := rfl
private lemma twoB1_slot_j : twoB1.slot = 1 := rfl
private lemma twoB1_height_j : twoB1.height = 1 := rfl
private lemma twoB1_prev_j : twoB1.prev = Option.some twoG.id := rfl
private lemma twoB1_ch_j : twoB1.contentsHash = 0 := rfl
private lemma twoB1_ki_j : twoB1.keyIndex = 0 := rfl
private lemma twoB2_slot_j : twoB2.slot = 2 := rfl
private lemma twoB2_height_j : twoB2.height = 2 := rfl
private lemma twoB2_prev_j : twoB2.prev = Option.some twoB1.id := rfl
private lemma twoB2_ch_j : twoB2.contentsHash = 0 := rfl
private lemma twoB2_ki_j : twoB2.keyIndex = 0 := rfl

private lemma twoSc_strip_j : stripSigs twoSc = [twoG, twoB1, twoB2] := rfl
private lemma twoTsSc_strip_j : stripSigs twoTsSc = [twoB1, twoB2] := rfl

private lemma twoEvents_get1_j (k : Fin (twoEvents 1).length) :
    k.val = 0 ∧ (twoEvents 1)[k] = twoEv1 := by
  rcases k with ⟨k, hkLt⟩
  have hk : k = 0 := Nat.lt_one_iff.mp hkLt
  subst hk
  exact ⟨rfl, rfl⟩

private lemma twoEvents_get2_j (k : Fin (twoEvents 2).length) :
    k.val = 0 ∧ (twoEvents 2)[k] = twoEv2 := by
  rcases k with ⟨k, hkLt⟩
  have hk : k = 0 := Nat.lt_one_iff.mp hkLt
  subst hk
  exact ⟨rfl, rfl⟩

private lemma twoExec_honestClock_j {Adm : Block → Prop} :
    HonestClockOn Adm 0 (fun _ _ => False) (traceLog (symKeyOf 1) twoEvents) := by
  intro r B hLog _ _
  obtain ⟨k, hkSigns⟩ := mem_traceLog_iff.mp hLog
  rcases hkSigns with ⟨_, pSig, hBId, hDig⟩
  match r with
  | 0 => exact Fin.elim0 k
  | 1 =>
    rcases k with ⟨k, hkLt⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt
    subst hk0
    change msgDigest twoIdT1 = Option.some B.id at hDig
    rw [msgDigest_twoIdT1, Option.some.injEq] at hDig
    have hIdEq : B.id = twoB1.id := hDig.symm
    have hPreEq := SymTerm.hash.inj
      (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB1_id_eq)))
    simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hPreEq
    have hSlot : B.slot = 1 := hPreEq.2.1
    omega
  | 2 =>
    rcases k with ⟨k, hkLt⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hkLt
    subst hk0
    change msgDigest twoIdT2 = Option.some B.id at hDig
    rw [msgDigest_twoIdT2, Option.some.injEq] at hDig
    have hIdEq : B.id = twoB2.id := hDig.symm
    have hPreEq := SymTerm.hash.inj
      (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB2_id_eq)))
    simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hPreEq
    have hSlot : B.slot = 2 := hPreEq.2.1
    omega
  | _ + 3 => exact Fin.elim0 k

open Classical in
private lemma twoExec_exposureBounded_j :
    ExposureBounded 1 1 0 (fun _ _ => False) := by
  intro v
  simp

open Classical in
private lemma twoExec_exposureBoundedEver_j :
    ExposureBoundedEver 1 0 (fun _ _ => False) := by
  intro v
  simp

private lemma twoChain_valid_j : ValidChain 1 [twoG, twoB1, twoB2] := by
  apply validChain_sound
  have hGen : genesisOk twoG = true := by
    simp only [genesisOk, twoG_height_j, twoG_prev_j, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hLinks : linksOk [twoG, twoB1, twoB2] = true := by
    simp only [linksOk, childOk, twoG_slot_j, twoG_height_j, twoB1_slot_j, twoB1_height_j,
      twoB1_prev_j, twoB2_slot_j, twoB2_height_j, twoB2_prev_j, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨trivial, by omega, trivial⟩, ⟨trivial, by omega, trivial⟩, trivial⟩
  have hDense : maturedWindowsDense 1 [twoG, twoB1, twoB2] twoB2.slot = true := by
    rw [twoB2_slot_j]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense
    rw [decide_eq_true_eq]
    have huCases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases huCases with rfl | rfl | rfl <;>
      simp [quorum, windowCount, blockInWindow, twoG_slot_j, twoB1_slot_j, twoB2_slot_j]
  have hValEq : validChain 1 [twoG, twoB1, twoB2] =
      (genesisOk twoG && linksOk [twoG, twoB1, twoB2] &&
        maturedWindowsDense 1 [twoG, twoB1, twoB2] twoB2.slot) := rfl
  rw [hValEq, hGen, hLinks, hDense]
  rfl

private lemma twoSc_formed_j :
    ∀ B ∈ stripSigs twoSc, B ≠ twoG → SymFormed (symKeyOf 1) 0 twoG B := by
  intro B hB hne
  rw [twoSc_strip_j] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact symTwoBlockExec.hAdm (Or.inl rfl)
  · exact symTwoBlockExec.hAdm (Or.inr rfl)

private lemma twoB1_symSigned_j :
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 twoB1 :=
  symSignedAtNonGen_of_sigsOk
    (by
      have h : validSignedChainK 1 symSigOps symRegistry twoSc = true := twoSc_validK
      rw [validSignedChainK, Bool.and_eq_true] at h
      exact h.1)
    twoSc_formed_j twoSc_signedAt twoB1
    (by rw [twoSc_strip_j]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB1_slot_j, twoG_slot_j] at hS
      omega)

private lemma twoB2_symSigned_j :
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 twoB2 :=
  symSignedAtNonGen_of_sigsOk
    (by
      have h : validSignedChainK 1 symSigOps symRegistry twoSc = true := twoSc_validK
      rw [validSignedChainK, Bool.and_eq_true] at h
      exact h.1)
    twoSc_formed_j twoSc_signedAt twoB2
    (by rw [twoSc_strip_j]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB2_slot_j, twoG_slot_j] at hS
      omega)

private lemma twoChain_adm_j : ∀ B ∈ [twoG, twoB1, twoB2], B ≠ twoG → twoAdm B := by
  intro B hB hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma twoChain_signed_j :
    ∀ B ∈ [twoG, twoB1, twoB2], B ≠ twoG →
      SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B := by
  intro B hB hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact twoB1_symSigned_j
  · exact twoB2_symSigned_j

/-! ### TS Genesis `CertOps` and Widened `SymbolicExecution` for #1–#2 -/

def tsGenClaim : CertClaim :=
  { tipId := twoG.id, tipSlot := twoG.slot, tipHeight := twoG.height, tail := [] }

def tsGenCertOps : MoltPetit.CertOps where
  verify rc := decide (rc = 0)
  claim _ := toTSClaim tsGenClaim
  certFor _ := 0
  tipSig _ := twoTsSigG

private lemma twoG_id_eq_j : twoG.id = termToNat (.hash (genesisPreimage 0 twoG)) := by
  change termToNat (.hash (genesisPreimage 0 (genesisBlock 0))) =
    termToNat (.hash (genesisPreimage 0 twoG))
  congr 2

private lemma twoTsG_sigOn_j : TSSigOn 1 (tsSymSigOps 0) twoG twoTsSigG := by
  dsimp only [TSSigOn, tsSymSigOps, twoTsSigG, twoSigG]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, and_self, ↓reduceIte,
    Int.toNat_natCast, Nat.unpair_pair]
  rw [natToTerm?_termToNat]
  simp only [msgDigest, twoG_id_eq_j, decide_eq_true_eq]
  exact ⟨rfl, rfl, trivial⟩

private lemma tsGenClaim_grounded {Signed : Block → Prop} :
    GroundedCert 1 Signed twoG tsGenClaim := by
  have hGenOk : genesisOk twoG = true := by
    simp only [genesisOk, twoG_height_j, twoG_prev_j, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hTail : ([twoG].filter fun x => decide (twoG.slot + 2 - 1 ≤ x.slot)) = [] := by
    simp only [List.filter_cons, List.filter_nil, twoG_slot_j]
    decide
  have hG := GroundedCert.genesis (n := 1) (Signed := Signed) hGenOk twoG_slot_j
  simpa [tsGenClaim, hTail] using hG

private lemma tsGenHistory_grounded {Signed : Block → Prop} :
    GroundedHistory 1 Signed twoG tsGenClaim [twoG] where
  valid := by
    simp only [validChain, genesisOk, twoG_height_j, twoG_prev_j, linksOk,
      maturedWindowsDense, twoG_slot_j, List.range_zero, List.all_nil, List.getLast?_singleton]
    rfl
  head := rfl
  tip := ⟨twoG, rfl, rfl, rfl, rfl⟩
  tail_eq := by
    simp only [tsGenClaim, List.filter_cons, List.filter_nil, twoG_slot_j]
    decide
  len_eq := rfl
  signed := fun B hB => by
    simp only [List.mem_singleton] at hB
    exact Or.inl hB

private lemma twoTsSc_validateSuffix_j :
    MoltPetit.validateSuffix 1 (toTSClaim tsGenClaim)
      (MoltPetit.stripSigs (toTSSigned twoTsSc)) = true := by
  rw [show toTSSigned twoTsSc =
    .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
      twoB1.contentsHash twoB1.keyIndex twoTsSig1
      (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
        twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
    from rfl]
  dsimp only [MoltPetit.stripSigs, MoltPetit.validateSuffix, toTSClaim, tsGenClaim, toTSChain]
  simp only [twoG_slot_j, twoG_height_j, twoB1_slot_j, twoB1_height_j, twoB1_prev_j,
    twoB2_slot_j, twoB2_height_j, twoB2_prev_j, Option.map_some, Int.ofNat_eq_natCast,
    MoltPetit.linksFrom, MoltPetit.appendChains, MoltPetit.tipSlotFrom,
    MoltPetit.maturedDense, MoltPetit.anchorsDense, MoltPetit.windowDense,
    MoltPetit.windowCount, MoltPetit.quorum, beq_self_eq_true, Bool.and_self]
  decide

private lemma twoTsSc_validateCertified_j :
    MoltPetit.validateCertifiedChain 1 (tsSymSigOps 0) tsGenCertOps
      (.cc 0 (toTSSigned twoTsSc)) = true := by
  dsimp only [MoltPetit.validateCertifiedChain, tsGenCertOps]
  rw [twoTsSc_sigsOk, twoTsSc_validateSuffix_j]
  rfl

/-- Widened `SymbolicExecution` over `TSFormed 1 (tsSymSigOps 0) twoG` for #2. -/
def symTwoBlockTSExec :
    SymbolicExecution (TSFormed 1 (tsSymSigOps 0) twoG) (fun _ _ => False) twoG where
  gidSeed := 0
  gRand := 0
  keyOf := symKeyOf 1
  events := twoEvents
  hGFormed := symTwoBlockExec.hGFormed
  hAdm := fun _ hTS => symFormed_of_tsFormed symTwoBlockExec.hGFormed hTS
  hValidEv := symTwoBlockExec.hValidEv
  hPreKnow := by
    intro r k v t hm
    match r with
    | 0 => exact Fin.elim0 k
    | 1 =>
      obtain ⟨_, hEv⟩ := twoEvents_get1_j k
      rw [hEv] at hm; cases hm
    | 2 =>
      obtain ⟨_, hEv⟩ := twoEvents_get2_j k
      rw [hEv] at hm; cases hm
    | _ + 3 => exact Fin.elim0 k
  hCustody := by
    intro r k B
    dsimp only
    intro _ _
    match r with
    | 0 => exact Fin.elim0 k
    | 1 =>
      obtain ⟨_, hEv⟩ := twoEvents_get1_j k
      rw [hEv]
      exact Or.inl ⟨rfl, not_false⟩
    | 2 =>
      obtain ⟨_, hEv⟩ := twoEvents_get2_j k
      rw [hEv]
      exact Or.inl ⟨rfl, not_false⟩
    | _ + 3 => exact Fin.elim0 k
  hHonOnce := by
    intro r r' k k' B B'
    dsimp only
    intro hS1 hS2 _ _ hH1 hH2 hSlot
    have hAdmOf : ∀ {t : Nat} {j : Fin (twoEvents t).length} {X : Block},
        EventSignsBlock (symKeyOf 1) (twoEvents t)[j] X → twoAdm X := by
      intro t j X hS
      match t with
      | 0 => exact Fin.elim0 j
      | 1 =>
        obtain ⟨_, hEv⟩ := twoEvents_get1_j j
        rw [hEv] at hS
        rcases hS with ⟨_, _, hBId, hDig⟩
        change msgDigest twoIdT1 = Option.some X.id at hDig
        rw [msgDigest_twoIdT1, Option.some.injEq] at hDig
        have hIdEq : X.id = twoB1.id := hDig.symm
        have hPreEq := SymTerm.hash.inj
          (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB1_id_eq)))
        simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hPreEq
        left
        exact block_eq_of_fields_j hPreEq.2.1 hPreEq.2.2.1 (optNatTerm_inj_w hPreEq.2.2.2.1) hIdEq
          hPreEq.2.2.2.2.2.1 hPreEq.2.2.2.2.2.2
      | 2 =>
        obtain ⟨_, hEv⟩ := twoEvents_get2_j j
        rw [hEv] at hS
        rcases hS with ⟨_, _, hBId, hDig⟩
        change msgDigest twoIdT2 = Option.some X.id at hDig
        rw [msgDigest_twoIdT2, Option.some.injEq] at hDig
        have hIdEq : X.id = twoB2.id := hDig.symm
        have hPreEq := SymTerm.hash.inj
          (termToNat_injective (hBId.symm.trans (hIdEq.trans twoB2_id_eq)))
        simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at hPreEq
        right
        exact block_eq_of_fields_j hPreEq.2.1 hPreEq.2.2.1 (optNatTerm_inj_w hPreEq.2.2.2.1) hIdEq
          hPreEq.2.2.2.2.2.1 hPreEq.2.2.2.2.2.2
      | _ + 3 => exact Fin.elim0 j
    exact symTwoBlockExec.hHonOnce r r' k k' B B' hS1 hS2 (hAdmOf hS1) (hAdmOf hS2) hH1 hH2 hSlot
where
  optNatTerm_inj_w : Function.Injective optNatTerm := fun a b h => by
    cases a <;> cases b <;>
      simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
    exact congrArg Option.some h
  block_eq_of_fields_j {a b : Block}
      (h1 : a.slot = b.slot) (h2 : a.height = b.height) (h3 : a.prev = b.prev)
      (h4 : a.id = b.id) (h5 : a.contentsHash = b.contentsHash) (h6 : a.keyIndex = b.keyIndex) :
      a = b := by
    cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

/-- #1 Joint witness for `symbolic_ts_timed_certified_agreement` (`n = 1, k = 1`). -/
theorem symbolic_ts_timed_certified_agreement_witness :
    blockAt? ([twoG] ++ [twoB1, twoB2]) 1 = blockAt? ([twoG] ++ [twoB1, twoB2]) 1 := by
  refine symbolic_ts_timed_certified_agreement (σ := 0) (ℓ := 1) (φ := 0) (n := 1) le_rfl
    (Adm := twoAdm) (exposed := fun _ _ => False) (G := twoG) (R := 2)
    symTwoBlockExec rfl twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum])
    (Formed := twoAdm) (fun _ h => h)
    (certOps := tsGenCertOps) (certOps' := tsGenCertOps)
    (fun hc hVer => by
      have : hc = 0 := of_decide_eq_true hVer
      subst this
      exact ⟨tsGenClaim, rfl, tsGenClaim_grounded⟩)
    (fun hc hVer => by
      have : hc = 0 := of_decide_eq_true hVer
      subst this
      exact ⟨tsGenClaim, rfl, tsGenClaim_grounded⟩)
    twoTsSc_validateCertified_j twoTsSc_validateCertified_j
    twoTsSc_signedAt twoTsSc_signedAt
    twoTsSc_strip_j twoTsSc_strip_j
    (sTip := twoB2) (sTip' := twoB2) rfl rfl
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    rfl rfl
    tsGenHistory_grounded tsGenHistory_grounded
    (k := 1) (by decide) (by decide)

/-- #2 Joint witness for `symbolic_ts_deployed_agreement` (`n = 1, k = 1`, `Adm := TSFormed`). -/
theorem symbolic_ts_deployed_agreement_witness :
    blockAt? ([twoG] ++ stripSigs twoTsSc) 1 = blockAt? ([twoG] ++ stripSigs twoTsSc) 1 := by
  have hDeployed :
      MoltPetit.validateDeployed 1 2 0 0 (tsSymSigOps 0) tsGenCertOps
        (.cc 0 (toTSSigned twoTsSc)) = true := by
    dsimp only [MoltPetit.validateDeployed]
    have hLen : decide (0 < MoltPetit.lengthOfSigned (toTSSigned twoTsSc)) = true := by
      rw [show toTSSigned twoTsSc =
        .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
          twoB1.contentsHash twoB1.keyIndex twoTsSig1
          (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
            twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
        from rfl]
      decide
    have hRec : MoltPetit.recentOk 2 0 (MoltPetit.tipSlotFrom (tsGenCertOps.claim 0).tipSlot
        (MoltPetit.stripSigs (toTSSigned twoTsSc))) = true := by
      rw [show toTSSigned twoTsSc =
        .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
          twoB1.contentsHash twoB1.keyIndex twoTsSig1
          (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
            twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
        from rfl]
      dsimp only [MoltPetit.stripSigs, MoltPetit.tipSlotFrom, tsGenCertOps, toTSClaim, tsGenClaim]
      simp only [twoG_slot_j, twoB1_slot_j, twoB2_slot_j]
      decide
    have hFut : MoltPetit.futureOk 2 0 (MoltPetit.tipSlotFrom (tsGenCertOps.claim 0).tipSlot
        (MoltPetit.stripSigs (toTSSigned twoTsSc))) = true := by
      rw [show toTSSigned twoTsSc =
        .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
          twoB1.contentsHash twoB1.keyIndex twoTsSig1
          (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
            twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
        from rfl]
      dsimp only [MoltPetit.stripSigs, MoltPetit.tipSlotFrom, tsGenCertOps, toTSClaim, tsGenClaim]
      simp only [twoG_slot_j, twoB1_slot_j, twoB2_slot_j]
      decide
    have hIds : MoltPetit.idsOk (tsSymSigOps 0) (tsGenCertOps.tipSig 0)
        (toTSSigned twoTsSc) = true := twoTsSc_idsOk
    simp only [twoTsSc_validateCertified_j, hLen, hIds, hRec, hFut, Bool.and_self]
  have hUnf : ∀ hc : MoltPetit.RawCertificate, tsGenCertOps.verify hc = true →
      ∃ cl : CertClaim, tsGenCertOps.claim hc = toTSClaim cl ∧
        GroundedCert 1 (fun B =>
          SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B ∧
          TSFormed 1 (tsSymSigOps 0) twoG B) twoG cl ∧
        TSTipSigned 1 (tsSymSigOps 0) twoG cl (tsGenCertOps.tipSig hc) := by
    intro hc hVer
    have : hc = 0 := of_decide_eq_true hVer
    subst this
    exact ⟨tsGenClaim, rfl, tsGenClaim_grounded,
      ⟨twoG, rfl, rfl, rfl, TSFormed.genesis, twoTsG_sigOn_j⟩⟩
  refine symbolic_ts_deployed_agreement (σ := 0) (ℓ := 1) (φ := 0) (n := 1) le_rfl
    (Adm := TSFormed 1 (tsSymSigOps 0) twoG) (exposed := fun _ _ => False) (G := twoG)
    (R := 2) (R' := 2)
    symTwoBlockTSExec rfl twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum]) (fun _ h => h)
    (Δ := 0) (now := 2) (now' := 2) (lead := 0) (by decide) (by decide)
    (certOps := tsGenCertOps) (certOps' := tsGenCertOps) hUnf hUnf
    hDeployed hDeployed twoTsSc_signedAt twoTsSc_signedAt
    rfl rfl tsGenHistory_grounded tsGenHistory_grounded
    (k := 1) (by decide) (by decide)

/-- #3 Joint witness for `symbolic_keyrot_loss_agreement` (`n = 1, h = 1`). -/
theorem symbolic_keyrot_loss_agreement_witness :
    blockAt? (stripSigs twoSc) 1 = blockAt? (stripSigs twoSc) 1 :=
  symbolic_keyrot_loss_agreement (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
    symTwoBlockExec rfl twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum])
    (R := 2) twoSc_validK twoSc_validK rfl rfl
    (fun B hB hne => twoChain_adm_j B hB hne) (fun B hB hne => twoChain_adm_j B hB hne)
    twoSc_signedAt twoSc_signedAt
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

/-- #4 Joint witness for `symbolic_lockstep_loss_agreement` (`n = 1, h = 1`). -/
theorem symbolic_lockstep_loss_agreement_witness :
    blockAt? (stripSigs twoSc) 1 = blockAt? (stripSigs twoSc) 1 :=
  symbolic_lockstep_loss_agreement (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
    symTwoBlockExec rfl twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum])
    (R := 2) twoSc_validLock twoSc_validLock rfl rfl
    (fun B hB hne => twoChain_adm_j B hB hne) (fun B hB hne => twoChain_adm_j B hB hne)
    twoSc_signedAt twoSc_signedAt
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

/-- #5 Joint witness for `symbolic_sched_loss_agreement` (`n = 1, h = 1`). -/
theorem symbolic_sched_loss_agreement_witness :
    blockAt? (stripSigs twoSc) 1 = blockAt? (stripSigs twoSc) 1 :=
  symbolic_sched_loss_agreement (n := 1) (σ := 0) (ℓ := 1) (φ := 0) (schedule := fun _ => 0) le_rfl
    symTwoBlockExec rfl twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum])
    (R := 2) twoSc_validSched twoSc_validSched rfl rfl
    (fun B hB hne => twoChain_adm_j B hB hne) (fun B hB hne => twoChain_adm_j B hB hne)
    twoSc_signedAt twoSc_signedAt
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

private lemma schedCertExposed_false_j (s r : Nat) :
    ¬ schedExposed 1 (fun _ => 0) (fun _ _ => False) (fun _ _ _ => False) s r := by
  rintro (h | ⟨_, _, h⟩) <;> exact h

open Classical in
private lemma symTwoBlockSched_exposureBounded_j :
    ExposureBounded 1 1 0
      (schedExposed 1 (fun _ => 0) (fun _ _ => False) (fun _ _ _ => False)) := by
  intro v
  have hEmpty :
      ((Finset.Ico v (v + 1)).filter fun s =>
        ∃ r, v ≤ r + 1 ∧ r < v + 1 + 0 ∧
          schedExposed 1 (fun _ => 0) (fun _ _ => False) (fun _ _ _ => False) s r) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    intro _ ⟨r, _, _, hExp⟩
    exact schedCertExposed_false_j s r hExp
  rw [hEmpty, Finset.card_empty]
  exact Nat.zero_le _

private lemma symTwoBlockSched_honestClock_j :
    HonestClockOn (fun B => twoAdm B ∧ (fun _ => 0) B.slot ≤ B.keyIndex) 0
      (schedExposed 1 (fun _ => 0) (fun _ _ => False) (fun _ _ _ => False))
      (traceLog (symKeyOf 1) twoEvents) :=
  fun _ _ hLog _ _ => twoExec_honestClock_j (Adm := fun _ => True) hLog trivial (fun h => h)

/-- #6 Joint witness for `symbolic_sched_exposure_agreement` (`n = 1, h = 1`). -/
theorem symbolic_sched_exposure_agreement_witness :
    blockAt? (stripSigs twoSc) 1 = blockAt? (stripSigs twoSc) 1 :=
  symbolic_sched_exposure_agreement (n := 1) (σ := 0) (ℓ := 1) (φ := 0)
    (schedule := fun _ => 0) le_rfl
    (Controlled := fun _ _ => False) (Stolen := fun _ _ _ => False)
    symTwoBlockSchedExec rfl symTwoBlockSched_honestClock_j symTwoBlockSched_exposureBounded_j
    (by simp [maxByzantine, quorum])
    (R := 2) twoSc_validSched twoSc_validSched rfl rfl
    (fun B hB hne => twoChain_adm_j B hB hne) (fun B hB hne => twoChain_adm_j B hB hne)
    twoSc_signedAt twoSc_signedAt
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

/-- #29 Joint witness for `symbolic_exposure_agreement_ever_on` (`n = 1, h = 1`). -/
theorem symbolic_exposure_agreement_ever_on_witness :
    blockAt? [twoG, twoB1, twoB2] 1 = blockAt? [twoG, twoB1, twoB2] 1 :=
  symbolic_exposure_agreement_ever_on (n := 1) (φ := 0) le_rfl
    symTwoBlockExec twoExec_exposureBoundedEver_j
    twoChain_valid_j twoChain_valid_j rfl rfl
    twoChain_adm_j twoChain_adm_j (R := 2)
    twoChain_signed_j twoChain_signed_j
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

private lemma schedCertGroundedHistory_j :
    GroundedHistory 1
      (fun B => SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B ∧ twoAdm B)
      twoG schedCertClaim [twoG, twoB1] where
  valid := schedCert_groundedHistory.valid
  head := schedCert_groundedHistory.head
  tip := schedCert_groundedHistory.tip
  tail_eq := schedCert_groundedHistory.tail_eq
  len_eq := schedCert_groundedHistory.len_eq
  signed := fun B hB => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨twoB1_symSigned_j, Or.inl rfl⟩

/-- #30 Joint witness for `symbolic_exposure_certified_agreement_ever_on` (`n = 1, h = 1`). -/
theorem symbolic_exposure_certified_agreement_ever_on_witness :
    blockAt? ([twoG, twoB1] ++ [twoB2]) 1 = blockAt? ([twoG, twoB1] ++ [twoB2]) 1 :=
  symbolic_exposure_certified_agreement_ever_on (n := 1) (φ := 0) le_rfl
    symTwoBlockExec twoExec_exposureBoundedEver_j (R := 2)
    (cl := schedCertClaim) (cl' := schedCertClaim)
    (s₁ := twoB2) (s₁' := twoB2) (srest := []) (srest' := [])
    (sTip := twoB2) (sTip' := twoB2) rfl rfl
    ⟨by rw [twoB2_height_j, schedCertClaim, twoB1_height_j],
      by dsimp only [schedCertClaim]; rw [twoB1_slot_j, twoB2_slot_j]; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev_j⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot_j, twoB2_slot_j] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      unfold windowCount blockInWindow
      simp [twoB2_slot_j])
    ⟨by rw [twoB2_height_j, schedCertClaim, twoB1_height_j],
      by dsimp only [schedCertClaim]; rw [twoB1_slot_j, twoB2_slot_j]; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev_j⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot_j, twoB2_slot_j] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      unfold windowCount blockInWindow
      simp [twoB2_slot_j])
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSigned_j, Or.inr rfl⟩)
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSigned_j, Or.inr rfl⟩)
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    schedCertGroundedHistory_j schedCertGroundedHistory_j
    (h := 1) (by decide) (by decide)

/-- #31 Joint witness for `symbolic_exposure_no_early_signing_ever_on` (`n = 1, B = twoB2, r = 2`). -/
theorem symbolic_exposure_no_early_signing_ever_on_witness :
    twoB2.slot ≤ 2 + (1 + maxByzantine 1 + 0 + 1 - quorum 1) :=
  symbolic_exposure_no_early_signing_ever_on (n := 1) (σ := 0) (φ := 0) le_rfl
    symTwoBlockExec twoExec_honestClock_j twoExec_exposureBoundedEver_j
    twoChain_valid_j rfl twoChain_adm_j (R := 2) twoChain_signed_j
    (B := twoB2) (by simp)
    (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB2_slot_j, twoG_slot_j] at hS
      omega)
    (by rw [twoB2_slot_j]; omega)
    (r := 2) (by
      rw [mem_traceLog_iff]
      exact ⟨⟨0, by simp [symTwoBlockExec, twoEvents]⟩,
        ⟨rfl, twoSig1, twoB2_id_eq, msgDigest_twoIdT2⟩⟩)

/-- Joint witness for `symbolic_exposure_certified_agreement_on` (`n = 1, σ = 0, ℓ = 1, φ = 0, R = 2, h = 1`). -/
theorem symbolic_exposure_certified_agreement_on_witness :
    blockAt? ([twoG, twoB1] ++ [twoB2]) 1 = blockAt? ([twoG, twoB1] ++ [twoB2]) 1 :=
  symbolic_exposure_certified_agreement_on (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
    symTwoBlockExec twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum]) (R := 2)
    (cl := schedCertClaim) (cl' := schedCertClaim)
    (s₁ := twoB2) (s₁' := twoB2) (srest := []) (srest' := [])
    (sTip := twoB2) (sTip' := twoB2) rfl rfl
    ⟨by rw [twoB2_height_j, schedCertClaim, twoB1_height_j],
      by dsimp only [schedCertClaim]; rw [twoB1_slot_j, twoB2_slot_j]; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev_j⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot_j, twoB2_slot_j] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      unfold windowCount blockInWindow
      simp [twoB2_slot_j])
    ⟨by rw [twoB2_height_j, schedCertClaim, twoB1_height_j],
      by dsimp only [schedCertClaim]; rw [twoB1_slot_j, twoB2_slot_j]; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev_j⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot_j, twoB2_slot_j] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      unfold windowCount blockInWindow
      simp [twoB2_slot_j])
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSigned_j, Or.inr rfl⟩)
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSigned_j, Or.inr rfl⟩)
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    schedCertGroundedHistory_j schedCertGroundedHistory_j
    (h := 1) (by decide) (by decide)

/-- Concrete `h = 1` witness for `symbolic_exposure_agreement_on` (`n = 1`). -/
theorem symbolic_exposure_agreement_on_h1_witness :
    blockAt? [twoG, twoB1, twoB2] 1 = blockAt? [twoG, twoB1, twoB2] 1 :=
  symbolic_exposure_agreement_on (n := 1) (σ := 0) (ℓ := 1) (φ := 0) le_rfl
    symTwoBlockExec twoExec_honestClock_j twoExec_exposureBounded_j
    (by simp [maxByzantine, quorum])
    twoChain_valid_j twoChain_valid_j rfl rfl
    twoChain_adm_j twoChain_adm_j (R := 2)
    twoChain_signed_j twoChain_signed_j
    (tip := twoB2) (tip' := twoB2) rfl rfl
    (by rw [twoB2_slot_j]) (by rw [twoB2_slot_j])
    (h := 1) (by decide) (by decide)

/-- Concrete `h = 1` witness for `symbolic_sched_exposure_certified_agreement` (`n = 1`). -/
theorem symbolic_sched_exposure_certified_agreement_h1_witness :
    blockAt? ([twoG, twoB1] ++ [twoB2]) 1 = blockAt? ([twoG, twoB1] ++ [twoB2]) 1 :=
  symSchedExposureCert_witness_nonvacuous.2.2 (h := 1) (by decide)

end GroupA

/-! ## Group B: Joint Witnesses on `symWitnessMode1/2/3` (#21–#25, `n = 4, φ = 3, ℓ = 4, t = 6`) -/

section GroupB

open Classical in
private lemma symWitnessMode_exposureBounded :
    ExposureBounded 4 4 3 symWitnessPlain.exposed := by
  intro v
  have hSub :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 4 ∧ r < v + 4 + 3 ∧ symWitnessPlain.exposed s r) ⊆
      badSlotsIn RunWitness.wBad v 4 := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico, badSlotsIn] at hs ⊢
    rcases hs with ⟨hv, _, _, _, hExp⟩
    exact ⟨hv, hExp⟩
  have hLe := Finset.card_le_card hSub
  have hBud := RunWitness.wBad_budget v
  have hEq : livenessBudget 4 = maxByzantine 4 := by decide
  omega

private lemma symWChain_len_eq (t : Nat) : (symWChain t).length = t + 1 - (t + 1) / 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · rw [ih]; omega
    · rw [List.length_append, List.length_singleton, ih]; omega

private lemma symWitnessMode1_post_len6 :
    1 + 4 < (symWitnessMode1.postChain ⟨0, by decide⟩ 6).length := by
  change 1 + 4 < (symWChain 6).length
  rw [symWChain_len_eq 6]
  omega

private lemma symWitnessMode1_post_len8 :
    1 + 4 < (symWitnessMode1.postChain ⟨1, by decide⟩ 8).length := by
  change 1 + 4 < (symWChain 8).length
  rw [symWChain_len_eq 8]
  omega

private lemma symWitnessMode2_post_len6 :
    1 + 4 < (symWitnessMode2.postChain ⟨0, by decide⟩ 6).length := by
  change 1 + 4 < (symWChain 6).length
  rw [symWChain_len_eq 6]
  omega

private lemma symWitnessMode2_post_len8 :
    1 + 4 < (symWitnessMode2.postChain ⟨1, by decide⟩ 8).length := by
  change 1 + 4 < (symWChain 8).length
  rw [symWChain_len_eq 8]
  omega

private lemma symWitnessMode3_post_len6 :
    1 + 4 < (symWitnessMode3.postChain ⟨0, by decide⟩ 6).length := by
  change 1 + 4 < (symWChain 6).length
  rw [symWChain_len_eq 6]
  omega

private lemma symWitnessMode3_post_len8 :
    1 + 4 < (symWitnessMode3.postChain ⟨1, by decide⟩ 8).length := by
  change 1 + 4 < (symWChain 8).length
  rw [symWChain_len_eq 8]
  omega

/-- Joint witness for `symbolic_timed_safety_finality`
    (`n = 4, φ = 3, ℓ = 4, t = 6 ≤ t' = 8, k = 1`). -/
theorem symbolic_timed_safety_finality_witness :
    blockAt? (symWitnessMode1.toSymbolicSafetyRun.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode1.toSymbolicSafetyRun.postChain ⟨0, by decide⟩ 8) 1 :=
  symbolic_timed_safety_finality symWitnessMode1.toSymbolicSafetyRun (ℓ := 4) (φ := 3)
    (by decide) (by decide) symWitnessMode_exposureBounded
    (by
      change 4 + maxByzantine 4 + (1 + 4 - 1) / 4 + 1 ≤ quorum 4 + 4
      decide)
    ⟨0, by decide⟩ (t := 6) (t' := 8) (by decide) (k := 1)
    symWitnessMode1_post_len6

/-- #21 Joint witness for `symbolic_timed_safety_finality_cross` (`n = 4, φ = 3, ℓ = 4, t = 6, t' = 8, k = 1`). -/
theorem symbolic_timed_safety_finality_cross_witness :
    blockAt? (symWitnessMode1.toSymbolicSafetyRun.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode1.toSymbolicSafetyRun.postChain ⟨1, by decide⟩ 8) 1 :=
  symbolic_timed_safety_finality_cross symWitnessMode1.toSymbolicSafetyRun (ℓ := 4) (φ := 3)
    (by decide) (by decide) symWitnessMode_exposureBounded
    (by
      change 4 + maxByzantine 4 + (1 + 4 - 1) / 4 + 1 ≤ quorum 4 + 4
      decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ 6 8 (k := 1)
    symWitnessMode1_post_len6 symWitnessMode1_post_len8

/-- #22 Joint witness for `symbolic_liveness_finality` (`n = 4, t = 6 ≤ t' = 8, k = 1`). -/
theorem symbolic_liveness_finality_witness :
    blockAt? (symWitnessMode1.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode1.postChain ⟨0, by decide⟩ 8) 1 :=
  symbolic_liveness_finality symWitnessMode1
    (by decide) (by decide) symWitnessPlain_bad_budget
    ⟨0, by decide⟩ (t := 6) (t' := 8) (by decide) (k := 1)
    symWitnessMode1_post_len6

/-- #23 Joint witness for `symbolic_liveness_finality_cross` (`n = 4, t = 6, t' = 8, k = 1`). -/
theorem symbolic_liveness_finality_cross_witness :
    blockAt? (symWitnessMode2.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode2.postChain ⟨1, by decide⟩ 8) 1 :=
  symbolic_liveness_finality_cross symWitnessMode2
    (by decide) (by decide) symWitnessPlain_bad_budget
    ⟨0, by decide⟩ ⟨1, by decide⟩ 6 8 (k := 1)
    symWitnessMode2_post_len6 symWitnessMode2_post_len8

/-- #24 Joint witness for `symbolic_timed_run_finality` (`n = 4, φ = 3, ℓ = 4, t = 6 ≤ t' = 8, k = 1`). -/
theorem symbolic_timed_run_finality_witness :
    blockAt? (symWitnessMode2.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode2.postChain ⟨0, by decide⟩ 8) 1 :=
  symbolic_timed_run_finality symWitnessMode2 (ℓ := 4) (φ := 3)
    (by decide) (by decide) symWitnessMode_exposureBounded
    (by
      change 4 + maxByzantine 4 + (1 + 4 - 1) / 4 + 1 ≤ quorum 4 + 4
      decide)
    ⟨0, by decide⟩ (t := 6) (t' := 8) (by decide) (k := 1)
    symWitnessMode2_post_len6

/-- #25 Joint witness for `symbolic_timed_run_finality_cross` (`n = 4, φ = 3, ℓ = 4, t = 6, t' = 8, k = 1`). -/
theorem symbolic_timed_run_finality_cross_witness :
    blockAt? (symWitnessMode3.postChain ⟨0, by decide⟩ 6) 1 =
      blockAt? (symWitnessMode3.postChain ⟨1, by decide⟩ 8) 1 :=
  symbolic_timed_run_finality_cross symWitnessMode3 (ℓ := 4) (φ := 3)
    (by decide) (by decide) symWitnessMode_exposureBounded
    (by
      change 4 + maxByzantine 4 + (1 + 4 - 1) / 4 + 1 ≤ quorum 4 + 4
      decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ 6 8 (k := 1)
    symWitnessMode3_post_len6 symWitnessMode3_post_len8

end GroupB

/-! ## Group C: Mode-3 Joint Witnesses (#8–#20, `n = 4, rosterGen := id`, `symWChain 12/13/14`, non-empty `Stolen`) -/

section GroupC

private lemma symWBlk_slot_j (s : Nat) : (symWBlk s).slot = s := by cases s <;> rfl
private lemma symWBlk_height_j (s : Nat) : (symWBlk s).height = s - s / 4 := by cases s <;> rfl
private lemma symWBlk_ki_j (s : Nat) : (symWBlk s).keyIndex = s / 4 := by cases s <;> rfl
private lemma symWBlk_ch_j (s : Nat) : (symWBlk s).contentsHash = 0 := by cases s <;> rfl

private lemma symWPair_parent_j (s : Nat) :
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

private lemma symWBlk_prev_j (s : Nat) (hs : 1 ≤ s) :
    (symWBlk s).prev = Option.some (symWBlk (symParentSlot s)).id := by
  cases s with
  | zero => omega
  | succ k =>
    change Option.some (if (k + 1) % 4 = 0 then (symWPair k).2 else (symWPair k).1).1.id = _
    rw [symWPair_parent_j]

private lemma symWBlk_id_j (s : Nat) : (symWBlk s).id = termToNat (symWIdT s) := by
  cases s with
  | zero => rfl
  | succ k =>
    simp only [symWBlk, symWPair, symWIdT]
    apply congrArg termToNat
    apply congrArg SymTerm.hash
    rw [symWPair_parent_j]
    simp only [blockPreimage]

private lemma symWSig_eq_j (s : Nat) :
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
    rw [symWPair_parent_j]
    dsimp only
    simp only [blockPreimage, symWBlk_slot_j, symWBlk_height_j,
      symWBlk_prev_j (k + 1) (Nat.succ_pos k), symWBlk_ch_j, symWBlk_ki_j]

private lemma symWEv_sigTerm_j (r : Nat) :
    (symWEv r).sigTerm = symWSig r := by
  rw [symWSig_eq_j r]
  rfl

private lemma symWIdT_isHash_j (s : Nat) : ∃ t, symWIdT s = .hash t := by
  cases s with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, rfl⟩

/-! ### Real Trace `mode3Events` with Honest `symWEvents` + Stolen-Key Fork Events `mode3ForkEv` & `mode3ForkRawEv` -/

def mode3ForkEv : SymEvent :=
  { key := (1, 0)
  , msg := .hash (blockPreimage lockForkBlk (.nat 999))
  , rand := 0
  , honest := false }

def mode3ForkRawEv : SymEvent :=
  { key := (1, 0)
  , msg := .nat lockForkBlk.id
  , rand := 1
  , honest := false }

def mode3Events (r : Nat) : List SymEvent :=
  if r = 1 then [symWEv 1, mode3ForkEv, mode3ForkRawEv] else symWEvents r

lemma mode3ForkEv_signs_lockForkBlk :
    EventSignsBlock (symKeyOf 4) mode3ForkEv lockForkBlk :=
  ⟨rfl, .nat 999, rfl, rfl⟩

lemma mode3ForkRawEv_signs_lockForkBlk :
    EventSignsBlock (symKeyOf 4) mode3ForkRawEv lockForkBlk :=
  ⟨rfl, .nat 999, rfl, rfl⟩

def mode3Stolen : Nat → Nat → Prop := fun i j => i = 1 ∧ j = 0

def mode3StolenAt : Nat → Nat → Nat → Prop := fun i j r => i = 1 ∧ j = 0 ∧ r = 1

def mode3HonestSigned : SigningLog := fun i s =>
  if s = 0 ∧ i = 0 then some (symWBlk 0)
  else if 1 ≤ s ∧ s % 4 ≠ 3 ∧ i = s % 4 then some (symWBlk s)
  else none

/-- Signature type restricted to terms derivable from `publishedBy mode3Events (symKeyOf 4) 0 0 symG R`. -/
def TraceSig (R : Nat) : Type :=
  { s : SymTerm // Derivable (publishedBy mode3Events (symKeyOf 4) 0 0 symG R) s }

/-- Plain `symSigOps.verify` lifted to `TraceSig R` (no block whitelist). -/
def traceSymSigOps (R : Nat) : SigOps (TraceSig R) (Nat × Nat) (Nat × Nat) where
  sign _ _ := ⟨.hash (genesisPreimage 0 symG), Derivable.pub (Or.inl (Or.inl rfl))⟩
  verify pk B s := symSigOps.verify pk B s.1

private lemma symWSig_derivable_mode3Events {s R : Nat} (hsR : s ≤ R) (hsGood : s % 4 ≠ 3) :
    Derivable (publishedBy mode3Events (symKeyOf 4) 0 0 symG R) (symWSig s) := by
  cases s with
  | zero => exact Derivable.pub (Or.inl (Or.inr rfl))
  | succ k =>
    have hMem : symWEv (k + 1) ∈ mode3Events (k + 1) := by
      unfold mode3Events symWEvents
      by_cases hk0 : k + 1 = 1
      · simp [hk0]
      · have hkPos : k ≠ 0 := by omega
        simp [hk0, hkPos, hsGood]
    have hPub : symWSig (k + 1) ∈ eventPub (symWEv (k + 1)) :=
      (symWEv_sigTerm_j (k + 1)).symm
    exact Derivable.pub (Or.inr ⟨k + 1, hsR, symWEv (k + 1), hMem, hPub⟩)

private lemma mode3Events_pub_isHashOrSig (R : Nat) :
    ∀ t ∈ publishedBy mode3Events (symKeyOf 4) 0 0 symG R, IsHashOrSig t := by
  intro t ht
  rcases ht with hInit | ⟨r, _, ev, _, rfl⟩
  · rcases hInit with rfl | rfl <;> trivial
  · trivial

private lemma lock_schedUnforgeableOn {InScope : Block → Prop}
    (hHashed : ∀ B, InScope B → SymHashed 0 B) {R now Δ : Nat} :
    SchedUnforgeableOn InScope 4 (fun _ => 0) (traceSymSigOps R) symRegistry
      (fun _ => False) mode3Stolen mode3HonestSigned now Δ where
  unforgeable := by
    intro sc sb j _ _ hScope _ hVer _ hNotStolen
    dsimp only [traceSymSigOps, symSigOps, symRegistry] at hVer
    rcases hSig : sb.sig.1 with _ | _ | _ | _ | _ | ⟨i, k, m, ρ⟩
    · simp [hSig] at hVer
    · simp [hSig] at hVer
    · simp [hSig] at hVer
    · simp [hSig] at hVer
    · simp [hSig] at hVer
    · rw [hSig, decide_eq_true_eq] at hVer
      rcases hVer with ⟨rfl, rfl, hDig⟩
      have hDer : Derivable (publishedBy mode3Events (symKeyOf 4) 0 0 symG R)
          (.sig (producerForSlot 4 sb.block.slot) k m ρ) := by
        rw [← hSig]; exact sb.sig.2
      have hMem := derivable_sig_mem (mode3Events_pub_isHashOrSig R) hDer
      have hSBHash : SymHashed 0 sb.block := hHashed sb.block hScope
      rcases hMem with hInit | ⟨r, _, ev, hEv, hPub⟩
      · rcases hInit with hEq | hEq
        · cases hEq
        · simp only [SymTerm.sig.injEq] at hEq
          rcases hEq with ⟨_, _, hm, _⟩
          rw [hm] at hDig
          have hIdNat : sb.block.id = (symWBlk 0).id :=
            (Option.some.inj hDig).symm.trans (symWBlk_id_j 0).symm
          have hW0Hash : SymHashed 0 (symWBlk 0) := Or.inl ⟨rfl, symWBlk_id_j 0⟩
          have hBlkEq : sb.block = symWBlk 0 := symHashed_id_inj hSBHash hW0Hash hIdNat
          rw [hBlkEq]
          rfl
      · change SymTerm.sig (producerForSlot 4 sb.block.slot) k m ρ = ev.sigTerm at hPub
        unfold mode3Events at hEv
        split_ifs at hEv with hr1
        · subst hr1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hEv
          rcases hEv with rfl | rfl | rfl
          · simp only [SymEvent.sigTerm, symWEv, SymTerm.sig.injEq] at hPub
            rcases hPub with ⟨_, _, hm, _⟩
            rw [hm] at hDig
            have hIdNat : sb.block.id = (symWBlk 1).id :=
              (Option.some.inj hDig).symm.trans (symWBlk_id_j 1).symm
            have hW1Hash : SymHashed 0 (symWBlk 1) :=
              Or.inr ⟨symWSig (symParentSlot 1), symWBlk_id_j 1⟩
            have hBlkEq : sb.block = symWBlk 1 := symHashed_id_inj hSBHash hW1Hash hIdNat
            rw [hBlkEq]
            rfl
          · simp only [SymEvent.sigTerm, mode3ForkEv, SymTerm.sig.injEq] at hPub
            rcases hPub with ⟨hProd, hk, _⟩
            exact False.elim (hNotStolen ⟨hProd, hk⟩)
          · simp only [SymEvent.sigTerm, mode3ForkRawEv, SymTerm.sig.injEq] at hPub
            rcases hPub with ⟨hProd, hk, _⟩
            exact False.elim (hNotStolen ⟨hProd, hk⟩)
        · simp only [symWEvents] at hEv
          split_ifs at hEv with hrGood
          · simp only [List.mem_singleton] at hEv
            subst hEv
            simp only [SymEvent.sigTerm, symWEv, SymTerm.sig.injEq] at hPub
            rcases hPub with ⟨_, _, hm, _⟩
            obtain ⟨t', ht'⟩ := symWIdT_isHash_j r
            rw [hm, ht', msgDigest, Option.some.injEq] at hDig
            have hIdNat : sb.block.id = (symWBlk r).id :=
              (hDig.symm.trans (congrArg termToNat ht'.symm)).trans (symWBlk_id_j r).symm
            have hWRHash : SymHashed 0 (symWBlk r) := by
              cases r with
              | zero => exact absurd hrGood.1 (by omega)
              | succ m => exact Or.inr ⟨symWSig (symParentSlot (m + 1)), symWBlk_id_j (m + 1)⟩
            have hBlkEq : sb.block = symWBlk r := symHashed_id_inj hSBHash hWRHash hIdNat
            have hr0 : r ≠ 0 := by omega
            rw [hBlkEq, symWBlk_slot_j r]
            simp [mode3HonestSigned, producerForSlot, hr0, hrGood.1, hrGood.2]
          · simp at hEv

private lemma mode3HonestSigned_declared :
    ∀ ⦃i s : Nat⦄ ⦃B : Block⦄, mode3HonestSigned i s = some B → B.keyIndex = id (s / 4) := by
  intro i s B h
  dsimp only [mode3HonestSigned] at h
  split_ifs at h with h0 h1
  · cases h; simp [h0.1, symWBlk_ki_j]
  · cases h; exact symWBlk_ki_j s

open Classical in
private lemma lockWindowBound (now Δ : Nat) :
    ∀ W, now + 2 ≤ (W + 2) * 4 + Δ →
      (badSlotsIn (badLockAt 4 id (fun _ => False) mode3Stolen) (W * 4) 4).card ≤ maxByzantine 4 := by
  intro W _
  have hSub :
      badSlotsIn (badLockAt 4 id (fun _ => False) mode3Stolen) (W * 4) 4 ⊆ {1} := by
    intro s hs
    simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, badLockAt, mode3Stolen,
      false_or, Finset.mem_singleton] at hs ⊢
    rcases hs.2 with ⟨hs1, hs4⟩
    have hW0 : s / 4 = 0 := hs4
    have hS4 : s < 4 := by omega
    simp only [producerForSlot] at hs1
    omega
  exact le_trans (Finset.card_le_card hSub) (by decide)

open Classical in
private lemma lockGenBound :
    ∀ j : Nat, ((Finset.range 4).filter (fun i => mode3Stolen i j)).card ≤ maxByzantine 4 := by
  intro j
  have hSub : (Finset.range 4).filter (fun i => mode3Stolen i j) ⊆ {1} := by
    intro i hi
    simp only [Finset.mem_filter, mode3Stolen, Finset.mem_singleton] at hi ⊢
    exact hi.2.1
  exact le_trans (Finset.card_le_card hSub) (by decide)

def mode3PackageGenOn {InScope : Block → Prop} (hHashed : ∀ B, InScope B → SymHashed 0 B)
    (R now Δ : Nat) :
    LockstepPackageGenOn InScope 4 id (traceSymSigOps R) symRegistry
      (fun _ => False) mode3Stolen mode3HonestSigned now Δ where
  unforgeable := lock_schedUnforgeableOn hHashed
  declared := mode3HonestSigned_declared
  windowBound := lockWindowBound now Δ
  genBound := lockGenBound

open Classical in
def mode3PackageOn {InScope : Block → Prop} (hHashed : ∀ B, InScope B → SymHashed 0 B)
    (R now Δ : Nat) :
    LockstepPackageOn InScope 4 id (traceSymSigOps R) symRegistry
      (fun _ => False) mode3Stolen mode3HonestSigned now Δ symG 0 1 where
  unforgeable := lock_schedUnforgeableOn hHashed
  declared := mode3HonestSigned_declared
  genesis_gen := rfl
  rentBound := by
    intro u
    simp [badSlotsIn]
  exposedBound := by
    intro u
    have hSub :
        exposedProducersSched 4 (lagSched 4 id) mode3Stolen u ⊆ {1} := by
      intro p hp
      simp only [exposedProducersSched, Finset.mem_image, Finset.mem_filter,
        theftSched, mode3Stolen, Finset.mem_singleton] at hp ⊢
      rcases hp with ⟨s, ⟨_, _, _, hs, _⟩, rfl⟩
      exact hs
    exact le_trans (Finset.card_le_card hSub) (by decide)
  budget_le := by decide

open Classical in
def mode3PackageTimedOn {InScope : Block → Prop} (hHashed : ∀ B, InScope B → SymHashed 0 B)
    (R now Δ : Nat) :
    LockstepPackageTimedOn InScope 4 id (traceSymSigOps R) symRegistry
      (fun _ => False) mode3StolenAt mode3HonestSigned now Δ where
  unforgeable := by
    have hEq : stolenOf mode3StolenAt = mode3Stolen := by
      ext i j
      simp [stolenOf, mode3StolenAt, mode3Stolen]
    rw [hEq]
    exact lock_schedUnforgeableOn hHashed
  declared := mode3HonestSigned_declared
  notAfter := by
    intro i j r hr
    rcases hr with ⟨_, rfl, rfl⟩
    decide
  windowBound := by
    intro W _
    have hSub :
        badSlotsIn (fun s => False ∨
          ∃ r, mode3StolenAt (producerForSlot 4 s) (id W) r ∧ id (r / 4) ≤ id W)
          (W * 4) 4 ⊆ {1} := by
      intro s hs
      simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, mode3StolenAt,
        false_or, Finset.mem_singleton] at hs ⊢
      rcases hs with ⟨hsWin, r, ⟨hp, hW, rfl⟩, _⟩
      have hW0 : W = 0 := hW
      subst hW0
      simp only [producerForSlot] at hp
      omega
    exact le_trans (Finset.card_le_card hSub) (by decide)
  preRetirementTheftBound := by
    intro j
    have hSub : preRetirementTheftProducers 4 id mode3StolenAt j ⊆ {1} := by
      intro i hi
      simp only [preRetirementTheftProducers, Finset.mem_filter, mode3StolenAt,
        Finset.mem_singleton] at hi ⊢
      rcases hi.2 with ⟨r, ⟨hi1, _⟩, _⟩
      exact hi1
    exact le_trans (Finset.card_le_card hSub) (by decide)

/-! ### Full Signed Chains `symWTraceChain` & Certified Suffix `symWSfx` from `symWChain` -/

private noncomputable def symWTraceChainAux (R : Nat) :
    ∀ (t : Nat), t ≤ R → SignedChain (TraceSig R)
  | 0, _ => [⟨symWBlk 0, ⟨symWSig 0, symWSig_derivable_mode3Events (Nat.zero_le R) (by decide)⟩⟩]
  | t + 1, hLe =>
    if h3 : (t + 1) % 4 = 3 then
      symWTraceChainAux R t (Nat.le_of_succ_le hLe)
    else
      symWTraceChainAux R t (Nat.le_of_succ_le hLe) ++
        [⟨symWBlk (t + 1), ⟨symWSig (t + 1), symWSig_derivable_mode3Events hLe h3⟩⟩]

private lemma symWTraceChainAux_strip (R t : Nat) (ht : t ≤ R) :
    stripSigs (symWTraceChainAux R t ht) = symWChain t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWTraceChainAux symWChain
    split
    · exact ih (Nat.le_of_succ_le ht)
    · simp only [stripSigs, List.map_append, List.map_cons, List.map_nil]
      exact congrArg (· ++ [symWBlk (t + 1)]) (ih (Nat.le_of_succ_le ht))

private lemma traceSymSigOk_step {R s : Nat} (hs : s ≤ R) (hGood : s % 4 ≠ 3) :
    sigOk 4 (traceSymSigOps R) symRegistry
      ⟨symWBlk s, ⟨symWSig s, symWSig_derivable_mode3Events hs hGood⟩⟩ = true := by
  obtain ⟨t, ht⟩ := symWIdT_isHash_j s
  change symSigOps.verify
      (symRegistry (producerForSlot 4 (symWBlk s).slot) (symWBlk s).keyIndex)
      (symWBlk s) (symWSig s) = true
  rw [symWSig_eq_j s]
  dsimp only [symSigOps, symRegistry]
  simp only [msgDigest, symWBlk_id_j s, ht, decide_eq_true_eq]
  exact ⟨rfl, rfl, trivial⟩

private lemma sigsOk_append_j {σ sk pk : Type} {n : Nat} {ops : SigOps σ sk pk}
    {reg : KeyRegistry pk} {a b : SignedChain σ}
    (ha : sigsOk n ops reg a = true) (hb : sigsOk n ops reg b = true) :
    sigsOk n ops reg (a ++ b) = true := by
  simp only [sigsOk, List.all_append] at ha hb ⊢
  rw [ha, hb]
  rfl

private lemma symWTraceChainAux_sigsOk (R t : Nat) (ht : t ≤ R) :
    sigsOk 4 (traceSymSigOps R) symRegistry (symWTraceChainAux R t ht) = true := by
  induction t with
  | zero =>
    simp only [symWTraceChainAux, sigsOk, List.all_cons, List.all_nil, Bool.and_true]
    exact traceSymSigOk_step (Nat.zero_le R) (by decide)
  | succ t ih =>
    unfold symWTraceChainAux
    split
    · exact ih (Nat.le_of_succ_le ht)
    · rename_i hGood
      refine sigsOk_append_j (ih (Nat.le_of_succ_le ht)) ?_
      simp only [sigsOk, List.all_cons, List.all_nil, Bool.and_true]
      exact traceSymSigOk_step ht hGood

private lemma symWChain_validK_lock (t : Nat) :
    validChainK 4 (symWChain t) = true ∧ lockstepOk 4 (symWChain t) = true := by
  have hM := symWitnessMode3_nonvacuous.2 t (⟨0, by decide⟩ : Fin 3)
  exact ⟨hM.1, hM.2.1⟩

private lemma symWTraceChainAux_validLock (R t : Nat) (ht : t ≤ R) :
    validSignedChainLock 4 (traceSymSigOps R) symRegistry (symWTraceChainAux R t ht) = true := by
  have hSigs := symWTraceChainAux_sigsOk R t ht
  have hStrip := symWTraceChainAux_strip R t ht
  have hM3 := symWChain_validK_lock t
  simp only [validSignedChainLock, hSigs, hStrip, hM3.1, hM3.2, Bool.and_self]

private lemma symWChain_mem_iff_j {t : Nat} {B : Block} :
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
      · rintro ⟨j, hj, hne, rfl⟩; exact ⟨j, by omega, hne, rfl⟩
      · rintro ⟨j, hj, hne, rfl⟩; exact ⟨j, by omega, hne, rfl⟩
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

private lemma symWBlk_signedDeclared {R s : Nat} (hs : s ≤ R) (hGood : s % 4 ≠ 3) :
    SignedDeclared 4 (traceSymSigOps R) symRegistry (symWBlk s) := by
  refine ⟨⟨symWSig s, symWSig_derivable_mode3Events hs hGood⟩, ?_⟩
  have hOk := traceSymSigOk_step hs hGood
  simpa [sigOk, symWBlk_slot_j, symWBlk_ki_j] using hOk

private lemma symWBlk_hashed {s : Nat} (hs : 1 ≤ s) : SymBlockHashed (symWBlk s) := by
  cases s with
  | zero => omega
  | succ k => exact ⟨symWSig (symParentSlot (k + 1)), symWBlk_id_j (k + 1)⟩

private lemma symG_genesisHashed : SymGenesisHashed 0 symG :=
  ⟨rfl, symWBlk_id_j 0⟩

private lemma symWChain_hashed (t : Nat) : SymChainHashed 0 (symWChain t) := by
  intro B hB
  obtain ⟨j, _, _, rfl⟩ := symWChain_mem_iff_j.mp hB
  constructor
  · intro h0
    rw [symWBlk_height_j] at h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact symG_genesisHashed
  · intro hPos
    rw [symWBlk_height_j] at hPos
    have hjPos : 1 ≤ j := by omega
    exact symWBlk_hashed hjPos

private def symWSfxAux : Nat → Chain
  | 0 => []
  | t + 1 => if (t + 1) % 4 = 3 then symWSfxAux t else symWSfxAux t ++ [symWBlk (t + 1)]

private lemma symWChain_eq_cons_sfx (t : Nat) : symWChain t = symG :: symWSfxAux t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain symWSfxAux
    split
    · exact ih
    · rw [ih, List.cons_append]

private lemma symWChain_head_blockAt0 (t : Nat) : blockAt? (symWChain t) 0 = some symG := by
  rw [symWChain_eq_cons_sfx t]
  rfl

private lemma symWChain_getLast_j (t : Nat) :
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

private lemma symWSfxAux_12_eq :
    symWSfxAux 12 =
      symWBlk 1 :: [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
        symWBlk 9, symWBlk 10, symWBlk 12] := by
  simp only [symWSfxAux]
  rfl

private lemma symWChain_blockAt_1_at12 :
    blockAt? (symWChain 12) 1 = some (symWBlk 1) := by
  rw [symWChain_eq_cons_sfx 12, symWSfxAux_12_eq]
  rfl

private lemma symWChain_blockAt_5_at12 :
    blockAt? (symWChain 12) 5 = some (symWBlk 6) := by
  rw [symWChain_eq_cons_sfx 12, symWSfxAux_12_eq]
  rfl

/-! ### Suffixes and Genesis Claim for Certified Mode-3 Theorems (#8–#12) -/

def lockGenClaim : CertClaim :=
  { tipId := symG.id, tipSlot := 0, tipHeight := 0, tail := [symG] }

private lemma symWSfxAux_13_eq :
    symWSfxAux 13 =
      symWBlk 1 :: [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
        symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13] := by
  simp only [symWSfxAux]
  rfl

private lemma symWSfxAux_14_eq :
    symWSfxAux 14 =
      symWBlk 1 :: [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
        symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14] := by
  simp only [symWSfxAux]
  rfl

private lemma lockGenClaim_groundedCert {R : Nat} {Occurred : Block → Prop} (hOcc : Occurred symG) :
    GroundedCertLock 4
      (fun B => Occurred B ∧ SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0) B)
      symG lockGenClaim 0 := by
  have hSignedG :
      Occurred symG ∧ SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0) symG :=
    ⟨hOcc, symWBlk_signedDeclared (Nat.zero_le R) (by decide), Or.inl symG_genesisHashed⟩
  have hGenOk : genesisOk symG = true := by
    simp only [genesisOk]
    rfl
  have hTail : ([symG].filter fun x => decide (symG.slot + 2 - 4 ≤ x.slot)) = [symG] := by
    rfl
  have hG := GroundedCertLock.genesis (n := 4)
    (Signed := fun B => Occurred B ∧ SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0) B)
    hGenOk rfl hSignedG
  simpa [lockGenClaim, hTail] using hG

private lemma lockGenHistory_grounded {R : Nat} :
    GroundedHistoryLock 4 (SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0))
      symG lockGenClaim 0 [symG] where
  valid := by
    have hM := (symWChain_validK_lock 0).1
    simp only [validChainK, Bool.and_eq_true] at hM
    exact hM.1
  lock := by
    have hM := (symWChain_validK_lock 0).2
    simpa [symWChain] using hM
  head := rfl
  tip := ⟨symG, rfl, rfl, rfl, rfl, rfl⟩
  tail_eq := rfl
  len_eq := rfl
  signed := fun B hB => by
    simp only [List.mem_singleton] at hB
    subst hB
    exact ⟨symWBlk_signedDeclared (Nat.zero_le R) (by decide), Or.inl symG_genesisHashed⟩
  gen_max := fun B hB => by
    simp only [List.mem_singleton] at hB
    subst hB
    exact Nat.zero_le _
  win_const := fun B hB _ => by
    simp only [List.mem_singleton] at hB
    subst hB
    rfl

private lemma linksOk_tail {a : Block} {l : Chain} (h : linksOk (a :: l) = true) :
    linksOk l = true := by
  cases l with
  | nil => rfl
  | cons b tl =>
    simp only [linksOk, Bool.and_eq_true] at h
    exact h.2

private lemma symWSfx_linksOk {t : Nat} {s₁ : Block} {srest : Chain}
    (hEq : symWSfxAux t = s₁ :: srest) : linksOk (s₁ :: srest) = true := by
  have hM := (symWChain_validK_lock t).1
  simp only [validChainK, Bool.and_eq_true] at hM
  have hVal := hM.1
  rw [symWChain_eq_cons_sfx t, hEq] at hVal
  simp only [validChain, Bool.and_eq_true] at hVal
  exact linksOk_tail hVal.1.2

private lemma symWSfx_dense {t : Nat} {s₁ : Block} {srest : Chain} {sTip : Block}
    (hEq : symWSfxAux t = s₁ :: srest) (hTip : (s₁ :: srest).getLast? = some sTip) :
    ∀ u : Nat, (lockGenClaim.tipSlot : Int) + 2 - 4 ≤ (u : Int) → u + 4 ≤ sTip.slot + 1 →
      quorum 4 ≤ windowCount (lockGenClaim.tail ++ s₁ :: srest) u 4 := by
  intro u _ huHi
  have hChainEq : lockGenClaim.tail ++ s₁ :: srest = symWChain t := by
    rw [← hEq, symWChain_eq_cons_sfx t]
    rfl
  rw [hChainEq]
  have hTipChain : (symWChain t).getLast? = some sTip := by
    rw [symWChain_eq_cons_sfx t, hEq]
    cases srest with
    | nil =>
      simp only [List.getLast?_singleton] at hTip
      simp only [List.getLast?_cons_cons, List.getLast?_singleton]
      exact hTip
    | cons b tl =>
      simp only [List.getLast?_cons_cons] at hTip ⊢
      exact hTip
  have hM := (symWChain_validK_lock t).1
  simp only [validChainK, Bool.and_eq_true] at hM
  have hVal := hM.1
  rw [symWChain_eq_cons_sfx t, hEq] at hVal
  have hTipCons : (symG :: s₁ :: srest).getLast? = some sTip := by
    simpa [symWChain_eq_cons_sfx t, hEq] using hTipChain
  simp only [validChain, hTipCons, Bool.and_eq_true, maturedWindowsDense, List.all_eq_true,
    List.mem_range, windowDense, decide_eq_true_eq] at hVal
  have huLt : u < sTip.slot + 2 - 4 := by omega
  simpa [symWChain_eq_cons_sfx t, hEq] using hVal.2 u huLt

private lemma lockstepFrom_of_symWChain {t : Nat} {s₁ : Block} {srest : Chain}
    (hEq : symWSfxAux t = s₁ :: srest) :
    lockstepFrom 4 0 0 (s₁ :: srest) = true := by
  have hM := (symWChain_validK_lock t).2
  rw [symWChain_eq_cons_sfx t, hEq] at hM
  have hAll : ∀ B ∈ s₁ :: srest,
      (0 ≤ B.keyIndex ∧ (0 / 4 = B.slot / 4 → 0 = B.keyIndex)) := by
    intro B hB
    have hMem : B ∈ symWChain t := by
      rw [symWChain_eq_cons_sfx t, hEq]
      exact List.mem_cons_of_mem _ hB
    obtain ⟨j, _, _, rfl⟩ := symWChain_mem_iff_j.mp hMem
    refine ⟨Nat.zero_le _, fun hDiv => ?_⟩
    rw [symWBlk_slot_j] at hDiv
    rw [symWBlk_ki_j, ← hDiv]
  have hRest : ∀ l : Chain, lockstepOk 4 l = true →
      ∀ prevSlot prevKi,
        (∀ b ∈ l, prevKi ≤ b.keyIndex ∧ (prevSlot / 4 = b.slot / 4 → prevKi = b.keyIndex)) →
        lockstepFrom 4 prevSlot prevKi l = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons x xs ih =>
      intro hLock prevSlot prevKi hPrev
      simp only [lockstepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hLock
      simp only [lockstepFrom, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hPrev x List.mem_cons_self, ih hLock.2 x.slot x.keyIndex (fun b hb => ?_)⟩
      have hxb := hLock.1 b hb
      exact ⟨hxb.2, hxb.1⟩
  have hLockTail : lockstepOk 4 (s₁ :: srest) = true := by
    unfold lockstepOk at hM
    rw [Bool.and_eq_true] at hM
    exact hM.2
  exact hRest (s₁ :: srest) hLockTail 0 0 hAll

private lemma symWSfx_signed (t : Nat) {R : Nat} (ht : t ≤ R) {s₁ : Block} {srest : Chain}
    (hEq : symWSfxAux t = s₁ :: srest) :
    ∀ B ∈ s₁ :: srest, SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0) B := by
  intro B hB
  have hMem : B ∈ symWChain t := by
    rw [symWChain_eq_cons_sfx t, hEq]
    exact List.mem_cons_of_mem _ hB
  obtain ⟨j, hjLe, hjGood, rfl⟩ := symWChain_mem_iff_j.mp hMem
  have hjPos : 1 ≤ j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    subst hjz
    have hPosMem : symWBlk 0 ∈ s₁ :: srest := hB
    have hSlotMem : ∀ x ∈ s₁ :: srest, 1 ≤ x.slot := by
      have hLinks := symWSfx_linksOk hEq
      have hGLink : childOk symG s₁ = true := by
        have hM := (symWChain_validK_lock t).1
        simp only [validChainK, Bool.and_eq_true] at hM
        have hVal := hM.1
        rw [symWChain_eq_cons_sfx t, hEq] at hVal
        simp only [validChain, linksOk, Bool.and_eq_true] at hVal
        exact hVal.1.2.1
      have hs1Slot : 1 ≤ s₁.slot := by
        simp only [childOk, Bool.and_eq_true, decide_eq_true_eq] at hGLink
        have hs0 : symG.slot = 0 := rfl
        omega
      have hMonoSlot : ∀ l : Chain, linksOk l = true →
          ∀ hd, l.head? = some hd → ∀ x ∈ l, hd.slot ≤ x.slot := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons a tl ih =>
          intro hl hd hhd x hx
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · cases tl with
            | nil => cases hx
            | cons b tl2 =>
              simp only [linksOk, Bool.and_eq_true, childOk, decide_eq_true_eq] at hl
              have hRec := ih hl.2 b rfl x hx
              omega
      exact fun x hx => le_trans hs1Slot (hMonoSlot (s₁ :: srest) hLinks s₁ rfl x hx)
    have h1 := hSlotMem (symWBlk 0) hPosMem
    have h0 : (symWBlk 0).slot = 0 := rfl
    omega
  exact ⟨symWBlk_signedDeclared (le_trans hjLe ht) hjGood, Or.inr (symWBlk_hashed hjPos)⟩

/-! ### The 13 Mode-3 Joint Witnesses (#8–#20) -/

/-- #8 Joint witness for `symbolic_lockstepGen_recent_certified_suffix_agreement` (`n = 4, i = 1`). -/
theorem symbolic_lockstepGen_recent_certified_suffix_agreement_witness :
    symWBlk 2 = symWBlk 2 := by
  let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
    symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
  let sfx14 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
    symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14]
  exact symbolic_lockstepGen_recent_certified_suffix_agreement (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (gidSeed := 0)
    symG_genesisHashed (Occurred := fun _ => True)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (cl := lockGenClaim) (cl' := lockGenClaim) (g := 0) (g' := 0)
    (lockGenClaim_groundedCert trivial) (lockGenClaim_groundedCert trivial)
    (s₁ := symWBlk 1) (s₁' := symWBlk 1) (srest := sfx13) (srest' := sfx14)
    (sTip := symWBlk 13) (sTip' := symWBlk 14) rfl rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (fun B hB => ⟨trivial, symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq B hB⟩)
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_14_eq)
    (symWSfx_dense symWSfxAux_14_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_14_eq)
    (fun B hB => ⟨trivial, symWSfx_signed 14 (R := 14) le_rfl symWSfxAux_14_eq B hB⟩)
    (by rw [symWBlk_slot_j 13]; omega) (by rw [symWBlk_slot_j 14]; omega)
    (i := 1) (i' := 1) (B := symWBlk 2) (B' := symWBlk 2) rfl rfl rfl
    (by decide) (by decide)

/-- #9 Joint witness for `symbolic_lockstep_recent_certified_suffix_agreement` (`n = 4, i = 1`). -/
theorem symbolic_lockstep_recent_certified_suffix_agreement_witness :
    symWBlk 2 = symWBlk 2 := by
  let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
    symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
  let sfx14 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
    symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14]
  exact symbolic_lockstep_recent_certified_suffix_agreement (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (R := 0) (T := 1) (gidSeed := 0)
    symG_genesisHashed (Occurred := fun _ => True)
    (mode3PackageOn (fun _ h => h.2) 14 14 2)
    (cl := lockGenClaim) (cl' := lockGenClaim) (g := 0) (g' := 0)
    (lockGenClaim_groundedCert trivial) (lockGenClaim_groundedCert trivial)
    (s₁ := symWBlk 1) (s₁' := symWBlk 1) (srest := sfx13) (srest' := sfx14)
    (sTip := symWBlk 13) (sTip' := symWBlk 14) rfl rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (fun B hB => ⟨trivial, symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq B hB⟩)
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_14_eq)
    (symWSfx_dense symWSfxAux_14_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_14_eq)
    (fun B hB => ⟨trivial, symWSfx_signed 14 (R := 14) le_rfl symWSfxAux_14_eq B hB⟩)
    (by rw [symWBlk_slot_j 13]; omega) (by rw [symWBlk_slot_j 14]; omega)
    (i := 1) (i' := 1) (B := symWBlk 2) (B' := symWBlk 2) rfl rfl rfl
    (by decide) (by decide)

/-- #10 Joint witness for `symbolic_lockstep_recent_certified_history_agreement` (`n = 4, k = 1`). -/
theorem symbolic_lockstep_recent_certified_history_agreement_witness :
    let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
    let sfx14 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14]
    blockAt? ([symG] ++ symWBlk 1 :: sfx13) 1 = blockAt? ([symG] ++ symWBlk 1 :: sfx14) 1 := by
  intro sfx13 sfx14
  exact symbolic_lockstep_recent_certified_history_agreement (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (R := 0) (T := 1) (gidSeed := 0)
    (c := [symG]) (c' := [symG])
    (s₁ := symWBlk 1) (s₁' := symWBlk 1) (srest := sfx13) (srest' := sfx14)
    (mode3PackageOn (fun _ h => h.2) 14 14 2)
    (cl := lockGenClaim) (cl' := lockGenClaim) (g := 0) (g' := 0)
    lockGenHistory_grounded lockGenHistory_grounded
    (sTip := symWBlk 13) (sTip' := symWBlk 14) rfl rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq)
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_14_eq)
    (symWSfx_dense symWSfxAux_14_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_14_eq)
    (symWSfx_signed 14 (R := 14) le_rfl symWSfxAux_14_eq)
    (by rw [symWBlk_slot_j 13]; omega) (by rw [symWBlk_slot_j 14]; omega)
    (k := 1) (by decide) (by decide)

/-- #11 Joint witness for `symbolic_lockstepGen_recent_certified_history_agreement` (`n = 4, k = 1`). -/
theorem symbolic_lockstepGen_recent_certified_history_agreement_witness :
    let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
    let sfx14 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14]
    blockAt? ([symG] ++ symWBlk 1 :: sfx13) 1 = blockAt? ([symG] ++ symWBlk 1 :: sfx14) 1 := by
  intro sfx13 sfx14
  exact symbolic_lockstepGen_recent_certified_history_agreement (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (gidSeed := 0)
    (c := [symG]) (c' := [symG])
    (s₁ := symWBlk 1) (s₁' := symWBlk 1) (srest := sfx13) (srest' := sfx14)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (cl := lockGenClaim) (cl' := lockGenClaim) (g := 0) (g' := 0)
    lockGenHistory_grounded lockGenHistory_grounded
    (sTip := symWBlk 13) (sTip' := symWBlk 14) rfl rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq)
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_14_eq)
    (symWSfx_dense symWSfxAux_14_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_14_eq)
    (symWSfx_signed 14 (R := 14) le_rfl symWSfxAux_14_eq)
    (by rw [symWBlk_slot_j 13]; omega) (by rw [symWBlk_slot_j 14]; omega)
    (k := 1) (by decide) (by decide)

/-- #12 Joint witness for `symbolic_lockstepGen_recent_certified_history_agreement_two_readings` (`n = 4, now = 14, now' = 15, k = 1`). -/
theorem symbolic_lockstepGen_recent_certified_history_agreement_two_readings_witness :
    let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
    let sfx14 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
      symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13, symWBlk 14]
    blockAt? ([symG] ++ symWBlk 1 :: sfx13) 1 = blockAt? ([symG] ++ symWBlk 1 :: sfx14) 1 := by
  intro sfx13 sfx14
  exact symbolic_lockstepGen_recent_certified_history_agreement_two_readings (n := 4) (by decide)
    (rosterGen := id) (ops := traceSymSigOps 14) (registry := symRegistry)
    (rented := fun _ => False) (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (now' := 15) (Δ := 2) (G := symG) (gidSeed := 0)
    (c := [symG]) (c' := [symG])
    (s₁ := symWBlk 1) (s₁' := symWBlk 1) (srest := sfx13) (srest' := sfx14)
    (mode3PackageGenOn (fun _ h => h.2) 14 (min 14 15) 2)
    (cl := lockGenClaim) (cl' := lockGenClaim) (g := 0) (g' := 0)
    lockGenHistory_grounded lockGenHistory_grounded
    (sTip := symWBlk 13) (sTip' := symWBlk 14) rfl rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq)
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_14_eq)
    (symWSfx_dense symWSfxAux_14_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_14_eq)
    (symWSfx_signed 14 (R := 14) le_rfl symWSfxAux_14_eq)
    (by rw [symWBlk_slot_j 13]; omega) (by rw [symWBlk_slot_j 14]; omega)
    (k := 1) (by decide) (by decide)

/-- #13 Joint witness for `symbolic_lockstep_recent_tip_ancestor_mem` (`n = 4`, len 10 vs 11, index 5). -/
theorem symbolic_lockstep_recent_tip_ancestor_mem_witness :
    ∃ i', i' + 4 < (stripSigs (symWTraceChainAux 14 13 (by decide))).length ∧
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) i' = some (symWBlk 6) := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  have hLen12 : 4 < (stripSigs sc12).length := by
    rw [hStrip12, symWChain_len_eq 12]; omega
  have hB : blockAt? (stripSigs sc12) ((stripSigs sc12).length - 1 - 4) = some (symWBlk 6) := by
    have hLen12Eq : (stripSigs sc12).length = 10 := by
      rw [hStrip12, symWChain_len_eq 12]
    rw [hLen12Eq, hStrip12]
    exact symWChain_blockAt_5_at12
  exact symbolic_lockstep_recent_tip_ancestor_mem (n := 4) (by decide) (rosterGen := id)
    (G := symG) (R := 0) (T := 1) 0 (sc := sc12) (sc' := sc13)
    (mode3PackageOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    (by rw [hStrip12]; exact symWChain_head_blockAt0 12)
    (by rw [hStrip13]; exact symWChain_head_blockAt0 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    hLen12
    (by rw [symWBlk_height_j 12, symWBlk_height_j 13]; omega)
    hB

/-- #14 Joint witness for `symbolic_lockstepGen_recent_genesis_agreement` (`n = 4`, len 10 vs 11). -/
theorem symbolic_lockstepGen_recent_genesis_agreement_witness :
    ∃ P : Block,
      blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 0 = some P ∧
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 0 = some P := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstepGen_recent_genesis_agreement (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (by rw [hStrip12, symWChain_len_eq 12]; omega)
    (by rw [hStrip13, symWChain_len_eq 13]; omega)

/-- #15 Joint witness for `symbolic_lockstepGen_recent_tip_ancestor_mem` (`n = 4`, len 10 vs 11, index 1). -/
theorem symbolic_lockstepGen_recent_tip_ancestor_mem_witness :
    ∃ i', i' + 2 * 4 < (stripSigs (symWTraceChainAux 14 13 (by decide))).length ∧
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) i' = some (symWBlk 1) := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  have hB : blockAt? (stripSigs sc12) ((stripSigs sc12).length - 1 - 2 * 4) = some (symWBlk 1) := by
    have hLen12Eq : (stripSigs sc12).length = 10 := by
      rw [hStrip12, symWChain_len_eq 12]
    rw [hLen12Eq, hStrip12]
    exact symWChain_blockAt_1_at12
  exact symbolic_lockstepGen_recent_tip_ancestor_mem (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (by rw [hStrip12, symWChain_len_eq 12]; omega)
    (by rw [symWBlk_height_j 12, symWBlk_height_j 13]; omega)
    hB

/-- #16 Joint witness for `symbolic_lockstepGen_shared_prefix_sharp` (`n = 4, k = 1`, len 10 vs 11). -/
theorem symbolic_lockstepGen_shared_prefix_sharp_witness :
    ∃ P : Block,
      blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 1 = some P ∧
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 1 = some P := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstepGen_shared_prefix_sharp (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (by rw [symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)
    (k := 1) (B := symWBlk 1) (by rw [hStrip12]; exact symWChain_blockAt_1_at12)
    (by rw [hStrip12, symWChain_len_eq 12, symWBlk_slot_j 12]; omega)

/-- #17 Joint witness for `symbolic_lockstepGen_shared_prefix_symmetric` (`n = 4, h = 1`, len 10 vs 11). -/
theorem symbolic_lockstepGen_shared_prefix_symmetric_witness :
    blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 1 =
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 1 := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstepGen_shared_prefix_symmetric (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (h := 1)
    (by rw [hStrip12, symWChain_len_eq 12, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)
    (by rw [hStrip13, symWChain_len_eq 13, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)

/-- #18 Joint witness for `symbolic_lockstep_client_safety` (`n = 4, h = 1`, len 10 vs 11). -/
theorem symbolic_lockstep_client_safety_witness :
    blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 1 =
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 1 := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstep_client_safety (n := 4) (by decide) (rosterGen := id)
    (G := symG) (R := 0) (T := 1) 0 (sc := sc12) (sc' := sc13)
    (mode3PackageOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    (by rw [hStrip12]; exact symWChain_head_blockAt0 12)
    (by rw [hStrip13]; exact symWChain_head_blockAt0 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (h := 1)
    (by rw [hStrip12, symWChain_len_eq 12]; omega)
    (by rw [hStrip13, symWChain_len_eq 13]; omega)

/-- #19 Joint witness for `symbolic_lockstep_client_safety_gen` (`n = 4, h = 1`, len 10 vs 11). -/
theorem symbolic_lockstep_client_safety_gen_witness :
    blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 1 =
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 1 := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstep_client_safety_gen (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageGenOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (h := 1)
    (by rw [hStrip12, symWChain_len_eq 12, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)
    (by rw [hStrip13, symWChain_len_eq 13, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)

/-- #20 Joint witness for `symbolic_lockstep_client_safety_timed` (`n = 4, h = 1`, len 10 vs 11, non-empty `stolenAt`). -/
theorem symbolic_lockstep_client_safety_timed_witness :
    blockAt? (stripSigs (symWTraceChainAux 14 12 (by decide))) 1 =
      blockAt? (stripSigs (symWTraceChainAux 14 13 (by decide))) 1 := by
  let sc12 := symWTraceChainAux 14 12 (by decide)
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip12 : stripSigs sc12 = symWChain 12 := symWTraceChainAux_strip 14 12 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip12 : (stripSigs sc12).getLast? = some (symWBlk 12) := by
    have h12 : (if (12 : Nat) % 4 = 3 then 12 - 1 else 12) = 12 := by decide
    rw [hStrip12, symWChain_getLast_j 12, h12]
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  exact symbolic_lockstep_client_safety_timed (n := 4) (by decide) (rosterGen := id)
    0 (sc := sc12) (sc' := sc13)
    (mode3PackageTimedOn (fun _ h => h.2) 14 14 2)
    (symWTraceChainAux_validLock 14 12 (by decide))
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip12]; exact symWChain_hashed 12) (by rw [hStrip13]; exact symWChain_hashed 13)
    hTip12 hTip13
    (by rw [symWBlk_slot_j 12]) (by rw [symWBlk_slot_j 13]; omega)
    (h := 1)
    (by rw [hStrip12, symWChain_len_eq 12, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)
    (by rw [hStrip13, symWChain_len_eq 13, symWBlk_slot_j 12, symWBlk_slot_j 13]; omega)

private lemma symWChain_symHashed (t : Nat) : ∀ {B : Block}, B ∈ symWChain t → SymHashed 0 B := by
  intro B hB
  by_cases h0 : B.height = 0
  · exact Or.inl ((symWChain_hashed t B hB).1 h0)
  · exact Or.inr ((symWChain_hashed t B hB).2 (Nat.pos_of_ne_zero h0))

private lemma lockGenClaim_groundedCert_hashed {R : Nat} :
    GroundedCertLock 4
      (SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0))
      symG lockGenClaim 0 := by
  have hSignedG : SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0) symG :=
    ⟨symWBlk_signedDeclared (Nat.zero_le R) (by decide), Or.inl symG_genesisHashed⟩
  have hGenOk : genesisOk symG = true := rfl
  have hTail : ([symG].filter fun x => decide (symG.slot + 2 - 4 ≤ x.slot)) = [symG] := rfl
  have hG := GroundedCertLock.genesis (n := 4)
    (Signed := SignedFormed 4 (traceSymSigOps R) symRegistry (SymHashed 0))
    hGenOk rfl hSignedG
  simpa [lockGenClaim, hTail] using hG

/-- Joint witness for `thm_lockstep_cert_gen_pinned` (`n = 4, rosterGen := id`, `sfx13`). -/
theorem lockstep_cert_gen_pinned_witness :
    (0 : Nat) = id (lockGenClaim.tipSlot / 4) := by
  let sfx13 := [symWBlk 2, symWBlk 4, symWBlk 5, symWBlk 6, symWBlk 8,
    symWBlk 9, symWBlk 10, symWBlk 12, symWBlk 13]
  exact lockstep_cert_gen_pinned (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (Formed := SymHashed 0) (R := 0) (T := 1)
    (mode3PackageOn (fun _ h => h) 14 14 2)
    (cl := lockGenClaim) (g := 0) lockGenClaim_groundedCert_hashed
    (s₁ := symWBlk 1) (srest := sfx13) (sTip := symWBlk 13) rfl
    ⟨rfl, by decide, symWBlk_prev_j 1 (by decide)⟩
    (symWSfx_linksOk symWSfxAux_13_eq)
    (symWSfx_dense symWSfxAux_13_eq rfl)
    (lockstepFrom_of_symWChain symWSfxAux_13_eq)
    (symWSfx_signed 13 (R := 14) (by decide) symWSfxAux_13_eq)
    (by rw [symWBlk_slot_j 13]; omega)
    ⟨symWBlk 4, by simp [sfx13], by rw [symWBlk_slot_j 4]; decide⟩

/-- Joint witness for `thm_lockstep_declares_rosterGen` (`n = 4, rosterGen := id`, `symWTraceChainAux 14 13`). -/
theorem lockstep_declares_rosterGen_witness :
    (∀ W, ∀ B ∈ stripSigs (symWTraceChainAux 14 13 (by decide)), B.slot / 4 = W →
      (∃ D ∈ stripSigs (symWTraceChainAux 14 13 (by decide)), W * 4 + 4 ≤ D.slot + 1) →
      B.keyIndex = id W) ∧
    (symWBlk 9).keyIndex = id 2 := by
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  have hAll := lockstep_declares_rosterGen (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (G := symG) (R := 0) (T := 1) (sc := sc13)
    (mode3PackageOn (fun B hB => symWChain_symHashed 13 (hStrip13 ▸ hB)) 14 14 2)
    (symWTraceChainAux_validLock 14 13 (by decide))
    (by rw [hStrip13]; exact symWChain_head_blockAt0 13)
    ⟨symWBlk 13, hTip13, by rw [symWBlk_slot_j 13]; omega⟩
  have hB9 : symWBlk 9 ∈ stripSigs sc13 := by
    rw [hStrip13, symWChain_mem_iff_j]
    exact ⟨9, by decide, by decide, rfl⟩
  have hD12 : symWBlk 12 ∈ stripSigs sc13 := by
    rw [hStrip13, symWChain_mem_iff_j]
    exact ⟨12, by decide, by decide, rfl⟩
  exact ⟨hAll, hAll 2 (symWBlk 9) hB9 (by rw [symWBlk_slot_j 9])
    ⟨symWBlk 12, hD12, by rw [symWBlk_slot_j 12]; decide⟩⟩

/-- Joint witness for `thm_lockstep_window_declares_rosterGen` (`n = 4, rosterGen := id`, `symWTraceChainAux 14 13`, `W = 2`). -/
theorem lockstep_window_declares_rosterGen_witness :
    (symWBlk 9).keyIndex = id 2 := by
  let sc13 := symWTraceChainAux 14 13 (by decide)
  have hStrip13 : stripSigs sc13 = symWChain 13 := symWTraceChainAux_strip 14 13 (by decide)
  have hTip13 : (stripSigs sc13).getLast? = some (symWBlk 13) := by
    have h13 : (if (13 : Nat) % 4 = 3 then 13 - 1 else 13) = 13 := by decide
    rw [hStrip13, symWChain_getLast_j 13, h13]
  have hB9 : symWBlk 9 ∈ stripSigs sc13 := by
    rw [hStrip13, symWChain_mem_iff_j]
    exact ⟨9, by decide, by decide, rfl⟩
  have hD12 : symWBlk 12 ∈ stripSigs sc13 := by
    rw [hStrip13, symWChain_mem_iff_j]
    exact ⟨12, by decide, by decide, rfl⟩
  exact lockstep_window_declares_rosterGen (n := 4) (by decide) (rosterGen := id)
    (ops := traceSymSigOps 14) (registry := symRegistry) (rented := fun _ => False)
    (Stolen := mode3Stolen) (honestSigned := mode3HonestSigned)
    (now := 14) (Δ := 2) (sc := sc13)
    (mode3PackageGenOn (fun B hB => symWChain_symHashed 13 (hStrip13 ▸ hB)) 14 14 2)
    (symWTraceChainAux_validLock 14 13 (by decide))
    ⟨symWBlk 13, hTip13, by rw [symWBlk_slot_j 13]; omega⟩
    2 (by decide)
    ⟨symWBlk 12, hD12, by rw [symWBlk_slot_j 12]; decide⟩
    hB9 (by rw [symWBlk_slot_j 9])

end GroupC

/-! ## Exposure Safety Joint Witness with Real Key Theft (`n = 4`, 1 exposed slot) -/

section ExposureTheftWitness

def expB6a : Block := symWBlk 6

private def expRawB6b : Block :=
  { slot := 6, height := 5, prev := Option.some (symWBlk 5).id,
    id := 0, contentsHash := 1, keyIndex := 1 }

def expIdT6b : SymTerm := .hash (blockPreimage expRawB6b (symWSig 5))

def expB6b : Block := { expRawB6b with id := termToNat expIdT6b }

def expChainA : Chain := symWChain 5 ++ [expB6a]

def expChainB : Chain := symWChain 5 ++ [expB6b]

def expExposed : Exposure := fun s r => s = 6 ∧ r = 6

def expAdm : Block → Prop := fun B =>
  B = symWBlk 1 ∨ B = symWBlk 2 ∨ B = symWBlk 4 ∨ B = symWBlk 5 ∨ B = expB6a ∨ B = expB6b

/-- Thief events in exposed slot `6` (`key = (2, 1)`):
(i) `expThiefHashEv` signs `expB6a.id` as hash `symWIdT 6`,
(ii) `expThiefRawEv` signs `expB6a.id` as raw bytes `.nat expB6a.id`,
(iii) `expThiefReRandEv` re-signs `symWIdT 6` with different randomness `rand := 2`,
`expThiefForkEv` signs admissible fork block `expB6b`,
(iv) `expThiefOtherEv` signs arbitrary bytes `.nat 42`. -/
def expThiefHashEv : SymEvent :=
  { key := (2, 1), msg := symWIdT 6, rand := 0, honest := false }

def expThiefRawEv : SymEvent :=
  { key := (2, 1), msg := .nat expB6a.id, rand := 1, honest := false }

def expThiefReRandEv : SymEvent :=
  { key := (2, 1), msg := symWIdT 6, rand := 2, honest := false }

def expThiefForkEv : SymEvent :=
  { key := (2, 1), msg := expIdT6b, rand := 3, honest := false }

def expThiefOtherEv : SymEvent :=
  { key := (2, 1), msg := .nat 42, rand := 4, honest := false }

def expEvents : Nat → List SymEvent
  | 1 => [symWEv 1]
  | 2 => [symWEv 2]
  | 4 => [symWEv 4]
  | 5 => [symWEv 5]
  | 6 => [expThiefHashEv, expThiefRawEv, expThiefReRandEv, expThiefForkEv, expThiefOtherEv]
  | _ => []

private lemma blockPreimage_with_id_exp (B : Block) (n : Nat) (s : SymTerm) :
    blockPreimage { B with id := n } s = blockPreimage B s := rfl

private lemma expB6a_id_eq :
    expB6a.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) := by
  have h := symWBlk_id_j 6
  have h6 : symParentSlot 6 = 5 := rfl
  simpa [expB6a, symWIdT, h6] using h

private lemma expB6b_id_val : expB6b.id = termToNat expIdT6b := by
  simp only [expB6b]

private lemma expB6b_idTerm_eq :
    SymTerm.hash (blockPreimage expB6b (symWSig 5)) = expIdT6b :=
  congrArg SymTerm.hash (blockPreimage_with_id_exp expRawB6b (termToNat expIdT6b) (symWSig 5))

private lemma expB6b_id_eq :
    expB6b.id = termToNat (.hash (blockPreimage expB6b (symWSig 5))) := by
  rw [expB6b_id_val]
  exact congrArg termToNat expB6b_idTerm_eq.symm

private lemma msgDigest_expIdT6b :
    msgDigest expIdT6b = Option.some expB6b.id := by
  rw [expB6b_id_val]
  rfl

private lemma derivable_optNatTerm_exp (pub : Set SymTerm) (o : Option Nat) :
    Derivable pub (optNatTerm o) := by
  cases o with
  | none => exact Derivable.none
  | some v => exact Derivable.some (Derivable.nat v)

private lemma derivable_blockPreimage_hash_exp {pub : Set SymTerm} (B : Block) {s : SymTerm}
    (hs : s ∈ pub) : Derivable pub (.hash (blockPreimage B s)) :=
  Derivable.hash (Derivable.pair (Derivable.nat 1)
    (Derivable.pair (Derivable.nat B.slot)
      (Derivable.pair (Derivable.nat B.height)
        (Derivable.pair (derivable_optNatTerm_exp pub B.prev)
          (Derivable.pair (Derivable.pub hs)
            (Derivable.pair (Derivable.nat B.contentsHash) (Derivable.nat B.keyIndex)))))))

private lemma symWBlk_formed_j (s : Nat) (hs : s % 4 ≠ 3) :
    SymFormedTerm (symKeyOf 4) 0 symG (symWBlk s) (symWIdT s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => exact SymFormedTerm.genesis rfl rfl
    | succ k =>
      let ps := symParentSlot (k + 1)
      have hpsLt : ps < k + 1 := by
        simp only [ps, symParentSlot]; split_ifs <;> omega
      have hpsGood : ps % 4 ≠ 3 := by
        simp only [ps, symParentSlot]; split_ifs <;> omega
      have hParent := ih ps hpsLt hpsGood
      have hDig : msgDigest (symWIdT ps) = Option.some (symWBlk ps).id := by
        rw [symWBlk_id_j ps]
        cases ps <;> rfl
      have hStep := SymFormedTerm.step (ρP := 0) hParent hDig
        (symWBlk_prev_j (k + 1) (Nat.succ_pos k))
      have hSigEq := symWSig_eq_j ps
      have hIdEq : (symWBlk (k + 1)).id =
          termToNat (.hash (blockPreimage (symWBlk (k + 1))
            (.sig (symKeyOf 4 (symWBlk ps)).1 (symKeyOf 4 (symWBlk ps)).2
              (symWIdT ps) 0))) := by
        rw [← hSigEq]
        exact symWBlk_id_j (k + 1)
      simpa only [← hSigEq] using hStep hIdEq

private lemma expB6b_formed : SymFormedTerm (symKeyOf 4) 0 symG expB6b expIdT6b := by
  have h5 := symWBlk_formed_j 5 (by decide)
  have hDig : msgDigest (symWIdT 5) = Option.some (symWBlk 5).id := by
    rw [symWBlk_id_j 5]; rfl
  have hPrev : expB6b.prev = Option.some (symWBlk 5).id := rfl
  have hSigEq := symWSig_eq_j 5
  have hId : expB6b.id = termToNat (.hash (blockPreimage expB6b
      (.sig (symKeyOf 4 (symWBlk 5)).1 (symKeyOf 4 (symWBlk 5)).2 (symWIdT 5) 0))) := by
    rw [← hSigEq]; exact expB6b_id_eq
  rw [← expB6b_idTerm_eq]
  simpa only [← hSigEq] using SymFormedTerm.step h5 hDig hPrev hId

private lemma expEvents_symWSig_mem {r k s : Nat} (hs : s ∈ ([1, 2, 4, 5] : List Nat)) (hsr : s < r) :
    symWSig s ∈ publishedBefore expEvents (symKeyOf 4) 0 0 symG r k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have hEv : symWEv s ∈ expEvents s := by
    rcases hs with rfl | rfl | rfl | rfl <;> simp [expEvents]
  exact Or.inr (Or.inl ⟨s, hsr, symWEv s, hEv, (symWEv_sigTerm_j s).symm⟩)

private lemma expSymWIdT_derivable {s r k : Nat} (hs : s ∈ ([1, 2, 4, 5, 6] : List Nat)) (hsr : s ≤ r) :
    Derivable (publishedBefore expEvents (symKeyOf 4) 0 0 symG r k) (symWIdT s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · have hPub : symWSig 0 ∈ publishedBefore expEvents (symKeyOf 4) 0 0 symG r k :=
      Or.inl (Or.inr rfl)
    exact derivable_blockPreimage_hash_exp (symWBlk 1) hPub
  · exact derivable_blockPreimage_hash_exp (symWBlk 2)
      (expEvents_symWSig_mem (s := 1) (by simp) (by omega))
  · exact derivable_blockPreimage_hash_exp (symWBlk 4)
      (expEvents_symWSig_mem (s := 2) (by simp) (by omega))
  · exact derivable_blockPreimage_hash_exp (symWBlk 5)
      (expEvents_symWSig_mem (s := 4) (by simp) (by omega))
  · exact derivable_blockPreimage_hash_exp (symWBlk 6)
      (expEvents_symWSig_mem (s := 5) (by simp) (by omega))

private lemma expPreKnow_real_event :
    ∀ t : SymTerm, expB6a.id = termToNat (.hash t) →
      Derivable (publishedBefore expEvents (symKeyOf 4) 0 0 symG 6 1) (.hash t) := by
  intro t ht
  have hEq : SymTerm.hash t = symWIdT 6 :=
    (termToNat_injective (ht.symm.trans (symWBlk_id_j 6))).symm ▸ rfl
  rw [hEq]
  exact expSymWIdT_derivable (by simp) le_rfl

private lemma block_eq_of_fields_exp {a b : Block}
    (h1 : a.slot = b.slot) (h2 : a.height = b.height) (h3 : a.prev = b.prev)
    (h4 : a.id = b.id) (h5 : a.contentsHash = b.contentsHash) (h6 : a.keyIndex = b.keyIndex) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma optNatTerm_inj_exp : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_eq_exp {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_inj_exp hPrev, hp, hCh, hKi⟩

private lemma symWEv_signs_iff_exp {r : Nat} (hr : 1 ≤ r) (B : Block) :
    EventSignsBlock (symKeyOf 4) (symWEv r) B ↔ B = symWBlk r := by
  constructor
  · rintro ⟨_, pSig, hBId, hDig⟩
    obtain ⟨pre, hPre⟩ := symWIdT_isHash_j r
    change msgDigest (symWIdT r) = Option.some B.id at hDig
    rw [hPre, msgDigest, Option.some.injEq] at hDig
    have hIdEq : B.id = (symWBlk r).id := by rw [symWBlk_id_j r, hPre, hDig]
    have hPreEq : blockPreimage B pSig = pre :=
      SymTerm.hash.inj (termToNat_injective (by rw [← hBId, ← hDig]))
    cases r with
    | zero => omega
    | succ k =>
      simp only [symWIdT, SymTerm.hash.injEq] at hPre
      rw [← hPre] at hPreEq
      obtain ⟨h1, h2, h3, _, h5, h6⟩ := blockPreimage_eq_exp hPreEq
      exact block_eq_of_fields_exp h1 h2 h3 hIdEq h5 h6
  · rintro rfl
    cases r with
    | zero => omega
    | succ k =>
      exact ⟨rfl, symWSig (symParentSlot (k + 1)), symWBlk_id_j (k + 1), by
        dsimp only [symWEv]; rw [symWBlk_id_j (k + 1)]; rfl⟩

private lemma slot_of_id_eq_hash {B : Block} {pSig t : SymTerm}
    (hB : B.id = termToNat (.hash (blockPreimage B pSig)))
    (hEq : B.id = termToNat (.hash t)) :
    blockPreimage B pSig = t :=
  SymTerm.hash.inj (termToNat_injective (hB.symm.trans hEq))

private lemma ne_42_hash (t : SymTerm) : (42 : Nat) ≠ termToNat (.hash t) := by
  intro h
  simp only [termToNat, Nat.pair] at h
  split_ifs at h
  · rcases Nat.lt_or_ge (termToNat t) 7 with h7 | h7
    · have : termToNat t = 5 ∨ termToNat t = 6 := by omega
      rcases this with h5 | h6
      · rw [h5] at h; omega
      · rw [h6] at h; omega
    · have hSq : 7 * 7 ≤ termToNat t * termToNat t := Nat.mul_le_mul h7 h7
      omega
  · omega

def expExec : SymbolicExecution expAdm expExposed symG where
  gidSeed := 0
  gRand := 0
  keyOf := symKeyOf 4
  events := expEvents
  hGFormed := ⟨rfl, rfl⟩
  hAdm := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨symWIdT 1, symWBlk_formed_j 1 (by decide)⟩
    · exact ⟨symWIdT 2, symWBlk_formed_j 2 (by decide)⟩
    · exact ⟨symWIdT 4, symWBlk_formed_j 4 (by decide)⟩
    · exact ⟨symWIdT 5, symWBlk_formed_j 5 (by decide)⟩
    · exact ⟨symWIdT 6, symWBlk_formed_j 6 (by decide)⟩
    · exact ⟨expIdT6b, expB6b_formed⟩
  hValidEv := by
    intro r k
    match r with
    | 0 | 3 | _ + 7 => exact Fin.elim0 k
    | 1 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact expSymWIdT_derivable (by simp) le_rfl
    | 2 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact expSymWIdT_derivable (by simp) le_rfl
    | 4 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact expSymWIdT_derivable (by simp) le_rfl
    | 5 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      exact expSymWIdT_derivable (by simp) le_rfl
    | 6 =>
      rcases k with ⟨k, hk⟩
      change k < 5 at hk
      have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hkCases with rfl | rfl | rfl | rfl | rfl
      · exact expSymWIdT_derivable (by simp) le_rfl
      · exact Derivable.nat expB6a.id
      · exact expSymWIdT_derivable (by simp) le_rfl
      · exact derivable_blockPreimage_hash_exp expRawB6b
          (expEvents_symWSig_mem (s := 5) (by simp) (by omega))
      · exact Derivable.nat 42
  hPreKnow := by
    intro r k v t hm _ hv
    match r with
    | 0 | 3 | _ + 7 => exact Fin.elim0 k
    | 1 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change symWIdT 1 = SymTerm.nat v at hm
      cases hm
    | 2 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change symWIdT 2 = SymTerm.nat v at hm
      cases hm
    | 4 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change symWIdT 4 = SymTerm.nat v at hm
      cases hm
    | 5 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      change symWIdT 5 = SymTerm.nat v at hm
      cases hm
    | 6 =>
      rcases k with ⟨k, hk⟩
      change k < 5 at hk
      have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hkCases with rfl | rfl | rfl | rfl | rfl
      · simp [expEvents, expThiefHashEv, symWIdT] at hm
      · simp only [expEvents, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero,
          expThiefRawEv, SymTerm.nat.injEq] at hm
        subst hm
        exact expPreKnow_real_event t hv
      · simp [expEvents, expThiefReRandEv, symWIdT] at hm
      · simp [expEvents, expThiefForkEv, expIdT6b] at hm
      · simp only [expEvents, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero,
          expThiefOtherEv, SymTerm.nat.injEq] at hm
        subst hm
        exact False.elim (ne_42_hash t hv)
  hCustody := by
    intro r k B
    dsimp only
    intro hSigns _
    match r with
    | 0 | 3 | _ + 7 => exact Fin.elim0 k
    | 1 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hB := (symWEv_signs_iff_exp (r := 1) (by decide) B).mp hSigns
      subst hB
      exact Or.inl ⟨rfl, fun h => by simp [expExposed, symWBlk_slot_j] at h⟩
    | 2 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hB := (symWEv_signs_iff_exp (r := 2) (by decide) B).mp hSigns
      subst hB
      exact Or.inl ⟨rfl, fun h => by simp [expExposed, symWBlk_slot_j] at h⟩
    | 4 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hB := (symWEv_signs_iff_exp (r := 4) (by decide) B).mp hSigns
      subst hB
      exact Or.inl ⟨rfl, fun h => by simp [expExposed, symWBlk_slot_j] at h⟩
    | 5 =>
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hB := (symWEv_signs_iff_exp (r := 5) (by decide) B).mp hSigns
      subst hB
      exact Or.inl ⟨rfl, fun h => by simp [expExposed, symWBlk_slot_j] at h⟩
    | 6 =>
      rcases k with ⟨k, hk⟩
      change k < 5 at hk
      have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hSigns with ⟨_, pSig, hBId, hDig⟩
      rcases hkCases with rfl | rfl | rfl | rfl | rfl
      · change msgDigest (symWIdT 6) = Option.some B.id at hDig
        have hId : B.id = expB6a.id :=
          (Option.some.inj hDig).symm.trans (symWBlk_id_j 6).symm
        have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
          hId.trans expB6a_id_eq
        have hPre := blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)
        exact Or.inr ⟨rfl, hPre.1.trans (symWBlk_slot_j 6), rfl⟩
      · change msgDigest (.nat expB6a.id) = Option.some B.id at hDig
        have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
          (Option.some.inj hDig).symm.trans expB6a_id_eq
        have hPre := blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)
        exact Or.inr ⟨rfl, hPre.1.trans (symWBlk_slot_j 6), rfl⟩
      · change msgDigest (symWIdT 6) = Option.some B.id at hDig
        have hId : B.id = expB6a.id :=
          (Option.some.inj hDig).symm.trans (symWBlk_id_j 6).symm
        have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
          hId.trans expB6a_id_eq
        have hPre := blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)
        exact Or.inr ⟨rfl, hPre.1.trans (symWBlk_slot_j 6), rfl⟩
      · change msgDigest expIdT6b = Option.some B.id at hDig
        rw [msgDigest_expIdT6b, Option.some.injEq] at hDig
        have hEq : B.id = termToNat (.hash (blockPreimage expB6b (symWSig 5))) :=
          hDig.symm.trans expB6b_id_eq
        have hPre := blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)
        exact Or.inr ⟨rfl, hPre.1, rfl⟩
      · change msgDigest (.nat 42) = Option.some B.id at hDig
        have h42 : (42 : Nat) = termToNat (.hash (blockPreimage B pSig)) :=
          (Option.some.inj hDig).trans hBId
        exact False.elim (ne_42_hash _ h42)
  hHonOnce := by
    intro r r' k k' B B'
    dsimp only
    intro hS1 hS2 _ _ hH1 hH2 hSlot
    have hHon : ∀ {t : Nat} {j : Fin (expEvents t).length} {X : Block},
        (expEvents t)[j].honest = true →
        EventSignsBlock (symKeyOf 4) (expEvents t)[j] X →
        (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5) ∧ X = symWBlk t := by
      intro t j X hHt hSign
      match t with
      | 0 | 3 | _ + 7 => exact Fin.elim0 j
      | 1 =>
        rcases j with ⟨j, hj⟩
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨Or.inl rfl, (symWEv_signs_iff_exp (r := 1) (by decide) X).mp hSign⟩
      | 2 =>
        rcases j with ⟨j, hj⟩
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨Or.inr (Or.inl rfl), (symWEv_signs_iff_exp (r := 2) (by decide) X).mp hSign⟩
      | 4 =>
        rcases j with ⟨j, hj⟩
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), (symWEv_signs_iff_exp (r := 4) (by decide) X).mp hSign⟩
      | 5 =>
        rcases j with ⟨j, hj⟩
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), (symWEv_signs_iff_exp (r := 5) (by decide) X).mp hSign⟩
      | 6 =>
        rcases j with ⟨j, hj⟩
        change j < 5 at hj
        have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hjCases with rfl | rfl | rfl | rfl | rfl <;> simp [expEvents,
          expThiefHashEv, expThiefRawEv, expThiefReRandEv, expThiefForkEv, expThiefOtherEv] at hHt
    obtain ⟨_, rfl⟩ := hHon hH1 hS1
    obtain ⟨_, rfl⟩ := hHon hH2 hS2
    rw [symWBlk_slot_j r, symWBlk_slot_j r'] at hSlot
    rw [hSlot]

private lemma expExec_honestClock :
    HonestClockOn expAdm 0 expExposed (traceLog (symKeyOf 4) expEvents) := by
  intro r B hLog _ hNotExp
  obtain ⟨k, hkSigns⟩ := mem_traceLog_iff.mp hLog
  match r with
  | 0 | 3 | _ + 7 => exact Fin.elim0 k
  | 1 =>
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [(symWEv_signs_iff_exp (r := 1) (by decide) B).mp hkSigns, symWBlk_slot_j 1]
  | 2 =>
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [(symWEv_signs_iff_exp (r := 2) (by decide) B).mp hkSigns, symWBlk_slot_j 2]
  | 4 =>
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [(symWEv_signs_iff_exp (r := 4) (by decide) B).mp hkSigns, symWBlk_slot_j 4]
  | 5 =>
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [(symWEv_signs_iff_exp (r := 5) (by decide) B).mp hkSigns, symWBlk_slot_j 5]
  | 6 =>
    rcases hkSigns with ⟨_, pSig, hBId, hDig⟩
    rcases k with ⟨k, hk⟩
    change k < 5 at hk
    have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hkCases with rfl | rfl | rfl | rfl | rfl
    · change msgDigest (symWIdT 6) = Option.some B.id at hDig
      have hId : B.id = expB6a.id :=
        (Option.some.inj hDig).symm.trans (symWBlk_id_j 6).symm
      have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
        hId.trans expB6a_id_eq
      have hSlot := (blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)).1.trans (symWBlk_slot_j 6)
      exact False.elim (hNotExp ⟨hSlot, rfl⟩)
    · change msgDigest (.nat expB6a.id) = Option.some B.id at hDig
      have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
        (Option.some.inj hDig).symm.trans expB6a_id_eq
      have hSlot := (blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)).1.trans (symWBlk_slot_j 6)
      exact False.elim (hNotExp ⟨hSlot, rfl⟩)
    · change msgDigest (symWIdT 6) = Option.some B.id at hDig
      have hId : B.id = expB6a.id :=
        (Option.some.inj hDig).symm.trans (symWBlk_id_j 6).symm
      have hEq : B.id = termToNat (.hash (blockPreimage expB6a (symWSig 5))) :=
        hId.trans expB6a_id_eq
      have hSlot := (blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)).1.trans (symWBlk_slot_j 6)
      exact False.elim (hNotExp ⟨hSlot, rfl⟩)
    · change msgDigest expIdT6b = Option.some B.id at hDig
      rw [msgDigest_expIdT6b, Option.some.injEq] at hDig
      have hEq : B.id = termToNat (.hash (blockPreimage expB6b (symWSig 5))) :=
        hDig.symm.trans expB6b_id_eq
      have hSlot := (blockPreimage_eq_exp (slot_of_id_eq_hash hBId hEq)).1
      exact False.elim (hNotExp ⟨hSlot, rfl⟩)
    · change msgDigest (.nat 42) = Option.some B.id at hDig
      have h42 : (42 : Nat) = termToNat (.hash (blockPreimage B pSig)) :=
        (Option.some.inj hDig).trans hBId
      exact False.elim (ne_42_hash _ h42)

open Classical in
private lemma expExec_exposureBounded :
    ExposureBounded 4 3 0 expExposed := by
  intro v
  have hSub :
      ((Finset.Ico v (v + 4)).filter fun s =>
        ∃ r, v ≤ r + 3 ∧ r < v + 4 + 0 ∧ expExposed s r) ⊆ ({6} : Finset Nat) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico, expExposed, Finset.mem_singleton] at hs ⊢
    rcases hs with ⟨_, _, _, _, hs6, _⟩
    exact hs6
  exact le_trans (Finset.card_le_card hSub) (by decide)

private lemma expChainA_valid : ValidChain 4 expChainA := by
  have hEq : expChainA = symWChain 6 := rfl
  rw [hEq]
  have hV := (symWChain_validK_lock 6).1
  simp only [validChainK, Bool.and_eq_true] at hV
  exact validChain_sound hV.1

private lemma expChainB_valid : ValidChain 4 expChainB := by
  have hList : expChainB = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] := rfl
  have hGen : genesisOk symG = true := rfl
  have hLinks : linksOk [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] = true := by
    simp only [linksOk, childOk, symWBlk_slot_j, symWBlk_height_j,
      symWBlk_prev_j 1 (by decide), symWBlk_prev_j 2 (by decide),
      symWBlk_prev_j 4 (by decide), symWBlk_prev_j 5 (by decide),
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩,
      ⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩,
      ⟨by decide, by decide, rfl⟩, trivial⟩
  have hDense : maturedWindowsDense 4
      [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] expB6b.slot = true := by
    have hSlot : expB6b.slot = 6 := rfl
    rw [hSlot]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense windowCount blockInWindow
    rw [decide_eq_true_eq, quorum]
    have h0 : symG.slot = 0 := rfl
    have h6 : expB6b.slot = 6 := rfl
    simp only [List.filter_cons, List.filter_nil, symWBlk_slot_j, h0, h6]
    have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases huCases with rfl | rfl | rfl | rfl <;> decide
  have hVal : validChain 4 expChainB = true := by
    rw [hList]
    have hValEq : validChain 4 [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] =
        (genesisOk symG &&
         linksOk [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] &&
         maturedWindowsDense 4 [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b]
           expB6b.slot) := rfl
    rw [hValEq, hGen, hLinks, hDense]
    rfl
  exact validChain_sound hVal

private lemma expChain_signed_base {s : Nat} (hs : s ∈ ([1, 2, 4, 5] : List Nat)) :
    SymSignedAtNonGen (symKeyOf 4) expEvents 0 0 symG 6 (symWBlk s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have hNe : symWBlk s ≠ symG := by
    intro hEq
    have hSl := congrArg Block.slot hEq
    rw [symWBlk_slot_j s] at hSl
    rcases hs with rfl | rfl | rfl | rfl <;> exact absurd hSl (by decide)
  have hEvMem : symWEv s ∈ expEvents s := by
    rcases hs with rfl | rfl | rfl | rfl <;> simp [expEvents]
  have hsLe : s ≤ 6 := by
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  have hDer : Derivable (publishedBy expEvents (symKeyOf 4) 0 0 symG 6) (symWSig s) := by
    rw [← symWEv_sigTerm_j s]
    exact Derivable.pub (Or.inr ⟨s, hsLe, symWEv s, hEvMem, rfl⟩)
  rw [symWSig_eq_j s] at hDer
  have hsPos : 1 ≤ s := by
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hDig : msgDigest (symWIdT (m + 1)) = Option.some (symWBlk (m + 1)).id := by
    rw [symWBlk_id_j (m + 1)]; rfl
  exact ⟨hNe, symWSig (symParentSlot (m + 1)), symWIdT (m + 1), 0,
    symWBlk_id_j (m + 1), hDig, hDer⟩

private lemma expChainA_signed :
    ∀ B ∈ expChainA, B ≠ symG →
      SymSignedAtNonGen (symKeyOf 4) expEvents 0 0 symG 6 B := by
  intro B hB hNe
  have hList : expChainA = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6a] := rfl
  rw [hList] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hNe rfl)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · have hEvMem : expThiefHashEv ∈ expEvents 6 := by simp [expEvents]
    have hDer : Derivable (publishedBy expEvents (symKeyOf 4) 0 0 symG 6)
        (.sig (symKeyOf 4 expB6a).1 (symKeyOf 4 expB6a).2 (symWIdT 6) 0) :=
      Derivable.pub (Or.inr ⟨6, le_rfl, expThiefHashEv, hEvMem, rfl⟩)
    have hDig : msgDigest (symWIdT 6) = Option.some expB6a.id := by
      change msgDigest (symWIdT 6) = Option.some (symWBlk 6).id
      rw [symWBlk_id_j 6]; rfl
    exact ⟨hNe, symWSig 5, symWIdT 6, 0, expB6a_id_eq, hDig, hDer⟩

private lemma expChainB_signed :
    ∀ B ∈ expChainB, B ≠ symG →
      SymSignedAtNonGen (symKeyOf 4) expEvents 0 0 symG 6 B := by
  intro B hB hNe
  have hList : expChainB = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] := rfl
  rw [hList] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hNe rfl)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · exact expChain_signed_base (by simp)
  · have hEvMem : expThiefForkEv ∈ expEvents 6 := by simp [expEvents]
    have hDer : Derivable (publishedBy expEvents (symKeyOf 4) 0 0 symG 6)
        (.sig (symKeyOf 4 expB6b).1 (symKeyOf 4 expB6b).2 expIdT6b 3) :=
      Derivable.pub (Or.inr ⟨6, le_rfl, expThiefForkEv, hEvMem, rfl⟩)
    have hDig : msgDigest expIdT6b = Option.some expB6b.id := msgDigest_expIdT6b
    exact ⟨hNe, symWSig 5, expIdT6b, 3, expB6b_id_eq, hDig, hDer⟩

/-- Joint witness for `thm_symbolic_exposure_agreement_on` (`n = 4, σ = 0, ℓ = 3, φ = 0, R = 6, h = 1`)
with one exposed slot (`slot = 6`), where the thief signs (i) `expB6a.id` as a hash,
(ii) `expB6a.id` as raw bytes (exercising `HashPreimageKnowledge` on a real event),
(iii) the same message twice with distinct randomness, and (iv) arbitrary bytes `.nat 42`,
and `expChainA` vs `expChainB` are distinct non-prefix chains. -/
theorem symbolic_exposure_agreement_theft_witness :
    expChainA ≠ expChainB ∧
    ¬ (expChainA <+: expChainB) ∧
    ¬ (expChainB <+: expChainA) ∧
    blockAt? expChainA 1 = blockAt? expChainB 1 := by
  have hNe : expChainA ≠ expChainB := by
    intro hEq
    have hListA : expChainA = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6a] := rfl
    have hListB : expChainB = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] := rfl
    rw [hListA, hListB] at hEq
    simp only [List.cons.injEq] at hEq
    have hCh := congrArg Block.contentsHash hEq.2.2.2.2.2.1
    have h0 : expB6a.contentsHash = 0 := symWBlk_ch_j 6
    have h1 : expB6b.contentsHash = 1 := rfl
    omega
  have hNotPfxAB : ¬ (expChainA <+: expChainB) := by
    intro hPfx
    have hLenA : expChainA.length = 6 := by
      simp only [expChainA, List.length_append, List.length_singleton, symWChain_len_eq 5]
    have hLenB : expChainB.length = 6 := by
      simp only [expChainB, List.length_append, List.length_singleton, symWChain_len_eq 5]
    exact hNe (hPfx.eq_of_length (hLenA.trans hLenB.symm))
  have hNotPfxBA : ¬ (expChainB <+: expChainA) := by
    intro hPfx
    have hLenA : expChainA.length = 6 := by
      simp only [expChainA, List.length_append, List.length_singleton, symWChain_len_eq 5]
    have hLenB : expChainB.length = 6 := by
      simp only [expChainB, List.length_append, List.length_singleton, symWChain_len_eq 5]
    exact hNe (hPfx.eq_of_length (hLenB.trans hLenA.symm)).symm
  have hAgree : blockAt? expChainA 1 = blockAt? expChainB 1 :=
    symbolic_exposure_agreement_on (n := 4) (σ := 0) (ℓ := 3) (φ := 0) (by decide)
      expExec expExec_honestClock expExec_exposureBounded (by decide)
      expChainA_valid expChainB_valid rfl rfl
      (fun B hB hNeG => by
        have hList : expChainA = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6a] := rfl
        rw [hList] at hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hNeG rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun B hB hNeG => by
        have hList : expChainB = [symG, symWBlk 1, symWBlk 2, symWBlk 4, symWBlk 5, expB6b] := rfl
        rw [hList] at hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hNeG rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (R := 6) expChainA_signed expChainB_signed
      (tip := expB6a) (tip' := expB6b) rfl rfl
      (by change 6 ≤ (symWBlk 6).slot + 0; rw [symWBlk_slot_j 6])
      (by rfl)
      (h := 1) (by decide) (by decide)
  exact ⟨hNe, hNotPfxAB, hNotPfxBA, hAgree⟩

end ExposureTheftWitness

end MoltPetit.Model
