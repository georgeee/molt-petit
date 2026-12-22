import Spec.SymbolicCryptoExt
import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.SymbolicWitness
import MoltPetit.Model.LivenessSyncModes
import MoltPetit.Model.SymbolicRotationBridge

/-!
# Extended Non-Vacuity Witnesses for the Symbolic Crypto Layer (`WP4`)

Provides all five non-vacuity witness suites from the extended symbolic-crypto design:
1. **Per-mode `SymbolicSyncRun` (`I6`):** lifts `symWitnessPlain` to `symWitnessMode1`,
   `symWitnessMode2` (schedule `fun s => s / 4`), and `symWitnessMode3` (roster `id`),
   proving `symWitnessMode1_nonvacuous`, `symWitnessMode2_nonvacuous`, and
   `symWitnessMode3_nonvacuous`.
2. **Key-rotation `SignedChain SymTerm` + `SymSignedChainAt` (`I3`):** lifts
   `symTwoBlockExec` to `twoSc`, witnessing `validSignedChainK`, `validSignedChainSched`,
   `validSignedChainLock`, `SymSignedChainAt`, and `symRot_witness_nonvacuous`.
3. **TypeScript `tsSymSigOps` + `SymSignedTSChainAt` (`I2a`):** witnesses `sigsOk`, `idsOk`,
   `TSFormed`, `SymSignedTSChainAt`, and `symTS_witness_nonvacuous`.
4. **Mode-3 theft `SymChainHashed` + `LockstepPackageGen` (`I4/I5a`):** constructs a
   concrete `LockstepPackageGen 4 (fun _ => 0) lockSymSigOps symRegistry ... 2 2` over
   `symWBlk 0..3` together with a made-up-parent fork block (`parentSig := .nat 999`)
   demonstrating `SymBlockHashed` without `SymFormed`, `SymChainHashed`, `ChainsIdInjective`,
   and `symLockstep_witness_nonvacuous`.
5. **Certified schedule exposure (`symbolic_sched_exposure_certified_agreement`):**
   constructs `symTwoBlockSchedExec` and a 2-block `GroundedHistorySched` `[twoG, twoB1]`
   (with suffix `[twoB2]`) over the `B = G ∨ (SymSignedAtNonGen ... ∧ Adm B)` premise,
   proving `symSchedExposureCert_witness_nonvacuous`.
-/

namespace MoltPetit.Model

/-! ## Suite 1: Per-Mode `SymbolicSyncRun` Witnesses (`I6`) -/

section PerModeWitnesses

private lemma symWBlk_slot' (s : Nat) : (symWBlk s).slot = s := by
  cases s <;> rfl

private lemma symWBlk_ki' (s : Nat) : (symWBlk s).keyIndex = s / 4 := by
  cases s <;> rfl

private lemma symWChain_mem_props {t : Nat} {B : Block} (hB : B ∈ symWChain t) :
    B.slot ≤ t ∧ B.keyIndex = B.slot / 4 := by
  induction t with
  | zero =>
    simp only [symWChain, List.mem_singleton] at hB
    subst hB
    exact ⟨le_rfl, rfl⟩
  | succ t ih =>
    unfold symWChain at hB
    split at hB
    · have h := ih hB
      exact ⟨Nat.le_succ_of_le h.1, h.2⟩
    · rw [List.mem_append, List.mem_singleton] at hB
      rcases hB with hOld | rfl
      · have h := ih hOld
        exact ⟨Nat.le_succ_of_le h.1, h.2⟩
      · exact ⟨by rw [symWBlk_slot'], by rw [symWBlk_slot', symWBlk_ki']⟩

private lemma symWChain_schedPinned (t : Nat) :
    schedPinned (fun s => s / 4) (symWChain t) = true := by
  rw [schedPinned, List.all_eq_true]
  intro b hb
  rw [decide_eq_true_eq, (symWChain_mem_props hb).2]

private lemma symWChain_lockstepOk (t : Nat) :
    lockstepOk 4 (symWChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symWChain
    split
    · exact ih
    · rw [lockstepOk_append_iff]
      refine ⟨ih, rfl, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      have haProps := symWChain_mem_props ha
      have hbSlot : (symWBlk (t + 1)).slot = t + 1 := symWBlk_slot' (t + 1)
      have hbKi : (symWBlk (t + 1)).keyIndex = (t + 1) / 4 := symWBlk_ki' (t + 1)
      refine ⟨fun hDiv => ?_, ?_⟩
      · rw [haProps.2, hDiv, hbSlot, hbKi]
      · rw [haProps.2, hbKi]
        exact Nat.div_le_div_right (Nat.le_succ_of_le haProps.1)

private lemma symWChain_keyMonoOk (t : Nat) :
    keyMonoOk 4 (symWChain t) = true :=
  keyMonoOk_of_lockstepOk (symWChain_lockstepOk t)

private lemma symWChain_keyFloor_le (t s i : Nat) (hts : t ≤ s) :
    keyFloor 4 (symWChain t) i ≤ s / 4 := by
  by_cases h0 : 0 < keyFloor 4 (symWChain t) i
  · obtain ⟨B, hBmem, _, hBki⟩ := exists_keyFloor_witness h0
    have hProps := symWChain_mem_props hBmem
    rw [← hBki, hProps.2]
    exact Nat.div_le_div_right (le_trans hProps.1 hts)
  · omega

private lemma foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (xs : List α) (init : β),
      (∀ b, ∀ x ∈ xs, f b x = g b x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldl_cons]
    rw [h init x (by simp)]
    exact foldl_congr_mem f g xs (g init x) (fun b y hy => h b y (by simp [hy]))

private lemma sel_eq_plain_of_ok {now : Nat} {spec : ModeSpec 4} {cur cand : Chain}
    (hCheck : spec.chainCheck cand = true)
    (hFilt : ∀ B ∈ cand, spec.blockFilter B) :
    sel 4 2 now spec symG symWAdm cur cand =
      sel 4 2 now (ModeSpec.plain 4) symG symWAdm cur cand := by
  unfold sel
  have hCond : selCond 4 2 now spec symG symWAdm cur cand ↔
      selCond 4 2 now (ModeSpec.plain 4) symG symWAdm cur cand := by
    unfold selCond
    constructor
    · rintro ⟨h1, _, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, rfl, h3, ?_, h5, h6, h7, h8⟩
      intro B hB
      rcases h4 B hB with rfl | ⟨hAdm, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hAdm, trivial⟩
    · rintro ⟨h1, _, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, hCheck, h3, ?_, h5, h6, h7, h8⟩
      intro B hB
      rcases h4 B hB with rfl | ⟨hAdm, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hAdm, hFilt B hB⟩
  by_cases h : selCond 4 2 now (ModeSpec.plain 4) symG symWAdm cur cand
  · rw [if_pos (hCond.mpr h), if_pos h]
  · rw [if_neg (mt hCond.mp h), if_neg h]

private lemma lift_safetyPreChain_eq (spec : ModeSpec 4)
    (p : symWitnessPlain.Owner) {s : Nat} (hs : 1 ≤ s) :
    safetyPreChain 4 2 spec (genesisBlock (mkGenesisId symWitnessPlain.gidSeed))
        symWitnessPlain.Adm symWitnessPlain.recvPre symWitnessPlain.postChain p s =
      symWChain (s - 1) := by
  cases s with
  | zero => exact absurd hs (by omega)
  | succ m => rfl

private lemma lift_safetyProduced_eq {spec : ModeSpec 4}
    (hKi : ∀ p s, 1 ≤ s →
      spec.chooseKi (symWitnessPlain.kiOwn p) s (symWChain (s - 1)) = s / 4)
    (p : symWitnessPlain.Owner) (s : Nat) :
    safetyProduced 4 2 spec (genesisBlock (mkGenesisId symWitnessPlain.gidSeed))
        symWitnessPlain.Adm symWitnessPlain.offline symWitnessPlain.ownerOf
        symWitnessPlain.newId symWitnessPlain.ch symWitnessPlain.kiOwn
        symWitnessPlain.recvPre symWitnessPlain.postChain p s =
      safetyProduced 4 2 (ModeSpec.plain 4) (genesisBlock (mkGenesisId symWitnessPlain.gidSeed))
        symWitnessPlain.Adm symWitnessPlain.offline symWitnessPlain.ownerOf
        symWitnessPlain.newId symWitnessPlain.ch symWitnessPlain.kiOwn
        symWitnessPlain.recvPre symWitnessPlain.postChain p s := by
  unfold safetyProduced
  split_ifs with hCond
  · dsimp only
    rw [lift_safetyPreChain_eq spec p hCond.1,
      lift_safetyPreChain_eq (ModeSpec.plain 4) p hCond.1,
      hKi p s hCond.1]
    rfl
  · rfl

private noncomputable def liftSymWitnessPlain (spec : ModeSpec 4)
    (hMode : ModeSpecOk spec)
    (hCheck : ∀ t, spec.chainCheck (symWChain t) = true)
    (hFilt : ∀ t, ∀ B ∈ symWChain t, spec.blockFilter B)
    (hKi : ∀ p s, 1 ≤ s →
      spec.chooseKi (symWitnessPlain.kiOwn p) s (symWChain (s - 1)) = s / 4) :
    SymbolicSyncRun 4 spec 2 where
  Owner := symWitnessPlain.Owner
  ownerOf := symWitnessPlain.ownerOf
  gidSeed := symWitnessPlain.gidSeed
  Adm := symWitnessPlain.Adm
  exposed := symWitnessPlain.exposed
  offline := symWitnessPlain.offline
  events := symWitnessPlain.events
  K := symWitnessPlain.K
  σ_t := symWitnessPlain.σ_t
  δ_t := symWitnessPlain.δ_t
  d_net := symWitnessPlain.d_net
  pre := symWitnessPlain.pre
  post := symWitnessPlain.post
  newId := symWitnessPlain.newId
  ch := symWitnessPlain.ch
  kiOwn := symWitnessPlain.kiOwn
  recvPre := symWitnessPlain.recvPre
  recvPost := symWitnessPlain.recvPost
  postChain := symWitnessPlain.postChain
  hPostZero := symWitnessPlain.hPostZero
  hPostSucc := fun p s => by
    have hPre : symWitnessPlain.recvPre p (s + 1) = [] := rfl
    have hPost : symWitnessPlain.recvPost p (s + 1) = (List.range (s + 2)).map symWChain := rfl
    have hPlain := symWitnessPlain.hPostSucc p s
    change symWitnessPlain.postChain p (s + 1) =
      ((symWitnessPlain.recvPost p (s + 1)).foldl
        (sel 4 2 (s + 1) spec (genesisBlock (mkGenesisId symWitnessPlain.gidSeed)) symWitnessPlain.Adm)
        ((symWitnessPlain.recvPre p (s + 1)).foldl
          (sel 4 2 s spec (genesisBlock (mkGenesisId symWitnessPlain.gidSeed)) symWitnessPlain.Adm)
          (symWitnessPlain.postChain p s)))
    have hFold :
        (symWitnessPlain.recvPost p (s + 1)).foldl
          (sel 4 2 (s + 1) spec symG symWAdm) (symWitnessPlain.postChain p s) =
        (symWitnessPlain.recvPost p (s + 1)).foldl
          (sel 4 2 (s + 1) (ModeSpec.plain 4) symG symWAdm) (symWitnessPlain.postChain p s) := by
      apply foldl_congr_mem
      intro cur cand hCand
      rw [hPost, List.mem_map] at hCand
      obtain ⟨k, _, rfl⟩ := hCand
      exact sel_eq_plain_of_ok (hCheck k) (hFilt k)
    simpa [hPre] using hPlain.trans hFold.symm
  hAdmFormed := symWitnessPlain.hAdmFormed
  hValidEv := symWitnessPlain.hValidEv
  hT := symWitnessPlain.hT
  hPreLo := symWitnessPlain.hPreLo
  hPreHi := symWitnessPlain.hPreHi
  hPostHi := symWitnessPlain.hPostHi
  hRecvPreSigned := symWitnessPlain.hRecvPreSigned
  hRecvPostSigned := symWitnessPlain.hRecvPostSigned
  hCustody := fun r k hAdm _ hNeG => symWitnessPlain.hCustody r k hAdm trivial hNeG
  hHonestProd := fun r k hAdm _ hNeG hHon => by
    obtain ⟨p, s, τ, hProd, h1, h2, h3⟩ := symWitnessPlain.hHonestProd r k hAdm trivial hNeG hHon
    refine ⟨p, s, τ, ?_, h1, h2, h3⟩
    rw [lift_safetyProduced_eq hKi]
    exact hProd
  inNet := symWitnessPlain.inNet
  honestNonempty := symWitnessPlain.honestNonempty
  rented := symWitnessPlain.rented
  advBad := symWitnessPlain.advBad
  outOfT := symWitnessPlain.outOfT
  honest_mapped := symWitnessPlain.honest_mapped
  hMode := hMode
  hPostLo := symWitnessPlain.hPostLo
  hHonAdm := fun p s b hProd => by
    rw [lift_safetyProduced_eq hKi] at hProd
    exact symWitnessPlain.hHonAdm p s b hProd
  hExpDecomp := fun r_sig B hAdm _ hNeG hExp =>
    symWitnessPlain.hExpDecomp r_sig B hAdm trivial hNeG hExp
  hNet := fun p s b hs hOut hProd v s' hIn hTime => by
    rw [lift_safetyProduced_eq hKi] at hProd
    rw [lift_safetyPreChain_eq spec p hs, ← lift_safetyPreChain_eq (ModeSpec.plain 4) p hs]
    exact symWitnessPlain.hNet p s b hs hOut hProd v s' hIn hTime

/-- Mode 1 (`K`) `SymbolicSyncRun 4 (ModeSpec.mode1 4) 2` witness lifted from `symWitnessPlain`. -/
noncomputable def symWitnessMode1 : SymbolicSyncRun 4 (ModeSpec.mode1 4) 2 :=
  liftSymWitnessPlain (ModeSpec.mode1 4) (ModeSpec.mode1_ok 4)
    symWChain_keyMonoOk (fun _ _ _ => trivial)
    (fun p s _ => by
      simp only [ModeSpec.mode1, symWitnessPlain]
      exact Nat.max_eq_left (symWChain_keyFloor_le (s - 1) s (producerForSlot 4 s) (by omega)))

/-- Mode 2 (`Sched`, schedule `s ↦ s / 4`) `SymbolicSyncRun` witness lifted from `symWitnessPlain`. -/
noncomputable def symWitnessMode2 : SymbolicSyncRun 4 (ModeSpec.mode2 4 (fun s => s / 4)) 2 :=
  liftSymWitnessPlain (ModeSpec.mode2 4 (fun s => s / 4))
    (ModeSpec.mode2_ok 4 (fun s => s / 4) (by decide))
    symWChain_schedPinned (fun _ _ _ => trivial) (fun _ _ _ => rfl)

/-- Mode 3 (`Lock`, roster `id`) `SymbolicSyncRun` witness lifted from `symWitnessPlain`. -/
noncomputable def symWitnessMode3 : SymbolicSyncRun 4 (ModeSpec.mode3 4 id) 2 :=
  liftSymWitnessPlain (ModeSpec.mode3 4 id)
    (ModeSpec.mode3_ok 4 id monotone_id rfl)
    (fun t => by simp [ModeSpec.mode3, symWChain_keyMonoOk t, symWChain_lockstepOk t])
    (fun _ _ hB => (symWChain_mem_props hB).2) (fun _ _ _ => rfl)

/-- Non-vacuity of `symbolic_liveness_global_timed_k` via `symWitnessMode1`. -/
theorem symWitnessMode1_nonvacuous :
    (0 < symWitnessMode1.σ_t ∧ 0 < symWitnessMode1.δ_t ∧ 2 + 1 = c_max 4) ∧
    (∀ t (v : symWitnessMode1.Owner),
      validChainK 4 (symWitnessMode1.postChain v t) = true ∧
      (symWitnessMode1.postChain v t).length ≥ 1 + honestSlotsIn symWitnessMode1.bad 1 t) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro t v
  have h := (symbolic_liveness_global_timed_k symWitnessMode1 le_rfl (by decide)
    symWitnessPlain_bad_budget t).2 v
  exact ⟨h.1, h.2 (fun _ => trivial)⟩

/-- Non-vacuity of `symbolic_liveness_global_timed_sched` via `symWitnessMode2`. -/
theorem symWitnessMode2_nonvacuous :
    (0 < symWitnessMode2.σ_t ∧ 0 < symWitnessMode2.δ_t ∧ 2 + 1 = c_max 4) ∧
    (∀ t (v : symWitnessMode2.Owner),
      validChain 4 (symWitnessMode2.postChain v t) = true ∧
      schedPinned (fun s => s / 4) (symWitnessMode2.postChain v t) = true ∧
      (symWitnessMode2.postChain v t).length ≥ 1 + honestSlotsIn symWitnessMode2.bad 1 t) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro t v
  have h := (symbolic_liveness_global_timed_sched (by decide : (0 : Nat) / 4 = 0)
    symWitnessMode2 le_rfl (by decide) symWitnessPlain_bad_budget t).2 v
  exact ⟨h.1, h.2.1, h.2.2 (fun _ => trivial)⟩

/-- Non-vacuity of `symbolic_liveness_global_timed_lock` via `symWitnessMode3`. -/
theorem symWitnessMode3_nonvacuous :
    (0 < symWitnessMode3.σ_t ∧ 0 < symWitnessMode3.δ_t ∧ 2 + 1 = c_max 4) ∧
    (∀ t (v : symWitnessMode3.Owner),
      validChainK 4 (symWitnessMode3.postChain v t) = true ∧
      lockstepOk 4 (symWitnessMode3.postChain v t) = true ∧
      (symWitnessMode3.postChain v t).length ≥ 1 + honestSlotsIn symWitnessMode3.bad 1 t) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro t v
  have h := (symbolic_liveness_global_timed_lock monotone_id rfl
    symWitnessMode3 le_rfl (by decide) symWitnessPlain_bad_budget t).2 v
  exact ⟨h.1, h.2.1, h.2.2 (fun _ => trivial)⟩

end PerModeWitnesses

/-! ## Suite 2: Key-Rotation `SignedChain SymTerm` + `SymSignedChainAt` (`I3`) -/

section KeyRotationWitness

private lemma twoG_slot' : twoG.slot = 0 := rfl
private lemma twoG_height' : twoG.height = 0 := rfl
private lemma twoG_prev' : twoG.prev = Option.none := rfl
private lemma twoG_ki' : twoG.keyIndex = 0 := rfl
private lemma twoB1_slot' : twoB1.slot = 1 := rfl
private lemma twoB1_height' : twoB1.height = 1 := rfl
private lemma twoB1_prev' : twoB1.prev = Option.some twoG.id := rfl
private lemma twoB1_ch' : twoB1.contentsHash = 0 := rfl
private lemma twoB1_ki' : twoB1.keyIndex = 0 := rfl
private lemma twoB2_slot' : twoB2.slot = 2 := rfl
private lemma twoB2_height' : twoB2.height = 2 := rfl
private lemma twoB2_prev' : twoB2.prev = Option.some twoB1.id := rfl
private lemma twoB2_ch' : twoB2.contentsHash = 0 := rfl
private lemma twoB2_ki' : twoB2.keyIndex = 0 := rfl

def twoSig2 : SymTerm := twoEv2.sigTerm

def twoSc : SignedChain SymTerm :=
  [⟨twoG, twoSigG⟩, ⟨twoB1, twoSig1⟩, ⟨twoB2, twoSig2⟩]

private lemma twoSc_strip : stripSigs twoSc = [twoG, twoB1, twoB2] := rfl

private lemma twoChain_valid' : validChain 1 [twoG, twoB1, twoB2] = true := by
  have hGen : genesisOk twoG = true := by
    simp only [genesisOk, twoG_height', twoG_prev', decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hLinks : linksOk [twoG, twoB1, twoB2] = true := by
    simp only [linksOk, childOk, twoG_slot', twoG_height', twoB1_slot', twoB1_height',
      twoB1_prev', twoB2_slot', twoB2_height', twoB2_prev', Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by omega, trivial⟩, ⟨trivial, by omega, trivial⟩, trivial⟩
  have hLast : ([twoG, twoB1, twoB2] : Chain).getLast? = some twoB2 := rfl
  have hDense : maturedWindowsDense 1 [twoG, twoB1, twoB2] twoB2.slot = true := by
    rw [twoB2_slot']
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense
    rw [decide_eq_true_eq]
    have huCases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases huCases with rfl | rfl | rfl <;>
      simp [quorum, windowCount, blockInWindow, twoG_slot', twoB1_slot', twoB2_slot']
  have hValEq : validChain 1 [twoG, twoB1, twoB2] =
      (genesisOk twoG && linksOk [twoG, twoB1, twoB2] &&
        maturedWindowsDense 1 [twoG, twoB1, twoB2] twoB2.slot) := rfl
  rw [hValEq, hGen, hLinks, hDense]
  rfl

private lemma twoG_ch' : twoG.contentsHash = 0 := rfl

private lemma blockPreimage_eq_of_fields {A B : Block} {p : SymTerm}
    (h1 : A.slot = B.slot) (h2 : A.height = B.height) (h3 : A.prev = B.prev)
    (h4 : A.contentsHash = B.contentsHash) (h5 : A.keyIndex = B.keyIndex) :
    blockPreimage A p = blockPreimage B p := by
  simp only [blockPreimage, h1, h2, h3, h4, h5]

private lemma symSigOk_of_eq {n : Nat} {B : Block} {idT s t : SymTerm}
    (ht : idT = .hash t)
    (hId : B.id = termToNat idT)
    (hSig : s = .sig (producerForSlot n B.slot) B.keyIndex (blockMsg B (.hash t))) :
    sigOk n symSigOps symRegistry ⟨B, s⟩ = true := by
  dsimp only [sigOk, symSigOps, symRegistry]
  rw [hId, ht, natToTerm?_termToNat, decide_eq_true_eq]
  exact hSig

private lemma sigsOk_three {σ sk pk : Type} {n : Nat} {ops : SigOps σ sk pk}
    {reg : KeyRegistry pk} {a b c : SignedBlock σ}
    (ha : sigOk n ops reg a = true)
    (hb : sigOk n ops reg b = true)
    (hc : sigOk n ops reg c = true) :
    sigsOk n ops reg [a, b, c] = true := by
  simp only [sigsOk, List.all_cons, List.all_nil, ha, hb, hc, Bool.and_self]

private lemma twoSc_sigsOk : sigsOk 1 symSigOps symRegistry twoSc = true := by
  have hGId : twoG.id = termToNat (.hash (genesisPreimage 0 twoG)) := by
    change termToNat (.hash (genesisPreimage 0 (genesisBlock 0))) =
      termToNat (.hash (genesisPreimage 0 twoG))
    congr 2
  have hSigG : sigOk 1 symSigOps symRegistry ⟨twoG, twoSigG⟩ = true :=
    symSigOk_of_eq (idT := .hash (genesisPreimage 0 twoG)) rfl hGId rfl
  have hB1Id : twoB1.id = termToNat twoIdT1 := by dsimp only [twoB1]
  have hSig1 : sigOk 1 symSigOps symRegistry ⟨twoB1, twoSig1⟩ = true :=
    symSigOk_of_eq (idT := twoIdT1) rfl hB1Id rfl
  have hB2Id : twoB2.id = termToNat (.hash (blockPreimage twoB2 twoSig1)) := by
    have hPre : blockPreimage (Block.mk 2 2 (Option.some twoB1.id) 0 0 0) twoSig1 =
        blockPreimage twoB2 twoSig1 :=
      blockPreimage_eq_of_fields twoB2_slot'.symm twoB2_height'.symm twoB2_prev'.symm
        twoB2_ch'.symm twoB2_ki'.symm
    have hIdRaw : twoB2.id = termToNat twoIdT2 := by dsimp only [twoB2]
    rw [hIdRaw]
    exact congrArg termToNat (congrArg SymTerm.hash hPre)
  have hSig2 : sigOk 1 symSigOps symRegistry ⟨twoB2, twoSig2⟩ = true :=
    symSigOk_of_eq (idT := .hash (blockPreimage twoB2 twoSig1)) rfl hB2Id rfl
  exact sigsOk_three hSigG hSig1 hSig2

private lemma keyMonoOk_of_zero {n : Nat} :
    ∀ c : Chain, (∀ B ∈ c, B.keyIndex = 0) → keyMonoOk n c = true
  | [], _ => rfl
  | b :: rest, h => by
    simp only [keyMonoOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun b' hb' _ => ?_, keyMonoOk_of_zero rest (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    rw [h b List.mem_cons_self, h b' (List.mem_cons_of_mem _ hb')]

private lemma lockstepOk_of_zero {n : Nat} :
    ∀ c : Chain, (∀ B ∈ c, B.keyIndex = 0) → lockstepOk n c = true
  | [], _ => rfl
  | b :: rest, h => by
    simp only [lockstepOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun b' hb' => ?_, lockstepOk_of_zero rest (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    rw [h b List.mem_cons_self, h b' (List.mem_cons_of_mem _ hb')]
    exact ⟨fun _ => rfl, le_rfl⟩

private lemma twoSc_chain_ki_zero : ∀ B ∈ [twoG, twoB1, twoB2], B.keyIndex = 0 := by
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact twoG_ki'
  · exact twoB1_ki'
  · exact twoB2_ki'

theorem twoSc_validK : validSignedChainK 1 symSigOps symRegistry twoSc = true := by
  have hMono : keyMonoOk 1 [twoG, twoB1, twoB2] = true :=
    keyMonoOk_of_zero [twoG, twoB1, twoB2] twoSc_chain_ki_zero
  simp only [validSignedChainK, twoSc_sigsOk, validChainK, twoSc_strip, twoChain_valid', hMono,
    Bool.and_self]

theorem twoSc_validSched :
    validSignedChainSched 1 (fun _ => 0) symSigOps symRegistry twoSc = true := by
  have hPin : schedPinned (fun _ => 0) [twoG, twoB1, twoB2] = true := by
    rw [schedPinned, List.all_eq_true]
    intro B hB
    rw [decide_eq_true_eq, twoSc_chain_ki_zero B hB]
  simp only [validSignedChainSched, twoSc_sigsOk, twoSc_strip, twoChain_valid', hPin,
    Bool.and_self]

theorem twoSc_validLock : validSignedChainLock 1 symSigOps symRegistry twoSc = true := by
  have hLock : lockstepOk 1 [twoG, twoB1, twoB2] = true :=
    lockstepOk_of_zero [twoG, twoB1, twoB2] twoSc_chain_ki_zero
  change validSignedChainK 1 symSigOps symRegistry twoSc && lockstepOk 1 (stripSigs twoSc) = true
  rw [twoSc_validK, twoSc_strip, hLock]
  rfl

theorem twoSc_signedAt : SymSignedChainAt 1 twoEvents 0 twoG 2 twoSc := by
  intro sb hsb hne
  simp only [twoSc, List.mem_cons, List.not_mem_nil, or_false] at hsb
  rcases hsb with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have hMem1 : twoEv1 ∈ twoEvents 1 := List.mem_singleton.mpr rfl
    have hPre1 : blockPreimage (Block.mk 1 1 (Option.some twoG.id) 0 0 0) twoSigG =
        blockPreimage twoB1 twoSigG :=
      blockPreimage_eq_of_fields twoB1_slot'.symm twoB1_height'.symm twoB1_prev'.symm
        twoB1_ch'.symm twoB1_ki'.symm
    have hIdTerm1 : twoIdT1 = SymTerm.hash (blockPreimage twoB1 twoSigG) :=
      congrArg SymTerm.hash hPre1
    have hSig1Eq : twoSig1 = twoEv1.sigTerm :=
      congrArg (SymTerm.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2)
        (congrArg (blockMsg twoB1) hIdTerm1)
    exact Derivable.pub (Or.inr ⟨1, by omega, twoEv1, hMem1, Or.inr hSig1Eq⟩)
  · have hMem2 : twoEv2 ∈ twoEvents 2 := List.mem_singleton.mpr rfl
    exact Derivable.pub (Or.inr ⟨2, by omega, twoEv2, hMem2, Or.inr rfl⟩)

/-- Non-vacuity witness for key-rotation validators (`validSignedChainK`, `validSignedChainSched`,
    `validSignedChainLock`) and check-time holding `SymSignedChainAt` over `symTwoBlockExec`. -/
theorem symRot_witness_nonvacuous :
    validSignedChainK 1 symSigOps symRegistry twoSc = true ∧
    validSignedChainSched 1 (fun _ => 0) symSigOps symRegistry twoSc = true ∧
    validSignedChainLock 1 symSigOps symRegistry twoSc = true ∧
    blockAt? (stripSigs twoSc) 0 = some twoG ∧
    (∀ B ∈ stripSigs twoSc, B ≠ twoG → twoAdm B) ∧
    SymSignedChainAt 1 twoEvents 0 twoG 2 twoSc ∧
    (∀ B ∈ stripSigs twoSc, B ≠ twoG → SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 B) := by
  refine ⟨twoSc_validK, twoSc_validSched, twoSc_validLock, rfl, ?_, twoSc_signedAt, ?_⟩
  · intro B hB hne
    simp only [twoSc_strip, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_signedAt

end KeyRotationWitness

/-! ## Suite 3: TypeScript `tsSymSigOps` + `SymSignedTSChainAt` (`I2a`) -/

section TSWitness

def twoTsSigG : MoltPetit.RawSignature := Int.ofNat (termToNat twoSigG)
def twoTsSig1 : MoltPetit.RawSignature := Int.ofNat (termToNat twoSig1)
def twoTsSig2 : MoltPetit.RawSignature := Int.ofNat (termToNat twoSig2)

def twoTsSc : SignedChain MoltPetit.RawSignature :=
  [⟨twoB1, twoTsSig1⟩, ⟨twoB2, twoTsSig2⟩]

private lemma tsSymSigOn_genesis {n gidSeed : Nat} {G : Block}
    (hPrev : G.prev = Option.none)
    (hId : G.id = termToNat (.hash (genesisPreimage gidSeed G))) :
    TSSigOn n (tsSymSigOps gidSeed) G
      (Int.ofNat (termToNat (.sig (symKeyOf n G).1 (symKeyOf n G).2
        (blockMsg G (.hash (genesisPreimage gidSeed G)))))) := by
  dsimp only [TSSigOn, tsSymSigOps]
  have hNat : natToTerm? G.id = Option.some (.hash (genesisPreimage gidSeed G)) := by
    rw [hId]; exact natToTerm?_termToNat _
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, and_self, ↓reduceIte,
    Int.toNat_natCast, Nat.unpair_pair]
  rw [hNat]
  simp only [genesisPreimage, hPrev, Option.map_none, decide_eq_true_eq]
  have hBEq : Block.mk G.slot G.height Option.none G.id G.contentsHash G.keyIndex = G := by
    cases G; simp only [Block.mk.injEq] at *; exact ⟨trivial, trivial, hPrev.symm, trivial, trivial, trivial⟩
  rw [hBEq]
  exact ⟨trivial, trivial, trivial, trivial, trivial, rfl⟩

private lemma tsSymSigOn_block {n gidSeed pid : Nat} {B : Block} {psT : SymTerm}
    (hPrev : B.prev = Option.some pid)
    (hId : B.id = termToNat (.hash (blockPreimage B psT))) :
    TSSigOn n (tsSymSigOps gidSeed) B
      (Int.ofNat (termToNat (.sig (symKeyOf n B).1 (symKeyOf n B).2
        (blockMsg B (.hash (blockPreimage B psT)))))) := by
  dsimp only [TSSigOn, tsSymSigOps]
  have hNat : natToTerm? B.id = Option.some (.hash (blockPreimage B psT)) := by
    rw [hId]; exact natToTerm?_termToNat _
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, and_self, ↓reduceIte,
    Int.toNat_natCast, Nat.unpair_pair]
  rw [hNat]
  have hPreEq : blockPreimage B psT = SymTerm.pair (.nat 1) (.pair (.nat B.slot) (.pair (.nat B.height)
      (.pair (optNatTerm (Option.some pid)) (.pair psT
        (.pair (.nat B.contentsHash) (.nat B.keyIndex)))))) := by
    simp only [blockPreimage, hPrev]
  rw [hPreEq, hPrev]
  simp only [Option.map_some, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte,
    Int.toNat_natCast, decide_eq_true_eq]
  have hBEq : Block.mk B.slot B.height (Option.some pid) B.id B.contentsHash B.keyIndex = B := by
    cases B; simp only [Block.mk.injEq] at *; exact ⟨trivial, trivial, hPrev.symm, trivial, trivial, trivial⟩
  rw [hBEq, ← hPreEq]
  exact ⟨trivial, trivial, rfl, trivial, rfl⟩

private lemma tsSymBlockId_some {gidSeed pid : Nat} {B : Block} {psT : SymTerm}
    (hPrev : B.prev = Option.some pid) :
    (tsSymSigOps gidSeed).blockId B.slot B.height (B.prev.map Int.ofNat)
      (Int.ofNat (termToNat psT)) B.contentsHash B.keyIndex =
    Int.ofNat (termToNat (.hash (blockPreimage B psT))) := by
  dsimp only [tsSymSigOps]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, and_self, ↓reduceIte,
    hPrev, Option.map_some, Int.toNat_natCast]
  change (match natToTerm? (termToNat psT) with
    | Option.some psT' =>
      let b : Block := Block.mk B.slot B.height (Option.some pid) 0 B.contentsHash B.keyIndex
      Int.ofNat (termToNat (.hash (blockPreimage b psT')))
    | Option.none => -1) = Int.ofNat (termToNat (.hash (blockPreimage B psT)))
  rw [natToTerm?_termToNat]
  dsimp only
  have hPreEq :
      blockPreimage (Block.mk B.slot B.height (Option.some pid) 0 B.contentsHash B.keyIndex) psT =
      blockPreimage B psT := by
    simp only [blockPreimage, hPrev]
  rw [hPreEq]

private lemma twoG_id_eq' : twoG.id = termToNat (.hash (genesisPreimage 0 twoG)) := by
  change termToNat (.hash (genesisPreimage 0 (genesisBlock 0))) =
    termToNat (.hash (genesisPreimage 0 twoG))
  congr 2

private lemma twoB1_id_eq' : twoB1.id = termToNat (.hash (blockPreimage twoB1 twoSigG)) := by
  have hPre : blockPreimage (Block.mk 1 1 (Option.some twoG.id) 0 0 0) twoSigG =
      blockPreimage twoB1 twoSigG :=
    blockPreimage_eq_of_fields twoB1_slot'.symm twoB1_height'.symm twoB1_prev'.symm
      twoB1_ch'.symm twoB1_ki'.symm
  have hIdRaw : twoB1.id = termToNat twoIdT1 := by dsimp only [twoB1]
  rw [hIdRaw]
  exact congrArg termToNat (congrArg SymTerm.hash hPre)

private lemma twoB2_id_eq' : twoB2.id = termToNat (.hash (blockPreimage twoB2 twoSig1)) := by
  have hPre : blockPreimage (Block.mk 2 2 (Option.some twoB1.id) 0 0 0) twoSig1 =
      blockPreimage twoB2 twoSig1 :=
    blockPreimage_eq_of_fields twoB2_slot'.symm twoB2_height'.symm twoB2_prev'.symm
      twoB2_ch'.symm twoB2_ki'.symm
  have hIdRaw : twoB2.id = termToNat twoIdT2 := by dsimp only [twoB2]
  rw [hIdRaw]
  exact congrArg termToNat (congrArg SymTerm.hash hPre)

private lemma twoTsG_sigOn : TSSigOn 1 (tsSymSigOps 0) twoG twoTsSigG :=
  tsSymSigOn_genesis twoG_prev' twoG_id_eq'

private lemma twoTsB1_sigOn : TSSigOn 1 (tsSymSigOps 0) twoB1 twoTsSig1 := by
  have hSig : twoTsSig1 = Int.ofNat (termToNat (.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2
      (blockMsg twoB1 (.hash (blockPreimage twoB1 twoSigG))))) := by
    have hPre : blockPreimage (Block.mk 1 1 (Option.some twoG.id) 0 0 0) twoSigG =
        blockPreimage twoB1 twoSigG :=
      blockPreimage_eq_of_fields twoB1_slot'.symm twoB1_height'.symm twoB1_prev'.symm
        twoB1_ch'.symm twoB1_ki'.symm
    have hIdT : twoIdT1 = .hash (blockPreimage twoB1 twoSigG) := congrArg SymTerm.hash hPre
    exact congrArg (fun x => Int.ofNat (termToNat x))
      (congrArg (SymTerm.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2)
        (congrArg (blockMsg twoB1) hIdT))
  rw [hSig]
  exact tsSymSigOn_block twoB1_prev' twoB1_id_eq'

private lemma twoTsB2_sigOn : TSSigOn 1 (tsSymSigOps 0) twoB2 twoTsSig2 :=
  tsSymSigOn_block twoB2_prev' twoB2_id_eq'

private lemma twoTsB1_blockId :
    (tsSymSigOps 0).blockId twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat)
      twoTsSigG twoB1.contentsHash twoB1.keyIndex = twoB1.id := by
  rw [show twoTsSigG = Int.ofNat (termToNat twoSigG) from rfl, tsSymBlockId_some twoB1_prev']
  exact congrArg Int.ofNat twoB1_id_eq'.symm

private lemma twoTsB2_blockId :
    (tsSymSigOps 0).blockId twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat)
      twoTsSig1 twoB2.contentsHash twoB2.keyIndex = twoB2.id := by
  rw [show twoTsSig1 = Int.ofNat (termToNat twoSig1) from rfl, tsSymBlockId_some twoB2_prev']
  exact congrArg Int.ofNat twoB2_id_eq'.symm

theorem twoTsSc_sigsOk :
    MoltPetit.sigsOk 1 (tsSymSigOps 0) (toTSSigned twoTsSc) = true := by
  have h1 : TSSigOn 1 (tsSymSigOps 0) twoB1 twoTsSig1 := twoTsB1_sigOn
  have h2 : TSSigOn 1 (tsSymSigOps 0) twoB2 twoTsSig2 := twoTsB2_sigOn
  dsimp only [TSSigOn] at h1 h2
  rw [show toTSSigned twoTsSc =
    .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
      twoB1.contentsHash twoB1.keyIndex twoTsSig1
      (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
        twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
    from rfl]
  simp only [MoltPetit.sigsOk, show (1 : Int) = ↑(1 : Nat) from rfl, ts_producerForSlot,
    h1, h2, Bool.and_self]

theorem twoTsSc_idsOk :
    MoltPetit.idsOk (tsSymSigOps 0) twoTsSigG (toTSSigned twoTsSc) = true := by
  have h1 : (tsSymSigOps 0).blockId twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat)
      twoTsSigG twoB1.contentsHash twoB1.keyIndex = twoB1.id := twoTsB1_blockId
  have h2 : (tsSymSigOps 0).blockId twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat)
      twoTsSig1 twoB2.contentsHash twoB2.keyIndex = twoB2.id := twoTsB2_blockId
  rw [show toTSSigned twoTsSc =
    .cons twoB1.slot twoB1.height (twoB1.prev.map Int.ofNat) twoB1.id
      twoB1.contentsHash twoB1.keyIndex twoTsSig1
      (.cons twoB2.slot twoB2.height (twoB2.prev.map Int.ofNat) twoB2.id
        twoB2.contentsHash twoB2.keyIndex twoTsSig2 .nil)
    from rfl]
  simp only [MoltPetit.idsOk, h1, h2, beq_self_eq_true, Bool.and_self]

theorem twoTsB1_tsFormed : TSFormed 1 (tsSymSigOps 0) twoG twoB1 :=
  TSFormed.step TSFormed.genesis twoTsG_sigOn twoB1_prev' twoTsB1_blockId

theorem twoTsB2_tsFormed : TSFormed 1 (tsSymSigOps 0) twoG twoB2 :=
  TSFormed.step twoTsB1_tsFormed twoTsB1_sigOn twoB2_prev' twoTsB2_blockId

theorem twoTsSc_signedAt : SymSignedTSChainAt 1 twoEvents 0 twoG 2 twoTsSc := by
  intro sb hsb _
  simp only [twoTsSc, List.mem_cons, List.not_mem_nil, or_false] at hsb
  rcases hsb with rfl | rfl
  · have hMem1 : twoEv1 ∈ twoEvents 1 := List.mem_singleton.mpr rfl
    have hPre1 : blockPreimage (Block.mk 1 1 (Option.some twoG.id) 0 0 0) twoSigG =
        blockPreimage twoB1 twoSigG :=
      blockPreimage_eq_of_fields twoB1_slot'.symm twoB1_height'.symm twoB1_prev'.symm
        twoB1_ch'.symm twoB1_ki'.symm
    have hIdT : twoIdT1 = .hash (blockPreimage twoB1 twoSigG) := congrArg SymTerm.hash hPre1
    have hSig1Eq : twoSig1 = twoEv1.sigTerm :=
      congrArg (SymTerm.sig (symKeyOf 1 twoB1).1 (symKeyOf 1 twoB1).2)
        (congrArg (blockMsg twoB1) hIdT)
    exact ⟨twoSig1, rfl, Derivable.pub (Or.inr ⟨1, by omega, twoEv1, hMem1, Or.inr hSig1Eq⟩)⟩
  · have hMem2 : twoEv2 ∈ twoEvents 2 := List.mem_singleton.mpr rfl
    exact ⟨twoSig2, rfl, Derivable.pub (Or.inr ⟨2, by omega, twoEv2, hMem2, Or.inr rfl⟩)⟩

/-- Non-vacuity witness for TypeScript `tsSymSigOps`, `TSFormed`, `SymSignedTSChainAt`,
    and `symSignedAtNonGen_of_tsSigsOk_tsFormed`. -/
theorem symTS_witness_nonvacuous :
    MoltPetit.sigsOk 1 (tsSymSigOps 0) (toTSSigned twoTsSc) = true ∧
    MoltPetit.idsOk (tsSymSigOps 0) twoTsSigG (toTSSigned twoTsSc) = true ∧
    TSFormed 1 (tsSymSigOps 0) twoG twoB1 ∧
    TSFormed 1 (tsSymSigOps 0) twoG twoB2 ∧
    SymSignedTSChainAt 1 twoEvents 0 twoG 2 twoTsSc ∧
    (∀ B ∈ stripSigs twoTsSc, B ≠ twoG → SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 B) := by
  refine ⟨twoTsSc_sigsOk, twoTsSc_idsOk, twoTsB1_tsFormed, twoTsB2_tsFormed,
    twoTsSc_signedAt, ?_⟩
  refine symSignedAtNonGen_of_tsSigsOk_tsFormed symTwoBlockExec.hGFormed
    twoTsSc_sigsOk ?_ twoTsSc_signedAt
  intro B hB
  simp only [twoTsSc, stripSigs, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · exact twoTsB1_tsFormed
  · exact twoTsB2_tsFormed

end TSWitness

/-! ## Suite 4: Mode-3 Theft `SymChainHashed` + `LockstepPackageGen` (`I4/I5a`) -/

section LockstepTheftWitness

def lockG : Block := symWBlk 0
def lockB1 : Block := symWBlk 1
def lockB2 : Block := symWBlk 2
def lockB3 : Block := symWBlk 3

private lemma lockG_slot : lockG.slot = 0 := rfl
private lemma lockG_height : lockG.height = 0 := rfl
private lemma lockG_prev : lockG.prev = Option.none := rfl
private lemma lockG_ki : lockG.keyIndex = 0 := rfl

private lemma lockB1_slot : lockB1.slot = 1 := rfl
private lemma lockB1_height : lockB1.height = 1 := rfl
private lemma lockB1_prev : lockB1.prev = Option.some lockG.id := rfl
private lemma lockB1_ki : lockB1.keyIndex = 0 := rfl

private lemma lockB2_slot : lockB2.slot = 2 := rfl
private lemma lockB2_height : lockB2.height = 2 := rfl
private lemma lockB2_prev : lockB2.prev = Option.some lockB1.id := rfl
private lemma lockB2_ki : lockB2.keyIndex = 0 := rfl

private lemma lockB3_slot : lockB3.slot = 3 := rfl
private lemma lockB3_height : lockB3.height = 3 := rfl
private lemma lockB3_prev : lockB3.prev = Option.some lockB2.id := rfl
private lemma lockB3_ki : lockB3.keyIndex = 0 := rfl

def lockHonestSigned : SigningLog := fun i s =>
  if s = 0 ∧ i = 0 then some lockG
  else if s = 1 ∧ i = 1 then some lockB1
  else if s = 2 ∧ i = 2 then some lockB2
  else if s = 3 ∧ i = 3 then some lockB3
  else none

/-- Unforgeable `SigOps` wrapper over `symSigOps` restricting verification to honestly signed
    blocks of the concrete witness. -/
def lockSymSigOps : SigOps SymTerm (Nat × Nat) (Nat × Nat) where
  sign := symSigOps.sign
  verify pk B s :=
    symSigOps.verify pk B s &&
    decide (B = lockG ∨ B = lockB1 ∨ B = lockB2 ∨ B = lockB3)

def lockPackageGen :
    LockstepPackageGen 4 (fun _ => 0) lockSymSigOps symRegistry
      (fun _ => False) (fun _ _ => False) lockHonestSigned 2 2 where
  unforgeable := {
    unforgeable := by
      intro sc sb j _ _ _ hVer _ _
      simp only [lockSymSigOps, Bool.and_eq_true, decide_eq_true_eq] at hVer
      rcases hVer.2 with hEq | hEq | hEq | hEq <;> rw [hEq]
      · simp [lockHonestSigned, lockG_slot, producerForSlot]
      · simp [lockHonestSigned, lockB1_slot, producerForSlot]
      · simp [lockHonestSigned, lockB2_slot, producerForSlot]
      · simp [lockHonestSigned, lockB3_slot, producerForSlot]
  }
  declared := by
    intro i s B h
    dsimp only [lockHonestSigned] at h
    split_ifs at h with h0 h1 h2 h3
    · cases h; exact lockG_ki
    · cases h; exact lockB1_ki
    · cases h; exact lockB2_ki
    · cases h; exact lockB3_ki
  windowBound := by
    intro W _
    have hEmpty :
        badSlotsIn (badLockAt 4 (fun _ => 0) (fun _ => False) (fun _ _ => False))
          (W * 4) 4 = ∅ := by
      ext s
      simp only [badSlotsIn, Finset.mem_filter, Finset.mem_Ico, badLockAt, or_self,
        Finset.notMem_empty, iff_false, not_and, not_false_eq_true, implies_true]
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  genBound := by
    intro j
    simp only [Finset.filter_false, Finset.card_empty, Nat.zero_le]

def lockSc : SignedChain SymTerm :=
  [ ⟨lockG, symWSig 0⟩,
    ⟨lockB1, symWSig 1⟩,
    ⟨lockB2, symWSig 2⟩,
    ⟨lockB3, symWSig 3⟩ ]

private lemma lockSc_strip : stripSigs lockSc = [lockG, lockB1, lockB2, lockB3] := rfl

private lemma lockWBlk_id (s : Nat) : (symWBlk s).id = termToNat (symWIdT s) := by
  cases s with
  | zero => rfl
  | succ k =>
    have hp : (if (k + 1) % 4 = 0 then (symWPair k).2 else (symWPair k).1) =
        (symWBlk (symParentSlot (k + 1)), symWSig (symParentSlot (k + 1))) := by
      by_cases h4 : (k + 1) % 4 = 0
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        subst hm
        have hps : symParentSlot (m + 1 + 1) = m := by simp [symParentSlot, h4]
        rw [if_pos h4, hps]
        rfl
      · have hps : symParentSlot (k + 1) = k := by simp [symParentSlot, h4]
        rw [if_neg h4, hps]
        rfl
    simp only [symWBlk, symWPair, symWIdT]
    apply congrArg termToNat
    apply congrArg SymTerm.hash
    rw [hp]
    simp only [blockPreimage]

private lemma lockWSig_eq (s : Nat) :
    symWSig s =
      SymTerm.sig (symKeyOf 4 (symWBlk s)).1 (symKeyOf 4 (symWBlk s)).2
        (blockMsg (symWBlk s) (symWIdT s)) := by
  cases s with
  | zero => rfl
  | succ k =>
    have hp : (if (k + 1) % 4 = 0 then (symWPair k).2 else (symWPair k).1) =
        (symWBlk (symParentSlot (k + 1)), symWSig (symParentSlot (k + 1))) := by
      by_cases h4 : (k + 1) % 4 = 0
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        subst hm
        have hps : symParentSlot (m + 1 + 1) = m := by simp [symParentSlot, h4]
        rw [if_pos h4, hps]
        rfl
      · have hps : symParentSlot (k + 1) = k := by simp [symParentSlot, h4]
        rw [if_neg h4, hps]
        rfl
    simp only [symWSig, symWBlk, symWPair, symWIdT]
    apply congrArg (SymTerm.sig _ _)
    apply congrArg (blockMsg _)
    apply congrArg SymTerm.hash
    rw [hp]
    simp only [blockPreimage]
    rfl

private lemma lockSigOk_step {s : Nat} {t : SymTerm} (ht : symWIdT s = .hash t)
    (hMem : symWBlk s = lockG ∨ symWBlk s = lockB1 ∨ symWBlk s = lockB2 ∨ symWBlk s = lockB3) :
    sigOk 4 lockSymSigOps symRegistry ⟨symWBlk s, symWSig s⟩ = true := by
  have hNat : natToTerm? (symWBlk s).id = Option.some (.hash t) := by
    rw [lockWBlk_id s, ht]
    exact natToTerm?_termToNat _
  dsimp only [sigOk, lockSymSigOps, symSigOps, symRegistry]
  rw [hNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, hMem⟩
  rw [lockWSig_eq s, ht]
  rfl

theorem lockSc_valid : validSignedChainLock 4 lockSymSigOps symRegistry lockSc = true := by
  have hSigs : sigsOk 4 lockSymSigOps symRegistry lockSc = true := by
    have h0 : sigOk 4 lockSymSigOps symRegistry ⟨lockG, symWSig 0⟩ = true :=
      lockSigOk_step (s := 0) rfl (Or.inl rfl)
    have h1 : sigOk 4 lockSymSigOps symRegistry ⟨lockB1, symWSig 1⟩ = true :=
      lockSigOk_step (s := 1) rfl (Or.inr (Or.inl rfl))
    have h2 : sigOk 4 lockSymSigOps symRegistry ⟨lockB2, symWSig 2⟩ = true :=
      lockSigOk_step (s := 2) rfl (Or.inr (Or.inr (Or.inl rfl)))
    have h3 : sigOk 4 lockSymSigOps symRegistry ⟨lockB3, symWSig 3⟩ = true :=
      lockSigOk_step (s := 3) rfl (Or.inr (Or.inr (Or.inr rfl)))
    simp only [lockSc, sigsOk, List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_self]
  have hGen : genesisOk lockG = true := by
    simp only [genesisOk, lockG_height, lockG_prev, decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hLinks : linksOk [lockG, lockB1, lockB2, lockB3] = true := by
    simp only [linksOk, childOk, lockG_slot, lockG_height, lockB1_slot, lockB1_height,
      lockB1_prev, lockB2_slot, lockB2_height, lockB2_prev, lockB3_slot, lockB3_height,
      lockB3_prev, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by omega, trivial⟩, ⟨trivial, by omega, trivial⟩,
      ⟨trivial, by omega, trivial⟩, trivial⟩
  have hLast : ([lockG, lockB1, lockB2, lockB3] : Chain).getLast? = some lockB3 := rfl
  have hDense : maturedWindowsDense 4 [lockG, lockB1, lockB2, lockB3] lockB3.slot = true := by
    rw [lockB3_slot]
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    have hu0 : u = 0 := by omega
    subst hu0
    unfold windowDense windowCount blockInWindow
    rw [decide_eq_true_eq, quorum]
    simp only [lockG_slot, lockB1_slot, lockB2_slot, lockB3_slot, List.filter_cons, List.filter_nil]
    decide
  have hVal : validChain 4 [lockG, lockB1, lockB2, lockB3] = true := by
    have hValEq : validChain 4 [lockG, lockB1, lockB2, lockB3] =
        (genesisOk lockG && linksOk [lockG, lockB1, lockB2, lockB3] &&
          maturedWindowsDense 4 [lockG, lockB1, lockB2, lockB3] lockB3.slot) := rfl
    rw [hValEq, hGen, hLinks, hDense]
    rfl
  have hKi0 : ∀ B ∈ [lockG, lockB1, lockB2, lockB3], B.keyIndex = 0 := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact lockG_ki
    · exact lockB1_ki
    · exact lockB2_ki
    · exact lockB3_ki
  have hKeyMono : keyMonoOk 4 [lockG, lockB1, lockB2, lockB3] = true :=
    keyMonoOk_of_zero [lockG, lockB1, lockB2, lockB3] hKi0
  have hLock : lockstepOk 4 [lockG, lockB1, lockB2, lockB3] = true :=
    lockstepOk_of_zero [lockG, lockB1, lockB2, lockB3] hKi0
  simp only [validSignedChainLock, validChainK, hSigs, lockSc_strip, hVal, hKeyMono, hLock,
    Bool.and_self]

private lemma lockG_hashed : SymGenesisHashed 0 lockG :=
  ⟨lockG_prev, congrArg termToNat (congrArg SymTerm.hash rfl)⟩

theorem lockSc_hashed : SymChainHashed 0 (stripSigs lockSc) := by
  intro B hB
  simp only [lockSc_strip, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => lockG_hashed, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => ⟨symWSig 0, lockWBlk_id 1⟩⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => ⟨symWSig 1, lockWBlk_id 2⟩⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => ⟨symWSig 2, lockWBlk_id 3⟩⟩

private def lockForkRaw : Block :=
  { slot := 1, height := 1, prev := Option.some lockG.id,
    id := 0, contentsHash := 1, keyIndex := 0 }

/-- Made-up-parent fork block at slot `1` whose id hashes `parentSig := .nat 999`. -/
def lockForkBlk : Block :=
  { lockForkRaw with id := termToNat (.hash (blockPreimage lockForkRaw (.nat 999))) }

theorem lockForkBlk_hashed : SymBlockHashed lockForkBlk := by
  refine ⟨.nat 999, ?_⟩
  have hPre : blockPreimage lockForkRaw (.nat 999) = blockPreimage lockForkBlk (.nat 999) :=
    blockPreimage_eq_of_fields rfl rfl rfl rfl rfl
  change termToNat (.hash (blockPreimage lockForkRaw (.nat 999))) =
    termToNat (.hash (blockPreimage lockForkBlk (.nat 999)))
  exact congrArg termToNat (congrArg SymTerm.hash hPre)

theorem lockForkBlk_not_symFormed : ¬ SymFormed (symKeyOf 4) 0 lockG lockForkBlk := by
  rintro ⟨idT, hFT⟩
  cases hFT with
  | @step P _ pIdT _ _ hId =>
    have hEq : termToNat (.hash (blockPreimage lockForkRaw (.nat 999))) =
        termToNat (.hash (blockPreimage lockForkBlk
          (.sig (symKeyOf 4 P).1 (symKeyOf 4 P).2 (blockMsg P pIdT)))) := hId
    have hPre := termToNat_injective hEq
    simp only [SymTerm.hash.injEq, blockPreimage, SymTerm.pair.injEq] at hPre
    cases hPre.2.2.2.2.1

theorem lockForkChain_hashed : SymChainHashed 0 [lockG, lockForkBlk] := by
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · exact ⟨fun _ => lockG_hashed, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => lockForkBlk_hashed⟩

/-- Non-vacuity witness for Mode-3 `LockstepPackageGen`, `validSignedChainLock`, `SymChainHashed`,
    derived `ChainsIdInjective`, and a made-up-parent fork block satisfying `SymBlockHashed`
    without `SymFormed`. -/
theorem symLockstep_witness_nonvacuous :
    validSignedChainLock 4 lockSymSigOps symRegistry lockSc = true ∧
    SymChainHashed 0 (stripSigs lockSc) ∧
    SymBlockHashed lockForkBlk ∧
    ¬ SymFormed (symKeyOf 4) 0 lockG lockForkBlk ∧
    ChainsIdInjective (stripSigs lockSc) [lockG, lockForkBlk] ∧
    Nonempty (LockstepPackageGen 4 (fun _ => 0) lockSymSigOps symRegistry
      (fun _ => False) (fun _ _ => False) lockHonestSigned 2 2) :=
  ⟨lockSc_valid, lockSc_hashed, lockForkBlk_hashed, lockForkBlk_not_symFormed,
    sym_chainsIdInjective_of_hashed lockSc_hashed lockForkChain_hashed, ⟨lockPackageGen⟩⟩

end LockstepTheftWitness

/-! ## Suite 5: Certified Schedule Exposure (`symbolic_sched_exposure_certified_agreement`) -/

section SchedExposureCertWitness

private def schedCertExposed : Exposure :=
  schedExposed 1 (fun _ => 0) (fun _ _ => False) (fun _ _ _ => False)

private lemma schedCertExposed_false (s r : Nat) : ¬ schedCertExposed s r := by
  rintro (h | ⟨_, _, h⟩) <;> exact h

def symTwoBlockSchedExec :
    SymbolicExecution (fun B => twoAdm B ∧ (fun _ => 0) B.slot ≤ B.keyIndex)
      schedCertExposed twoG where
  gidSeed := 0
  keyOf := symKeyOf 1
  events := twoEvents
  hGFormed := symTwoBlockExec.hGFormed
  hAdm := fun _ hB => symTwoBlockExec.hAdm hB.1
  hValidEv := symTwoBlockExec.hValidEv
  hCustody := by
    intro r k
    dsimp only
    intro hAdm
    rcases symTwoBlockExec.hCustody r k hAdm.1 with ⟨hHon, _⟩ | ⟨_, hFalse⟩
    · exact Or.inl ⟨hHon, schedCertExposed_false _ _⟩
    · exact False.elim hFalse
  hHonOnce := by
    intro r r' k k'
    dsimp only
    intro hA1 hA2 hH1 hH2 hSlot
    exact symTwoBlockExec.hHonOnce r r' k k' hA1.1 hA2.1 hH1 hH2 hSlot

private lemma symTwoBlockSched_honestClock :
    HonestClockOn (fun B => twoAdm B ∧ (fun _ => 0) B.slot ≤ B.keyIndex) 0
      schedCertExposed (traceLog twoEvents) := by
  intro r B hLog _ _
  match r with
  | 0 => simp [traceLog, twoEvents] at hLog
  | 1 =>
    simp only [traceLog, twoEvents, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hLog
    rw [hLog]
    change twoEv1.block.slot ≤ 1 + 0
    have hs : twoEv1.block.slot = 1 := rfl
    omega
  | 2 =>
    simp only [traceLog, twoEvents, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hLog
    rw [hLog]
    change twoEv2.block.slot ≤ 2 + 0
    have hs : twoEv2.block.slot = 2 := rfl
    omega
  | _ + 3 => simp [traceLog, twoEvents] at hLog

open Classical in
private lemma symTwoBlockSched_exposureBounded :
    ExposureBounded 1 1 0 schedCertExposed := by
  intro v
  have hEmpty :
      ((Finset.Ico v (v + 1)).filter fun s =>
        ∃ r, v ≤ r + 1 ∧ r < v + 1 + 0 ∧ schedCertExposed s r) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
    intro _ ⟨r, _, _, hExp⟩
    exact schedCertExposed_false s r hExp
  rw [hEmpty, Finset.card_empty]
  exact Nat.zero_le _

def schedCertClaim : CertClaim :=
  { tipId := twoB1.id, tipSlot := twoB1.slot, tipHeight := twoB1.height, tail := [] }

private lemma windowCount_two_one {a b : Block} (ha : a.slot = 0) (hb : b.slot = 1) (u : Nat)
    (hu : u = 0 ∨ u = 1) : 1 ≤ windowCount [a, b] u 1 := by
  unfold windowCount blockInWindow
  rcases hu with rfl | rfl <;> simp [ha, hb]

private lemma schedCertPrefix_valid : validChain 1 [twoG, twoB1] = true := by
  have hGen : genesisOk twoG = true := by
    simp only [genesisOk, twoG_height', twoG_prev', decide_eq_true_eq]
    exact ⟨trivial, trivial⟩
  have hLinks : linksOk [twoG, twoB1] = true := by
    simp only [linksOk, childOk, twoG_slot', twoG_height', twoB1_slot', twoB1_height',
      twoB1_prev', Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by omega, trivial⟩, trivial⟩
  have hLast : ([twoG, twoB1] : Chain).getLast? = some twoB1 := rfl
  have hDense : maturedWindowsDense 1 [twoG, twoB1] twoB1.slot = true := by
    rw [twoB1_slot']
    unfold maturedWindowsDense
    rw [List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    unfold windowDense
    rw [decide_eq_true_eq, quorum]
    exact windowCount_two_one twoG_slot' twoB1_slot' u (by omega)
  have hValEq : validChain 1 [twoG, twoB1] =
      (genesisOk twoG && linksOk [twoG, twoB1] &&
        maturedWindowsDense 1 [twoG, twoB1] twoB1.slot) := rfl
  rw [hValEq, hGen, hLinks, hDense]
  rfl

private lemma twoB1_symSignedAt :
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 twoB1 :=
  symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_signedAt twoB1
    (by rw [twoSc_strip]; exact List.mem_cons_of_mem _ List.mem_cons_self) (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB1_slot', twoG_slot'] at hS
      omega)

private lemma twoB2_symSignedAt :
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 twoB2 :=
  symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_signedAt twoB2
    (by rw [twoSc_strip]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB2_slot', twoG_slot'] at hS
      omega)

private lemma filter_two_false {a b : Block} {k : Nat}
    (ha : ¬ k ≤ a.slot) (hb : ¬ k ≤ b.slot) :
    ([] : Chain) = [a, b].filter (fun x => decide (k ≤ x.slot)) := by
  simp only [List.filter_cons, List.filter_nil, decide_eq_false ha, decide_eq_false hb,
    Bool.false_eq_true, ↓reduceIte]

private lemma windowCount_one_at2 {a : Block} (ha : a.slot = 2) :
    1 ≤ windowCount [a] 2 1 := by
  unfold windowCount blockInWindow
  simp [ha]

private lemma blockAt?_cons_zero (a : Block) (l : Chain) : blockAt? (a :: l) 0 = some a := rfl
private lemma getLast?_two (a b : Block) : ([a, b] : Chain).getLast? = some b := rfl

/-- Two-block `GroundedHistorySched` witness `[twoG, twoB1]` over the corrected
    `B = G ∨ (SymSignedAtNonGen ... ∧ Adm B)` predicate. -/
theorem schedCert_groundedHistory :
    GroundedHistorySched 1 (fun _ => 0)
      (fun B => B = twoG ∨ (SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 B ∧ twoAdm B))
      twoG schedCertClaim [twoG, twoB1] where
  valid := schedCertPrefix_valid
  pinned := by
    rw [schedPinned, List.all_eq_true]
    intro B _
    rw [decide_eq_true_eq]
    exact Nat.zero_le _
  head := blockAt?_cons_zero twoG [twoB1]
  tip := ⟨twoB1, getLast?_two twoG twoB1,
    by dsimp only [schedCertClaim],
    by dsimp only [schedCertClaim],
    by dsimp only [schedCertClaim]⟩
  tail_eq := filter_two_false
    (by dsimp only [schedCertClaim]; rw [twoB1_slot', twoG_slot']; omega)
    (by dsimp only [schedCertClaim]; rw [twoB1_slot']; omega)
  len_eq := by
    simp only [schedCertClaim, twoB1_height', List.length_cons, List.length_nil]
  signed := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨twoB1_symSignedAt, Or.inl rfl⟩

/-- Non-vacuity witness for `symbolic_sched_exposure_certified_agreement` over a 2-block
    certified prefix `[twoG, twoB1]` and suffix `[twoB2]`. -/
theorem symSchedExposureCert_witness_nonvacuous :
    [twoG, twoB1].length ≥ 2 ∧
    GroundedHistorySched 1 (fun _ => 0)
      (fun B => B = twoG ∨ (SymSignedAtNonGen (symKeyOf 1) twoEvents 0 twoG 2 B ∧ twoAdm B))
      twoG schedCertClaim [twoG, twoB1] ∧
    (∀ {h : Nat}, h + 1 < ([twoG, twoB1] ++ [twoB2]).length →
      blockAt? ([twoG, twoB1] ++ [twoB2]) h = blockAt? ([twoG, twoB1] ++ [twoB2]) h) := by
  refine ⟨by simp only [List.length_cons, List.length_nil]; omega, schedCert_groundedHistory, ?_⟩
  intro h hDeep
  refine symbolic_sched_exposure_certified_agreement (n := 1) (σ := 0) (ℓ := 1) (φ := 0)
    (schedule := fun _ => 0) le_rfl symTwoBlockSchedExec rfl symTwoBlockSched_honestClock
    symTwoBlockSched_exposureBounded (by simp [maxByzantine, quorum])
    (R := 2) (cl := schedCertClaim) (cl' := schedCertClaim)
    (s₁ := twoB2) (s₁' := twoB2) (srest := []) (srest' := [])
    (sTip := twoB2) (sTip' := twoB2)
    rfl rfl
    ⟨by rw [twoB2_height', schedCertClaim, twoB1_height'],
      by dsimp only [schedCertClaim]; rw [twoB1_slot', twoB2_slot']; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev'⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot', twoB2_slot'] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      exact windowCount_one_at2 twoB2_slot')
    ⟨by rw [twoB2_height', schedCertClaim, twoB1_height'],
      by dsimp only [schedCertClaim]; rw [twoB1_slot', twoB2_slot']; omega,
      by dsimp only [schedCertClaim]; exact twoB2_prev'⟩
    rfl
    (fun u huLo huHi => by
      have hu2 : u = 2 := by
        simp only [schedCertClaim, twoB1_slot', twoB2_slot'] at huLo huHi
        omega
      subst hu2
      rw [schedCertClaim, List.nil_append, quorum]
      exact windowCount_one_at2 twoB2_slot')
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSignedAt, Or.inr rfl, Nat.zero_le _⟩)
    (fun B hB => by
      simp only [List.mem_singleton] at hB
      subst hB
      exact ⟨twoB2_symSignedAt, Or.inr rfl, Nat.zero_le _⟩)
    (by rw [twoB2_slot']) (by rw [twoB2_slot'])
    schedCert_groundedHistory schedCert_groundedHistory
    hDeep hDeep

end SchedExposureCertWitness

end MoltPetit.Model
