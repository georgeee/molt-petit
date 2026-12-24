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
4. **Mode-3 fork block (`I4/I5a`):** defines `lockForkBlk` over `lockG` (`symWBlk 0`)
   with a made-up-parent fork block (`parentSig := .nat 999`) demonstrating
   `SymBlockHashed` without `SymFormed` and `SymChainHashed` (`lockForkChain_hashed`).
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
  gRand := symWitnessPlain.gRand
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
  hPreKnow := symWitnessPlain.hPreKnow
  hT := symWitnessPlain.hT
  hPreLo := symWitnessPlain.hPreLo
  hPreHi := symWitnessPlain.hPreHi
  hPostHi := symWitnessPlain.hPostHi
  hRecvPreSigned := symWitnessPlain.hRecvPreSigned
  hRecvPostSigned := symWitnessPlain.hRecvPostSigned
  hCustody := fun r k B hSigns hAdm _ hNeG => symWitnessPlain.hCustody r k B hSigns hAdm trivial hNeG
  hHonestProd := fun r k B hSigns hAdm _ hNeG hHon => by
    obtain ⟨p, s, τ, hProd, h1, h2, h3⟩ := symWitnessPlain.hHonestProd r k B hSigns hAdm trivial hNeG hHon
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

private lemma symSigOk_of_eq {n : Nat} {B : Block} {s m : SymTerm} {ρ : Nat}
    (hDig : msgDigest m = Option.some B.id)
    (hSig : s = .sig (producerForSlot n B.slot) B.keyIndex m ρ) :
    sigOk n symSigOps symRegistry ⟨B, s⟩ = true := by
  dsimp only [sigOk, symSigOps, symRegistry]
  rw [hSig]
  simp only [hDig, decide_eq_true_eq, and_self]

private lemma sigsOk_three {σ sk pk : Type} {n : Nat} {ops : SigOps σ sk pk}
    {reg : KeyRegistry pk} {a b c : SignedBlock σ}
    (ha : sigOk n ops reg a = true)
    (hb : sigOk n ops reg b = true)
    (hc : sigOk n ops reg c = true) :
    sigsOk n ops reg [a, b, c] = true := by
  simp only [sigsOk, List.all_cons, List.all_nil, ha, hb, hc, Bool.and_self]

private lemma twoSc_sigsOk : sigsOk 1 symSigOps symRegistry twoSc = true := by
  have hDigG : msgDigest (.hash (genesisPreimage 0 twoG)) = Option.some twoG.id := rfl
  have hSigG : sigOk 1 symSigOps symRegistry ⟨twoG, twoSigG⟩ = true :=
    symSigOk_of_eq hDigG rfl
  have hSig1 : sigOk 1 symSigOps symRegistry ⟨twoB1, twoSig1⟩ = true :=
    symSigOk_of_eq msgDigest_twoIdT1 rfl
  have hSig2 : sigOk 1 symSigOps symRegistry ⟨twoB2, twoSig2⟩ = true :=
    symSigOk_of_eq msgDigest_twoIdT2 rfl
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

theorem twoSc_signedAt : SymSignedChainAt 1 twoEvents 0 0 twoG 2 twoSc := by
  intro sb hsb hne
  simp only [twoSc, List.mem_cons, List.not_mem_nil, or_false] at hsb
  rcases hsb with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have hMem1 : twoEv1 ∈ twoEvents 1 := List.mem_singleton.mpr rfl
    exact Derivable.pub (Or.inr ⟨1, by omega, twoEv1, hMem1, rfl⟩)
  · have hMem2 : twoEv2 ∈ twoEvents 2 := List.mem_singleton.mpr rfl
    exact Derivable.pub (Or.inr ⟨2, by omega, twoEv2, hMem2, rfl⟩)

private lemma twoSc_formed :
    ∀ B ∈ stripSigs twoSc, B ≠ twoG → SymFormed (symKeyOf 1) 0 twoG B := by
  intro B hB hne
  simp only [twoSc_strip, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact symTwoBlockExec.hAdm (Or.inl rfl)
  · exact symTwoBlockExec.hAdm (Or.inr rfl)

/-- Non-vacuity witness for key-rotation validators (`validSignedChainK`, `validSignedChainSched`,
    `validSignedChainLock`) and check-time holding `SymSignedChainAt` over `symTwoBlockExec`. -/
theorem symRot_witness_nonvacuous :
    validSignedChainK 1 symSigOps symRegistry twoSc = true ∧
    validSignedChainSched 1 (fun _ => 0) symSigOps symRegistry twoSc = true ∧
    validSignedChainLock 1 symSigOps symRegistry twoSc = true ∧
    blockAt? (stripSigs twoSc) 0 = some twoG ∧
    (∀ B ∈ stripSigs twoSc, B ≠ twoG → twoAdm B) ∧
    SymSignedChainAt 1 twoEvents 0 0 twoG 2 twoSc ∧
    (∀ B ∈ stripSigs twoSc, B ≠ twoG → SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B) := by
  refine ⟨twoSc_validK, twoSc_validSched, twoSc_validLock, rfl, ?_, twoSc_signedAt, ?_⟩
  · intro B hB hne
    simp only [twoSc_strip, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_formed twoSc_signedAt

end KeyRotationWitness

/-! ## Suite 3: TypeScript `tsSymSigOps` + `SymSignedTSChainAt` (`I2a`) -/

section TSWitness

def twoTsSigG : MoltPetit.RawSignature := Int.ofNat (termToNat twoSigG)
def twoTsSig1 : MoltPetit.RawSignature := Int.ofNat (termToNat twoSig1)
def twoTsSig2 : MoltPetit.RawSignature := Int.ofNat (termToNat twoSig2)

def twoTsSc : SignedChain MoltPetit.RawSignature :=
  [⟨twoB1, twoTsSig1⟩, ⟨twoB2, twoTsSig2⟩]

private lemma tsSymSigOn_msg {n gidSeed : Nat} {B : Block} {m : SymTerm} {ρ : Nat}
    (hDig : msgDigest m = Option.some B.id) :
    TSSigOn n (tsSymSigOps gidSeed) B
      (Int.ofNat (termToNat (.sig (symKeyOf n B).1 (symKeyOf n B).2 m ρ))) := by
  dsimp only [TSSigOn, tsSymSigOps]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, and_self, ↓reduceIte,
    Int.toNat_natCast, Nat.unpair_pair]
  rw [natToTerm?_termToNat]
  simp only [hDig, decide_eq_true_eq]
  exact ⟨rfl, rfl, trivial⟩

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

private lemma twoG_id_eq' : twoG.id = termToNat (.hash (genesisPreimage 0 twoG)) := rfl

private lemma twoB1_id_eq' : twoB1.id = termToNat (.hash (blockPreimage twoB1 twoSigG)) := by
  have hPre : blockPreimage (Block.mk 1 1 (Option.some twoG.id) 0 0 0) twoSigG =
      blockPreimage twoB1 twoSigG :=
    blockPreimage_eq_of_fields twoB1_slot'.symm twoB1_height'.symm twoB1_prev'.symm
      twoB1_ch'.symm twoB1_ki'.symm
  have hIdRaw : twoB1.id = termToNat twoIdT1 := twoB1_id_val
  rw [hIdRaw]
  exact congrArg termToNat (congrArg SymTerm.hash hPre)

private lemma twoB2_id_eq' : twoB2.id = termToNat (.hash (blockPreimage twoB2 twoSig1)) := by
  have hPre : blockPreimage (Block.mk 2 2 (Option.some twoB1.id) 0 0 0) twoSig1 =
      blockPreimage twoB2 twoSig1 :=
    blockPreimage_eq_of_fields twoB2_slot'.symm twoB2_height'.symm twoB2_prev'.symm
      twoB2_ch'.symm twoB2_ki'.symm
  have hIdRaw : twoB2.id = termToNat twoIdT2 := twoB2_id_val
  rw [hIdRaw]
  exact congrArg termToNat (congrArg SymTerm.hash hPre)

private lemma twoTsG_sigOn : TSSigOn 1 (tsSymSigOps 0) twoG twoTsSigG :=
  tsSymSigOn_msg (show msgDigest (.hash (genesisPreimage 0 twoG)) = Option.some twoG.id from rfl)

private lemma twoTsB1_sigOn : TSSigOn 1 (tsSymSigOps 0) twoB1 twoTsSig1 :=
  tsSymSigOn_msg msgDigest_twoIdT1

private lemma twoTsB2_sigOn : TSSigOn 1 (tsSymSigOps 0) twoB2 twoTsSig2 :=
  tsSymSigOn_msg msgDigest_twoIdT2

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

theorem twoTsSc_signedAt : SymSignedTSChainAt 1 twoEvents 0 0 twoG 2 twoTsSc := by
  intro sb hsb _
  simp only [twoTsSc, List.mem_cons, List.not_mem_nil, or_false] at hsb
  rcases hsb with rfl | rfl
  · have hMem1 : twoEv1 ∈ twoEvents 1 := List.mem_singleton.mpr rfl
    exact ⟨twoSig1, rfl, Derivable.pub (Or.inr ⟨1, by omega, twoEv1, hMem1, rfl⟩)⟩
  · have hMem2 : twoEv2 ∈ twoEvents 2 := List.mem_singleton.mpr rfl
    exact ⟨twoSig2, rfl, Derivable.pub (Or.inr ⟨2, by omega, twoEv2, hMem2, rfl⟩)⟩

/-- Non-vacuity witness for TypeScript `tsSymSigOps`, `TSFormed`, `SymSignedTSChainAt`,
    and `symSignedAtNonGen_of_tsSigsOk_tsFormed`. -/
theorem symTS_witness_nonvacuous :
    MoltPetit.sigsOk 1 (tsSymSigOps 0) (toTSSigned twoTsSc) = true ∧
    MoltPetit.idsOk (tsSymSigOps 0) twoTsSigG (toTSSigned twoTsSc) = true ∧
    TSFormed 1 (tsSymSigOps 0) twoG twoB1 ∧
    TSFormed 1 (tsSymSigOps 0) twoG twoB2 ∧
    SymSignedTSChainAt 1 twoEvents 0 0 twoG 2 twoTsSc ∧
    (∀ B ∈ stripSigs twoTsSc, B ≠ twoG → SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B) := by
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

/-! ## Suite 4: Mode-3 Fork Block `lockForkBlk` (`I4/I5a`) -/

section LockstepTheftWitness

def lockG : Block := symWBlk 0

private lemma lockG_prev : lockG.prev = Option.none := rfl

private lemma lockG_hashed : SymGenesisHashed 0 lockG :=
  ⟨lockG_prev, congrArg termToNat (congrArg SymTerm.hash rfl)⟩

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
  | @step P _ pIdT pMsg ρP _ _ _ hId =>
    have hEq : termToNat (.hash (blockPreimage lockForkRaw (.nat 999))) =
        termToNat (.hash (blockPreimage lockForkBlk
          (.sig (symKeyOf 4 P).1 (symKeyOf 4 P).2 pMsg ρP))) := hId
    have hPre := termToNat_injective hEq
    simp only [SymTerm.hash.injEq, blockPreimage, SymTerm.pair.injEq] at hPre
    cases hPre.2.2.2.2.1

theorem lockForkChain_hashed : SymChainHashed 0 [lockG, lockForkBlk] := by
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · exact ⟨fun _ => lockG_hashed, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => lockForkBlk_hashed⟩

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
  gRand := 0
  keyOf := symKeyOf 1
  events := twoEvents
  hGFormed := symTwoBlockExec.hGFormed
  hAdm := fun _ hB => symTwoBlockExec.hAdm hB.1
  hValidEv := symTwoBlockExec.hValidEv
  hPreKnow := fun r k v t hm hEx => symTwoBlockExec.hPreKnow r k v t hm (by
    rcases hEx with ⟨B, hAB, hFB⟩
    exact ⟨B, hAB.1, hFB⟩)
  hCustody := by
    intro r k B
    dsimp only
    intro hSigns hAdm
    rcases symTwoBlockExec.hCustody r k B hSigns hAdm.1 with ⟨hHon, _⟩ | ⟨_, hFalse⟩
    · exact Or.inl ⟨hHon, schedCertExposed_false _ _⟩
    · exact False.elim hFalse
  hHonOnce := by
    intro r r' k k' B B'
    dsimp only
    intro hS1 hS2 hA1 hA2 hH1 hH2 hSlot
    exact symTwoBlockExec.hHonOnce r r' k k' B B' hS1 hS2 hA1.1 hA2.1 hH1 hH2 hSlot

private lemma symTwoBlockSched_honestClock :
    HonestClockOn (fun B => twoAdm B ∧ (fun _ => 0) B.slot ≤ B.keyIndex) 0
      schedCertExposed (traceLog (symKeyOf 1) twoEvents) := by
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
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 twoB1 :=
  symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_formed twoSc_signedAt twoB1
    (by rw [twoSc_strip]; exact List.mem_cons_of_mem _ List.mem_cons_self) (by
      intro hEq
      have hS := congrArg Block.slot hEq
      rw [twoB1_slot', twoG_slot'] at hS
      omega)

private lemma twoB2_symSignedAt :
    SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 twoB2 :=
  symSignedAtNonGen_of_sigsOk twoSc_sigsOk twoSc_formed twoSc_signedAt twoB2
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
      (fun B => B = twoG ∨ (SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B ∧ twoAdm B))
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
      (fun B => B = twoG ∨ (SymSignedAtNonGen (symKeyOf 1) twoEvents 0 0 twoG 2 B ∧ twoAdm B))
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
