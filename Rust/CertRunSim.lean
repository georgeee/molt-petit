import Rust.Deployed
import Rust.SelectBase
import Rust.Select
import Rust.Wire
import MoltPetit.Model.KeyStealingLockstepTheft

/-!
# Certified-Chain Run Simulation

Bridge between the Rust certified-chain implementation and the synchronous model:

- **Well-formedness and representation**: `AttestsMode`, `WellFormedWith`, `WellFormed`, and
  `StandsFor` across all four `SelectMode`s; chain invariants and tip slot/height/id extraction
  from certificate state (including empty suffixes and genesis at slot 0); uniqueness of the
  represented chain by tip id (including distinct certificates for one chain).
- **Wire selection simulation**: soundness, completeness, no-op for invalid candidates, and fold
  simulation for `select_deployed_wire` across all four modes. For `.Lock` (mode 3), the prefix
  roster duty `Mode3PrefixRosterOk` and suffix roster check `WireMode3SuffixOk` are separate
  hypotheses here.
- **Mode-3 prefix roster duty from `N7`**: `mode3_prefix_roster_of_N7` shows that `N7` (together
  with `N1`, `N3`, signing-box custody `X0`–`X5`, and the clock/order/id/availability premises)
  discharges `Mode3PrefixRosterOk` on accepted mode-3 chains (via
  `lockstep_theft_complete_window_keyIndex` in `MoltPetit/Model/KeyStealingLockstepTheft.lean`).
-/

open Aeneas Std Result

namespace Rust

open molt_petit

/-! ## Well-formedness and representation per mode -/

/-- Mode-specific certificate attestation from `Spec/RustBridge.lean`, evaluated at
    the values returned by the `CryptoD` getters. -/
def AttestsMode {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (cert : Hash)
    (bs : List (Block × Hash)) : Prop :=
  ∃ (stO : CertStateG U64) (ts : Hash),
    I.cert_state crypto cert = ok stO ∧
    I.cert_tip_sig crypto cert = ok ts ∧
    match mode with
    | .Plain => AttestsCore I crypto n q G sG bs stO ts
    | .KeyMono => ∃ out : FloorsG U64,
        I.cert_floors_state crypto cert = ok out ∧
        AttestsK I crypto n q G sG bs stO out ts
    | .Sched era => AttestsSched I crypto n q era G sG bs stO ts
    | .Lock => ∃ gO : U64,
        I.cert_gen crypto cert = ok gO ∧
        AttestsLock I crypto n q G sG bs stO gO ts

/-- Non-clock suffix checks against an attested history `bs` and certificate getters:
    signatures, ids from `ts`, links, `Nat`-level density (avoiding `u64` overflow on
    future-slot received suffixes), and the mode's suffix rule. Empty suffixes pass. -/
def SuffixNonClockOk {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (mode : SelectMode)
    (G : Block) (bs : List (Block × Hash)) (stO : CertStateG U64) (ts : Hash)
    (outOpt : Option (FloorsG U64)) (gOpt : Option U64) (suffix : SignedChain) : Prop :=
  ∃ tl : Chain,
    strip_sigs suffix = ok tl ∧
    sigs_ok I.CryptoInst n crypto suffix = ok true ∧
    ids_ok I crypto (some ts) suffix = ok true ∧
    (tl = .Nil ∨
      ∃ s1 tl' sTip,
        tl = .Cons s1 tl' ∧
        (toModelBlock s1 :: toModelChain tl').getLast? = some sTip ∧
        (toModelBlock s1).height = stO.tip_height.val + 1 ∧
        stO.tip_slot.val < (toModelBlock s1).slot ∧
        (toModelBlock s1).prev = some (hashGToNat stO.tip_id) ∧
        MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl') = true ∧
        let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
        ∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n.val ≤ (u : Int) →
          u + n.val ≤ sTip.slot + 1 →
          MoltPetit.Model.quorum n.val ≤
            MoltPetit.Model.windowCount (cl₀.tail ++ toModelBlock s1 :: toModelChain tl') u n.val) ∧
    match mode with
    | .Plain => True
    | .KeyMono => ∃ out, outOpt = some out ∧
        MoltPetit.Model.keyMonoFrom n.val (floorsFun out) (toModelChain tl) = true
    | .Sched era => (tl = .Nil ∨ 0 < era.val) ∧
        MoltPetit.Model.schedPinned (fun s => s / era.val) (toModelChain tl) = true
    | .Lock => ∃ gO, gOpt = some gO ∧
        MoltPetit.Model.lockstepFrom n.val stO.tip_slot.val gO.val (toModelChain tl) = true

/-- A certified chain `cc` is well formed with attested history `bs` when `cc = .CC cert suffix`,
    `cert` verifies, `AttestsMode` holds at the `CryptoD` getter values for `bs`, and `suffix`
    passes `SuffixNonClockOk`. -/
def WellFormedWith {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (bs : List (Block × Hash))
    (cc : CertifiedChain) : Prop :=
  ∃ cert suffix stO ts outOpt gOpt,
    cc = .CC cert suffix ∧
    I.CryptoInst.cert_verify crypto cert = ok true ∧
    I.cert_state crypto cert = ok stO ∧
    I.cert_tip_sig crypto cert = ok ts ∧
    (match mode with
     | .Plain => outOpt = none ∧ gOpt = none ∧ AttestsCore I crypto n q G sG bs stO ts
     | .KeyMono => ∃ out, outOpt = some out ∧ gOpt = none ∧
         I.cert_floors_state crypto cert = ok out ∧ AttestsK I crypto n q G sG bs stO out ts
     | .Sched era => outOpt = none ∧ gOpt = none ∧ AttestsSched I crypto n q era G sG bs stO ts
     | .Lock => ∃ gO, outOpt = none ∧ gOpt = some gO ∧
         I.cert_gen crypto cert = ok gO ∧ AttestsLock I crypto n q G sG bs stO gO ts) ∧
    SuffixNonClockOk I crypto n mode G bs stO ts outOpt gOpt suffix

/-- A certified chain `cc` is well formed when `WellFormedWith` holds for some
    attested history `bs`. -/
def WellFormed {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (cc : CertifiedChain) : Prop :=
  ∃ bs, WellFormedWith I crypto n q mode G sG bs cc

/-- `cc` stands for full chain `c` when `cc = .CC cert suffix` is well formed with
    some `bs` and `c = fullChain G bs tl` (where `strip_sigs suffix = ok tl`). -/
def StandsFor {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (cc : CertifiedChain)
    (c : MoltPetit.Model.Chain) : Prop :=
  ∃ cert suffix bs tl,
    cc = .CC cert suffix ∧
    strip_sigs suffix = ok tl ∧
    WellFormedWith I crypto n q mode G sG bs (.CC cert suffix) ∧
    c = fullChain G bs tl

private lemma foldCoreOut_history_tip_aux {C} {I : CryptoD C} {crypto : C} {n q : U64}
    {G : Block} :
    ∀ (bs : List (Block × Hash)) (T : Block) (sT : Hash) (st : CertStateG U64)
      (stO : CertStateG U64) (ts : Hash),
    FormedFrom I crypto n G T →
    SigOn I.CryptoInst crypto n T sT →
    st.tip_id = toHashG T.id →
    st.tip_slot = T.slot →
    st.tip_height = T.height →
    SigHist I crypto n sT bs ts →
    FoldCoreLoose n q st (bs.map Prod.fst) stO →
    ∃ T' : Block,
      (T :: bs.map Prod.fst).getLast? = some T' ∧
      FormedFrom I crypto n G T' ∧
      SigOn I.CryptoInst crypto n T' ts ∧
      stO.tip_id = toHashG T'.id ∧
      stO.tip_slot = T'.slot ∧
      stO.tip_height = T'.height
  | [], T, sT, st, stO, ts, hT, hSigT, hst_id, hst_slot, hst_height, hSig, hFold => by
    dsimp [SigHist] at hSig; subst hSig
    dsimp [FoldCoreLoose] at hFold; subst hFold
    exact ⟨T, rfl, hT, hSigT, hst_id, hst_slot, hst_height⟩
  | (b, s) :: rest, T, sT, st, stO, ts, hT, hSigT, hst_id, hst_slot, hst_height,
      hSig, hFold => by
    dsimp [List.map, FoldCoreLoose] at hFold
    obtain ⟨hstep, t', hfold_rest⟩ := hFold
    dsimp [SigHist] at hSig
    obtain ⟨hSig_b, hid_b, hSig_rest⟩ := hSig
    have hprev := cert_step_core_be_prev hst_id hstep
    have hb_formed : FormedFrom I crypto n G b := FormedFrom.step hT hSigT hprev hid_b
    obtain ⟨T', hlast, hT', hSigT', h1, h2, h3⟩ :=
      foldCoreOut_history_tip_aux rest b s (stepState b t') stO ts
        hb_formed hSig_b rfl rfl rfl hSig_rest hfold_rest
    refine ⟨T', ?_, hT', hSigT', h1, h2, h3⟩
    simpa [List.getLast?] using hlast

private lemma foldCoreOut_history_tip {C} {I : CryptoD C} {crypto : C} {n q : U64}
    {G : Block} {sG : Hash} {bs : List (Block × Hash)} {stO : CertStateG U64} {ts : Hash}
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSig : SigHist I crypto n sG bs ts)
    (hFold : FoldCoreLoose n q (genesisState n.val G) (bs.map Prod.fst) stO) :
    ∃ T : Block,
      (G :: bs.map Prod.fst).getLast? = some T ∧
      FormedFrom I crypto n G T ∧
      SigOn I.CryptoInst crypto n T ts ∧
      stO.tip_id = toHashG T.id ∧
      stO.tip_slot = T.slot ∧
      stO.tip_height = T.height :=
  foldCoreOut_history_tip_aux bs G sG (genesisState n.val G) stO ts
    FormedFrom.genesis hSigG rfl rfl rfl hSig hFold

private lemma tipHashOfState_eq_of_toHashG {st : CertStateG U64} {h : Hash}
    (hst : st.tip_id = toHashG h) : tipHashOfState st = h := by
  unfold tipHashOfState
  rw [hst]
  cases h; rfl

private lemma wellFormedWith_unpack {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {G : Block} {sG : Hash} {bs : List (Block × Hash)}
    {cert : Hash} {suffix : SignedChain}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert suffix)) :
    ∃ (stO : CertStateG U64) (ts : Hash) (outOpt : Option (FloorsG U64))
      (gOpt : Option U64) (tl : Chain) (T : Block),
      I.CryptoInst.cert_verify crypto cert = ok true ∧
      I.cert_state crypto cert = ok stO ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      strip_sigs suffix = ok tl ∧
      SuffixNonClockOk I crypto n mode G bs stO ts outOpt gOpt suffix ∧
      MoltPetit.Model.GroundedHistory n.val (DSigned I crypto n G) (toModelBlock G)
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
        ((G :: bs.map Prod.fst).map toModelBlock) ∧
      stateView n.val stO = MoltPetit.Model.claimView
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) ∧
      (G :: bs.map Prod.fst).getLast? = some T ∧
      FormedFrom I crypto n G T ∧
      SigOn I.CryptoInst crypto n T ts ∧
      stO.tip_id = toHashG T.id ∧
      stO.tip_slot = T.slot ∧
      stO.tip_height = T.height ∧
      (∀ out, mode = .KeyMono → outOpt = some out →
        MoltPetit.Model.GroundedHistoryK n.val (DSigned I crypto n G) (toModelBlock G)
          (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
          (floorsFun out) ((G :: bs.map Prod.fst).map toModelBlock)) ∧
      (∀ era, mode = .Sched era →
        ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock, B.slot / era.val ≤ B.keyIndex) ∧
      (∀ gO, mode = .Lock → gOpt = some gO →
        MoltPetit.Model.GroundedHistoryLock n.val (DSigned I crypto n G) (toModelBlock G)
          (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
          gO.val ((G :: bs.map Prod.fst).map toModelBlock)) := by
  obtain ⟨cert', suffix', stO, ts, outOpt, gOpt, hcc, hver, hst, hts, hMode, hSuf⟩ := hWF
  injection hcc with hcert hsfx
  subst cert' suffix'
  have ⟨tl, hstrip, _⟩ := hSuf
  cases mode with
  | Plain =>
    obtain ⟨rfl, rfl, hA⟩ := hMode
    obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hA
    obtain ⟨T, hlast, hT, hSigT, h1, h2, h3⟩ :=
      foldCoreOut_history_tip hSigG hA.1 (foldCoreOut_to_loose hA.2)
    refine ⟨stO, ts, none, none, tl, T, hver, hst, hts, hstrip, hSuf, hhist, hview,
      hlast, hT, hSigT, h1, h2, h3, ?_, ?_, ?_⟩
    · intro _ hm _; cases hm
    · intro _ hm; cases hm
    · intro _ hm _; cases hm
  | KeyMono =>
    obtain ⟨out, rfl, rfl, _, hA⟩ := hMode
    obtain ⟨_, hhist, hhistK, hview⟩ := attestsK_history hn hq hG hSigG hA
    obtain ⟨T, hlast, hT, hSigT, h1, h2, h3⟩ :=
      foldCoreOut_history_tip hSigG hA.1 (foldKOut_to_core hA.2)
    refine ⟨stO, ts, some out, none, tl, T, hver, hst, hts, hstrip, hSuf, hhist, hview,
      hlast, hT, hSigT, h1, h2, h3, ?_, ?_, ?_⟩
    · intro out' _ hout
      injection hout with hout; subst hout
      exact hhistK
    · intro _ hm; cases hm
    · intro _ hm _; cases hm
  | Sched era =>
    obtain ⟨rfl, rfl, hA⟩ := hMode
    have hera := hEra era rfl
    obtain ⟨_, hhistS, hview, hpinned⟩ := attestsSched_history hn hq hera hG hSigG hA
    have hhist : MoltPetit.Model.GroundedHistory n.val (DSigned I crypto n G) (toModelBlock G)
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
        ((G :: bs.map Prod.fst).map toModelBlock) :=
      ⟨hhistS.valid, hhistS.head, hhistS.tip, hhistS.tail_eq, hhistS.len_eq,
        fun B hB => (hhistS.signed B hB).elim (Or.inl ·) (fun h => Or.inr h.1)⟩
    obtain ⟨T, hlast, hT, hSigT, h1, h2, h3⟩ :=
      foldCoreOut_history_tip hSigG hA.1 (foldSchedOut_to_core hA.2)
    refine ⟨stO, ts, none, none, tl, T, hver, hst, hts, hstrip, hSuf, hhist, hview,
      hlast, hT, hSigT, h1, h2, h3, ?_, ?_, ?_⟩
    · intro _ hm _; cases hm
    · intro era' hera'
      injection hera' with hera'; subst era'
      exact hpinned
    · intro _ hm _; cases hm
  | Lock =>
    obtain ⟨gO, rfl, rfl, _, hA⟩ := hMode
    obtain ⟨_, hhistLock, hhist, hview⟩ := attestsLock_history hn hq hG hSigG hA
    obtain ⟨T, hlast, hT, hSigT, h1, h2, h3⟩ :=
      foldCoreOut_history_tip hSigG hA.1 (foldLockOut_to_core hA.2)
    refine ⟨stO, ts, none, some gO, tl, T, hver, hst, hts, hstrip, hSuf, hhist, hview,
      hlast, hT, hSigT, h1, h2, h3, ?_, ?_, ?_⟩
    · intro _ hm _; cases hm
    · intro _ hm; cases hm
    · intro gO' _ hgO
      injection hgO with hgO; subst hgO
      exact hhistLock

private lemma schedPinned_append {f : Nat → Nat} {c₁ c₂ : MoltPetit.Model.Chain} :
    MoltPetit.Model.schedPinned f (c₁ ++ c₂) =
      (MoltPetit.Model.schedPinned f c₁ && MoltPetit.Model.schedPinned f c₂) := by
  simp [MoltPetit.Model.schedPinned, List.all_append]

/-- Every well-formed certified chain stands for at least one model chain. -/
theorem standsFor_exists_of_wellFormed
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {G : Block} {sG : Hash} {cc : CertifiedChain}
    (hwf : WellFormed I crypto n q mode G sG cc) :
    ∃ c, StandsFor I crypto n q mode G sG cc c := by
  obtain ⟨bs, cert, suffix, stO, ts, outOpt, gOpt, rfl, hver, hst, hts, hMode, hSuf⟩ := hwf
  have ⟨tl, hstrip, _⟩ := hSuf
  exact ⟨fullChain G bs tl, cert, suffix, bs, tl, rfl, hstrip,
    ⟨cert, suffix, stO, ts, outOpt, gOpt, rfl, hver, hst, hts, hMode, hSuf⟩, rfl⟩

/-- A chain stood for by a well-formed pair is non-empty, valid, rooted at `G`, passes
    the mode's `chainCheck`, and consists solely of `DSigned` blocks (including `G`). -/
theorem standsFor_chain_props
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (rosterGen : Nat → Nat)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cc : CertifiedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG cc c) :
    c ≠ [] ∧
    MoltPetit.Model.ValidChain n.val c ∧
    MoltPetit.Model.validChain n.val c = true ∧
    c.head? = some (toModelBlock G) ∧
    MoltPetit.Model.blockAt? c 0 = some (toModelBlock G) ∧
    (toModelMode n.val rosterGen mode).chainCheck c = true ∧
    (∀ B ∈ c, DSigned I crypto n G B) := by
  obtain ⟨cert, suffix, bs, tl, rfl, hstrip, hWF, rfl⟩ := hSF
  obtain ⟨stO, ts, outOpt, gOpt, tl', T, _, _, _, hstrip', hSuf, hhist, hview,
      _, hT, hSigT, hstO_id, hstO_slot, hstO_height, hK, hS, hL⟩ :=
    wellFormedWith_unpack hn hq hEra hG hSigG hWF
  rw [hstrip] at hstrip'; injection hstrip' with htl; subst htl
  obtain ⟨tl0, hstrip0, hsig, hids, hnil_or, hModeSuf⟩ := hSuf
  rw [hstrip] at hstrip0; injection hstrip0 with htl0; subst htl0
  have hSigG_ds : DSigned I crypto n G (toModelBlock G) :=
    ⟨rustSigned_of_sigOn hSigG, ⟨G, rfl, FormedFrom.genesis⟩⟩
  have hPrefixNe : ((G :: bs.map Prod.fst).map toModelBlock) ≠ [] := by simp
  have hNe : fullChain G bs tl ≠ [] := by
    unfold fullChain
    intro h
    rw [List.append_eq_nil_iff] at h
    exact hPrefixNe h.1
  have hHeadAt0 : MoltPetit.Model.blockAt? (fullChain G bs tl) 0 = some (toModelBlock G) := by
    unfold fullChain MoltPetit.Model.blockAt?
    rw [List.getElem?_append_left (by simp)]
    exact hhist.head
  have hHead : (fullChain G bs tl).head? = some (toModelBlock G) := by
    unfold fullChain
    simp
  have hPrefSigned : ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock, DSigned I crypto n G B := by
    intro B hB
    rcases hhist.signed B hB with rfl | hds
    · exact hSigG_ds
    · exact hds
  rcases hnil_or with rfl | ⟨s1, tl_sub, sTip, rfl, hTipS, hH, hSl, hPr, hLinks, hDense⟩
  · -- Empty suffix case
    have hcEq : fullChain G bs .Nil = (G :: bs.map Prod.fst).map toModelBlock := by
      unfold fullChain; simp [toModelChain]
    have hVal : MoltPetit.Model.validChain n.val (fullChain G bs .Nil) = true := by
      rw [hcEq]; exact hhist.valid
    have hVS : MoltPetit.Model.ValidChain n.val (fullChain G bs .Nil) :=
      MoltPetit.Model.validChain_sound hVal
    have hDS : ∀ B ∈ fullChain G bs .Nil, DSigned I crypto n G B := by
      rw [hcEq]; exact hPrefSigned
    have hChk : (toModelMode n.val rosterGen mode).chainCheck (fullChain G bs .Nil) = true := by
      rw [hcEq]
      cases mode with
      | Plain => rfl
      | KeyMono =>
        obtain ⟨out, hout, _⟩ := hModeSuf
        have hk := (hK out rfl hout).valid
        rw [MoltPetit.Model.validChainK, Bool.and_eq_true] at hk
        exact hk.2
      | Sched era =>
        simp only [toModelMode, MoltPetit.Model.ModeSpec.mode2, MoltPetit.Model.schedPinned,
          List.all_eq_true, decide_eq_true_eq]
        exact hS era rfl
      | Lock =>
        obtain ⟨gO, hgO, _⟩ := hModeSuf
        have hLock := (hL gO rfl hgO).lock
        simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3, Bool.and_eq_true]
        exact ⟨MoltPetit.Model.keyMonoOk_of_lockstepOk hLock, hLock⟩
    exact ⟨hNe, hVS, hVal, hHead, hHeadAt0, hChk, hDS⟩
  · -- Non-empty suffix case
    have hTipId_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipId = hashToNat T.id := by
      have h1 : (modelClaimOf n.val (toModelBlock G)
          ((bs.map Prod.fst).map toModelBlock)).tipId = hashGToNat stO.tip_id :=
        congrArg (fun v => v.1) hview.symm
      rw [h1, hstO_id, hashGToNat_toHashG]
    have hTipSlot_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipSlot = stO.tip_slot.val :=
      congrArg (fun v => v.2.1) hview.symm
    have hTipHeight_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipHeight = stO.tip_height.val :=
      congrArg (fun v => v.2.2.1) hview.symm
    have hLink : (toModelBlock s1).height =
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipHeight + 1 ∧
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot <
          (toModelBlock s1).slot ∧
        (toModelBlock s1).prev = some (modelClaimOf n.val (toModelBlock G)
          ((bs.map Prod.fst).map toModelBlock)).tipId := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hTipHeight_eq]; exact hH
      · rw [hTipSlot_eq]; exact hSl
      · rw [hTipId_eq]; rw [hstO_id, hashGToNat_toHashG] at hPr; exact hPr
    have hVal : MoltPetit.Model.validChain n.val (fullChain G bs (.Cons s1 tl_sub)) = true := by
      unfold fullChain; rw [toModelChain_cons]
      exact MoltPetit.Model.grounded_suffix_history_of hhist hTipS hLink hLinks hDense
    have hVS : MoltPetit.Model.ValidChain n.val (fullChain G bs (.Cons s1 tl_sub)) :=
      MoltPetit.Model.validChain_sound hVal
    have hprev_T : (toModelBlock s1).prev = some (hashToNat T.id) := by
      rw [hstO_id, hashGToNat_toHashG] at hPr; exact hPr
    have hlinks_chain : ChainLinks T.id (.Cons s1 tl_sub) :=
      chainLinks_of_toModel_linksOk tl_sub hprev_T hLinks
    have hSufSigned := dsigned_of_sigs_ok_ids_ok hT hSigT hsig hstrip hids hlinks_chain
    have hDS : ∀ B ∈ fullChain G bs (.Cons s1 tl_sub), DSigned I crypto n G B := by
      intro B hB
      unfold fullChain at hB
      rcases List.mem_append.mp hB with hB1 | hB2
      · exact hPrefSigned B hB1
      · exact hSufSigned B hB2
    have hChk : (toModelMode n.val rosterGen mode).chainCheck
        (fullChain G bs (.Cons s1 tl_sub)) = true := by
      cases mode with
      | Plain => rfl
      | KeyMono =>
        obtain ⟨out, hout, hKM⟩ := hModeSuf
        have hhistK := hK out rfl hout
        have hcM : MoltPetit.Model.keyMonoOk n.val
            ((G :: bs.map Prod.fst).map toModelBlock) = true := by
          have := hhistK.valid
          rw [MoltPetit.Model.validChainK, Bool.and_eq_true] at this
          exact this.2
        have hKM_floor : MoltPetit.Model.keyMonoFrom n.val
            (MoltPetit.Model.keyFloor n.val ((G :: bs.map Prod.fst).map toModelBlock))
            (toModelChain (.Cons s1 tl_sub)) = true := by
          rw [MoltPetit.Model.keyMonoFrom_congr hhistK.floors]
          exact hKM
        exact MoltPetit.Model.keyMonoOk_append_of_from hcM hKM_floor
      | Sched era =>
        obtain ⟨_, hPin⟩ := hModeSuf
        simp only [toModelMode, MoltPetit.Model.ModeSpec.mode2, fullChain, schedPinned_append,
          Bool.and_eq_true]
        refine ⟨?_, hPin⟩
        simp only [MoltPetit.Model.schedPinned, List.all_eq_true, decide_eq_true_eq]
        exact hS era rfl
      | Lock =>
        obtain ⟨gO, hgO, hLS⟩ := hModeSuf
        have hhistL := hL gO rfl hgO
        have hLS' : MoltPetit.Model.lockstepFrom n.val
            (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot
            gO.val (toModelChain (.Cons s1 tl_sub)) = true := by
          rw [hTipSlot_eq]; exact hLS
        have hres := MoltPetit.Model.groundedHistoryLock_suffix_history hn hhistL hTipS hLink
          hLinks hDense hLS' (fun B hB => hSufSigned B (by rwa [toModelChain_cons]))
        have hLock : MoltPetit.Model.lockstepOk n.val
            (fullChain G bs (.Cons s1 tl_sub)) = true := by
          unfold fullChain; rw [toModelChain_cons]; exact hres.2.1
        simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3, Bool.and_eq_true]
        exact ⟨MoltPetit.Model.keyMonoOk_of_lockstepOk hLock, hLock⟩
    exact ⟨hNe, hVS, hVal, hHead, hHeadAt0, hChk, hDS⟩

private lemma suffix_tip_extract_aux {C : Type} {I : CryptoD C} {crypto : C} {n : U64} :
    ∀ (sc : SignedChain) (tl : Chain) (T : Block) (sT : Hash),
      strip_sigs sc = ok tl →
      sigs_ok I.CryptoInst n crypto sc = ok true →
      SigOn I.CryptoInst crypto n T sT →
      (tl = .Nil ∨ ∃ s1 tl', tl = .Cons s1 tl' ∧
        (toModelBlock s1).height = T.height.val + 1 ∧
        MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl') = true) →
      ∃ (tipSig : Hash) (tipS tipH : U64) (tipId : Hash) (tipR : Block),
        signed_tip_sig_from sT sc = ok tipSig ∧
        signed_tip_slot_from T.slot sc = ok tipS ∧
        signed_tip_height_from T.height sc = ok tipH ∧
        signed_tip_id_from T.id sc = ok tipId ∧
        (toModelBlock T :: toModelChain tl).getLast? = some (toModelBlock tipR) ∧
        SigOn I.CryptoInst crypto n tipR tipSig ∧
        tipS = tipR.slot ∧
        tipH = tipR.height ∧
        tipId = tipR.id ∧
        tipR.height.val = T.height.val + (toModelChain tl).length
  | .SNil, tl, T, sT, hstrip, _, hSigT, _ => by
    rw [strip_sigs] at hstrip
    injection hstrip with htl; subst htl
    refine ⟨sT, T.slot, T.height, T.id, T, ?_, ?_, ?_, ?_, rfl, hSigT, rfl, rfl, rfl, by
      simp [toModelChain]⟩
    all_goals first
      | rw [signed_tip_sig_from]
      | rw [signed_tip_slot_from]
      | rw [signed_tip_height_from]
      | rw [signed_tip_id_from]
  | .SCons b s sc', tl, T, sT, hstrip, hsig, hSigT, hLinks => by
    rw [strip_sigs] at hstrip
    obtain ⟨tl0, hstrip0, htl⟩ := bind_inv hstrip
    injection htl with htl; subst htl
    obtain ⟨hSig_b, hsig_rest⟩ := sigs_ok_cons hsig
    rcases hLinks with hnil | ⟨s1, tl', hcons, hH, hL⟩
    · cases hnil
    · injection hcons with hs1 htl'; subst s1 tl'
      have hlinks_next : tl0 = .Nil ∨ ∃ s2 tl'', tl0 = .Cons s2 tl'' ∧
          (toModelBlock s2).height = b.height.val + 1 ∧
          MoltPetit.Model.linksOk (toModelBlock s2 :: toModelChain tl'') = true := by
        cases htl0 : tl0 with
        | Nil => exact Or.inl rfl
        | Cons s2 tl'' =>
          right
          rw [htl0, toModelChain_cons, MoltPetit.Model.linksOk, Bool.and_eq_true] at hL
          have hchild := MoltPetit.Model.childOk_iff.mp hL.1
          exact ⟨s2, tl'', rfl, hchild.1, hL.2⟩
      obtain ⟨tipSig, tipS, tipH, tipId, tipR, hs1, hs2, hs3, hs4, hlast, hSigTip,
          hS, hH_eq, hId, hlen⟩ :=
        suffix_tip_extract_aux sc' tl0 b s hstrip0 hsig_rest hSig_b hlinks_next
      refine ⟨tipSig, tipS, tipH, tipId, tipR, ?_, ?_, ?_, ?_, ?_, hSigTip, hS, hH_eq, hId, ?_⟩
      · rw [signed_tip_sig_from]; exact hs1
      · rw [signed_tip_slot_from]; exact hs2
      · rw [signed_tip_height_from]; exact hs3
      · rw [signed_tip_id_from]; exact hs4
      · rw [toModelChain_cons]
        simpa [List.getLast?] using hlast
      · rw [toModelChain_cons, List.length_cons]
        have hHb : b.height.val = T.height.val + 1 := hH
        omega

/-- Tip slot, tip height, tip id, and tip signature read from the certificate state and signed
    suffix (`signed_tip_slot_from`, `signed_tip_height_from`, `signed_tip_id_from`,
    `signed_tip_sig_from`) match the tip of the chain `c` that `(.CC cert suffix)` stands for,
    including when `suffix = .SNil` or `c = [toModelBlock G]` at slot 0. -/
theorem standsFor_tip_eq
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c) :
    ∃ (stO : CertStateG U64) (ts tipSig : Hash) (tipS tipH : U64) (tipId : Hash)
      (tipR : Block) (tip : MoltPetit.Model.Block),
      I.cert_state crypto cert = ok stO ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      signed_tip_sig_from ts suffix = ok tipSig ∧
      signed_tip_slot_from stO.tip_slot suffix = ok tipS ∧
      signed_tip_height_from stO.tip_height suffix = ok tipH ∧
      signed_tip_id_from (tipHashOfState stO) suffix = ok tipId ∧
      toModelBlock tipR = tip ∧
      SigOn I.CryptoInst crypto n tipR tipSig ∧
      c.getLast? = some tip ∧
      tipS.val = MoltPetit.Model.tipSlotD c ∧
      tip.slot = tipS.val ∧
      tipH.val + 1 = c.length ∧
      tip.height = tipH.val ∧
      hashToNat tipId = tip.id := by
  obtain ⟨cert', suffix', bs, tl, hcc, hstrip, hWF, rfl⟩ := hSF
  injection hcc with hcert hsfx; subst cert' suffix'
  obtain ⟨stO, ts, outOpt, gOpt, tl', T, _, hst, hts, hstrip', hSuf, hhist, _,
      hlastT, _, hSigT, hstO_id, hstO_slot, hstO_height, _⟩ :=
    wellFormedWith_unpack hn hq hEra hG hSigG hWF
  rw [hstrip] at hstrip'; injection hstrip' with htl; subst htl
  obtain ⟨tl0, hstrip0, hsig, _, hnil_or, _⟩ := hSuf
  rw [hstrip] at hstrip0; injection hstrip0 with htl0; subst htl0
  have hlinks_arg : tl = .Nil ∨ ∃ s1 tl', tl = .Cons s1 tl' ∧
      (toModelBlock s1).height = T.height.val + 1 ∧
      MoltPetit.Model.linksOk (toModelBlock s1 :: toModelChain tl') = true := by
    rcases hnil_or with rfl | ⟨s1, tl', sTip, rfl, _, hH, _, _, hLinks, _⟩
    · exact Or.inl rfl
    · right
      refine ⟨s1, tl', rfl, ?_, hLinks⟩
      rw [← hstO_height]; exact hH
  obtain ⟨tipSig, tipS, tipH, tipId, tipR, h1, h2, h3, h4, hlast_suf, hSigTip,
      hS, hH, hId, hlen⟩ :=
    suffix_tip_extract_aux suffix tl T ts hstrip hsig hSigT hlinks_arg
  rw [← hstO_slot] at h2
  rw [← hstO_height] at h3
  rw [← tipHashOfState_eq_of_toHashG hstO_id] at h4
  have hPrefLast : ((G :: bs.map Prod.fst).map toModelBlock).getLast? = some (toModelBlock T) := by
    rw [List.getLast?_map, hlastT]; rfl
  have hFullLast : (fullChain G bs tl).getLast? = some (toModelBlock tipR) := by
    unfold fullChain
    cases htl_cases : toModelChain tl with
    | nil =>
      rw [htl_cases] at hlast_suf
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast_suf
      rw [List.append_nil, hPrefLast, hlast_suf]
    | cons x xs =>
      have hlast_eq : (toModelBlock T :: x :: xs).getLast? = (x :: xs).getLast? := by
        simp [List.getLast?]
      rw [htl_cases] at hlast_suf
      rw [hlast_eq] at hlast_suf
      rw [List.getLast?_append]
      simp [hlast_suf]
  have hPrefLen : ((G :: bs.map Prod.fst).map toModelBlock).length = T.height.val + 1 := by
    have hcl_h : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipHeight = T.height.val := by
      obtain ⟨t, ht, _, _, htH⟩ := hhist.tip
      rw [hPrefLast] at ht; injection ht with ht; subst ht
      exact htH.symm
    rw [hhist.len_eq, hcl_h]
  refine ⟨stO, ts, tipSig, tipS, tipH, tipId, tipR, toModelBlock tipR,
    hst, hts, h1, h2, h3, h4, rfl, hSigTip, hFullLast, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MoltPetit.Model.tipSlotD, hFullLast, hS, toModelBlock]
  · rw [hS]; rfl
  · unfold fullChain
    rw [List.length_append, hPrefLen, hH, hlen]
    omega
  · rw [hH]; rfl
  · rw [hId]; rfl

private lemma validChain_ext_of_chainsIdInjective {n : Nat}
    {c₁ c₂ : MoltPetit.Model.Chain} {tip₁ tip₂ : MoltPetit.Model.Block}
    (hV1 : MoltPetit.Model.ValidChain n c₁)
    (hV2 : MoltPetit.Model.ValidChain n c₂)
    (hInj : MoltPetit.Model.ChainsIdInjective c₁ c₂)
    (hTip1 : c₁.getLast? = some tip₁)
    (hTip2 : c₂.getLast? = some tip₂)
    (hId : tip₁.id = tip₂.id) :
    c₁ = c₂ := by
  have hTipEq : tip₁ = tip₂ :=
    hInj (Or.inl (List.mem_of_getLast? hTip1)) (Or.inr (List.mem_of_getLast? hTip2)) hId
  have hNe1 : c₁ ≠ [] := by intro h; rw [h] at hTip1; cases hTip1
  have hNe2 : c₂ ≠ [] := by intro h; rw [h] at hTip2; cases hTip2
  have hAt1 := MoltPetit.Model.blockAt_getLast hTip1
  have hAt2 := MoltPetit.Model.blockAt_getLast hTip2
  have hLen : c₁.length = c₂.length := by
    have h1 := hV1.1 hAt1
    have h2 := hV2.1 hAt2
    rw [hTipEq] at h1
    have hp1 : 1 ≤ c₁.length := Nat.pos_of_ne_zero (fun h => hNe1 (List.length_eq_zero_iff.mp h))
    have hp2 : 1 ≤ c₂.length := Nat.pos_of_ne_zero (fun h => hNe2 (List.length_eq_zero_iff.mp h))
    omega
  have hDown : ∀ (d k : Nat), k + d = c₁.length - 1 →
      MoltPetit.Model.blockAt? c₁ k = MoltPetit.Model.blockAt? c₂ k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk1 : k = c₁.length - 1 := by omega
      have hk2 : k = c₂.length - 1 := by omega
      rw [hk1, hAt1, ← hk1, hk2, hAt2, hTipEq]
    | succ d ih =>
      intro k hk
      have hSucc := ih (k + 1) (by omega)
      have hlt1 : k + 1 < c₁.length := by omega
      have hlt2 : k + 1 < c₂.length := by omega
      obtain ⟨B1, hB1⟩ : ∃ B, MoltPetit.Model.blockAt? c₁ (k + 1) = some B :=
        ⟨c₁[k + 1], by simp [MoltPetit.Model.blockAt?, List.getElem?_eq_getElem hlt1]⟩
      have hB2 : MoltPetit.Model.blockAt? c₂ (k + 1) = some B1 := by
        rw [← hSucc, hB1]
      obtain ⟨P1, hP1, hPrev1⟩ := hV1.2.2.1 hB1
      obtain ⟨P2, hP2, hPrev2⟩ := hV2.2.2.1 hB2
      have hPid : P1.id = P2.id := by
        rw [hPrev1] at hPrev2
        injection hPrev2
      have hP1mem : P1 ∈ c₁ := List.mem_of_getElem? (by simpa [MoltPetit.Model.blockAt?] using hP1)
      have hP2mem : P2 ∈ c₂ := List.mem_of_getElem? (by simpa [MoltPetit.Model.blockAt?] using hP2)
      have hPeq : P1 = P2 := hInj (Or.inl hP1mem) (Or.inr hP2mem) hPid
      rw [hP1, hP2, hPeq]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < c₁.length
  · exact hDown (c₁.length - 1 - k) k (by omega)
  · have h1 : c₁[k]? = none := List.getElem?_eq_none (by omega)
    have h2 : c₂[k]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]

/-- **Uniqueness by tip id**: two well-formed certified chains (possibly with different
    certificates) standing for `c₁` and `c₂` whose tips have the same id stand for the same
    full chain `c₁ = c₂`. -/
theorem standsFor_unique_of_tip_id_eq
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cc₁ cc₂ : CertifiedChain} {c₁ c₂ : MoltPetit.Model.Chain}
    (hInj : MoltPetit.Model.ChainsIdInjective c₁ c₂)
    {tip₁ tip₂ : MoltPetit.Model.Block}
    (hSF₁ : StandsFor I crypto n q mode G sG cc₁ c₁)
    (hSF₂ : StandsFor I crypto n q mode G sG cc₂ c₂)
    (hTip₁ : c₁.getLast? = some tip₁)
    (hTip₂ : c₂.getLast? = some tip₂)
    (hId : tip₁.id = tip₂.id) :
    c₁ = c₂ := by
  have h1 := (standsFor_chain_props hn hq (fun _ => 0) hEra hG hSigG hSF₁).2.1
  have h2 := (standsFor_chain_props hn hq (fun _ => 0) hEra hG hSigG hSF₂).2.1
  exact validChain_ext_of_chainsIdInjective h1 h2 hInj hTip₁ hTip₂ hId

/-- A single well-formed certified chain stands for at most one full chain. -/
theorem standsFor_unique
    {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cc : CertifiedChain} {c₁ c₂ : MoltPetit.Model.Chain}
    (hInj : MoltPetit.Model.ChainsIdInjective c₁ c₂)
    (hSF₁ : StandsFor I crypto n q mode G sG cc c₁)
    (hSF₂ : StandsFor I crypto n q mode G sG cc c₂) :
    c₁ = c₂ := by
  have ⟨cert, suffix, _, _, hcc, _⟩ := hSF₁
  subst cc
  obtain ⟨stO₁, _, _, _, _, tipId₁, _, tip₁, hst₁, _, _, _, _, hid₁, _, _, hTip₁, _, _, _, _,
      hId₁⟩ := standsFor_tip_eq hn hq hEra hG hSigG hSF₁
  obtain ⟨stO₂, _, _, _, _, tipId₂, _, tip₂, hst₂, _, _, _, _, hid₂, _, _, hTip₂, _, _, _, _,
      hId₂⟩ := standsFor_tip_eq hn hq hEra hG hSigG hSF₂
  rw [hst₁] at hst₂; injection hst₂ with hstEq; subst hstEq
  rw [hid₁] at hid₂; injection hid₂ with hidEq; subst hidEq
  exact standsFor_unique_of_tip_id_eq hn hq hEra hG hSigG hInj hSF₁ hSF₂ hTip₁ hTip₂
    (by rw [← hId₁, ← hId₂])

/-! ## Wire selection simulation for `select_deployed_wire` and its fold -/

/-- Totality of `block_id`, `key_for`, and `verify` on every block/signature encountered
    while building and checking a received `WireSignedChain` from `(pid, psig)`. -/
def WireSuffixCryptoTotal {C : Type} (I : CryptoD C) (crypto : C) (n : U64) :
    Hash → Hash → WireSignedChain → Prop
  | _, _, .WNil => True
  | pid, psig, .WCons wb sig tl =>
      ∃ id, I.block_id crypto wb.slot wb.height (some pid) (some psig)
        wb.contents_hash wb.key_index = ok id ∧
      (∀ i, producer_for_slot n wb.slot = ok i →
        ∃ k, I.CryptoInst.key_for crypto i wb.key_index = ok k ∧
        ∃ v, I.CryptoInst.verify crypto k
          { slot := wb.slot, height := wb.height, prev := some pid, id := id,
            contents_hash := wb.contents_hash, key_index := wb.key_index } sig = ok v) ∧
      WireSuffixCryptoTotal I crypto n id sig tl

/-- Totality of the `CryptoD` calls made by `select_deployed_wire` on a received
    wire candidate `cand` in `mode`. -/
def CryptoTotalOn {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (mode : SelectMode)
    (cand : WireCertifiedChain) : Prop :=
  ∀ cert wsfx, cand = .WCC cert wsfx →
    ∃ st ts b,
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      I.CryptoInst.cert_verify crypto cert = ok b ∧
      (mode = .Lock → ∃ g, I.cert_gen crypto cert = ok g) ∧
      WireSuffixCryptoTotal I crypto n (tipHashOfState st) ts wsfx

/-- Extract the list of `WireBlock`s from a `WireSignedChain`. -/
def wireBlocks : WireSignedChain → List WireBlock
  | .WNil => []
  | .WCons wb _ tl => wb :: wireBlocks tl

/-- All non-clock checks performed by `select_deployed_wire`: non-`WInvalid`, non-empty
    suffix, `build_deployed_suffix` succeeds, and the built pair is `WellFormed`. -/
def WireNonClockOk {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (cand : WireCertifiedChain) : Prop :=
  ∃ cert wsfx sc,
    cand = .WCC cert wsfx ∧
    wsfx ≠ .WNil ∧
    build_deployed_suffix I crypto cert wsfx = ok sc ∧
    WellFormed I crypto n q mode G sG (.CC cert sc)

/-- Mode-3 suffix roster check (`WireMode3SuffixOk`): in `.Lock` mode every block in the
    wire suffix declares `rosterGen (slot / n)`; trivial in the other three modes. -/
def WireMode3SuffixOk (n : U64) (mode : SelectMode) (rosterGen : Nat → Nat)
    (cand : WireCertifiedChain) : Prop :=
  match mode, cand with
  | .Lock, .WCC _ wsfx =>
      ∀ wb ∈ wireBlocks wsfx, wb.key_index.val = rosterGen (wb.slot.val / n.val)
  | _, _ => True

/-- Membership in the filtered receive list ("passes every check without a clock"):
    `WireNonClockOk` plus, in mode 3, `WireMode3SuffixOk`. -/
def InRecvList {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (rosterGen : Nat → Nat) (G : Block) (sG : Hash)
    (cand : WireCertifiedChain) : Prop :=
  WireNonClockOk I crypto n q mode G sG cand ∧
  WireMode3SuffixOk n mode rosterGen cand

/-- The mode-3 prefix duty for an attested history `bs`: every block of the certified prefix
    `G :: bs` uses `rosterGen (slot / n)`. -/
def Mode3PrefixRosterOk (n : U64) (G : Block) (bs : List (Block × Hash))
    (rosterGen : Nat → Nat) : Prop :=
  ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock, B.keyIndex = rosterGen (B.slot / n.val)

private lemma build_signed_chain_from_wireBlocks {C : Type} (I : CryptoD C) (crypto : C) :
    ∀ (wsfx : WireSignedChain) (pid psig : Hash) (sc : SignedChain) (tl : Chain),
      build_signed_chain_from I crypto pid psig wsfx = ok sc →
      strip_sigs sc = ok tl →
      (∀ B ∈ toModelChain tl, ∃ wb ∈ wireBlocks wsfx,
        B.slot = wb.slot.val ∧ B.keyIndex = wb.key_index.val) ∧
      (wsfx ≠ .WNil → tl ≠ .Nil)
  | .WNil, _, _, sc, tl, hBuild, hStrip => by
    rw [build_signed_chain_from] at hBuild
    injection hBuild with hsc; subst hsc
    rw [strip_sigs] at hStrip
    injection hStrip with htl; subst htl
    exact ⟨fun B hB => by simp [toModelChain] at hB, fun h => absurd rfl h⟩
  | .WCons wb sig rest, pid, psig, sc, tl, hBuild, hStrip => by
    rw [build_signed_chain_from] at hBuild
    obtain ⟨id, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨sc', hBuild', hsc⟩ := bind_inv hBuild
    injection hsc with hsc; subst hsc
    rw [strip_sigs] at hStrip
    obtain ⟨tl', hStrip', htl⟩ := bind_inv hStrip
    injection htl with htl; subst htl
    obtain ⟨hmem, _⟩ := build_signed_chain_from_wireBlocks I crypto rest id sig sc' tl' hBuild' hStrip'
    refine ⟨?_, fun _ h => by cases h⟩
    intro B hB
    rw [toModelChain_cons, List.mem_cons] at hB
    rcases hB with rfl | hB'
    · exact ⟨wb, by simp [wireBlocks], rfl, rfl⟩
    · obtain ⟨wb', hwb', hs, hk⟩ := hmem B hB'
      exact ⟨wb', by simp [wireBlocks, hwb'], hs, hk⟩

private lemma wellFormedWith_of_validate_deployed_mode
    {C : Type} {I : CryptoD C} {crypto : C} {n q now delta lead : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {sc : SignedChain} {bs : List (Block × Hash)}
    (hAtt : AttestsMode I crypto n q mode G sG cert bs)
    (hVal : validate_deployed_mode I n now delta lead mode crypto cert sc = ok true) :
    WellFormedWith I crypto n q mode G sG bs (.CC cert sc) := by
  have hBase := validate_deployed_mode_to_base hVal
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts, hst, hcl, hstrip, hcons, htip,
      hver, hsig, hts, hids, hsuf, _, _⟩ := validate_deployed_sound hBase
  obtain ⟨stO, ts0, hstO, hts0, hAttBody⟩ := hAtt
  rw [hstO] at hst; injection hst with hst; subst hst
  rw [hts0] at hts; injection hts with hts; subst hts
  have htip_rw : tip_slot_from cl.tip_slot (Chain.Cons s1 tl_sub) =
      tip_slot_from s1.slot tl_sub := by rw [tip_slot_from]
  rw [hcons, htip_rw] at htip
  obtain ⟨sTip, hTipS, _⟩ := tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  have hcv_cl : MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO :=
    claim_of_state_sound hcl
  have hSufCore : ∀ (hview : stateView n.val stO = MoltPetit.Model.claimView
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))),
      ∃ tl, strip_sigs sc = ok tl ∧
        sigs_ok I.CryptoInst n crypto sc = ok true ∧
        ids_ok I crypto (some ts0) sc = ok true ∧
        (tl = .Nil ∨ ∃ s1' tl' sTip',
          tl = .Cons s1' tl' ∧
          (toModelBlock s1' :: toModelChain tl').getLast? = some sTip' ∧
          (toModelBlock s1').height = stO.tip_height.val + 1 ∧
          stO.tip_slot.val < (toModelBlock s1').slot ∧
          (toModelBlock s1').prev = some (hashGToNat stO.tip_id) ∧
          MoltPetit.Model.linksOk (toModelBlock s1' :: toModelChain tl') = true ∧
          let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
          ∀ u : Nat, (cl₀.tipSlot : Int) + 2 - n.val ≤ (u : Int) →
            u + n.val ≤ sTip'.slot + 1 →
            MoltPetit.Model.quorum n.val ≤
              MoltPetit.Model.windowCount (cl₀.tail ++ toModelBlock s1' :: toModelChain tl') u n.val) := by
    intro hview
    have hcv : MoltPetit.Model.claimView (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)) = MoltPetit.Model.claimView (toModelClaim cl) := by
      rw [← hview, hcv_cl]
    rw [hcons] at hsuf
    obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
    have hTipId_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipId = hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hview.symm
    have hTipSlot_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipSlot = stO.tip_slot.val :=
      congrArg (fun v => v.2.1) hview.symm
    have hTipHeight_eq : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipHeight = stO.tip_height.val :=
      congrArg (fun v => v.2.2.1) hview.symm
    refine ⟨stripped, hstrip, hsig, hids, Or.inr ⟨s1, tl_sub, sTip, hcons, hTipS, ?_, ?_, ?_,
      hLinks, hDense⟩⟩
    · rw [← hTipHeight_eq]; exact hLink.1
    · rw [← hTipSlot_eq]; exact hLink.2.1
    · rw [← hTipId_eq]; exact hLink.2.2
  cases mode with
  | Plain =>
    obtain ⟨_, _, hview⟩ := attestsCore_history hn hq hG hSigG hAttBody
    obtain ⟨tl, h1, h2, h3, h4⟩ := hSufCore hview
    exact ⟨cert, sc, stO, ts0, none, none, rfl, hver, hstO, hts0, ⟨rfl, rfl, hAttBody⟩,
      tl, h1, h2, h3, h4, trivial⟩
  | KeyMono =>
    obtain ⟨out, hout, hAttK⟩ := hAttBody
    obtain ⟨_, _, _, hview⟩ := attestsK_history hn hq hG hSigG hAttK
    obtain ⟨tl, h1, h2, h3, h4⟩ := hSufCore hview
    rw [validate_deployed_mode] at hVal
    obtain ⟨_, fg, fl, stripped', hfg, hfl_state, hstrip', hshape, hkeymono⟩ :=
      validate_deployed_k_sound hVal
    rw [hout] at hfg; injection hfg with hfg; subst hfg
    rw [h1] at hstrip'; injection hstrip' with hstrip'; subst hstrip'
    rw [floors_shape_ok] at hshape
    have hshapeTS : MoltPetit.floorsShapeFrom 0 (n.val : Int) (toTSFloors fl) = true := by
      simpa using floors_shape_from_corr fl 0#u64 n hshape
    have hhas : ∀ j : Nat, j < n.val → MoltPetit.Model.FloorHas (toTSFloors fl) j :=
      fun j hj => MoltPetit.Model.floorHas_of_shapeFrom (toTSFloors fl) 0 hshapeTS j
        (Int.natCast_nonneg j) (by exact_mod_cast hj)
    have hden : ∀ j : Nat, j < n.val →
        MoltPetit.floorLookup (toTSFloors fl) (j : Int) = ((floorsFun out j : Nat) : Int) := by
      intro j hj
      have hlook := floorLookup_floors_of_state out 0#u64 fl hfl_state j
      have h0 : (0#u64 : U64).val = 0 := rfl
      rw [h0, Nat.zero_add] at hlook
      exact hlook
    have hts := key_mono_from_corr (by omega) tl fl hkeymono
    have hKM : MoltPetit.Model.keyMonoFrom n.val (floorsFun out) (toModelChain tl) = true :=
      (MoltPetit.Model.ts_keyMonoFromTs hn (toModelChain tl) (toTSFloors fl)
        (floorsFun out) hhas hden).mp hts
    exact ⟨cert, sc, stO, ts0, some out, none, rfl, hver, hstO, hts0,
      ⟨out, rfl, rfl, hout, hAttK⟩, tl, h1, h2, h3, h4, out, rfl, hKM⟩
  | Sched era =>
    have hera := hEra era rfl
    obtain ⟨_, _, hview, _⟩ := attestsSched_history hn hq hera hG hSigG hAttBody
    obtain ⟨tl, h1, h2, h3, h4⟩ := hSufCore hview
    rw [validate_deployed_mode] at hVal
    obtain ⟨_, stripped', hstrip', hpin⟩ := validate_deployed_sched_sound hVal
    rw [h1] at hstrip'; injection hstrip' with hstrip'; subst hstrip'
    exact ⟨cert, sc, stO, ts0, none, none, rfl, hver, hstO, hts0,
      ⟨rfl, rfl, hAttBody⟩, tl, h1, h2, h3, h4, Or.inr hera, sched_pin_ok_sound tl hpin⟩
  | Lock =>
    obtain ⟨gO, hgO, hAttL⟩ := hAttBody
    obtain ⟨_, _, _, hview⟩ := attestsLock_history hn hq hG hSigG hAttL
    obtain ⟨tl, h1, h2, h3, h4⟩ := hSufCore hview
    rw [validate_deployed_mode] at hVal
    obtain ⟨_, st', g', stripped', hst', hg', hstrip', hlock⟩ :=
      validate_deployed_lock_sound hVal
    rw [hstO] at hst'; injection hst' with hst'; subst hst'
    rw [hgO] at hg'; injection hg' with hg'; subst hg'
    rw [h1] at hstrip'; injection hstrip' with hstrip'; subst hstrip'
    exact ⟨cert, sc, stO, ts0, none, some gO, rfl, hver, hstO, hts0,
      ⟨gO, rfl, rfl, hgO, hAttL⟩, tl, h1, h2, h3, h4, gO, rfl, lockstep_from_sound tl hlock⟩

private lemma select_deployed_chain_better {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {crypto : C} {cur cand : CertifiedChain}
    (hSel : select_deployed I n delta now mode crypto cur cand = ok cand)
    (hNe : cand ≠ cur) :
    ∃ cert sfx st candH candS,
      cand = .CC cert sfx ∧
      I.cert_state crypto cert = ok st ∧
      signed_tip_height_from st.tip_height sfx = ok candH ∧
      signed_tip_slot_from st.tip_slot sfx = ok candS ∧
      (cur = .Invalid ∨ ∃ cur_cert cur_sfx cur_st curH curS,
        cur = .CC cur_cert cur_sfx ∧
        I.cert_state crypto cur_cert = ok cur_st ∧
        signed_tip_height_from cur_st.tip_height cur_sfx = ok curH ∧
        signed_tip_slot_from cur_st.tip_slot cur_sfx = ok curS ∧
        (candH.val > curH.val ∨ (candH.val = curH.val ∧ candS.val > curS.val))) := by
  rw [select_deployed] at hSel
  obtain ⟨b, hb, h⟩ := bind_inv hSel
  cases b with
  | false =>
    simp at h
    exact absurd h.symm hNe
  | true =>
    unfold should_select_deployed at hb
    cases cand with
    | Invalid => simp at hb
    | CC cert sfx =>
      obtain ⟨v, hv, hb⟩ := bind_inv hb
      cases v with
      | false => simp at hb
      | true =>
        obtain ⟨st, hst, hb⟩ := bind_inv hb
        obtain ⟨candS, hcandS, hb⟩ := bind_inv hb
        obtain ⟨candH, hcandH, hb⟩ := bind_inv hb
        obtain ⟨b1, hb1, hb⟩ := bind_inv hb
        cases b1 with
        | false => simp at hb
        | true =>
          refine ⟨cert, sfx, st, candH, candS, rfl, hst, hcandH, hcandS, ?_⟩
          cases cur with
          | Invalid => exact Or.inl rfl
          | CC cur_cert cur_sfx =>
            right
            obtain ⟨cur_st, hcur_st, hb⟩ := bind_inv hb
            obtain ⟨curH, hcurH, hb⟩ := bind_inv hb
            obtain ⟨curS, hcurS, hb⟩ := bind_inv hb
            rw [chain_better_iff] at hb
            injection hb with hb
            have hcmp := of_decide_eq_true hb
            exact ⟨cur_cert, cur_sfx, cur_st, curH, curS, rfl, hcur_st, hcurH, hcurS, hcmp⟩

private lemma select_deployed_wire_accepted_selCond_of_standsFor_aux
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B, B ≠ toModelBlock G → B.slot ≤ now.val → DSigned I crypto n G B → Adm B)
    {cur : CertifiedChain} {cand : WireCertifiedChain}
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {bs : List (Block × Hash)} {tl : Chain}
    {c_cur c_cand : MoltPetit.Model.Chain}
    (hCandEq : cand = .WCC cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hStrip : strip_sigs sc = ok tl)
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc))
    (hEqC : c_cand = fullChain G bs tl)
    (hSuffixRoster : mode = .Lock → WireMode3SuffixOk n mode rosterGen cand)
    (hPrefixRoster : mode = .Lock →
      validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
      Mode3PrefixRosterOk n G bs rosterGen)
    (hCur : StandsFor I crypto n q mode G sG cur c_cur)
    (hSel : select_deployed_wire I n delta now mode crypto cur cand = ok (.CC cert sc))
    (hAcc : (.CC cert sc) ≠ cur) :
    MoltPetit.Model.selCond n.val delta.val now.val
      (toModelMode n.val rosterGen mode) (toModelBlock G) Adm c_cur c_cand := by
  subst hCandEq hEqC
  rw [select_deployed_wire_eq_wcc I n delta now mode crypto cur cert wsfx hBuild] at hSel
  have hCandSF : StandsFor I crypto n q mode G sG (.CC cert sc) (fullChain G bs tl) :=
    ⟨cert, sc, bs, tl, rfl, hStrip, hWF, rfl⟩
  obtain ⟨_, hVS_cand, hval_cand, hHead_cand, _, hChk_cand, hDS_cand⟩ :=
    standsFor_chain_props hn hq rosterGen hEra hG hSigG hCandSF
  obtain ⟨st_cand, _, _, tipS_cand, tipH_cand, _, _, tip_cand, hst_cand, _, _,
      htipS_cand, htipH_cand, _, _, _, hLast_cand, htipSlot_cand, _, hLen_cand, _, _⟩ :=
    standsFor_tip_eq hn hq hEra hG hSigG hCandSF
  have hSelW : select_deployed_wire I n delta now mode crypto cur (.WCC cert wsfx) =
      ok (.CC cert sc) := by
    rw [select_deployed_wire_eq_wcc I n delta now mode crypto cur cert wsfx hBuild]; exact hSel
  rcases select_deployed_wire_sound hSelW with
    hEq | ⟨cert', wsfx', sc', tl', st', ts', tipH', tipS', hcand', hBuild', hres',
      hst', hts', hstrip', _, _, hmode, htipH', htipS', hstart, hle, hrec⟩
  · exact absurd hEq hAcc
  · injection hcand' with hc1 hw1; subst hc1 hw1
    rw [hBuild] at hBuild'; injection hBuild' with hsc'; subst hsc'
    rw [hst_cand] at hst'; injection hst' with hst'; subst hst'
    rw [htipH_cand] at htipH'; injection htipH' with htipH'; subst htipH'
    rw [htipS_cand] at htipS'; injection htipS' with htipS'; subst htipS'
    obtain ⟨cert_c, sfx_c, st_c, candH_c, candS_c, hcc_c, hst_c, hcandH_c, hcandS_c, hbetter⟩ :=
      select_deployed_chain_better hSel hAcc
    injection hcc_c with hc2 hs2; subst hc2 hs2
    rw [hst_cand] at hst_c; injection hst_c with hst_c; subst hst_c
    rw [htipH_cand] at hcandH_c; injection hcandH_c with hcandH_c; subst hcandH_c
    rw [htipS_cand] at hcandS_c; injection hcandS_c with hcandS_c; subst hcandS_c
    have ⟨cur_cert, cur_sfx, _, _, hcur_eq, _⟩ := hCur
    rcases hbetter with hInv | ⟨cur_cert', cur_sfx', cur_st, curH, curS, hcur_eq',
        hcur_st, hcurH, hcurS, hcmp⟩
    · rw [hcur_eq] at hInv; cases hInv
    · rw [hcur_eq] at hcur_eq'
      injection hcur_eq' with hcc1 hcs1; subst hcc1 hcs1
      obtain ⟨st_cur, _, _, tipS_cur, tipH_cur, _, _, _, hst_cur, _, _,
          htipS_cur, htipH_cur, _, _, _, _, htipSlot_cur, _, hLen_cur, _, _⟩ :=
        standsFor_tip_eq hn hq hEra hG hSigG (hcur_eq ▸ hCur)
      rw [hst_cur] at hcur_st; injection hcur_st with hcur_st; subst hcur_st
      rw [htipH_cur] at hcurH; injection hcurH with hcurH; subst hcurH
      rw [htipS_cur] at hcurS; injection hcurS with hcurS; subst hcurS
      have hLex : (fullChain G bs tl).length > c_cur.length ∨
          ((fullChain G bs tl).length = c_cur.length ∧
            MoltPetit.Model.tipSlotD (fullChain G bs tl) > MoltPetit.Model.tipSlotD c_cur) := by
        rw [← hLen_cand, ← hLen_cur, ← htipSlot_cand, ← htipSlot_cur]
        omega
      have hFilt : ∀ B ∈ fullChain G bs tl,
          B = toModelBlock G ∨ (Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
        intro B hB
        by_cases hBG : B = toModelBlock G
        · exact Or.inl hBG
        · right
          have hBleTip : B.slot ≤ tip_cand.slot :=
            MoltPetit.Model.slot_le_tip_of_mem hVS_cand.2.1 hLast_cand hB
          have hBleNow : B.slot ≤ now.val := by
            have : tip_cand.slot = tipS_cand.val := by
              rw [htipSlot_cand, MoltPetit.Model.tipSlotD, hLast_cand]; rfl
            omega
          refine ⟨hAdm B hBG hBleNow (hDS_cand B hB), ?_⟩
          cases mode with
          | Plain => trivial
          | KeyMono => trivial
          | Sched _ => trivial
          | Lock =>
            rw [validate_deployed_mode] at hmode
            have hPref := hPrefixRoster rfl hmode
            have hSuf := hSuffixRoster rfl
            unfold fullChain at hB
            rcases List.mem_append.mp hB with hB1 | hB2
            · exact hPref B hB1
            · rw [build_deployed_suffix] at hBuild
              obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
              obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
              obtain ⟨hwb, _⟩ :=
                build_signed_chain_from_wireBlocks I crypto wsfx _ _ sc tl hBuild hStrip
              obtain ⟨wb, hmem, hs, hk⟩ := hwb B hB2
              have hro := hSuf wb hmem
              change B.keyIndex = rosterGen (B.slot / n.val)
              rw [hs, hk]
              exact hro
      refine ⟨hval_cand, hChk_cand, hHead_cand, hFilt, ?_, ?_, ?_, hLex⟩
      · rw [← htipSlot_cand]; exact hle
      · rw [← htipSlot_cand]; exact hrec
      · rw [← htipSlot_cand]; exact hstart

/-- **Soundness**: if `select_deployed_wire` accepts `cand` (`res ≠ cur`), then
    `res` is well formed and stands for a chain `c_cand` meeting `selCond` against `c_cur`
    (with the mode-3 suffix and prefix roster checks as separate hypotheses in `.Lock` mode). -/
theorem select_deployed_wire_accepted_selCond
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B, B ≠ toModelBlock G → B.slot ≤ now.val → DSigned I crypto n G B → Adm B)
    {cur res : CertifiedChain} {cand : WireCertifiedChain}
    (hN0 : ∀ cert wsfx, cand = .WCC cert wsfx →
      I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs)
    {c_cur : MoltPetit.Model.Chain}
    (hSuffixRoster : mode = .Lock → WireMode3SuffixOk n mode rosterGen cand)
    (hPrefixRoster : mode = .Lock → ∀ cert wsfx sc,
      cand = .WCC cert wsfx →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
      ∃ bs, AttestsMode I crypto n q .Lock G sG cert bs ∧
        Mode3PrefixRosterOk n G bs rosterGen)
    (hCur : StandsFor I crypto n q mode G sG cur c_cur)
    (hSel : select_deployed_wire I n delta now mode crypto cur cand = ok res)
    (hAcc : res ≠ cur) :
    ∃ c_cand,
      StandsFor I crypto n q mode G sG res c_cand ∧
      MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock G) Adm c_cur c_cand := by
  rcases select_deployed_wire_sound hSel with
    rfl | ⟨cert, wsfx, sc, tl, st, ts, tipH, tipS, hCandEq, hBuild, hRes,
      hst, hts, hstrip, hids, hlinks, hmode, htipH, htipS, hstart, hle, hrec⟩
  · exact absurd rfl hAcc
  · subst res
    have hbase := validate_deployed_mode_to_base hmode
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hver, _⟩ := validate_deployed_sound hbase
    have hBS : ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
        (mode = .Lock → Mode3PrefixRosterOk n G bs rosterGen) := by
      cases mode with
      | Lock =>
        rw [validate_deployed_mode] at hmode
        obtain ⟨bs, hA, hP⟩ := hPrefixRoster rfl cert wsfx sc hCandEq hBuild hmode
        exact ⟨bs, hA, fun _ => hP⟩
      | Plain | KeyMono | Sched _ =>
        obtain ⟨bs, hA⟩ := hN0 cert wsfx hCandEq hver
        exact ⟨bs, hA, fun h => by cases h⟩
    obtain ⟨bs, hAtt, hPref⟩ := hBS
    have hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc) :=
      wellFormedWith_of_validate_deployed_mode hn hq hEra hG hSigG hAtt hmode
    have hCandSF : StandsFor I crypto n q mode G sG (.CC cert sc) (fullChain G bs tl) :=
      ⟨cert, sc, bs, tl, rfl, hstrip, hWF, rfl⟩
    refine ⟨fullChain G bs tl, hCandSF, ?_⟩
    exact select_deployed_wire_accepted_selCond_of_standsFor_aux hn hq hEra hG hSigG hAdm
      hCandEq hBuild hstrip hWF rfl hSuffixRoster (fun h _ => hPref h) hCur hSel hAcc

/-- **Soundness for a fixed `StandsFor` witness**: companion to
    `select_deployed_wire_accepted_selCond` for a chosen `bs` witnessing `(.CC cert sc)`
    standing for `c_cand`, proving `selCond` directly for `c_cand` without `hInj`. -/
theorem select_deployed_wire_accepted_selCond_of_standsFor
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B, B ≠ toModelBlock G → B.slot ≤ now.val → DSigned I crypto n G B → Adm B)
    {cur : CertifiedChain} {cand : WireCertifiedChain}
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {bs : List (Block × Hash)} {tl : Chain}
    {c_cur c_cand : MoltPetit.Model.Chain}
    (hCandEq : cand = .WCC cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hStrip : strip_sigs sc = ok tl)
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc))
    (hEqC : c_cand = fullChain G bs tl)
    (hSuffixRoster : mode = .Lock → WireMode3SuffixOk n mode rosterGen cand)
    (hPrefixRoster : mode = .Lock →
      validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
      Mode3PrefixRosterOk n G bs rosterGen)
    (hCur : StandsFor I crypto n q mode G sG cur c_cur)
    (hSel : select_deployed_wire I n delta now mode crypto cur cand = ok (.CC cert sc))
    (hAcc : (.CC cert sc) ≠ cur) :
    MoltPetit.Model.selCond n.val delta.val now.val
      (toModelMode n.val rosterGen mode) (toModelBlock G) Adm c_cur c_cand :=
  select_deployed_wire_accepted_selCond_of_standsFor_aux hn hq hEra hG hSigG hAdm
    hCandEq hBuild hStrip hWF hEqC hSuffixRoster hPrefixRoster hCur hSel hAcc

private lemma strip_sigs_model_eq : ∀ (sc : SignedChain) (tl : Chain),
    strip_sigs sc = ok tl →
    toModelChain tl = MoltPetit.Model.stripSigs (toModelSignedChain sc)
  | .SNil, tl, h => by
    rw [strip_sigs] at h; injection h with h; subst h; rfl
  | .SCons b s rest, tl, h => by
    rw [strip_sigs] at h
    obtain ⟨tl', h', htl⟩ := bind_inv h; injection htl with htl; subst htl
    rw [toModelChain_cons, toModelSignedChain, MoltPetit.Model.stripSigs]
    simp only [List.map_cons]
    congr 1
    exact strip_sigs_model_eq rest tl' h'

private lemma strip_sigs_length_eq : ∀ (sc : SignedChain) (tl : Chain),
    strip_sigs sc = ok tl →
    (toModelSignedChain sc).length = (toModelChain tl).length
  | .SNil, tl, h => by
    rw [strip_sigs] at h; injection h with h; subst h; rfl
  | .SCons _ _ rest, tl, h => by
    rw [strip_sigs] at h
    obtain ⟨tl', h', htl⟩ := bind_inv h; injection htl with htl; subst htl
    rw [toModelSignedChain, toModelChain_cons, List.length_cons, List.length_cons]
    congr 1
    exact strip_sigs_length_eq rest tl' h'

private lemma mem_toModelSignedChain_mem_chain : ∀ (sc : SignedChain) (tl : Chain)
    (sb : MoltPetit.Model.SignedBlock Hash),
    strip_sigs sc = ok tl →
    sb ∈ toModelSignedChain sc →
    sb.block ∈ toModelChain tl
  | .SNil, _, _, _, hmem => by cases hmem
  | .SCons b s rest, tl, sb, hstrip, hmem => by
    rw [strip_sigs] at hstrip
    obtain ⟨tl', h', htl⟩ := bind_inv hstrip; injection htl with htl; subst htl
    rw [toModelSignedChain, List.mem_cons] at hmem
    rw [toModelChain_cons, List.mem_cons]
    rcases hmem with rfl | hmem'
    · exact Or.inl rfl
    · exact Or.inr (mem_toModelSignedChain_mem_chain rest tl' sb h' hmem')

private lemma floors_of_state_spec : ∀ (fg : FloorsG U64) (k n : U64),
    k.val + floorsLen fg = n.val →
    ∃ fl : FloorList,
      floors_of_state k fg = ok fl ∧
      floors_shape_from k n fl = ok true ∧
      ∀ (j : U64), k.val ≤ j.val → j.val < n.val →
        ∃ f : U64, floor_lookup fl j = ok f ∧ f.val = floorsFun fg (j.val - k.val)
  | .FNil, k, n, hk => by
    have hkn : k = n := UScalar.eq_of_val_eq (by simpa [floorsLen] using hk)
    subst hkn
    refine ⟨.FNil, by rw [floors_of_state], by rw [floors_shape_from]; simp, fun j h1 h2 => by omega⟩
  | .FCons f tl, k, n, hk => by
    have hklt : k.val < n.val := by simp [floorsLen] at hk; omega
    have h1 : (1#u64 : U64).val = 1 := rfl
    obtain ⟨k1, hk1, hk1v⟩ := u64_add_ok (x := k) (y := 1#u64) (by scalar_tac)
    have hk1_eq : k1.val = k.val + 1 := by rw [hk1v, h1]
    have htl_len : k1.val + floorsLen tl = n.val := by
      simp [floorsLen] at hk; omega
    obtain ⟨fl1, hfl1, hsh1, hlook1⟩ := floors_of_state_spec tl k1 n htl_len
    refine ⟨.FCons k f fl1, ?_, ?_, ?_⟩
    · rw [floors_of_state, hk1, bind_tc_ok, hfl1, bind_tc_ok]
    · rw [floors_shape_from]
      have hklt_u : k < n := by scalar_tac
      simp only [ite_true, hklt_u, hk1, bind_tc_ok, hsh1]
    · intro j hkj hjn
      rw [floor_lookup]
      by_cases hkeq : k = j
      · subst hkeq
        simp only [ite_true]
        refine ⟨f, rfl, ?_⟩
        simp [floorsFun]
      · simp only [hkeq, ite_false]
        have hk1j : k1.val ≤ j.val := by
          have : k.val ≠ j.val := fun h => hkeq (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨f', hf', hfv⟩ := hlook1 j hk1j hjn
        refine ⟨f', hf', ?_⟩
        have hsub : j.val - k.val = (j.val - k1.val) + 1 := by omega
        rw [hsub]
        simp [floorsFun]
        exact hfv

private lemma floor_bump_shape :
    ∀ (fl : FloorList) (k n i v : U64) (bumped : FloorList),
      floors_shape_from k n fl = ok true →
      floor_bump fl i v = ok bumped →
      floors_shape_from k n bumped = ok true
  | .FNil, k, n, _, _, bumped, hsh, hbump => by
    rw [floor_bump] at hbump; injection hbump with hbump; subst hbump
    exact hsh
  | .FCons p f0 tl, k, n, i, v, bumped, hsh, hbump => by
    rw [floors_shape_from] at hsh
    split at hsh
    · rename_i hp_k
      split at hsh
      · rename_i hk_n
        obtain ⟨k1, hk1, hsh_tl⟩ := bind_inv hsh
        rw [floor_bump] at hbump
        obtain ⟨nf, _, hbump⟩ := bind_inv hbump
        obtain ⟨rest, hrest, hbump⟩ := bind_inv hbump
        injection hbump with hbump; subst hbump
        rw [floors_shape_from]
        simp only [hp_k, ite_true, hk_n, hk1, bind_tc_ok]
        by_cases hp : p = i
        · rw [if_pos hp, clone_floors_eq tl] at hrest
          injection hrest with hrest; subst hrest
          exact hsh_tl
        · rw [if_neg hp] at hrest
          exact floor_bump_shape tl k1 n i v rest hsh_tl hrest
      · simp at hsh
    · simp at hsh

private lemma floor_lookup_bump_eq :
    ∀ (fl : FloorList) (k n i me v : U64) (bumped : FloorList),
      floors_shape_from k n fl = ok true →
      k.val ≤ me.val → me.val < n.val →
      floor_bump fl i v = ok bumped →
      ∀ (f : U64), floor_lookup fl me = ok f →
        ∃ f', floor_lookup bumped me = ok f' ∧
          f'.val = (if i = me then max f.val v.val else f.val)
  | .FNil, k, n, _, me, _, _, hsh, hkm, hmn, _, _, _ => by
    rw [floors_shape_from] at hsh; injection hsh with hsh
    have : k.val = n.val := congrArg UScalar.val (of_decide_eq_true hsh)
    omega
  | .FCons p f0 tl, k, n, i, me, v, bumped, hsh, hkm, hmn, hbump, f, hf => by
    rw [floors_shape_from] at hsh
    split at hsh
    · rename_i hp_k
      split at hsh
      · rename_i hk_n
        obtain ⟨k1, hk1, hsh_tl⟩ := bind_inv hsh
        have h1 : (1#u64 : U64).val = 1 := rfl
        have hk1_eq : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#u64
          rw [hk1, h1] at this
          simpa using this.2.1
        rw [floor_bump] at hbump
        obtain ⟨nf, hnf, hbump⟩ := bind_inv hbump
        obtain ⟨rest, hrest, hbump⟩ := bind_inv hbump
        injection hbump with hbump; subst hbump
        rw [floor_lookup] at hf
        by_cases hme : p = me
        · rw [if_pos hme] at hf; injection hf with hf; subst hf
          have hlook : floor_lookup (.FCons p nf rest) me = ok nf := by
            rw [floor_lookup, if_pos hme]
          refine ⟨nf, hlook, ?_⟩
          by_cases hp : p = i
          · have hime : i = me := by subst hp; exact hme
            rw [if_pos hime]
            rw [if_pos hp] at hnf
            by_cases hfv : f0 < v
            · rw [if_pos hfv] at hnf; injection hnf with hnf; subst hnf; scalar_tac
            · rw [if_neg hfv] at hnf; injection hnf with hnf; subst hnf; scalar_tac
          · have hime : i ≠ me := fun h => hp (by subst h; exact hme)
            rw [if_neg hime]
            rw [if_neg hp] at hnf
            injection hnf with hnf; subst hnf; rfl
        · rw [if_neg hme] at hf
          have hk1_me : k1.val ≤ me.val := by
            have hpk : p = k := hp_k
            have hne : k.val ≠ me.val := fun h => hme (by rw [hpk]; exact UScalar.eq_of_val_eq h)
            omega
          have hlook : floor_lookup (.FCons p nf rest) me = floor_lookup rest me := by
            rw [floor_lookup, if_neg hme]
          by_cases hp : p = i
          · have hime : i ≠ me := fun h => hme (by subst h; exact hp)
            rw [if_neg hime]
            rw [if_pos hp, clone_floors_eq tl] at hrest
            injection hrest with hrest; subst hrest
            rw [hlook, hf]
            exact ⟨f, rfl, rfl⟩
          · rw [if_neg hp] at hrest
            obtain ⟨f', hf', heq⟩ :=
              floor_lookup_bump_eq tl k1 n i me v rest hsh_tl hk1_me hmn hrest f hf
            rw [hlook, hf']
            refine ⟨f', rfl, ?_⟩
            by_cases hime : i = me
            · rw [if_pos hime] at heq ⊢; exact heq
            · rw [if_neg hime] at heq ⊢; exact heq
      · simp at hsh
    · simp at hsh

private lemma foldKOut_floorsLen {n q : U64} (hn : 1 ≤ n.val) :
    ∀ {st fl bs stO out},
      floorsLen fl = n.val →
      FoldKOut n q st fl bs stO out →
      floorsLen out = n.val
  | _, _, [], _, _, hlen, h => by
    dsimp [FoldKOut] at h; rw [h.2]; exact hlen
  | _, _, _ :: _, _, _, hlen, h => by
    dsimp [FoldKOut] at h
    obtain ⟨_, _, fl', _, hfl', hrest⟩ := h
    have ⟨hlen', _⟩ := cert_next_floors_be_sound hn hlen hfl'
    exact foldKOut_floorsLen hn hlen' hrest

private lemma key_mono_from_complete {n : U64} (hn : 1 ≤ n.val) :
    ∀ (c : Chain) (fl : FloorList) (g : Nat → Nat),
      floors_shape_from 0#u64 n fl = ok true →
      (∀ (j : U64), j.val < n.val → ∃ f, floor_lookup fl j = ok f ∧ f.val = g j.val) →
      MoltPetit.Model.keyMonoFrom n.val g (toModelChain c) = true →
      key_mono_from n fl c = ok true
  | .Nil, fl, _, _, _, _ => by rw [key_mono_from]
  | .Cons b tl, fl, g, hsh, hden, hkm => by
    rw [toModelChain_cons, MoltPetit.Model.keyMonoFrom, Bool.and_eq_true, decide_eq_true_eq] at hkm
    obtain ⟨hge, hkm_tl⟩ := hkm
    obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := b.slot) (y := n) (by omega)
    have hprod : producer_for_slot n b.slot = ok i := by
      rw [producer_for_slot]; exact hi
    have hi_lt : i.val < n.val := by rw [hiv]; exact Nat.mod_lt _ (by omega)
    have hi_eq : MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = i.val := by
      simp [MoltPetit.Model.producerForSlot, toModelBlock, hiv]
    obtain ⟨f, hf, hfv⟩ := hden i hi_lt
    have hle : f ≤ b.key_index := by
      have hle_val : f.val ≤ b.key_index.val := by
        change f.val ≤ (toModelBlock b).keyIndex
        rw [hfv, ← hi_eq]
        exact hge
      scalar_tac
    obtain ⟨bumped, hbump⟩ := floor_bump_total fl i b.key_index
    have hsh_b : floors_shape_from 0#u64 n bumped = ok true :=
      floor_bump_shape fl 0#u64 n i b.key_index bumped hsh hbump
    let g' : Nat → Nat := fun m => if i.val = m then max (g i.val) b.key_index.val else g m
    have hden' : ∀ (j : U64), j.val < n.val →
        ∃ f', floor_lookup bumped j = ok f' ∧ f'.val = g' j.val := by
      intro j hj
      obtain ⟨fj, hfj, hfjv⟩ := hden j hj
      have h0le : (0#u64 : U64).val ≤ j.val := Nat.zero_le _
      obtain ⟨f', hf', hf'eq⟩ :=
        floor_lookup_bump_eq fl 0#u64 n i j b.key_index bumped hsh h0le hj hbump fj hfj
      refine ⟨f', hf', ?_⟩
      dsimp [g']
      by_cases hij : i = j
      · have hijv : i.val = j.val := by rw [hij]
        rw [if_pos hij] at hf'eq; rw [if_pos hijv]
        rw [hf'eq, hfjv, ← hijv]
      · have hijv : i.val ≠ j.val := fun h => hij (UScalar.eq_of_val_eq h)
        rw [if_neg hij] at hf'eq; rw [if_neg hijv]
        rw [hf'eq, hfjv]
    have hkm_tl' : MoltPetit.Model.keyMonoFrom n.val g' (toModelChain tl) = true := by
      have hcongr : ∀ m, m < n.val → g' m =
          (fun x => if MoltPetit.Model.producerForSlot n.val (toModelBlock b).slot = x then
            max (g x) (toModelBlock b).keyIndex else g x) m := by
        intro m _
        dsimp [g']
        rw [hi_eq]
        by_cases hm : i.val = m
        · subst hm; simp [toModelBlock]
        · simp [hm]
      rw [MoltPetit.Model.keyMonoFrom_congr_lt hn hcongr (toModelChain tl)]
      exact hkm_tl
    rw [key_mono_from, hprod, bind_tc_ok, hf, bind_tc_ok, hbump, bind_tc_ok, if_pos hle]
    exact key_mono_from_complete hn tl bumped g' hsh_b hden' hkm_tl'

private lemma key_mono_from_total {n : U64} (hn : 1 ≤ n.val) :
    ∀ (c : Chain) (fl : FloorList), ∃ b : Bool, key_mono_from n fl c = ok b
  | .Nil, _ => ⟨true, by rw [key_mono_from]⟩
  | .Cons b tl, fl => by
    obtain ⟨i, hi, hiv⟩ := u64_rem_tot (x := b.slot) (y := n) (by omega)
    have hprod : producer_for_slot n b.slot = ok i := by rw [producer_for_slot]; exact hi
    obtain ⟨f, hf⟩ := floor_lookup_total fl i
    obtain ⟨bumped, hbump⟩ := floor_bump_total fl i b.key_index
    rw [key_mono_from, hprod, bind_tc_ok, hf, bind_tc_ok, hbump, bind_tc_ok]
    by_cases hle : f ≤ b.key_index
    · rw [if_pos hle]
      exact key_mono_from_total hn tl bumped
    · rw [if_neg hle]
      exact ⟨false, rfl⟩

private lemma sched_pin_ok_total (era : U64) :
    ∀ (c : Chain), ∃ b : Bool, sched_pin_ok era c = ok b
  | .Nil => ⟨true, by rw [sched_pin_ok]⟩
  | .Cons b tl => by
    rw [sched_pin_ok]
    by_cases hera : era > 0#u64
    · rw [if_pos hera]
      have hpos : 0 < era.val := by scalar_tac
      obtain ⟨i, hi, _⟩ := u64_div_tot (x := b.slot) (y := era) hpos
      rw [hi, bind_tc_ok]
      by_cases hle : i ≤ b.key_index
      · rw [if_pos hle]; exact sched_pin_ok_total era tl
      · rw [if_neg hle]; exact ⟨false, rfl⟩
    · rw [if_neg hera]; exact ⟨false, rfl⟩

private lemma validate_deployed_mode_total_of_wellFormed
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {sc : SignedChain} {bs : List (Block × Hash)}
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc)) :
    ∃ b : Bool, validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok b := by
  obtain ⟨stO, ts, outOpt, gOpt, tl, T, hver, hstO, hts, hstrip, hSuf, hhist, hview,
      _, _, _, hstO_id, hstO_slot, hstO_height, hK, hS, hL⟩ :=
    wellFormedWith_unpack hn hq hEra hG hSigG hWF
  obtain ⟨tl0, hstrip0, hsig, hids, hnil_or, _⟩ := hSuf
  rw [hstrip] at hstrip0; injection hstrip0 with htl0; subst htl0
  have hBaseTot : ∃ b : Bool,
      validate_deployed I n now delta 0#u64 crypto cert sc = ok b := by
    rcases hnil_or with rfl | ⟨s1, tl_sub, sTip, rfl, hTipS, hH, hSl, hPr, hLinks, hDense⟩
    · rw [validate_deployed]
      simp only [bind_tc_ok, hver, ite_true, hstO, hstrip]
      have his : is_nil .Nil = ok true := by rw [is_nil]
      obtain ⟨tip, htip, _⟩ := tip_slot_from_total .Nil stO.tip_slot
      simp only [his, htip, ite_false]
      exact ⟨false, rfl⟩
    · obtain ⟨tip, htip, htipv⟩ := tip_slot_from_total (.Cons s1 tl_sub) stO.tip_slot
      have htip_rw : tip_slot_from stO.tip_slot (.Cons s1 tl_sub) =
          tip_slot_from s1.slot tl_sub := by rw [tip_slot_from]
      have htip' : tip_slot_from s1.slot tl_sub = ok tip := by rwa [← htip_rw]
      obtain ⟨sTip', hTipS', htipS_val⟩ :=
        tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip'
      rw [hTipS] at hTipS'; injection hTipS' with hTipS'; subst sTip'
      by_cases hfut : now < tip
      · have hfut_ok : future_ok now 0#u64 tip = ok false := by
          obtain ⟨i, hi, hiv⟩ := u64_sub_ok (x := tip) (y := now) (by scalar_tac)
          rw [future_ok, if_neg (by scalar_tac), hi, bind_tc_ok]
          have h0 : (0#u64 : U64).val = 0 := rfl
          have hlt : ¬ (i ≤ 0#u64) := by scalar_tac
          simp [hlt]
        rw [validate_deployed]
        have his : is_nil (.Cons s1 tl_sub) = ok false := by rw [is_nil]
        simp only [bind_tc_ok, hver, ite_true, hstO, hstrip, his, htip,
          Bool.not_false, ite_true, hsig, hts, hids, hfut_ok, Bool.false_eq_true, ite_false]
        exact ⟨false, rfl⟩
      · have hTipLeNow : tip.val ≤ now.val := by scalar_tac
        have hfut_ok : future_ok now 0#u64 tip = ok true := by
          rw [future_ok, if_pos (by scalar_tac)]
        have hBounds := linksOk_length_and_bounds (toModelChain tl_sub) (toModelBlock s1) hLinks
        have hAllLeTip : ∀ b ∈ toModelBlock s1 :: toModelChain tl_sub, b.slot ≤ tip.val := by
          intro b hb
          have := (hBounds.1 b hb).2
          have htd : MoltPetit.Model.tipSlotD (toModelBlock s1 :: toModelChain tl_sub) =
              sTip.slot := by simp [MoltPetit.Model.tipSlotD, hTipS]
          omega
        have hpref_height : stO.tip_height.val ≤ stO.tip_slot.val := by
          have hcl_h : stO.tip_height.val = (modelClaimOf n.val (toModelBlock G)
              ((bs.map Prod.fst).map toModelBlock)).tipHeight :=
            congrArg (fun v => v.2.2.1) hview
          have hcl_s : stO.tip_slot.val = (modelClaimOf n.val (toModelBlock G)
              ((bs.map Prod.fst).map toModelBlock)).tipSlot :=
            congrArg (fun v => v.2.1) hview
          obtain ⟨t, ht, _, htS, htH⟩ := hhist.tip
          have hV := MoltPetit.Model.validChain_sound hhist.valid
          have hAt := MoltPetit.Model.blockAt_getLast ht
          have htSeq := hV.1 hAt
          have h0 := hhist.head
          have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
          have hgap := MoltPetit.Model.slot_ge_of_height_gap hV.2.1 h0 hAt (by omega)
          rw [hGslot] at hgap
          omega
        have hcl_slot_lt : stO.tip_slot.val < tip.val := by
          have h1 := hAllLeTip (toModelBlock s1) (by simp)
          omega
        obtain ⟨cl, hcl⟩ := claim_of_state_total n stO (by scalar_tac)
        have hcl_cv : MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO :=
          claim_of_state_sound hcl
        have hcl_s : cl.tip_slot.val = stO.tip_slot.val := congrArg (fun v => v.2.1) hcl_cv
        have hcl_h : cl.tip_height.val = stO.tip_height.val := congrArg (fun v => v.2.2.1) hcl_cv
        have hs1_le : s1.height.val ≤ s1.slot.val := by
          change (toModelBlock s1).height ≤ (toModelBlock s1).slot
          omega
        let clTmp : CertClaim :=
          { tip_slot := stO.tip_slot
            tip_height := stO.tip_height
            tip_id :=
              { a := stO.tip_id.a, b := stO.tip_id.b
                c := stO.tip_id.c, d := stO.tip_id.d }
            tail := .Nil }
        have hltc : links_to_claim clTmp s1 = ok true := by
          rw [links_to_claim_iff _ _ (by dsimp [clTmp]; omega)]
          exact congrArg ok (decide_eq_true ⟨hH, hSl, hPr⟩)
        dsimp [clTmp] at hltc
        have hlf : links_from s1 tl_sub = ok true := by
          rw [links_from_iff_guarded tl_sub s1 hs1_le, hLinks]
        have hSufOv : SuffixNoOverflow n (toModelClaim cl) (toModelSignedChain sc) := by
          let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
          have hPrefV := MoltPetit.Model.validChain_sound hhist.valid
          have hTailSlotMap : (toModelClaim cl).tail.map (·.slot) = cl₀.tail.map (·.slot) :=
            congrArg (fun v => v.2.2.2) (hcl_cv.trans hview)
          have hTailSlotsLe : ∀ b ∈ (toModelClaim cl).tail, b.slot ≤ cl₀.tipSlot := by
            intro b hb
            have hmem : b.slot ∈ cl₀.tail.map (·.slot) := by
              rw [← hTailSlotMap]; exact List.mem_map_of_mem hb
            rw [List.mem_map] at hmem
            obtain ⟨b0, hb0, hb0s⟩ := hmem
            rw [hhist.tail_eq, List.mem_filter] at hb0
            obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
            rw [← hb0s, ← htS]
            exact MoltPetit.Model.slot_le_tip_of_mem hPrefV.2.1 ht hb0.1
          have hTailLen : (toModelClaim cl).tail.length ≤ cl₀.tipSlot + 1 := by
            have h1 : (toModelClaim cl).tail.length = cl₀.tail.length := by
              have := congrArg List.length hTailSlotMap; simpa using this
            rw [h1]
            have hle_p : cl₀.tail.length ≤ ((G :: bs.map Prod.fst).map toModelBlock).length := by
              rw [hhist.tail_eq]; exact List.length_filter_le _ _
            obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
            have hAt := MoltPetit.Model.blockAt_getLast ht
            have h0 := hhist.head
            have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
            have hgap := MoltPetit.Model.slot_ge_of_height_gap hPrefV.2.1 h0 hAt
              (by have := ((G :: bs.map Prod.fst).map toModelBlock).length; omega)
            rw [hGslot, htS] at hgap
            have hne : ((G :: bs.map Prod.fst).map toModelBlock) ≠ [] := by simp
            have hpos : 1 ≤ ((G :: bs.map Prod.fst).map toModelBlock).length :=
              Nat.pos_of_ne_zero (fun h => hne (List.length_eq_zero_iff.mp h))
            dsimp [cl₀] at hle_p ⊢
            have hlen_le : ((G :: bs.map Prod.fst).map toModelBlock).length ≤
                (modelClaimOf n.val (toModelBlock G)
                  ((bs.map Prod.fst).map toModelBlock)).tipSlot + 1 := by omega
            exact Nat.le_trans hle_p hlen_le
          have hcl₀_s : cl₀.tipSlot = stO.tip_slot.val :=
            congrArg (fun v => v.2.1) hview.symm
          have hSufLen : (toModelSignedChain sc).length ≤ tip.val - stO.tip_slot.val := by
            rw [strip_sigs_length_eq sc (.Cons s1 tl_sub) hstrip, toModelChain_cons]
            have htd : MoltPetit.Model.tipSlotD (toModelBlock s1 :: toModelChain tl_sub) =
                sTip.slot := by simp [MoltPetit.Model.tipSlotD, hTipS]
            have h3 := hBounds.2.2
            rw [htd] at h3
            omega
          dsimp [toModelClaim] at hTailLen
          refine ⟨by dsimp [toModelClaim]; omega, by dsimp [toModelClaim]; omega,
            by dsimp [toModelClaim]; omega, ?_, ?_⟩
          · intro b hb; have := hTailSlotsLe b hb; omega
          · intro sb hsb
            have hmem := mem_toModelSignedChain_mem_chain sc (.Cons s1 tl_sub) sb hstrip hsb
            rw [toModelChain_cons] at hmem
            have hsle := hAllLeTip sb.block hmem
            have hhle : sb.block.height ≤ sb.block.slot := by
              have h1 := (hBounds.2.1 sb.block hmem).2
              have h2 := hBounds.1 sb.block hmem
              omega
            omega
        have hvs_eq := validate_suffix_eq hn hnMax
          (strip_sigs_model_eq sc (.Cons s1 tl_sub) hstrip) hSufOv
        obtain ⟨vsb, hvsb⟩ : ∃ b, validate_suffix n cl (.Cons s1 tl_sub) = ok b :=
          ⟨_, hvs_eq⟩
        rw [validate_deployed]
        have his : is_nil (.Cons s1 tl_sub) = ok false := by rw [is_nil]
        simp only [bind_tc_ok, hver, ite_true, hstO, hstrip, his, htip,
          Bool.not_false, ite_true, hsig, hts, hids, hfut_ok, hltc, hlf]
        dsimp
        simp only [if_pos rfl, hcl, hvsb, bind_tc_ok]
        cases vsb with
        | false => exact ⟨false, rfl⟩
        | true =>
          dsimp
          obtain ⟨rb, hrb⟩ : ∃ rb, recent_ok now delta tip = ok rb := by
            rw [recent_ok]
            by_cases hle : now ≤ tip
            · exact ⟨true, by simp [hle]⟩
            · obtain ⟨i, hi, _⟩ := u64_sub_ok (x := now) (y := tip) (by scalar_tac)
              exact ⟨decide (i ≤ delta), by simp [hle, hi]⟩
          exact ⟨rb, hrb⟩
  obtain ⟨bBase, hbBase⟩ := hBaseTot
  cases mode with
  | Plain =>
    rw [validate_deployed_mode]
    exact ⟨bBase, hbBase⟩
  | KeyMono =>
    rw [validate_deployed_mode, validate_deployed_k, hbBase, bind_tc_ok]
    cases bBase with
    | false => exact ⟨false, rfl⟩
    | true =>
      obtain ⟨cert', _, stO', _, _, _, hcc', _, hstO', _, hMode, _⟩ := hWF
      injection hcc' with hcc'; subst cert'
      rw [hstO] at hstO'; injection hstO' with hstO'; subst stO'
      obtain ⟨out, _, _, hout, hAttK⟩ := hMode
      have hlen : floorsLen out = n.val :=
        foldKOut_floorsLen hn (floorsLen_initFloors n.val G.key_index) hAttK.2
      obtain ⟨fl, hfl, hsh, _⟩ :=
        floors_of_state_spec out 0#u64 n (by simp [hlen])
      have hshape : floors_shape_ok n fl = ok true := by
        rw [floors_shape_ok]; exact hsh
      obtain ⟨bKM, hbKM⟩ := key_mono_from_total hn tl fl
      exact ⟨bKM, by simp [hout, hfl, hstrip, hshape, hbKM]⟩
  | Sched era =>
    rw [validate_deployed_mode, validate_deployed_sched, hstrip, bind_tc_ok, hbBase, bind_tc_ok]
    cases bBase with
    | false => exact ⟨false, rfl⟩
    | true => exact sched_pin_ok_total era tl
  | Lock =>
    obtain ⟨cert', _, stO', _, _, _, hcc', _, hstO', _, hMode, _⟩ := hWF
    injection hcc' with hcc'; subst cert'
    rw [hstO] at hstO'; injection hstO' with hstO'; subst stO'
    obtain ⟨gO, _, _, hgO, _⟩ := hMode
    rw [validate_deployed_mode, validate_deployed_lock, hstO, bind_tc_ok, hgO, bind_tc_ok,
      hstrip, bind_tc_ok, hbBase, bind_tc_ok]
    cases bBase with
    | false => exact ⟨false, rfl⟩
    | true =>
      rw [lockstep_from_iff n hn]
      exact ⟨_, rfl⟩

private lemma validate_deployed_mode_eq_true_of_wellFormed
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {sc : SignedChain} {bs : List (Block × Hash)} {tl : Chain}
    {tipS : U64} {stO : CertStateG U64}
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc))
    (hStrip : strip_sigs sc = ok tl)
    (htlNe : tl ≠ .Nil)
    (hstO : I.cert_state crypto cert = ok stO)
    (htipS : signed_tip_slot_from stO.tip_slot sc = ok tipS)
    (hFut : tipS.val ≤ now.val)
    (hRec : now.val ≤ tipS.val + delta.val) :
    validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok true := by
  obtain ⟨cert', sc', stO', ts, outOpt, gOpt, hcc, hver, hstO', hts, hMode, hSuf⟩ := hWF
  injection hcc with h1 h2; subst cert' sc'
  rw [hstO] at hstO'; injection hstO' with hstO'; subst stO'
  obtain ⟨tl0, hstrip0, hsig, hids, hnil_or, hModeSuf⟩ := hSuf
  rw [hStrip] at hstrip0; injection hstrip0 with htl0; subst htl0
  rcases hnil_or with rfl | ⟨s1, tl_sub, sTip, rfl, hTipS, hH, hSl, hPr, hLinks, hDense⟩
  · exact absurd rfl htlNe
  · obtain ⟨stO_u, _, _, _, _, _, _, hst_u, _, _, _, hhist, hview, _, _, _, _, _, _, _, _, _⟩ :=
      wellFormedWith_unpack hn hq hEra hG hSigG
        ⟨cert, sc, stO, ts, outOpt, gOpt, rfl, hver, hstO, hts, hMode,
          .Cons s1 tl_sub, hStrip, hsig, hids,
          Or.inr ⟨s1, tl_sub, sTip, rfl, hTipS, hH, hSl, hPr, hLinks, hDense⟩, hModeSuf⟩
    rw [hstO] at hst_u; injection hst_u with hst_u; subst stO_u
    have htip_eq : tip_slot_from stO.tip_slot (.Cons s1 tl_sub) = ok tipS := by
      rw [tip_slot_from_eq_signed_tip_slot_from stO.tip_slot sc (.Cons s1 tl_sub) hStrip]
      exact htipS
    have htip_rw : tip_slot_from stO.tip_slot (.Cons s1 tl_sub) =
        tip_slot_from s1.slot tl_sub := by rw [tip_slot_from]
    have htip' : tip_slot_from s1.slot tl_sub = ok tipS := by rwa [← htip_rw]
    obtain ⟨sTip', hTipS', htipS_val⟩ :=
      tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip'
    rw [hTipS] at hTipS'; injection hTipS' with hTipS'; subst sTip'
    have hBounds := linksOk_length_and_bounds (toModelChain tl_sub) (toModelBlock s1) hLinks
    have hAllLeTip : ∀ b ∈ toModelBlock s1 :: toModelChain tl_sub, b.slot ≤ tipS.val := by
      intro b hb
      have := (hBounds.1 b hb).2
      have htd : MoltPetit.Model.tipSlotD (toModelBlock s1 :: toModelChain tl_sub) =
          sTip.slot := by simp [MoltPetit.Model.tipSlotD, hTipS]
      omega
    have hpref_height : stO.tip_height.val ≤ stO.tip_slot.val := by
      obtain ⟨t, ht, _, htS, htH⟩ := hhist.tip
      have hV := MoltPetit.Model.validChain_sound hhist.valid
      have hAt := MoltPetit.Model.blockAt_getLast ht
      have htSeq := hV.1 hAt
      have h0 := hhist.head
      have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
      have hgap := MoltPetit.Model.slot_ge_of_height_gap hV.2.1 h0 hAt (by omega)
      have hcl_h : stO.tip_height.val = (modelClaimOf n.val (toModelBlock G)
          ((bs.map Prod.fst).map toModelBlock)).tipHeight :=
        congrArg (fun v => v.2.2.1) hview
      have hcl_s : stO.tip_slot.val = (modelClaimOf n.val (toModelBlock G)
          ((bs.map Prod.fst).map toModelBlock)).tipSlot :=
        congrArg (fun v => v.2.1) hview
      rw [hGslot] at hgap
      omega
    have hcl_slot_lt : stO.tip_slot.val < tipS.val := by
      have h1 := hAllLeTip (toModelBlock s1) (by simp)
      omega
    obtain ⟨cl, hcl⟩ := claim_of_state_total n stO (by scalar_tac)
    have hcl_cv : MoltPetit.Model.claimView (toModelClaim cl) = stateView n.val stO :=
      claim_of_state_sound hcl
    have hcl_s : cl.tip_slot.val = stO.tip_slot.val := congrArg (fun v => v.2.1) hcl_cv
    have hcl_h : cl.tip_height.val = stO.tip_height.val := congrArg (fun v => v.2.2.1) hcl_cv
    have hcl_id : hashToNat cl.tip_id = hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hcl_cv
    have hs1_le : s1.height.val ≤ s1.slot.val := by
      change (toModelBlock s1).height ≤ (toModelBlock s1).slot; omega
    let clTmp : CertClaim :=
      { tip_slot := stO.tip_slot
        tip_height := stO.tip_height
        tip_id :=
          { a := stO.tip_id.a, b := stO.tip_id.b
            c := stO.tip_id.c, d := stO.tip_id.d }
        tail := .Nil }
    have hltc : links_to_claim clTmp s1 = ok true := by
      rw [links_to_claim_iff _ _ (by dsimp [clTmp]; omega)]
      exact congrArg ok (decide_eq_true ⟨hH, hSl, hPr⟩)
    dsimp [clTmp] at hltc
    have hlf : links_from s1 tl_sub = ok true := by
      rw [links_from_iff_guarded tl_sub s1 hs1_le, hLinks]
    have hSufOv : SuffixNoOverflow n (toModelClaim cl) (toModelSignedChain sc) := by
      let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
      have hPrefV := MoltPetit.Model.validChain_sound hhist.valid
      have hTailSlotMap : (toModelClaim cl).tail.map (·.slot) = cl₀.tail.map (·.slot) :=
        congrArg (fun v => v.2.2.2) (hcl_cv.trans hview)
      have hTailSlotsLe : ∀ b ∈ (toModelClaim cl).tail, b.slot ≤ cl₀.tipSlot := by
        intro b hb
        have hmem : b.slot ∈ cl₀.tail.map (·.slot) := by
          rw [← hTailSlotMap]; exact List.mem_map_of_mem hb
        rw [List.mem_map] at hmem
        obtain ⟨b0, hb0, hb0s⟩ := hmem
        rw [hhist.tail_eq, List.mem_filter] at hb0
        obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
        rw [← hb0s, ← htS]
        exact MoltPetit.Model.slot_le_tip_of_mem hPrefV.2.1 ht hb0.1
      have hTailLen : (toModelClaim cl).tail.length ≤ cl₀.tipSlot + 1 := by
        have h1 : (toModelClaim cl).tail.length = cl₀.tail.length := by
          have := congrArg List.length hTailSlotMap; simpa using this
        rw [h1]
        have hle_p : cl₀.tail.length ≤ ((G :: bs.map Prod.fst).map toModelBlock).length := by
          rw [hhist.tail_eq]; exact List.length_filter_le _ _
        obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
        have hAt := MoltPetit.Model.blockAt_getLast ht
        have h0 := hhist.head
        have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
        have hgap := MoltPetit.Model.slot_ge_of_height_gap hPrefV.2.1 h0 hAt
          (by have := ((G :: bs.map Prod.fst).map toModelBlock).length; omega)
        rw [hGslot, htS] at hgap
        have hne : ((G :: bs.map Prod.fst).map toModelBlock) ≠ [] := by simp
        have hpos : 1 ≤ ((G :: bs.map Prod.fst).map toModelBlock).length :=
          Nat.pos_of_ne_zero (fun h => hne (List.length_eq_zero_iff.mp h))
        dsimp [cl₀] at hle_p ⊢
        have hlen_le : ((G :: bs.map Prod.fst).map toModelBlock).length ≤
            (modelClaimOf n.val (toModelBlock G)
              ((bs.map Prod.fst).map toModelBlock)).tipSlot + 1 := by omega
        exact Nat.le_trans hle_p hlen_le
      have hcl₀_s : cl₀.tipSlot = stO.tip_slot.val := congrArg (fun v => v.2.1) hview.symm
      have hSufLen : (toModelSignedChain sc).length ≤ tipS.val - stO.tip_slot.val := by
        rw [strip_sigs_length_eq sc (.Cons s1 tl_sub) hStrip, toModelChain_cons]
        have htd : MoltPetit.Model.tipSlotD (toModelBlock s1 :: toModelChain tl_sub) =
            sTip.slot := by simp [MoltPetit.Model.tipSlotD, hTipS]
        have h3 := hBounds.2.2
        rw [htd] at h3
        omega
      dsimp [toModelClaim] at hTailLen
      refine ⟨by dsimp [toModelClaim]; omega, by dsimp [toModelClaim]; omega,
        by dsimp [toModelClaim]; omega, ?_, ?_⟩
      · intro b hb; have := hTailSlotsLe b hb; omega
      · intro sb hsb
        have hmem := mem_toModelSignedChain_mem_chain sc (.Cons s1 tl_sub) sb hStrip hsb
        rw [toModelChain_cons] at hmem
        have hsle := hAllLeTip sb.block hmem
        have hhle : sb.block.height ≤ sb.block.slot := by
          have h1 := (hBounds.2.1 sb.block hmem).2
          have h2 := hBounds.1 sb.block hmem
          omega
        omega
    have hvs_eq := validate_suffix_eq hn hnMax
      (strip_sigs_model_eq sc (.Cons s1 tl_sub) hStrip) hSufOv
    have hvs : validate_suffix n cl (.Cons s1 tl_sub) = ok true := by
      rw [hvs_eq]
      have hstrip_m := strip_sigs_model_eq sc (.Cons s1 tl_sub) hStrip
      rw [toModelChain_cons] at hstrip_m
      rw [← hstrip_m]
      have hcl_tail_map : (toModelClaim cl).tail.map (·.slot) =
          (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tail.map
            (·.slot) :=
        congrArg (fun v => v.2.2.2) (hcl_cv.trans hview)
      apply congrArg ok
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hLinks⟩, ?_⟩
      · exact ⟨by dsimp [toModelClaim]; rw [hcl_h]; exact hH,
          by dsimp [toModelClaim]; rw [hcl_s]; exact hSl,
          by dsimp [toModelClaim]; rw [hcl_id]; exact hPr⟩
      · rw [hTipS]
        simp only [List.all_eq_true, List.mem_range]
        intro d hd
        rw [MoltPetit.Model.windowDense, decide_eq_true_eq]
        have hwin_eq : MoltPetit.Model.windowCount
            ((toModelClaim cl).tail ++ toModelBlock s1 :: toModelChain tl_sub)
            ((toModelClaim cl).tipSlot + 2 - n.val + d) n.val =
            MoltPetit.Model.windowCount
              ((modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tail ++
                toModelBlock s1 :: toModelChain tl_sub)
              ((toModelClaim cl).tipSlot + 2 - n.val + d) n.val :=
          windowCount_append_eq_of_tail_map_slot hcl_tail_map _ _
        rw [hwin_eq]
        have hcl_s0 : (toModelClaim cl).tipSlot =
            (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot :=
          congrArg (fun v => v.2.1) (hcl_cv.trans hview)
        rw [hcl_s0]
        apply hDense
        · push_cast; omega
        · rw [← hcl_s0]; omega
    have hfut_ok : future_ok now 0#u64 tipS = ok true := by
      rw [future_ok, if_pos (by scalar_tac)]
    have hrec_ok : recent_ok now delta tipS = ok true := by
      rw [recent_ok_iff]; exact congrArg ok (decide_eq_true hRec)
    have hBaseTrue : validate_deployed I n now delta 0#u64 crypto cert sc = ok true := by
      rw [validate_deployed]
      have his : is_nil (.Cons s1 tl_sub) = ok false := by rw [is_nil]
      simp only [bind_tc_ok, hver, ite_true, hstO, hStrip, his, htip_eq,
        Bool.not_false, ite_true, hsig, hts, hids, hfut_ok, hltc, hlf]
      dsimp
      simp only [ite_true, if_pos rfl, hcl, hvs, hrec_ok, bind_tc_ok]
    cases mode with
    | Plain => rw [validate_deployed_mode]; exact hBaseTrue
    | KeyMono =>
      obtain ⟨out, houtOpt, _, hout, hAttK⟩ := hMode
      obtain ⟨out', hout', hKM⟩ := hModeSuf
      rw [houtOpt] at hout'; injection hout' with hout'; subst out'
      have hlen : floorsLen out = n.val :=
        foldKOut_floorsLen hn (floorsLen_initFloors n.val G.key_index) hAttK.2
      obtain ⟨fl, hfl, hsh, hden⟩ :=
        floors_of_state_spec out 0#u64 n (by simp [hlen])
      have hshape : floors_shape_ok n fl = ok true := by rw [floors_shape_ok]; exact hsh
      have h0val : (0#u64 : U64).val = 0 := rfl
      have hkm_ok : key_mono_from n fl (.Cons s1 tl_sub) = ok true :=
        key_mono_from_complete hn (.Cons s1 tl_sub) fl (floorsFun out) hsh
          (fun j hj => by simpa [h0val] using hden j (Nat.zero_le _) hj) hKM
      simp only [validate_deployed_mode, validate_deployed_k, hBaseTrue, bind_tc_ok, ite_true,
        hout, hfl, hStrip, hshape, hkm_ok]
    | Sched era =>
      obtain ⟨_, hPin⟩ := hModeSuf
      have hera := hEra era rfl
      have hpin_ok : sched_pin_ok era (.Cons s1 tl_sub) = ok true := by
        rw [sched_pin_ok_iff era hera]
        exact congrArg ok hPin
      rw [validate_deployed_mode, validate_deployed_sched, hStrip, bind_tc_ok,
        hBaseTrue, bind_tc_ok, if_pos rfl, hpin_ok]
    | Lock =>
      obtain ⟨gO, _, hgOpt, hgO, _⟩ := hMode
      obtain ⟨gO', hgO', hLS⟩ := hModeSuf
      rw [hgOpt] at hgO'; injection hgO' with hgO'; subst gO'
      rw [validate_deployed_mode, validate_deployed_lock, hstO, bind_tc_ok, hgO, bind_tc_ok,
        hStrip, bind_tc_ok, hBaseTrue, bind_tc_ok, if_pos rfl, lockstep_from_iff n hn, hLS]

/-- **Converse**: if `cand` passes every non-clock check (`InRecvList`) and the
    chain `c_cand` it stands for satisfies `selCond` against `c_cur`, then
    `select_deployed_wire` accepts `cand` and returns `.CC cert sc` standing for `c_cand`. -/
theorem select_deployed_wire_accepts_of_selCond
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {Adm : MoltPetit.Model.Block → Prop}
    {cur : CertifiedChain} {cand : WireCertifiedChain}
    {c_cur c_cand : MoltPetit.Model.Chain}
    (hCur : StandsFor I crypto n q mode G sG cur c_cur)
    (hIn : InRecvList I crypto n q mode rosterGen G sG cand)
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    (hCandEq : cand = .WCC cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hCandSF : StandsFor I crypto n q mode G sG (.CC cert sc) c_cand)
    (hCond : MoltPetit.Model.selCond n.val delta.val now.val
      (toModelMode n.val rosterGen mode) (toModelBlock G) Adm c_cur c_cand) :
    select_deployed_wire I n delta now mode crypto cur cand = ok (.CC cert sc) := by
  subst hCandEq
  rw [select_deployed_wire_eq_wcc I n delta now mode crypto cur cert wsfx hBuild]
  have ⟨cert', wsfx', sc', hce, hwsfx_ne, hBuild', _⟩ := hIn.1
  injection hce with h1 h2; subst cert' wsfx'
  rw [hBuild] at hBuild'; injection hBuild' with h3; subst sc'
  have ⟨cert'', sc'', bs, tl, hcc, hStrip, hWF, _⟩ := hCandSF
  injection hcc with h4 h5; subst cert'' sc''
  have htlNe : tl ≠ .Nil := by
    rw [build_deployed_suffix] at hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    exact (build_signed_chain_from_wireBlocks I crypto wsfx _ _ sc tl hBuild hStrip).2 hwsfx_ne
  obtain ⟨st_cand, _, _, tipS_cand, tipH_cand, _, _, _, hst_cand, _, _,
      htipS_cand, htipH_cand, _, _, _, _, htipSlot_cand, _, hLen_cand, _, _⟩ :=
    standsFor_tip_eq hn hq hEra hG hSigG hCandSF
  have hVal : validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok true :=
    validate_deployed_mode_eq_true_of_wellFormed hn hnMax hq hNow hEra hG hSigG hWF hStrip htlNe
      hst_cand htipS_cand (by rw [htipSlot_cand]; exact hCond.2.2.2.2.1)
      (by rw [htipSlot_cand]; exact hCond.2.2.2.2.2.1)
  have hStart : startup_ok n delta now tipS_cand = ok true := by
    rw [startup_ok_iff]
    exact congrArg ok (decide_eq_true (by rw [htipSlot_cand]; exact hCond.2.2.2.2.2.2.1))
  have ⟨cur_cert, cur_sfx, _, _, hcur_eq, _⟩ := hCur
  subst cur
  obtain ⟨st_cur, _, _, tipS_cur, tipH_cur, _, _, _, hst_cur, _, _,
      htipS_cur, htipH_cur, _, _, _, _, htipSlot_cur, _, hLen_cur, _, _⟩ :=
    standsFor_tip_eq hn hq hEra hG hSigG hCur
  have hBetter : chain_better tipH_cur tipS_cur tipH_cand tipS_cand = ok true := by
    rw [chain_better_iff]
    refine congrArg ok (decide_eq_true ?_)
    have hlex := hCond.2.2.2.2.2.2.2
    omega
  rw [select_deployed, should_select_deployed]
  simp only [bind_tc_ok, hVal, ite_true, hst_cand, htipS_cand, htipH_cand, hStart,
    hst_cur, htipH_cur, htipS_cur, hBetter]

private lemma build_signed_chain_from_total_of_crypto {C : Type} {I : CryptoD C} {crypto : C}
    {n : U64} :
    ∀ (wsfx : WireSignedChain) (pid psig : Hash),
      WireSuffixCryptoTotal I crypto n pid psig wsfx →
      ∃ sc, build_signed_chain_from I crypto pid psig wsfx = ok sc ∧
        (1 ≤ n.val → ∃ v : Bool, sigs_ok I.CryptoInst n crypto sc = ok v)
  | .WNil, _, _, _ =>
    ⟨.SNil, by rw [build_signed_chain_from], fun _ => ⟨true, by rw [sigs_ok]⟩⟩
  | .WCons wb sig tl, pid, psig, ⟨id, hid, hsig, hrest⟩ => by
    obtain ⟨sc', hsc', hsigs'⟩ := build_signed_chain_from_total_of_crypto tl id sig hrest
    let bNew : Block :=
      { slot := wb.slot, height := wb.height, prev := some pid, id := id,
        contents_hash := wb.contents_hash, key_index := wb.key_index }
    refine ⟨.SCons bNew sig sc', ?_, ?_⟩
    · rw [build_signed_chain_from, hid, bind_tc_ok, hsc', bind_tc_ok]
    · intro hn
      obtain ⟨i, hi, _⟩ := u64_rem_tot (x := wb.slot) (y := n) (by omega)
      have hprod : producer_for_slot n wb.slot = ok i := by rw [producer_for_slot]; exact hi
      obtain ⟨k, hk, v, hv⟩ := hsig i hprod
      obtain ⟨v', hv'⟩ := hsigs' hn
      rw [sigs_ok, hprod, bind_tc_ok, hk, bind_tc_ok, hv, bind_tc_ok]
      cases v with
      | false => exact ⟨false, rfl⟩
      | true => exact ⟨v', hv'⟩

private lemma strip_sigs_total : ∀ (sc : SignedChain), ∃ tl : Chain, strip_sigs sc = ok tl
  | .SNil => ⟨.Nil, by rw [strip_sigs]⟩
  | .SCons b _ rest => by
    obtain ⟨tl', h'⟩ := strip_sigs_total rest
    exact ⟨.Cons b tl', by rw [strip_sigs, h', bind_tc_ok]⟩

private lemma sched_pin_ok_era_of_cons {era : U64} {b : Block} {tl : Chain}
    (h : sched_pin_ok era (.Cons b tl) = ok true) : 0 < era.val := by
  rw [sched_pin_ok] at h
  split_ifs at h with hera
  · scalar_tac
  · simp at h

private lemma select_deployed_wire_noop_of_not_nonClockOk_aux
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode}
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    (hTot : CryptoTotalOn I crypto n mode (.WCC cert wsfx))
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hN0 : I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs)
    (hFail : ¬ WireNonClockOk I crypto n q mode G sG (.WCC cert wsfx)) :
    validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok false := by
  obtain ⟨st, ts, bver, hst, hts, hver, hgen, _⟩ := hTot cert wsfx rfl
  obtain ⟨tl, hstrip⟩ := strip_sigs_total sc
  obtain ⟨st', ts', hst', hts', hids, _⟩ := build_deployed_suffix_ids_links I crypto hBuild hstrip
  rw [hst] at hst'; injection hst' with hst'; subst st'
  rw [hts] at hts'; injection hts' with hts'; subst ts'
  have hsigs : ∃ v : Bool, sigs_ok I.CryptoInst n crypto sc = ok v := by
    have hBuild' := hBuild
    rw [build_deployed_suffix, hst, bind_tc_ok, hts, bind_tc_ok] at hBuild'
    obtain ⟨st2, ts2, _, hst2, hts2, _, _, hSufTot⟩ := hTot cert wsfx rfl
    rw [hst] at hst2; injection hst2 with hst2; subst st2
    rw [hts] at hts2; injection hts2 with hts2; subst ts2
    obtain ⟨sc', hsc', hsigs'⟩ :=
      build_signed_chain_from_total_of_crypto wsfx (tipHashOfState st) ts hSufTot
    change build_signed_chain_from I crypto (tipHashOfState st) ts wsfx = ok sc at hBuild'
    rw [hBuild'] at hsc'; injection hsc' with hsc'; subst sc'
    exact hsigs' hn
  have hBaseTot : ∃ b : Bool,
      validate_deployed I n now delta 0#u64 crypto cert sc = ok b := by
    cases bver with
    | false =>
      rw [validate_deployed, hver]; simp
    | true =>
      obtain ⟨bs, hAtt⟩ := hN0 hver
      have hEra_noop : ∀ era, mode = .Sched era → 0 < era.val →
          stateView n.val st = MoltPetit.Model.claimView
            (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) ∧
          MoltPetit.Model.GroundedHistory n.val (DSigned I crypto n G) (toModelBlock G)
            (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
            ((G :: bs.map Prod.fst).map toModelBlock) := by
        intro era hmode hera
        subst hmode
        obtain ⟨stO, ts0, hstO, _, hAttS⟩ := hAtt
        rw [hst] at hstO; injection hstO with hstO; subst stO
        obtain ⟨_, hhistS, hview, _⟩ := attestsSched_history hn hq hera hG hSigG hAttS
        exact ⟨hview, ⟨hhistS.valid, hhistS.head, hhistS.tip, hhistS.tail_eq, hhistS.len_eq,
          fun B hB => (hhistS.signed B hB).elim (Or.inl ·) (fun h => Or.inr h.1)⟩⟩
      have hStView : ∃ (cl₀ : MoltPetit.Model.CertClaim),
          stateView n.val st = MoltPetit.Model.claimView cl₀ ∧
          MoltPetit.Model.GroundedHistory n.val (DSigned I crypto n G) (toModelBlock G)
            cl₀ ((G :: bs.map Prod.fst).map toModelBlock) := by
        obtain ⟨stO, ts0, hstO, _, hAttBody⟩ := hAtt
        rw [hst] at hstO; injection hstO with hstO; subst stO
        cases mode with
        | Plain =>
          obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hAttBody
          exact ⟨_, hview, hhist⟩
        | KeyMono =>
          obtain ⟨_, _, hAttK⟩ := hAttBody
          obtain ⟨_, hhist, _, hview⟩ := attestsK_history hn hq hG hSigG hAttK
          exact ⟨_, hview, hhist⟩
        | Sched era =>
          by_cases hera : 0 < era.val
          · exact ⟨_, hEra_noop era rfl hera⟩
          · -- Even if era = 0, FoldSchedOut implies FoldCoreOut!
            have hFoldCore := foldSchedOut_to_coreOut hAttBody.2
            obtain ⟨_, hhist, hview⟩ :=
              attestsCore_history hn hq hG hSigG ⟨hAttBody.1, hFoldCore⟩
            exact ⟨_, hview, hhist⟩
        | Lock =>
          obtain ⟨_, _, hAttL⟩ := hAttBody
          obtain ⟨_, _, hhist, hview⟩ := attestsLock_history hn hq hG hSigG hAttL
          exact ⟨_, hview, hhist⟩
      obtain ⟨cl₀, hview, hhist⟩ := hStView
      have hpref_height : st.tip_height.val ≤ st.tip_slot.val := by
        obtain ⟨t, ht, _, htS, htH⟩ := hhist.tip
        have hV := MoltPetit.Model.validChain_sound hhist.valid
        have hAt := MoltPetit.Model.blockAt_getLast ht
        have htSeq := hV.1 hAt
        have h0 := hhist.head
        have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
        have hgap := MoltPetit.Model.slot_ge_of_height_gap hV.2.1 h0 hAt (by omega)
        have hcl_h : st.tip_height.val = cl₀.tipHeight := congrArg (fun v => v.2.2.1) hview
        have hcl_s : st.tip_slot.val = cl₀.tipSlot := congrArg (fun v => v.2.1) hview
        rw [hGslot] at hgap; omega
      cases htl_c : tl with
      | Nil =>
        rw [validate_deployed]
        obtain ⟨tip, htip, _⟩ := tip_slot_from_total .Nil st.tip_slot
        have his : is_nil .Nil = ok true := by rw [is_nil]
        simp only [bind_tc_ok, hver, ite_true, hst, hstrip, htl_c, his, htip, ite_false]
        exact ⟨false, rfl⟩
      | Cons s1 tl_sub =>
        obtain ⟨vsig, hvsig⟩ := hsigs
        obtain ⟨tip, htip, _⟩ := tip_slot_from_total (.Cons s1 tl_sub) st.tip_slot
        have his : is_nil (.Cons s1 tl_sub) = ok false := by rw [is_nil]
        rw [validate_deployed]
        simp only [bind_tc_ok, hver, ite_true, hst, hstrip, htl_c, his, htip, Bool.not_false,
          ite_true]
        rw [hvsig, bind_tc_ok]
        cases vsig with
        | false => exact ⟨false, rfl⟩
        | true =>
          simp only [ite_true, hts, bind_tc_ok, hids]
          by_cases hfut : now < tip
          · have hfut_ok : future_ok now 0#u64 tip = ok false := by
              obtain ⟨i, hi, hiv⟩ := u64_sub_ok (x := tip) (y := now) (by scalar_tac)
              rw [future_ok, if_neg (by scalar_tac), hi, bind_tc_ok]
              have hlt : ¬ (i ≤ 0#u64) := by scalar_tac
              simp [hlt]
            simp only [hfut_ok, Bool.false_eq_true, ite_false]
            exact ⟨false, rfl⟩
          · have hTipLeNow : tip.val ≤ now.val := by scalar_tac
            have hfut_ok : future_ok now 0#u64 tip = ok true := by
              rw [future_ok, if_pos (by scalar_tac)]
            simp only [hfut_ok, ite_true]
            by_cases hlt_s1 : st.tip_slot < s1.slot
            · have hstH_ov : st.tip_height.val + 1 ≤ U64.max := by
                have hs1_max : s1.slot.val ≤ U64.max := by scalar_tac
                have hlt_v : st.tip_slot.val < s1.slot.val := by scalar_tac
                omega
              have hltc_rw := links_to_claim_iff
                { tip_slot := st.tip_slot
                  tip_height := st.tip_height
                  tip_id :=
                    { a := st.tip_id.a, b := st.tip_id.b
                      c := st.tip_id.c, d := st.tip_id.d }
                  tail := .Nil } s1 hstH_ov
              rw [hltc_rw]
              change ∃ b, (do
                let (stripped1, links) ← do
                  let b5 := decide (s1.height.val = st.tip_height.val + 1 ∧
                    st.tip_slot.val < s1.slot.val ∧
                    s1.prev.map hashToNat = some (hashToNat (tipHashOfState st)))
                  let b6 ← if b5 = true then links_from s1 tl_sub else ok false
                  ok (Chain.Cons s1 tl_sub, b6)
                if links = true then do
                  let cl ← claim_of_state n st
                  let b5 ← validate_suffix n cl stripped1
                  if b5 = true then recent_ok now delta tip else ok false
                else ok false) = ok b
              by_cases hltc_b : s1.height.val = st.tip_height.val + 1 ∧
                  st.tip_slot.val < s1.slot.val ∧
                  s1.prev.map hashToNat = some (hashToNat (tipHashOfState st))
              · have hdec : decide (s1.height.val = st.tip_height.val + 1 ∧
                    st.tip_slot.val < s1.slot.val ∧
                    s1.prev.map hashToNat = some (hashToNat (tipHashOfState st))) = true :=
                  decide_eq_true hltc_b
                simp only [hdec, bind_tc_ok, ite_true]
                have hs1_le : s1.height.val ≤ s1.slot.val := by omega
                rw [links_from_iff_guarded tl_sub s1 hs1_le]
                simp only [bind_tc_ok]
                by_cases hLinks : MoltPetit.Model.linksOk
                    (toModelBlock s1 :: toModelChain tl_sub) = true
                · simp only [hLinks, ite_true]
                  have htip_rw : tip_slot_from st.tip_slot (.Cons s1 tl_sub) =
                      tip_slot_from s1.slot tl_sub := by rw [tip_slot_from]
                  have htip' : tip_slot_from s1.slot tl_sub = ok tip := by rwa [← htip_rw]
                  obtain ⟨sTip, hTipS, htipS_val⟩ :=
                    tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip'
                  have hBounds := linksOk_length_and_bounds
                    (toModelChain tl_sub) (toModelBlock s1) hLinks
                  have hAllLeTip : ∀ b ∈ toModelBlock s1 :: toModelChain tl_sub,
                      b.slot ≤ tip.val := by
                    intro b hb
                    have := (hBounds.1 b hb).2
                    have htd : MoltPetit.Model.tipSlotD
                        (toModelBlock s1 :: toModelChain tl_sub) = sTip.slot := by
                      simp [MoltPetit.Model.tipSlotD, hTipS]
                    omega
                  have hcl_slot_lt : st.tip_slot.val < tip.val := by
                    have h1 : (toModelBlock s1).slot ≤ tip.val :=
                      hAllLeTip (toModelBlock s1) (by simp)
                    change s1.slot.val ≤ tip.val at h1
                    have hlt_v : st.tip_slot.val < s1.slot.val := hltc_b.2.1
                    omega
                  obtain ⟨cl, hcl⟩ := claim_of_state_total n st (by scalar_tac)
                  have hcl_cv : MoltPetit.Model.claimView (toModelClaim cl) =
                      stateView n.val st := claim_of_state_sound hcl
                  have hSufOv : SuffixNoOverflow n (toModelClaim cl)
                      (toModelSignedChain sc) := by
                    have hPrefV := MoltPetit.Model.validChain_sound hhist.valid
                    have hTailSlotMap : (toModelClaim cl).tail.map (·.slot) =
                        cl₀.tail.map (·.slot) :=
                      congrArg (fun v => v.2.2.2) (hcl_cv.trans hview)
                    have hTailSlotsLe : ∀ b ∈ (toModelClaim cl).tail,
                        b.slot ≤ cl₀.tipSlot := by
                      intro b hb
                      have hmem : b.slot ∈ cl₀.tail.map (·.slot) := by
                        rw [← hTailSlotMap]; exact List.mem_map_of_mem hb
                      rw [List.mem_map] at hmem
                      obtain ⟨b0, hb0, hb0s⟩ := hmem
                      rw [hhist.tail_eq, List.mem_filter] at hb0
                      obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
                      have := MoltPetit.Model.slot_le_tip_of_mem hPrefV.2.1 ht hb0.1
                      omega
                    have hTailLen : (toModelClaim cl).tail.length ≤ cl₀.tipSlot + 1 := by
                      have h1 : (toModelClaim cl).tail.length = cl₀.tail.length := by
                        have := congrArg List.length hTailSlotMap; simpa using this
                      rw [h1]
                      have hle_p : cl₀.tail.length ≤
                          ((G :: bs.map Prod.fst).map toModelBlock).length := by
                        rw [hhist.tail_eq]; exact List.length_filter_le _ _
                      obtain ⟨t, ht, _, htS, _⟩ := hhist.tip
                      have hAt := MoltPetit.Model.blockAt_getLast ht
                      have h0 := hhist.head
                      have hGslot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
                      have hgap := MoltPetit.Model.slot_ge_of_height_gap hPrefV.2.1 h0 hAt
                        (by have := ((G :: bs.map Prod.fst).map toModelBlock).length; omega)
                      rw [hGslot, htS] at hgap
                      have hne : ((G :: bs.map Prod.fst).map toModelBlock) ≠ [] := by simp
                      have hpos : 1 ≤ ((G :: bs.map Prod.fst).map toModelBlock).length :=
                        Nat.pos_of_ne_zero (fun h => hne (List.length_eq_zero_iff.mp h))
                      omega
                    have hcl₀_s : cl₀.tipSlot = st.tip_slot.val :=
                      congrArg (fun v => v.2.1) hview.symm
                    have hcl_s : cl.tip_slot.val = st.tip_slot.val :=
                      congrArg (fun v => v.2.1) hcl_cv
                    have hcl_h : cl.tip_height.val = st.tip_height.val :=
                      congrArg (fun v => v.2.2.1) hcl_cv
                    have hstrip_c : strip_sigs sc = ok (.Cons s1 tl_sub) := by
                      rw [hstrip, htl_c]
                    have hSufLen : (toModelSignedChain sc).length ≤ tip.val - st.tip_slot.val := by
                      rw [strip_sigs_length_eq sc (.Cons s1 tl_sub) hstrip_c, toModelChain_cons]
                      have htd : MoltPetit.Model.tipSlotD
                          (toModelBlock s1 :: toModelChain tl_sub) = sTip.slot := by
                        simp [MoltPetit.Model.tipSlotD, hTipS]
                      have h3 := hBounds.2.2
                      rw [htd] at h3
                      simp only [List.length_cons] at h3 ⊢
                      dsimp [toModelBlock] at h3
                      have hlt_v : st.tip_slot.val < s1.slot.val := hltc_b.2.1
                      have h1 : (toModelBlock s1).slot ≤ tip.val := hAllLeTip (toModelBlock s1) (by simp)
                      change s1.slot.val ≤ tip.val at h1
                      omega
                    dsimp [toModelClaim] at hTailLen
                    refine ⟨by dsimp [toModelClaim]; omega, by dsimp [toModelClaim]; omega,
                      by dsimp [toModelClaim]; omega, ?_, ?_⟩
                    · intro b hb; have := hTailSlotsLe b hb; omega
                    · intro sb hsb
                      have hmem := mem_toModelSignedChain_mem_chain sc (.Cons s1 tl_sub) sb
                        hstrip_c hsb
                      rw [toModelChain_cons] at hmem
                      have hsle := hAllLeTip sb.block hmem
                      have hhle : sb.block.height ≤ sb.block.slot := by
                        have h1 := (hBounds.2.1 sb.block hmem).2
                        have h2 := hBounds.1 sb.block hmem
                        have hs1_m : (toModelBlock s1).height ≤ (toModelBlock s1).slot := hs1_le
                        omega
                      omega
                  have hstrip_c : strip_sigs sc = ok (.Cons s1 tl_sub) := by
                    rw [hstrip, htl_c]
                  have hvs_eq := validate_suffix_eq hn hnMax
                    (strip_sigs_model_eq sc (.Cons s1 tl_sub) hstrip_c) hSufOv
                  obtain ⟨vsb, hvsb⟩ : ∃ b, validate_suffix n cl (.Cons s1 tl_sub) = ok b :=
                    ⟨_, hvs_eq⟩
                  dsimp
                  simp only [hcl, hvsb, if_pos rfl, bind_tc_ok]
                  cases vsb with
                  | false => exact ⟨false, rfl⟩
                  | true =>
                    dsimp
                    obtain ⟨rb, hrb⟩ : ∃ rb, recent_ok now delta tip = ok rb := by
                      rw [recent_ok]
                      by_cases hle : now ≤ tip
                      · exact ⟨true, by simp [hle]⟩
                      · obtain ⟨i, hi, _⟩ := u64_sub_ok (x := now) (y := tip) (by scalar_tac)
                        exact ⟨decide (i ≤ delta), by simp [hle, hi]⟩
                    exact ⟨rb, hrb⟩
                · exact ⟨false, by simp [hLinks]⟩
              · have hdec : decide (s1.height.val = st.tip_height.val + 1 ∧
                    st.tip_slot.val < s1.slot.val ∧
                    s1.prev.map hashToNat = some (hashToNat (tipHashOfState st))) = false :=
                  decide_eq_false hltc_b
                refine ⟨false, ?_⟩
                simp only [hdec, Bool.false_eq_true, ite_false, bind_tc_ok]
                change (if false = true then do
                    let cl ← claim_of_state n st
                    let b5 ← validate_suffix n cl (Chain.Cons s1 tl_sub)
                    if b5 = true then recent_ok now delta tip else ok false
                  else ok false) = ok false
                simp only [Bool.false_eq_true, ite_false]
            · have hlt_s1_val : ¬ (st.tip_slot.val < s1.slot.val) := by scalar_tac
              have hltc_false : links_to_claim
                  { tip_slot := st.tip_slot
                    tip_height := st.tip_height
                    tip_id :=
                      { a := st.tip_id.a, b := st.tip_id.b
                        c := st.tip_id.c, d := st.tip_id.d }
                    tail := .Nil } s1 = ok false := by
                rw [links_to_claim]
                cases hp : s1.prev with
                | none => simp [hp, hlt_s1, hlt_s1_val]
                | some p => simp [hp, hlt_s1, hlt_s1_val, molt_petit.hash_eq]; split_ifs <;> rfl
              rw [hltc_false]
              exact ⟨false, by simp⟩
  obtain ⟨bBase, hbBase⟩ := hBaseTot
  have hModeTot : ∃ bMode : Bool,
      validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok bMode := by
    cases mode with
    | Plain => exact ⟨bBase, by rw [validate_deployed_mode]; exact hbBase⟩
    | KeyMono =>
      rw [validate_deployed_mode, validate_deployed_k, hbBase, bind_tc_ok]
      cases bBase with
      | false => exact ⟨false, rfl⟩
      | true =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hver_true, _⟩ :=
          validate_deployed_sound hbBase
        obtain ⟨bs, hAtt⟩ := hN0 hver_true
        obtain ⟨stO, _, hstO, _, out, hout, hAttK⟩ := hAtt
        have hlen : floorsLen out = n.val :=
          foldKOut_floorsLen hn (floorsLen_initFloors n.val G.key_index) hAttK.2
        obtain ⟨fl, hfl, hsh, _⟩ := floors_of_state_spec out 0#u64 n (by simp [hlen])
        have hshape : floors_shape_ok n fl = ok true := by rw [floors_shape_ok]; exact hsh
        obtain ⟨bKM, hbKM⟩ := key_mono_from_total hn tl fl
        exact ⟨bKM, by simp [hout, hfl, hstrip, hshape, hbKM]⟩
    | Sched era =>
      rw [validate_deployed_mode, validate_deployed_sched, hstrip, bind_tc_ok, hbBase, bind_tc_ok]
      cases bBase with
      | false => exact ⟨false, rfl⟩
      | true => exact sched_pin_ok_total era tl
    | Lock =>
      obtain ⟨g, hg⟩ := hgen rfl
      rw [validate_deployed_mode, validate_deployed_lock, hst, bind_tc_ok, hg, bind_tc_ok,
        hstrip, bind_tc_ok, hbBase, bind_tc_ok]
      cases bBase with
      | false => exact ⟨false, rfl⟩
      | true =>
        rw [lockstep_from_iff n hn]
        exact ⟨_, rfl⟩
  obtain ⟨bMode, hbMode⟩ := hModeTot
  cases bMode with
  | false => exact hbMode
  | true =>
    exfalso
    apply hFail
    have hBase := validate_deployed_mode_to_base hbMode
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hver_true, _⟩ :=
      validate_deployed_sound hBase
    obtain ⟨bs, hAtt⟩ := hN0 hver_true
    have hEra_mode : ∀ era, mode = .Sched era → 0 < era.val := by
      intro era hm
      subst hm
      rw [validate_deployed_mode] at hbMode
      obtain ⟨_, stripped', hstrip', hpin⟩ := validate_deployed_sched_sound hbMode
      obtain ⟨_, _, stripped'', _, s1, tl_sub, _, _, _, hstrip'', hcons, _⟩ :=
        validate_deployed_sound hBase
      rw [hstrip'] at hstrip''; injection hstrip'' with hs
      rw [← hs] at hcons
      rw [hcons] at hpin
      exact sched_pin_ok_era_of_cons hpin
    have hWF := wellFormedWith_of_validate_deployed_mode hn hq hEra_mode hG hSigG hAtt hbMode
    have hwsfx_ne : wsfx ≠ .WNil := by
      intro hnil
      subst hnil
      rw [build_deployed_suffix, hst, bind_tc_ok, hts, bind_tc_ok, build_signed_chain_from]
        at hBuild
      injection hBuild with hsc; subst hsc
      obtain ⟨_, _, stripped', _, s1, tl_sub, _, _, _, hstrip', hcons, _⟩ :=
        validate_deployed_sound hBase
      rw [strip_sigs] at hstrip'
      injection hstrip' with hnil2
      rw [← hnil2] at hcons
      cases hcons
    exact ⟨cert, wsfx, sc, rfl, hwsfx_ne, hBuild, bs, hWF⟩

/-- **No-op for failing pairs**: if `cand` fails any non-clock check of
    `select_deployed_wire` (`¬ WireNonClockOk`), then `select_deployed_wire` returns `ok cur`
    (even when `cand` contains a block from the far future). -/
theorem select_deployed_wire_noop_of_not_nonClockOk
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode}
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cur : CertifiedChain} {cand : WireCertifiedChain}
    (hTot : CryptoTotalOn I crypto n mode cand)
    (hN0 : ∀ cert wsfx, cand = .WCC cert wsfx →
      I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs)
    (hFail : ¬ WireNonClockOk I crypto n q mode G sG cand) :
    select_deployed_wire I n delta now mode crypto cur cand = ok cur := by
  cases cand with
  | WInvalid => exact select_deployed_wire_eq_invalid I n delta now mode crypto cur
  | WCC cert wsfx =>
    obtain ⟨st, ts, bver, hst, hts, hver, hgen, hSufTot⟩ := hTot cert wsfx rfl
    obtain ⟨sc, hsc, _⟩ := build_signed_chain_from_total_of_crypto wsfx (tipHashOfState st) ts hSufTot
    have hBuild : build_deployed_suffix I crypto cert wsfx = ok sc := by
      rw [build_deployed_suffix, hst, bind_tc_ok, hts, bind_tc_ok]; exact hsc
    have hValFalse := select_deployed_wire_noop_of_not_nonClockOk_aux (delta := delta) (now := now)
      hn hnMax hq hNow hG hSigG hTot hBuild (hN0 cert wsfx rfl) hFail
    rw [select_deployed_wire_eq_wcc I n delta now mode crypto cur cert wsfx hBuild]
    rw [select_deployed, should_select_deployed, hValFalse]
    simp

/-- Correspondence between a received list of `WireCertifiedChain`s, the attested prefix
    witnesses `bss` for kept candidates, and the filtered model chain list `recv`: each
    candidate either passes `InRecvList` and contributes the chain `fullChain G bs tl`
    witnessed by its `bs`, or fails `WireNonClockOk` and is dropped.
    In `.Lock` mode, `cands` is the suffix-roster-filtered list produced by `select_node_wire`
    (candidates passing `WireNonClockOk` but failing `WireMode3SuffixOk` are already
    removed by `select_node_wire`). -/
inductive RecvPairsRel {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (rosterGen : Nat → Nat) (G : Block) (sG : Hash) :
    List WireCertifiedChain → List (Option (List (Block × Hash))) →
      List MoltPetit.Model.Chain → Prop
  | nil : RecvPairsRel I crypto n q mode rosterGen G sG [] [] []
  | keep {cand bs c cands bss recv} :
      InRecvList I crypto n q mode rosterGen G sG cand →
      (∃ cert wsfx sc tl, cand = .WCC cert wsfx ∧
        build_deployed_suffix I crypto cert wsfx = ok sc ∧
        strip_sigs sc = ok tl ∧
        WellFormedWith I crypto n q mode G sG bs (.CC cert sc) ∧
        c = fullChain G bs tl) →
      RecvPairsRel I crypto n q mode rosterGen G sG cands bss recv →
      RecvPairsRel I crypto n q mode rosterGen G sG
        (cand :: cands) (some bs :: bss) (c :: recv)
  | drop {cand cands bss recv} :
      ¬ WireNonClockOk I crypto n q mode G sG cand →
      RecvPairsRel I crypto n q mode rosterGen G sG cands bss recv →
      RecvPairsRel I crypto n q mode rosterGen G sG
        (cand :: cands) (none :: bss) recv

private lemma select_deployed_wire_total_of_standsFor
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cur : CertifiedChain} {cand : WireCertifiedChain}
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {bs : List (Block × Hash)} {c_cur : MoltPetit.Model.Chain}
    (hCandEq : cand = .WCC cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc))
    (hCur : StandsFor I crypto n q mode G sG cur c_cur) :
    ∃ res : CertifiedChain,
      select_deployed_wire I n delta now mode crypto cur cand = ok res := by
  subst hCandEq
  rw [select_deployed_wire_eq_wcc I n delta now mode crypto cur cert wsfx hBuild]
  obtain ⟨bMode, hbMode⟩ :=
    validate_deployed_mode_total_of_wellFormed hn hnMax hq hNow hEra hG hSigG hWF
  rw [select_deployed, should_select_deployed, hbMode, bind_tc_ok]
  cases bMode with
  | false => exact ⟨cur, rfl⟩
  | true =>
    obtain ⟨c_cand, hCandSF⟩ := standsFor_exists_of_wellFormed ⟨bs, hWF⟩
    obtain ⟨st_cand, _, _, tipS_cand, tipH_cand, _, _, _, hst_cand, _, _,
        htipS_cand, htipH_cand, _, _, _, _, _, _, _, _, _⟩ :=
      standsFor_tip_eq hn hq hEra hG hSigG hCandSF
    have ⟨cur_cert, cur_sfx, _, _, hcur_eq, _⟩ := hCur
    subst cur
    obtain ⟨st_cur, _, _, tipS_cur, tipH_cur, _, _, _, hst_cur, _, _,
        htipS_cur, htipH_cur, _, _, _, _, _, _, _, _, _⟩ :=
      standsFor_tip_eq hn hq hEra hG hSigG hCur
    simp only [hst_cand, bind_tc_ok, htipS_cand, htipH_cand, startup_ok_iff]
    by_cases hst_b : (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ tipS_cand.val)
    · have hst_dec : decide (3 ≤ delta.val + 1 → n.val ≤ now.val →
          n.val - 1 ≤ tipS_cand.val) = true := decide_eq_true hst_b
      simp only [hst_dec, ite_true, hst_cur, bind_tc_ok, htipH_cur, htipS_cur, chain_better_iff]
      split_ifs
      · exact ⟨.CC cert sc, rfl⟩
      · exact ⟨.CC cur_cert cur_sfx, rfl⟩
    · have hst_dec : decide (3 ≤ delta.val + 1 → n.val ≤ now.val →
          n.val - 1 ≤ tipS_cand.val) = false := decide_eq_false hst_b
      simp only [hst_dec, Bool.false_eq_true, ite_false]
      exact ⟨.CC cur_cert cur_sfx, rfl⟩

/-- **Fold simulation**: folding `select_deployed_wire` over `cands` starting
    from `cur` (standing for `c_cur`) succeeds and yields a well-formed pair standing for
    `recv.foldl (MoltPetit.Model.sel ...) c_cur`. (In `.Lock` mode, `cands` is the
    suffix-roster-filtered list produced by `select_node_wire`.) -/
theorem select_deployed_wire_foldlM_equiv
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max) (hq : quorum n = ok q)
    (hNow : now.val + 1 + n.val ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cands : List WireCertifiedChain} {bss : List (Option (List (Block × Hash)))}
    {recv : List MoltPetit.Model.Chain}
    (hTot : ∀ cand ∈ cands, CryptoTotalOn I crypto n mode cand)
    (hN0 : ∀ cert wsfx, .WCC cert wsfx ∈ cands →
      I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs)
    {Adm : MoltPetit.Model.Block → Prop}
    (hAdm : ∀ B, B ≠ toModelBlock G → B.slot ≤ now.val → DSigned I crypto n G B → Adm B)
    (hRel : RecvPairsRel I crypto n q mode rosterGen G sG cands bss recv)
    (hPrefixRoster : mode = .Lock → ∀ p ∈ cands.zip bss, ∀ cert wsfx sc bs,
      p = (.WCC cert wsfx, some bs) →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
      WireMode3SuffixOk n .Lock rosterGen (.WCC cert wsfx) →
      Mode3PrefixRosterOk n G bs rosterGen)
    {cur : CertifiedChain} {c_cur : MoltPetit.Model.Chain}
    (hCur : StandsFor I crypto n q mode G sG cur c_cur) :
    ∃ res : CertifiedChain,
      cands.foldlM (select_deployed_wire I n delta now mode crypto) cur = ok res ∧
      StandsFor I crypto n q mode G sG res
        (recv.foldl (MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock G) Adm) c_cur) := by
  induction hRel generalizing cur c_cur with
  | nil =>
    exact ⟨cur, rfl, hCur⟩
  | @keep cand bs c cands bss recv hIn hKeep hRest ih =>
    obtain ⟨cert, wsfx, sc, tl, hCandEq, hBuild, hStrip, hWF, hEqC⟩ := hKeep
    have hCandSF : StandsFor I crypto n q mode G sG (.CC cert sc) c :=
      ⟨cert, sc, bs, tl, rfl, hStrip, hWF, hEqC⟩
    have hTot_rest : ∀ cand' ∈ cands, CryptoTotalOn I crypto n mode cand' :=
      fun cand' hc => hTot cand' (List.mem_cons_of_mem _ hc)
    have hN0_rest : ∀ cert' wsfx', .WCC cert' wsfx' ∈ cands →
        I.CryptoInst.cert_verify crypto cert' = ok true →
        ∃ bs', AttestsMode I crypto n q mode G sG cert' bs' :=
      fun cert' wsfx' hc => hN0 cert' wsfx' (List.mem_cons_of_mem _ hc)
    have hPref_rest : mode = .Lock → ∀ p ∈ cands.zip bss, ∀ cert' wsfx' sc' bs',
        p = (.WCC cert' wsfx', some bs') →
        build_deployed_suffix I crypto cert' wsfx' = ok sc' →
        validate_deployed_lock I n now delta 0#u64 crypto cert' sc' = ok true →
        WireMode3SuffixOk n .Lock rosterGen (.WCC cert' wsfx') →
        Mode3PrefixRosterOk n G bs' rosterGen :=
      fun hm p hp => hPrefixRoster hm p (by simp [List.zip_cons_cons, hp])
    by_cases hCond : MoltPetit.Model.selCond n.val delta.val now.val
        (toModelMode n.val rosterGen mode) (toModelBlock G) Adm c_cur c
    · have hStep := select_deployed_wire_accepts_of_selCond hn hnMax hq hNow hEra hG hSigG hCur
        hIn hCandEq hBuild hCandSF hCond
      obtain ⟨res, hFold, hRes⟩ := ih hTot_rest hN0_rest hPref_rest hCandSF
      refine ⟨res, ?_, ?_⟩
      · simp only [List.foldlM_cons, hStep, bind_tc_ok]
        exact hFold
      · simp only [List.foldl_cons, MoltPetit.Model.sel, if_pos hCond]
        exact hRes
    · obtain ⟨stepRes, hStep⟩ := select_deployed_wire_total_of_standsFor hn hnMax hq hNow hEra
        hG hSigG hCandEq hBuild hWF hCur
      have hStepEq : stepRes = cur := by
        by_contra hNe
        have hSelCond := select_deployed_wire_accepted_selCond_of_standsFor hn hq hEra hG hSigG hAdm
          hCandEq hBuild hStrip hWF hEqC (fun hm => hm ▸ hIn.2)
          (fun hm hval => hPrefixRoster hm (.WCC cert wsfx, some bs)
            (by rw [← hCandEq]; simp [List.zip_cons_cons]) cert wsfx sc bs rfl hBuild hval
            (hm ▸ hCandEq ▸ hIn.2))
          hCur
          (by
            rcases select_deployed_wire_sound hStep with
              rfl | ⟨cert', wsfx', sc', _, _, _, _, _, hc', hb', hr', _⟩
            · exact absurd rfl hNe
            · rw [hCandEq] at hc'; injection hc' with hc1 hc2; subst cert' wsfx'
              rw [hBuild] at hb'; injection hb' with hb'; subst sc'
              subst stepRes; exact hStep)
          (by
            intro hEq
            rcases select_deployed_wire_sound hStep with
              rfl | ⟨cert', wsfx', sc', _, _, _, _, _, hc', hb', hr', _⟩
            · exact absurd rfl hNe
            · rw [hCandEq] at hc'; injection hc' with hc1 hc2; subst cert' wsfx'
              rw [hBuild] at hb'; injection hb' with hb'; subst sc'
              subst stepRes; exact hNe hEq)
        exact hCond hSelCond
      subst stepRes
      obtain ⟨res, hFold, hRes⟩ := ih hTot_rest hN0_rest hPref_rest hCur
      refine ⟨res, ?_, ?_⟩
      · simp only [List.foldlM_cons, hStep, bind_tc_ok]
        exact hFold
      · simp only [List.foldl_cons, MoltPetit.Model.sel, if_neg hCond]
        exact hRes
  | @drop cand cands bss recv hFail hRest ih =>
    have hStep : select_deployed_wire I n delta now mode crypto cur cand = ok cur :=
      select_deployed_wire_noop_of_not_nonClockOk hn hnMax hq hNow hG hSigG
        (hTot cand (by simp))
        (fun cert wsfx hc => hN0 cert wsfx (by rw [← hc]; simp))
        hFail
    have hTot_rest : ∀ cand' ∈ cands, CryptoTotalOn I crypto n mode cand' :=
      fun cand' hc => hTot cand' (List.mem_cons_of_mem _ hc)
    have hN0_rest : ∀ cert' wsfx', .WCC cert' wsfx' ∈ cands →
        I.CryptoInst.cert_verify crypto cert' = ok true →
        ∃ bs', AttestsMode I crypto n q mode G sG cert' bs' :=
      fun cert' wsfx' hc => hN0 cert' wsfx' (List.mem_cons_of_mem _ hc)
    have hPref_rest : mode = .Lock → ∀ p ∈ cands.zip bss, ∀ cert' wsfx' sc' bs',
        p = (.WCC cert' wsfx', some bs') →
        build_deployed_suffix I crypto cert' wsfx' = ok sc' →
        validate_deployed_lock I n now delta 0#u64 crypto cert' sc' = ok true →
        WireMode3SuffixOk n .Lock rosterGen (.WCC cert' wsfx') →
        Mode3PrefixRosterOk n G bs' rosterGen :=
      fun hm p hp => hPrefixRoster hm p (by simp [List.zip_cons_cons, hp])
    obtain ⟨res, hFold, hRes⟩ := ih hTot_rest hN0_rest hPref_rest hCur
    refine ⟨res, ?_, hRes⟩
    simp only [List.foldlM_cons, hStep, bind_tc_ok]
    exact hFold

/-! ## `N7` discharges the mode-3 prefix roster duty -/

/-- Under `N7` (together with `N1`, `N3`, signing-box custody `X0`–`X5`, and the
    clock/order/id/availability premises, with `Adm` cut to `slot ≤ H` and `log` cut to real
    slots `≤ H + 1`), any mode-3 pair accepted by `validate_deployed_lock` at `now ≤ H`
    (with `lead = 0#u64`) whose suffix uses `rosterGen` satisfies `Mode3PrefixRosterOk`
    for its attested history `bs` (every block behind its certificate uses `rosterGen`). -/
theorem mode3_prefix_roster_of_N7
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta now : U64}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {H : Nat} (hNowH : now.val ≤ H)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hGki : G.key_index = 0#u64)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {rosterGen : Nat → Nat} (hRoster0 : rosterGen 0 = 0)
    -- `STAY` + `X4` clock, tick, order, and id-injectivity premises
    {Owner : Type} (ownerOf : Nat → Option Owner)
    (boxEntry : Owner → Nat → Option MoltPetit.Model.Block)
    (pre : Owner → Nat → Nat)
    {exposed : MoltPetit.Model.Exposure} {log : MoltPetit.Model.TimedLog}
    {K σ_t δ_t d_net σ ℓ p φ : Nat}
    (hT : σ_t + δ_t + d_net + 1 ≤ K)
    (hPreLo : ∀ (owner : Owner) (s : Nat), 1 ≤ s → s ≤ H → s * K ≤ pre owner s + σ_t)
    (hPreHi : ∀ (owner : Owner) (s : Nat), 1 ≤ s → s ≤ H → pre owner s ≤ s * K + δ_t)
    (hIdInj : ∀ ⦃B B' : MoltPetit.Model.Block⦄,
      MoltPetit.Model.AvailableAt log (toModelBlock G) B (H + 1) →
      MoltPetit.Model.AvailableAt log (toModelBlock G) B' (H + 1) →
      (B = toModelBlock G ∨ (DSigned I crypto n G B ∧ B.slot ≤ H)) →
      (B' = toModelBlock G ∨ (DSigned I crypto n G B' ∧ B'.slot ≤ H)) →
      B.id = B'.id → B = B')
    (hChainOrder : ∀ ⦃r : Nat⦄ ⦃B C : MoltPetit.Model.Block⦄, r ≤ H + 1 →
      B ∈ log r → DSigned I crypto n G B → B.slot ≤ H →
      MoltPetit.Model.AvailableAt log (toModelBlock G) C (H + 1) →
      (C = toModelBlock G ∨ (DSigned I crypto n G C ∧ C.slot ≤ H)) →
      B.prev = some C.id → MoltPetit.Model.AvailableAt log (toModelBlock G) C r)
    -- `N3` (custody) + `X4` (sealing window `[pre, pre + d_net]`) + `X0`–`X5` (unique box)
    (hN3 : ∀ ⦃r : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r ≤ H + 1 → B.slot ≤ H →
      B ≠ toModelBlock G → B ∈ log r → DSigned I crypto n G B →
      B.keyIndex = rosterGen (B.slot / n.val) → ¬ exposed B.slot r →
      1 ≤ B.slot ∧ ∃ (owner : Owner) (τ : Nat),
        ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some owner ∧
        boxEntry owner B.slot = some B ∧
        τ / K = r ∧ pre owner B.slot ≤ τ ∧ τ ≤ pre owner B.slot + d_net)
    -- `N7` (mode-3 budget, honest-version rule, and exposure link)
    {rentedAt Stolen : Nat → Nat → Prop}
    (hSigma : σ_t ≤ σ * K)
    (hPhi : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.LockstepTheftBudget n.val rosterGen ℓ p rentedAt Stolen)
    (hLookback : 2 * n.val - 1 + σ ≤ ℓ)
    (hPushback : n.val + φ ≤ p + 1)
    (hRotHonest : ∀ ⦃r : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r ≤ H + 1 → B.slot ≤ H →
      B ≠ toModelBlock G → B ∈ log r → DSigned I crypto n G B →
      ¬ rentedAt (MoltPetit.Model.producerForSlot n.val B.slot) r →
      ¬ Stolen (MoltPetit.Model.producerForSlot n.val B.slot) B.keyIndex →
      B.keyIndex = rosterGen (B.slot / n.val))
    (hExpLink : ∀ ⦃s r : Nat⦄, 1 ≤ s → s ≤ H → r ≤ H + 1 →
      exposed s r →
      rentedAt (MoltPetit.Model.producerForSlot n.val s) r ∨
        Stolen (MoltPetit.Model.producerForSlot n.val s) (rosterGen (s / n.val)))
    -- Validated mode-3 chain, real slot `R ≤ now + 1`, availability (`N0` + `STAY`),
    -- and suffix roster check
    {cert : Hash} {suffix : SignedChain} {bs : List (Block × Hash)}
    (hAtt : AttestsMode I crypto n q .Lock G sG cert bs)
    (hval : validate_deployed_lock I n now delta 0#u64 crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {R : Nat} (hR : R ≤ now.val + 1)
    (hAvail : ∀ B ∈ fullChain G bs tl, MoltPetit.Model.AvailableAt log (toModelBlock G) B R)
    (hSuffixRoster : ∀ B ∈ toModelChain tl, B.keyIndex = rosterGen (B.slot / n.val)) :
    Mode3PrefixRosterOk n G bs rosterGen := by
  obtain ⟨stO, ts, hstO, hts, gO, hgO, hAttL⟩ := hAtt
  obtain ⟨hvalBase, st', g', stripped', hst', hg', hstrip', hlockFrom⟩ :=
    validate_deployed_lock_sound hval
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0, hst, hcl, hstrip, hcons, htip,
      hver, hsig, hts0, hids, hsuf, hrec, hfut⟩ := validate_deployed_sound hvalBase
  rw [hstr] at hstrip hstrip'
  injection hstrip with hstrip; subst stripped
  injection hstrip' with hstrip'; subst stripped'
  rw [hstO] at hst hst'
  injection hst with hst; subst st
  injection hst' with hst'; subst st'
  rw [hgO] at hg'
  injection hg' with hg'; subst g'
  rw [hts] at hts0
  injection hts0 with hts0; subst ts0
  obtain ⟨_, hhistLock, hhist, hview⟩ := attestsLock_history hn hq hG hSigG hAttL
  have htip_rw : tip_slot_from cl.tip_slot (.Cons s1 tl_sub) =
      tip_slot_from s1.slot tl_sub := by rw [tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, htipSlot⟩ :=
    tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  have hcv : MoltPetit.Model.claimView
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      MoltPetit.Model.claimView (toModelClaim cl) := by
    rw [← hview, claim_of_state_sound hcl]
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  have hLockS : MoltPetit.Model.lockstepFrom n.val
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot
      gO.val (toModelBlock s1 :: toModelChain tl_sub) = true := by
    have h1 : (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot =
        stO.tip_slot.val := congrArg (fun v => v.2.1) hview.symm
    rw [h1, ← toModelChain_cons]
    exact lockstep_from_sound (.Cons s1 tl_sub) (by rw [← hstrip]; exact hlockFrom)
  have ⟨_, T, hT_form, hSigT, hstO_id, _, _⟩ :=
    foldCoreOut_history_formed hSigG hAttL.1 (foldLockOut_to_core hAttL.2)
  have h_tipId : (modelClaimOf n.val (toModelBlock G)
      ((bs.map Prod.fst).map toModelBlock)).tipId = hashToNat T.id := by
    have h1 : (modelClaimOf n.val (toModelBlock G)
        ((bs.map Prod.fst).map toModelBlock)).tipId = hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hview.symm
    rw [h1, hstO_id, hashGToNat_toHashG]
  have hprev_T : (toModelBlock s1).prev = some (hashToNat T.id) := by
    rw [hLink.2.2, h_tipId]
  have hlinks_chain : ChainLinks T.id tl := by
    rw [hstrip]; exact chainLinks_of_toModel_linksOk tl_sub hprev_T hLinks
  have hSufSigned := dsigned_of_sigs_ok_ids_ok hT_form hSigT hsig hstr hids hlinks_chain
  have hFull := MoltPetit.Model.groundedHistoryLock_suffix_history hn hhistLock hTipS hLink hLinks
    hDense hLockS (fun B hB => hSufSigned B (by rw [hstrip, toModelChain_cons]; exact hB))
  have hc_eq : fullChain G bs tl =
      (G :: bs.map Prod.fst).map toModelBlock ++ toModelBlock s1 :: toModelChain tl_sub := by
    unfold fullChain; rw [hstrip, toModelChain_cons]
  have hVal : MoltPetit.Model.ValidChain n.val (fullChain G bs tl) := by
    rw [hc_eq]; exact MoltPetit.Model.validChain_sound hFull.1
  have hLock : MoltPetit.Model.lockstepOk n.val (fullChain G bs tl) = true := by
    rw [hc_eq]; exact hFull.2.1
  have hHead : MoltPetit.Model.blockAt? (fullChain G bs tl) 0 = some (toModelBlock G) := by
    rw [hc_eq]; exact hFull.2.2.1
  have hDS_full : ∀ B ∈ fullChain G bs tl, DSigned I crypto n G B := by
    rw [hc_eq]; exact hFull.2.2.2.2.1
  have hTipFull : (fullChain G bs tl).getLast? = some sTip := by
    rw [hc_eq, List.getLast?_append, hTipS]; rfl
  have hTipSlotLeH : sTip.slot ≤ H := by
    have hf := future_ok_sound hfut
    have h0 : (0#u64 : U64).val = 0 := rfl
    rw [h0, Nat.add_zero] at hf
    omega
  have hRecent : R ≤ sTip.slot + φ := by
    have hrec_s := recent_ok_sound hrec
    omega
  have hGSlot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
  let logCut : MoltPetit.Model.TimedLog := fun r => if r ≤ H + 1 then log r else ∅
  let AdmCut : MoltPetit.Model.Block → Prop :=
    fun B => B ≠ toModelBlock G ∧ 1 ≤ B.slot ∧ B.slot ≤ H ∧ DSigned I crypto n G B
  have hKpos : 1 ≤ K := by omega
  have hAvail_to_orig : ∀ {B R'}, MoltPetit.Model.AvailableAt logCut (toModelBlock G) B R' →
      MoltPetit.Model.AvailableAt log (toModelBlock G) B R' := by
    intro B R' hAv
    rcases hAv with rfl | ⟨r, hr, hrlog⟩
    · exact Or.inl rfl
    · dsimp [logCut] at hrlog
      split_ifs at hrlog with hrH
      · exact Or.inr ⟨r, hr, hrlog⟩
      · simp at hrlog
  have hSignedEver_to_avail : ∀ {B}, MoltPetit.Model.SignedEver logCut (toModelBlock G) B →
      MoltPetit.Model.AvailableAt log (toModelBlock G) B (H + 1) := by
    intro B hSE
    rcases hSE with rfl | ⟨r, hrlog⟩
    · exact Or.inl rfl
    · dsimp [logCut] at hrlog
      split_ifs at hrlog with hrH
      · exact Or.inr ⟨r, hrH, hrlog⟩
      · simp at hrlog
  have hexec : MoltPetit.Model.LockstepTheftExecutionOn AdmCut n.val rosterGen
      rentedAt Stolen σ 0 logCut (toModelBlock G) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- honest_once
      intro r r' B B' hB hB' hAB hAB' hSlot hHon hHon'
      dsimp [logCut] at hB hB'
      split_ifs at hB with hrH <;> [skip; simp at hB]
      split_ifs at hB' with hrH' <;> [skip; simp at hB']
      have hKi : B.keyIndex = rosterGen (B.slot / n.val) :=
        hRotHonest hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2
          (fun h => hHon (Or.inl h)) (fun h => hHon (Or.inr h))
      have hKi' : B'.keyIndex = rosterGen (B'.slot / n.val) :=
        hRotHonest hrH' hAB'.2.2.1 hAB'.1 hB' hAB'.2.2.2
          (fun h => hHon' (Or.inl h)) (fun h => hHon' (Or.inr h))
      have hnExp : ¬ exposed B.slot r := by
        intro hexp
        rcases hExpLink hAB.2.1 hAB.2.2.1 hrH hexp with h1 | h2
        · exact hHon (Or.inl h1)
        · rw [← hKi] at h2; exact hHon (Or.inr h2)
      have hnExp' : ¬ exposed B'.slot r' := by
        intro hexp
        rcases hExpLink hAB'.2.1 hAB'.2.2.1 hrH' hexp with h1 | h2
        · exact hHon' (Or.inl h1)
        · rw [← hKi'] at h2; exact hHon' (Or.inr h2)
      obtain ⟨_, owner, τ, hown, hbox, _⟩ :=
        hN3 hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2 hKi hnExp
      obtain ⟨_, owner', τ', hown', hbox', _⟩ :=
        hN3 hrH' hAB'.2.2.1 hAB'.1 hB' hAB'.2.2.2 hKi' hnExp'
      rw [hSlot, hown'] at hown
      injection hown with hownEq; subst owner'
      rw [hSlot, hbox'] at hbox
      injection hbox with hboxEq
      exact hboxEq.symm
    · -- chain_order
      intro r B C hB hAB hSE hAC hPrev
      dsimp [logCut] at hB
      split_ifs at hB with hrH <;> [skip; simp at hB]
      have hCAv := hSignedEver_to_avail hSE
      have hC_disj : C = toModelBlock G ∨ (DSigned I crypto n G C ∧ C.slot ≤ H) :=
        hAC.elim Or.inl (fun h => Or.inr ⟨h.2.2.2, h.2.2.1⟩)
      have hRes := hChainOrder hrH hB hAB.2.2.2 hAB.2.2.1 hCAv hC_disj hPrev
      rcases hRes with rfl | ⟨r', hr', hr'log⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', hr', by dsimp [logCut]; rw [if_pos (by omega)]; exact hr'log⟩
    · -- id_inj
      intro B B' hSE hSE' hB hB' hId
      exact hIdInj (hSignedEver_to_avail hSE) (hSignedEver_to_avail hSE')
        (hB.elim Or.inl (fun h => Or.inr ⟨h.2.2.2, h.2.2.1⟩))
        (hB'.elim Or.inl (fun h => Or.inr ⟨h.2.2.2, h.2.2.1⟩)) hId
    · -- clock
      intro r B hB hAB hHon
      dsimp [logCut] at hB
      split_ifs at hB with hrH <;> [skip; simp at hB]
      have hKi : B.keyIndex = rosterGen (B.slot / n.val) :=
        hRotHonest hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2
          (fun h => hHon (Or.inl h)) (fun h => hHon (Or.inr h))
      have hnExp : ¬ exposed B.slot r := by
        intro hexp
        rcases hExpLink hAB.2.1 hAB.2.2.1 hrH hexp with h1 | h2
        · exact hHon (Or.inl h1)
        · rw [← hKi] at h2; exact hHon (Or.inr h2)
      obtain ⟨_, owner, τ, _, _, hτdiv, hτlo, _⟩ :=
        hN3 hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2 hKi hnExp
      have hplo := hPreLo owner B.slot hAB.2.1 hAB.2.2.1
      have hτlt : τ < (r + 1) * K := by
        have h1 := Nat.div_add_mod τ K
        have h2 := Nat.mod_lt τ hKpos
        rw [hτdiv] at h1
        have h3 : (r + 1) * K = K * r + K := by ring
        omega
      have hmul : B.slot * K < (r + σ + 1) * K := by
        have h1 : (r + σ + 1) * K = (r + 1) * K + σ * K := by ring
        omega
      have hlt : B.slot < r + σ + 1 := Nat.lt_of_mul_lt_mul_right hmul
      omega
    · -- lag
      intro r B hB hAB _ hHon
      dsimp [logCut] at hB
      split_ifs at hB with hrH <;> [skip; simp at hB]
      have hKi : B.keyIndex = rosterGen (B.slot / n.val) :=
        hRotHonest hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2
          (fun h => hHon (Or.inl h)) (fun h => hHon (Or.inr h))
      have hnExp : ¬ exposed B.slot r := by
        intro hexp
        rcases hExpLink hAB.2.1 hAB.2.2.1 hrH hexp with h1 | h2
        · exact hHon (Or.inl h1)
        · rw [← hKi] at h2; exact hHon (Or.inr h2)
      obtain ⟨_, owner, τ, _, _, hτdiv, _, hτhi⟩ :=
        hN3 hrH hAB.2.2.1 hAB.1 hB hAB.2.2.2 hKi hnExp
      have hphi := hPreHi owner B.slot hAB.2.1 hAB.2.2.1
      have hτlt : τ < (B.slot + 1) * K := by
        have h1 : (B.slot + 1) * K = B.slot * K + K := by ring
        omega
      have hdiv_lt : r < B.slot + 1 := by
        rw [← hτdiv]
        exact (Nat.div_lt_iff_lt_mul hKpos).mpr hτlt
      omega
    · -- declared
      intro r B hB hAB hNeG hHon
      dsimp [logCut] at hB
      split_ifs at hB with hrH <;> [skip; simp at hB]
      exact hRotHonest hrH hAB.2.2.1 hNeG hB hAB.2.2.2
        (fun h => hHon (Or.inl h)) (fun h => hHon (Or.inr h))
  have hAdmCut : ∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G → AdmCut B := by
    intro B hBc hNeG
    have hBleTip : B.slot ≤ sTip.slot :=
      MoltPetit.Model.slot_le_tip_of_mem hVal.2.1 hTipFull hBc
    have hBpos : 1 ≤ B.slot := by
      obtain ⟨m, hm⟩ := MoltPetit.Model.exists_blockAt_of_mem hBc
      cases m with
      | zero =>
        rw [hHead] at hm; injection hm with hm
        exact absurd hm.symm hNeG
      | succ k =>
        have hgap := MoltPetit.Model.slot_ge_of_height_gap hVal.2.1 hHead hm (Nat.zero_le _)
        rw [hGSlot] at hgap
        omega
    exact ⟨hNeG, hBpos, by omega, hDS_full B hBc⟩
  have hAvailCut : ∀ B ∈ fullChain G bs tl,
      MoltPetit.Model.AvailableAt logCut (toModelBlock G) B R := by
    intro B hBc
    rcases hAvail B hBc with rfl | ⟨r, hr, hrlog⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, by dsimp [logCut]; rw [if_pos (by omega)]; exact hrlog⟩
  intro B hB
  have hBc : B ∈ fullChain G bs tl := by
    unfold fullChain; exact List.mem_append_left _ hB
  by_cases hW0 : B.slot / n.val = 0
  · have hGc : toModelBlock G ∈ fullChain G bs tl := by
      unfold fullChain; exact List.mem_append_left _ (by simp)
    have hdiv_eq : B.slot / n.val = (toModelBlock G).slot / n.val := by
      rw [hW0, hGSlot, Nat.zero_div]
    have hp := List.pairwise_iff_getElem.mp ((MoltPetit.Model.lockstepOk_iff_pairwise _).mp hLock)
    obtain ⟨i, hi⟩ := MoltPetit.Model.exists_blockAt_of_mem hBc
    have hi' := List.getElem?_eq_some_iff.mp (by simpa [MoltPetit.Model.blockAt?] using hi)
    have h0' := List.getElem?_eq_some_iff.mp (by simpa [MoltPetit.Model.blockAt?] using hHead)
    have hki_eq : B.keyIndex = (toModelBlock G).keyIndex := by
      cases i with
      | zero => rw [hHead] at hi; injection hi with hEq; rw [hEq]
      | succ k =>
        have h := hp 0 (k + 1) h0'.1 hi'.1 (by omega)
        rw [h0'.2, hi'.2] at h
        exact (h.1 hdiv_eq.symm).symm
    have hGki_m : (toModelBlock G).keyIndex = 0 := by
      change G.key_index.val = 0; rw [hGki]; rfl
    rw [hW0, hRoster0, hki_eq, hGki_m]
  · by_cases hWTip : B.slot / n.val = sTip.slot / n.val
    · have hsTipTl : sTip ∈ toModelChain tl := by
        rw [hstrip, toModelChain_cons]
        exact List.mem_of_getLast? hTipS
      have hsTipC : sTip ∈ fullChain G bs tl := List.mem_of_getLast? hTipFull
      have hp := List.pairwise_iff_getElem.mp ((MoltPetit.Model.lockstepOk_iff_pairwise _).mp hLock)
      obtain ⟨i, hi⟩ := MoltPetit.Model.exists_blockAt_of_mem hBc
      obtain ⟨j, hj⟩ := MoltPetit.Model.exists_blockAt_of_mem hsTipC
      have hi' := List.getElem?_eq_some_iff.mp (by simpa [MoltPetit.Model.blockAt?] using hi)
      have hj' := List.getElem?_eq_some_iff.mp (by simpa [MoltPetit.Model.blockAt?] using hj)
      have hki_eq : B.keyIndex = sTip.keyIndex := by
        rcases lt_trichotomy i j with hij | rfl | hij
        · have h := hp i j hi'.1 hj'.1 hij
          rw [hi'.2, hj'.2] at h; exact h.1 hWTip
        · rw [hi] at hj; injection hj with hEq; rw [hEq]
        · have h := hp j i hj'.1 hi'.1 hij
          rw [hj'.2, hi'.2] at h; exact (h.1 hWTip.symm).symm
      rw [hWTip, hki_eq]
      exact hSuffixRoster sTip hsTipTl
    · have hW1 : 1 ≤ B.slot / n.val := Nat.pos_of_ne_zero hW0
      have hBleTip : B.slot ≤ sTip.slot :=
        MoltPetit.Model.slot_le_tip_of_mem hVal.2.1 hTipFull hBc
      have hdiv_lt : B.slot / n.val < sTip.slot / n.val := by
        have := Nat.div_le_div_right (c := n.val) hBleTip
        omega
      have hComp : (B.slot / n.val) * n.val + n.val ≤ sTip.slot + 1 := by
        have h1 : (B.slot / n.val + 1) * n.val ≤ (sTip.slot / n.val) * n.val :=
          Nat.mul_le_mul_right n.val hdiv_lt
        have h2 : (sTip.slot / n.val) * n.val ≤ sTip.slot := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le sTip.slot n.val
        have h3 : (B.slot / n.val + 1) * n.val = (B.slot / n.val) * n.val + n.val := by ring
        omega
      exact MoltPetit.Model.lockstep_theft_complete_window_keyIndex hn hGSlot hexec (by omega)
        hBudget hLookback hPushback hVal hLock hHead hAdmCut hAvailCut hTipFull hRecent
        hW1 hComp B hBc rfl

end Rust
