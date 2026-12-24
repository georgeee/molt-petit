import Spec.SymbolicCrypto
import Spec.Statements
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.ExposureCert

/-!
# Symbolic Crypto Bridge and Headline Corollaries

Bridges the Dolev-Yao symbolic structures (`SymbolicExecution`, `SymbolicSafetyRun`,
`SymbolicSyncRun`) into the protocol model's `SigningExecutionOn`, `TimedSafetyRun`,
and `TimedSyncRun`:
- **Derived from crypto lemmas** (`sym_chainOrderOn`, `sym_id_inj`,
  `sym_availableAt_of_signedAt`, `sym_hbridge_nonGen`): `ChainOrderOn`, `id_inj`,
  `hRecvPreAvail` / `hRecvPostAvail`, `hAvail` / `hAvail'`, and `hbridge`.
- **Projected from custody + honest timing** (not derived from the crypto lemmas):
  `honest_once` (from `hCustody` + `hHonOnce`) and `hUnforge` (from `hCustody` +
  `hHonestProd`).
Lifts the main safety, liveness, and no-early-signing theorems.
-/

namespace MoltPetit.Model

/-! ## Bridge Constructors and Unforgeability -/

private theorem mkGenesisBlock_formed (gidSeed : Nat) :
    (genesisBlock (mkGenesisId gidSeed)).prev = Option.none ∧
    (genesisBlock (mkGenesisId gidSeed)).id =
      termToNat (.hash (genesisPreimage gidSeed (genesisBlock (mkGenesisId gidSeed)))) := by
  refine ⟨rfl, ?_⟩
  change mkGenesisId gidSeed = _
  unfold mkGenesisId
  exact congrArg (fun t => termToNat (.hash t))
    (rfl : genesisPreimage gidSeed (genesisBlock 0) =
      genesisPreimage gidSeed (genesisBlock (mkGenesisId gidSeed)))

/-- Derive `ChainOrderOn` from a `SymbolicExecution`. -/
def SymbolicExecution.toChainOrder {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G) :
    ChainOrderOn Adm (traceLog hexec.keyOf hexec.events) G :=
  sym_chainOrderOn hexec.hGFormed hexec.hAdm hexec.hValidEv hexec.hPreKnow

/-- Bridge a `SymbolicExecution` into `SigningExecutionOn`. -/
def SymbolicExecution.toSigningExecutionOn {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution Adm exposed G) :
    SigningExecutionOn Adm exposed (traceLog hexec.keyOf hexec.events) G where
  honest_once := by
    intro r r' B B' hB hB' hAdmB hAdmB' hSlot hUnexp hUnexp'
    obtain ⟨k, hSigns⟩ := mem_traceLog_iff.mp hB
    obtain ⟨k', hSigns'⟩ := mem_traceLog_iff.mp hB'
    have hCust := hexec.hCustody r k B hSigns hAdmB
    have hCust' := hexec.hCustody r' k' B' hSigns' hAdmB'
    have hHon : (hexec.events r)[k].honest = true := by
      rcases hCust with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · exact False.elim (hUnexp hExp)
    have hHon' : (hexec.events r')[k'].honest = true := by
      rcases hCust' with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · rw [hSlot] at hUnexp'
        exact False.elim (hUnexp' hExp)
    exact hexec.hHonOnce r r' k k' B B' hSigns hSigns' hAdmB hAdmB' hHon hHon' hSlot
  chain_order := hexec.toChainOrder
  id_inj := sym_id_inj hexec.hGFormed hexec.hAdm (traceLog hexec.keyOf hexec.events)

/-- Proposition that `B` was produced honestly at some tick `τ ∈ [pre p s, pre p s + d_net]`
    in real slot `r_sig = τ / K`. -/
def SymbolicSafetyRun.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s τ : Nat),
    r.produced p s = some B ∧ r.pre p s ≤ τ ∧ τ ≤ r.pre p s + r.d_net ∧ τ / r.K = r_sig

/-- `hUnforge` for `SymbolicSafetyRun`, projected from `hCustody` and `hHonestProd`
    (not derived from the Dolev-Yao crypto lemmas). -/
theorem SymbolicSafetyRun.unforge {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) :
    ∀ (r_sig : Nat) (B : Block),
      B ∈ r.log r_sig → r.Adm B → spec.blockFilter B → B ≠ r.G →
      ¬ r.exposed B.slot r_sig → r.HonestPart r_sig B := by
  intro r_sig B hLog hAdm hFilt hNeG hUnexp
  obtain ⟨k, hSigns⟩ := mem_traceLog_iff.mp (by simpa [SymbolicSafetyRun.log] using hLog)
  have hCust := r.hCustody r_sig k B hSigns hAdm hFilt hNeG
  rcases hCust with ⟨hHon, _⟩ | ⟨_, hExp⟩
  · exact r.hHonestProd r_sig k B hSigns hAdm hFilt hNeG hHon
  · exact False.elim (hUnexp hExp)

/-- Bridge a `SymbolicSafetyRun` into `TimedSafetyRun` (`postChain` matches definitionally). -/
noncomputable def SymbolicSafetyRun.toTimedSafetyRun {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) : TimedSafetyRun n spec Δ where
  Owner := r.Owner
  ownerOf := r.ownerOf
  gid := mkGenesisId r.gidSeed
  Adm := r.Adm
  exposed := r.exposed
  offline := r.offline
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.newId
  ch := r.ch
  kiOwn := r.kiOwn
  recvPre := r.recvPre
  recvPost := r.recvPost
  postChain := r.postChain
  hPostZero := r.hPostZero
  hPostSucc := r.hPostSucc
  hIdInj := sym_id_inj (mkGenesisBlock_formed r.gidSeed) r.hAdmFormed r.log
  hChainOrder :=
    sym_chainOrderOn (mkGenesisBlock_formed r.gidSeed) r.hAdmFormed r.hValidEv r.hPreKnow
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostHi := r.hPostHi
  hRecvPreAvail := fun p s c hs hc B hB =>
    sym_availableAt_of_signedAt (mkGenesisBlock_formed r.gidSeed).2
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPreSigned p s c hs hc B hB hBG))
  hRecvPostAvail := fun p s c hs hc B hB =>
    sym_availableAt_of_signedAt (mkGenesisBlock_formed r.gidSeed).2
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPostSigned p s c hs hc B hB hBG))
  hUnforge := r.unforge

/-- Underlying `TimedRunCore` projected from a `SymbolicSyncRun`. -/
noncomputable def SymbolicSyncRun.toTimedRunCore {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) : TimedRunCore n spec Δ where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := r.inNet
  honestNonempty := r.honestNonempty
  gid := mkGenesisId r.gidSeed
  Adm := r.Adm
  exposed := r.exposed
  rented := r.rented
  advBad := r.advBad
  offline := r.offline
  outOfT := r.outOfT
  honest_mapped := r.honest_mapped
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.newId
  ch := r.ch
  kiOwn := r.kiOwn
  recvPre := r.recvPre
  recvPost := r.recvPost

theorem SymbolicSyncRun.toTimedRunCore_postChain_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) :
    ∀ s : Nat, r.toTimedRunCore.postChain p s = r.postChain p s
  | 0 => (r.hPostZero p).symm
  | s + 1 => by
      have ih := r.toTimedRunCore_postChain_eq p s
      let preC := (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm)
        (r.toTimedRunCore.postChain p s)
      change (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) preC =
        r.postChain p (s + 1)
      dsimp only [preC]
      rw [ih]
      exact (r.hPostSucc p s).symm

theorem SymbolicSyncRun.toTimedRunCore_preChain_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) :
    ∀ s : Nat, r.toTimedRunCore.preChain p s = r.preChain p s
  | 0 => rfl
  | s + 1 => by
      change (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm)
          (r.toTimedRunCore.postChain p s) =
        (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s)
      rw [r.toTimedRunCore_postChain_eq p s]

theorem SymbolicSyncRun.toTimedRunCore_produced_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) (s : Nat) :
    r.toTimedRunCore.produced p s = r.produced p s := by
  have hpre : r.toTimedRunCore.preChain p s =
      safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p s :=
    r.toTimedRunCore_preChain_eq p s
  dsimp only [TimedRunCore.produced, SymbolicSafetyRun.produced, safetyProduced]
  rw [hpre]
  rfl

/-- Bridge a `SymbolicSyncRun` into `TimedSyncRun`. -/
noncomputable def SymbolicSyncRun.toTimedSyncRun {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) : TimedSyncRun n spec Δ :=
  let sr := r.toSymbolicSafetyRun.toTimedSafetyRun
  { toTimedRunCore := r.toTimedRunCore
    hMode := r.hMode
    hIdInj := sr.hIdInj
    hChainOrder := sr.hChainOrder
    hT := r.hT
    hPreLo := r.hPreLo
    hPreHi := r.hPreHi
    hPostLo := r.hPostLo
    hPostHi := r.hPostHi
    hRecvPreAvail := sr.hRecvPreAvail
    hRecvPostAvail := sr.hRecvPostAvail
    hHonAdm := fun p s b hb => by
      rw [r.toTimedRunCore_produced_eq] at hb
      exact r.hHonAdm p s b hb
    hUnforge := fun r_sig B hLog hAdm hFilt hNeG hUnexp => by
      obtain ⟨p, s, τ, hProd, hPre, hTau, hDiv⟩ :=
        r.toSymbolicSafetyRun.unforge r_sig B hLog hAdm hFilt hNeG hUnexp
      refine ⟨p, s, τ, ?_, hPre, hTau, hDiv⟩
      rw [r.toTimedRunCore_produced_eq]
      exact hProd
    hExpDecomp := r.hExpDecomp
    hNet := fun p s b hs hOut hb v s' hv hDeliv => by
      rw [r.toTimedRunCore_produced_eq] at hb
      rw [r.toTimedRunCore_preChain_eq]
      exact r.hNet p s b hs hOut hb v s' hv hDeliv }

theorem SymbolicSyncRun.toTimedSyncRun_bad_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) :
    r.toTimedSyncRun.bad = r.bad :=
  rfl

theorem SymbolicSyncRun.toTimedSyncRun_postChain_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) (s : Nat) :
    r.toTimedSyncRun.postChain p s = r.postChain p s :=
  r.toTimedRunCore_postChain_eq p s

theorem SymbolicSyncRun.toTimedSyncRun_preChain_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) (s : Nat) :
    r.toTimedSyncRun.preChain p s = r.preChain p s :=
  r.toTimedRunCore_preChain_eq p s

theorem SymbolicSyncRun.toTimedSyncRun_produced_eq {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) (p : r.Owner) (s : Nat) :
    r.toTimedSyncRun.produced p s = r.produced p s :=
  r.toTimedRunCore_produced_eq p s

/-! ## Headline Corollaries -/

private def SigningExecutionOn.weaken {Adm Signed : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    SigningExecutionOn Signed exposed log G where
  honest_once _ _ _ _ hB hB' hSB hSB' hSlot hU hU' :=
    hexec.honest_once hB hB' (hSub hSB) (hSub hSB') hSlot hU hU'
  chain_order _ _ _ hB hSB hSC hC hPrev :=
    hexec.chain_order hB (hSub hSB) hSC (hC.elim Or.inl (fun h => Or.inr (hSub h))) hPrev
  id_inj _ _ hS hS' hB hB' hId :=
    hexec.id_inj hS hS' (hB.elim Or.inl (fun h => Or.inr (hSub h)))
      (hB'.elim Or.inl (fun h => Or.inr (hSub h))) hId

private def HonestClockOn.weaken {Adm Signed : Block → Prop} {σ : Nat} {exposed : Exposure}
    {log : TimedLog}
    (hClock : HonestClockOn Adm σ exposed log)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    HonestClockOn Signed σ exposed log :=
  fun _ _ hB hSig hU => hClock hB (hSub hSig) hU

/-- Symbolic-crypto corollary of `liveness_global_timed` (generic form);
    derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail`, while
    projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `honest_mapped`,
    `hMode`, `hExpDecomp`, `hNet`, and `hBudget`. -/
theorem symbolic_liveness_global_timed : MoltPaper.thm_symbolic_liveness_global_timed := by
  intro n Δ spec r hn hΔ hBudget t
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hLive := liveness_global_timed r.toTimedSyncRun hn hΔ hBudget' t
  refine ⟨?_, ?_⟩
  · intro ht hGood
    have hGood' : ¬ r.toTimedSyncRun.bad t := by rw [hBadEq]; exact hGood
    obtain ⟨_, p, b, hOwn, hIn, hProd, hVal, hChk⟩ := hLive.1 ht hGood'
    rw [r.toTimedSyncRun_produced_eq] at hProd
    rw [r.toTimedSyncRun_preChain_eq] at hVal hChk
    exact ⟨p, b, hOwn, hIn, hProd, hVal, hChk⟩
  · intro v
    obtain ⟨hVal, hChk, hLen⟩ := hLive.2 v
    rw [hBadEq] at hLen
    rw [r.toTimedSyncRun_postChain_eq] at hVal hChk hLen
    exact ⟨hVal, hChk, hLen⟩

/-- Symbolic-crypto corollary of `timed_safety_finality`;
    derives `hIdInj`, `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail`, while
    projecting `hUnforge` from `hCustody` + `hHonestProd` and assuming `hBudget` and `hL'`. -/
theorem symbolic_timed_safety_finality : MoltPaper.thm_symbolic_timed_safety_finality := by
  intro n Δ ℓ φ spec r hn hφ hBudget hL' v t t' ht k hDeep
  exact timed_safety_finality r.toTimedSafetyRun hn hφ hBudget hL' v ht hDeep

/-- Symbolic-crypto corollary of `exposure_agreement_on` (full-chain core of `thm:lc`);
    derives `ChainOrderOn`, `id_inj`, and `hAvail`/`hAvail'` via
    `sym_availableAt_of_signedAt` from `hSigned`/`hSigned'`, while projecting `honest_once`
    from `hCustody` + `hHonOnce` and assuming `HonestClockOn`, `ExposureBounded`, and `Adm`. -/
theorem symbolic_exposure_agreement_on : MoltPaper.thm_symbolic_exposure_agreement_on := by
  intro n σ ℓ φ hn Adm exposed G hexec hClock hBudget hL' c c' hc hc' hHead hHead'
    hAdm hAdm' R hSigned hSigned' tip tip' hTip hTip' hRecent hRecent' h hDeep hDeep'
  have hAvail : ∀ B ∈ c, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB =>
    sym_availableAt_of_signedAt hexec.hGFormed.2
      (if hBG : B = G then Or.inl hBG else Or.inr (hSigned B hB hBG))
  have hAvail' : ∀ B ∈ c', AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB =>
    sym_availableAt_of_signedAt hexec.hGFormed.2
      (if hBG : B = G then Or.inl hBG else Or.inr (hSigned' B hB hBG))
  exact exposure_agreement_on hn hexec.toSigningExecutionOn hClock hBudget hL'
    hc hc' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `exposure_no_early_signing_on`;
    derives `ChainOrderOn` and `hAvail` via `sym_availableAt_of_signedAt` from `hSigned`,
    while assuming `HonestClockOn`, `ExposureBounded`, and `Adm`. -/
theorem symbolic_no_early_signing : MoltPaper.thm_symbolic_no_early_signing := by
  intro n σ ℓ φ hn Adm exposed G hexec hClock hBudget hL hL' c hc hHead hAdm
    R hSigned B hB hBG r hr
  have hAvail : ∀ B ∈ c, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B' hB' =>
    sym_availableAt_of_signedAt hexec.hGFormed.2
      (if hBG' : B' = G then Or.inl hBG' else Or.inr (hSigned B' hB' hBG'))
  exact exposure_no_early_signing_on hn hexec.toChainOrder hClock hBudget hL hL'
    hc hHead hAdm hAvail hB hBG hr

/-- Symbolic-crypto corollary of `exposure_certified_agreement_on`;
    derives `ChainOrderOn`, `id_inj`, and `hbridge` (`sym_hbridge_nonGen` on
    `SymSignedAtNonGen`), while projecting `honest_once` from `hCustody` + `hHonOnce`
    and assuming `HonestClockOn`, `ExposureBounded`, and `Adm` on the certified chains. -/
theorem symbolic_exposure_certified_agreement_on :
    MoltPaper.thm_symbolic_exposure_certified_agreement_on := by
  intro n σ ℓ φ hn Adm exposed G hexec hClock hBudget hL' R cl cl'
    s₁ s₁' srest srest' sTip sTip' hTipS hTipS' hLink hLinks hDense
    hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent' c c' hc hc' h hDeep hDeep'
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weaken (fun _ h => h.2))
    (hClock.weaken (fun _ h => h.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- Symbolic-crypto corollary of `timed_light_client_finality` (`thm:lc`, cross-time
    finality by tip height); derives `ChainOrderOn`, `id_inj`, and `AvailableAt` on the
    two compared certified chains from `SymbolicExecution`, assuming `HonestLagOn` on
    `traceLog` and `δ_s < φ`. -/
theorem symbolic_timed_light_client_finality :
    MoltPaper.thm_symbolic_timed_light_client_finality := by
  intro n σ δ_s ℓ φ hn Adm exposed G hexec hClock hLag hLagLt hBudget hL' R R' cl cl'
    s₁ s₁' srest srest' sTip sTip' hTipS hTipS' hLink hLinks hDense
    hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent' c c' hc hc' hHeightLe h hDeep
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B R :=
    fun B hB => by
      rcases List.mem_append.mp hB with hBc | hBs
      · rcases hc.signed B hBc with rfl | hSig
        · exact Or.inl rfl
        · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B R' :=
    fun B hB => by
      rcases List.mem_append.mp hB with hBc | hBs
      · rcases hc'.signed B hBc with rfl | hSig
        · exact Or.inl rfl
        · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_finality_on hn
    hexec.toSigningExecutionOn hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    (fun B hB => (hSigned B hB).2) (fun B hB => (hSigned' B hB).2)
    hRecent hRecent'
    { valid := hc.valid, head := hc.head, tip := hc.tip,
      tail_eq := hc.tail_eq, len_eq := hc.len_eq,
      signed := fun B hB => (hc.signed B hB).imp id And.right }
    { valid := hc'.valid, head := hc'.head, tip := hc'.tip,
      tail_eq := hc'.tail_eq, len_eq := hc'.len_eq,
      signed := fun B hB => (hc'.signed B hB).imp id And.right }
    hAvail hAvail' hHeightLe hDeep

end MoltPetit.Model
