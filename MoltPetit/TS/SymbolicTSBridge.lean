import Spec.SymbolicCryptoExt
import Spec.Statements
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.SymbolicCryptoExt
import MoltPetit.Model.ExposureCert
import MoltPetit.TS.Bridge
import MoltPetit.TS.Results
import MoltPetit.TS.TimedResults

/-!
# Symbolic TypeScript Bridge (I2a)

Proves the 2 **I2a** symbolic TypeScript light-client safety corollaries
(`symbolic_ts_timed_certified_agreement` and `symbolic_ts_deployed_agreement`),
instantiating `MoltPetit.SigOps` with `tsSymSigOps hexec.gidSeed` and deriving
`(C1)`–`(C3)` from `SymbolicExecution`, `SymSignedTSChainAt`, and `SymSignedAtNonGen`
on the certified histories.
-/

namespace MoltPetit.Model

/-! ## Local Helpers -/

private def SigningExecutionOn.weakenTS {Adm Signed : Block → Prop} {exposed : Exposure}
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

private def HonestClockOn.weakenTS {Adm Signed : Block → Prop} {σ : Nat} {exposed : Exposure}
    {log : TimedLog}
    (hClock : HonestClockOn Adm σ exposed log)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    HonestClockOn Signed σ exposed log :=
  fun _ _ hB hSig hU => hClock hB (hSub hSig) hU

private lemma ne_genesis_of_tsChainLinks {G : Block} (hGPrev : G.prev = Option.none) :
    ∀ {pid : Nat} {c : Chain}, TSChainLinks pid c → ∀ B ∈ c, B ≠ G
  | _, [], _, _, hB => by cases hB
  | _, _ :: rest, ⟨hPrev, hRest⟩, B, hB => by
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB'
    · intro hEq
      rw [hEq, hGPrev] at hPrev
      cases hPrev
    · exact ne_genesis_of_tsChainLinks hGPrev hRest B hB'

private theorem getD_getLast_cons_ts {g tip : Block} {rest : Chain}
    (f : Block → Nat) (hTip : (g :: rest).getLast? = some tip) :
    ((rest.getLast?.map f).getD (f g)) = f tip := by
  cases rest with
  | nil =>
    simp at hTip
    simp [hTip]
  | cons b2 rest2 =>
    rw [List.getLast?_cons_cons] at hTip
    simp [hTip]

/-! ## I2a: Symbolic TypeScript Light-Client Corollaries (2 Theorems) -/

/-- Symbolic-crypto corollary of `ts_timed_certified_agreement`. -/
theorem symbolic_ts_timed_certified_agreement :
    MoltPaper.thm_symbolic_ts_timed_certified_agreement := by
  intro σ ℓ φ n hn Adm exposed G R hexec hKey hClock hBudget hL'
    Formed hFormedAdm certOps certOps' hUnf hUnf' h h' sc sc'
    hval hval' hScSig hScSig' s₁ s₁' srest srest' hsc hsc'
    sTip sTip' hTipS hTipS' hFormedS hFormedS' hRecent hRecent'
    cl cl' hcl hcl' c c' hc hc' k hDeep hDeep'
  obtain ⟨hcv, hsg, hsfx⟩ := ts_validateCertifiedChain_sound hval
  obtain ⟨hcv', hsg', hsfx'⟩ := ts_validateCertifiedChain_sound hval'
  obtain ⟨cl0, hclEq, _⟩ := hUnf h hcv
  obtain ⟨cl0', hclEq', _⟩ := hUnf' h' hcv'
  have hcl0_eq : cl0 = cl := toTSClaim_injective (hclEq.symm.trans hcl)
  subst cl0
  have hcl0'_eq : cl0' = cl' := toTSClaim_injective (hclEq'.symm.trans hcl')
  subst cl0'
  rw [hsc] at hsfx
  rw [hsc'] at hsfx'
  rw [hcl] at hsfx
  rw [hcl'] at hsfx'
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound hTipS hsfx
  obtain ⟨hLink', hLinks', hDense'⟩ := ts_validateSuffix_sound hTipS' hsfx'
  have hChainL : TSChainLinks cl.tipId (s₁ :: srest) :=
    ts_chainLinks_of_linksOk srest hLink.2.2 hLinks
  have hChainL' : TSChainLinks cl'.tipId (s₁' :: srest') :=
    ts_chainLinks_of_linksOk srest' hLink'.2.2 hLinks'
  have hSym : ∀ B ∈ stripSigs sc, B ≠ G → SymFormed (symKeyOf n) hexec.gidSeed G B := by
    intro B hB _
    rw [hsc] at hB
    rw [← hKey]
    exact hexec.hAdm (hFormedAdm (hFormedS B hB))
  have hSym' : ∀ B ∈ stripSigs sc', B ≠ G → SymFormed (symKeyOf n) hexec.gidSeed G B := by
    intro B hB _
    rw [hsc'] at hB
    rw [← hKey]
    exact hexec.hAdm (hFormedAdm (hFormedS' B hB))
  have hSigsSym := symSignedAtNonGen_of_tsSigsOk hsg hSym hScSig
  have hSigsSym' := symSignedAtNonGen_of_tsSigsOk hsg' hSym' hScSig'
  rw [hsc] at hSigsSym
  rw [hsc'] at hSigsSym'
  have hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B := by
    intro B hB
    have hs := hSigsSym B hB (ne_genesis_of_tsChainLinks hexec.hGFormed.1 hChainL B hB)
    rw [← hKey] at hs
    exact ⟨hs, hFormedS B hB⟩
  have hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B := by
    intro B hB
    have hs := hSigsSym' B hB (ne_genesis_of_tsChainLinks hexec.hGFormed.1 hChainL' B hB)
    rw [← hKey] at hs
    exact ⟨hs, hFormedS' B hB⟩
  have hc'0 : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
      G cl c := by
    simpa [hKey] using hc
  have hc'1 : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Formed B)
      G cl' c' := by
    simpa [hKey] using hc'
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'0.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'1.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weakenTS (fun _ hB => hFormedAdm hB.2))
    (hClock.weakenTS (fun _ hB => hFormedAdm hB.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc'0 hc'1 hAvail hAvail' hDeep hDeep'

/-- Symbolic-crypto corollary of `ts_deployed_agreement`. -/
theorem symbolic_ts_deployed_agreement :
    MoltPaper.thm_symbolic_ts_deployed_agreement := by
  intro σ ℓ φ n hn Adm exposed G R R' hexec hKey hClock hBudget hL' hFormedAdm
    Δ now now' lead hClk hClk' certOps certOps' hUnf hUnf' h h' sc sc'
    hval hval' hScSig hScSig' cl cl' hcl hcl' c c' hc hc' k hDeep hDeep'
  dsimp [MoltPetit.validateDeployed] at hval hval'
  simp only [Bool.and_eq_true] at hval hval'
  obtain ⟨⟨⟨⟨hvalCC, hlen⟩, hids⟩, hrec⟩, -⟩ := hval
  obtain ⟨⟨⟨⟨hvalCC', hlen'⟩, hids'⟩, hrec'⟩, -⟩ := hval'
  have hlen_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc) := of_decide_eq_true hlen
  rw [lengthOfSigned_toTSSigned] at hlen_int
  have hlen_sc : 0 < sc.length := by omega
  have hsc_ne : sc ≠ [] := by
    intro h_nil
    subst h_nil
    simp at hlen_sc
  obtain ⟨sb, sbrest, rfl⟩ := List.exists_cons_of_ne_nil hsc_ne
  have hlen'_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc') := of_decide_eq_true hlen'
  rw [lengthOfSigned_toTSSigned] at hlen'_int
  have hlen'_sc : 0 < sc'.length := by omega
  have hsc'_ne : sc' ≠ [] := by
    intro h_nil
    subst h_nil
    simp at hlen'_sc
  obtain ⟨sb', sbrest', rfl⟩ := List.exists_cons_of_ne_nil hsc'_ne
  let s₁ := sb.block
  let srest := stripSigs sbrest
  let s₁' := sb'.block
  let srest' := stripSigs sbrest'
  have ⟨sTip, hTipS⟩ : ∃ t, (s₁ :: srest).getLast? = some t := by
    cases h_t : (s₁ :: srest).getLast? with
    | some t => exact ⟨t, rfl⟩
    | none => simp at h_t
  have ⟨sTip', hTipS'⟩ : ∃ t, (s₁' :: srest').getLast? = some t := by
    cases h_t : (s₁' :: srest').getLast? with
    | some t => exact ⟨t, rfl⟩
    | none => simp at h_t
  obtain ⟨hcv, hsig, hsfx⟩ := ts_validateCertifiedChain_sound hvalCC
  obtain ⟨hcv', hsig', hsfx'⟩ := ts_validateCertifiedChain_sound hvalCC'
  obtain ⟨cl0, hcl0_eq, _, hTipSig⟩ := hUnf h hcv
  have hcl_same : cl0 = cl := toTSClaim_injective (hcl0_eq.symm.trans hcl)
  cases hcl_same
  obtain ⟨cl0', hcl0'_eq, _, hTipSig'⟩ := hUnf' h' hcv'
  have hcl'_same : cl0' = cl' := toTSClaim_injective (hcl0'_eq.symm.trans hcl')
  cases hcl'_same
  obtain ⟨T, hT_id, -, -, hT_formed, hT_sig⟩ := hTipSig
  obtain ⟨T', hT'_id, -, -, hT'_formed, hT'_sig⟩ := hTipSig'
  rw [hcl] at hsfx
  rw [hcl'] at hsfx'
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound hTipS hsfx
  obtain ⟨hLink', hLinks', hDense'⟩ := ts_validateSuffix_sound hTipS' hsfx'
  have hs1_prev : s₁.prev = some T.id := by rw [hLink.2.2, hT_id]
  have hs1'_prev : s₁'.prev = some T'.id := by rw [hLink'.2.2, hT'_id]
  have hlinks : TSChainLinks T.id (s₁ :: srest) :=
    ts_chainLinks_of_linksOk srest hs1_prev hLinks
  have hlinks' : TSChainLinks T'.id (s₁' :: srest') :=
    ts_chainLinks_of_linksOk srest' hs1'_prev hLinks'
  have hFormedS : ∀ B ∈ stripSigs (sb :: sbrest),
      TSFormed n (tsSymSigOps hexec.gidSeed) G B := by
    intro B hB
    exact ts_idsOk_formed T (certOps.tipSig h) (sb :: sbrest)
      hT_formed hT_sig hsig hids hlinks B hB
  have hFormedS' : ∀ B ∈ stripSigs (sb' :: sbrest'),
      TSFormed n (tsSymSigOps hexec.gidSeed) G B := by
    intro B hB
    exact ts_idsOk_formed T' (certOps'.tipSig h') (sb' :: sbrest')
      hT'_formed hT'_sig hsig' hids' hlinks' B hB
  have hRecent : max R R' ≤ sTip.slot + φ := by
    simp only [MoltPetit.recentOk] at hrec
    have hrec_le :
        now ≤ MoltPetit.tipSlotFrom (certOps.claim h).tipSlot
          (MoltPetit.stripSigs (toTSSigned (sb :: sbrest))) + Δ :=
      of_decide_eq_true hrec
    rw [show toTSSigned (sb :: sbrest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig
        (toTSSigned sbrest) from rfl] at hrec_le
    dsimp [MoltPetit.stripSigs, MoltPetit.tipSlotFrom] at hrec_le
    rw [ts_stripSigs, ts_tipSlotFrom, getD_getLast_cons_ts Block.slot hTipS] at hrec_le
    omega
  have hRecent' : max R R' ≤ sTip'.slot + φ := by
    simp only [MoltPetit.recentOk] at hrec'
    have hrec'_le :
        now' ≤ MoltPetit.tipSlotFrom (certOps'.claim h').tipSlot
          (MoltPetit.stripSigs (toTSSigned (sb' :: sbrest'))) + Δ :=
      of_decide_eq_true hrec'
    rw [show toTSSigned (sb' :: sbrest') =
      .cons sb'.block.slot sb'.block.height (sb'.block.prev.map Int.ofNat)
        sb'.block.id sb'.block.contentsHash sb'.block.keyIndex sb'.sig
        (toTSSigned sbrest') from rfl] at hrec'_le
    dsimp [MoltPetit.stripSigs, MoltPetit.tipSlotFrom] at hrec'_le
    rw [ts_stripSigs, ts_tipSlotFrom, getD_getLast_cons_ts Block.slot hTipS'] at hrec'_le
    omega
  have hSigsSym := symSignedAtNonGen_of_tsSigsOk_tsFormed hexec.hGFormed hsig hFormedS hScSig
  have hSigsSym' := symSignedAtNonGen_of_tsSigsOk_tsFormed hexec.hGFormed hsig' hFormedS' hScSig'
  have hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G (max R R') B ∧
      TSFormed n (tsSymSigOps hexec.gidSeed) G B := by
    intro B hB
    have hB' : B ∈ stripSigs (sb :: sbrest) := hB
    have hs := symSignedAtNonGen_mono (Nat.le_max_left R R')
      (hSigsSym B hB' (ne_genesis_of_tsChainLinks hexec.hGFormed.1 hlinks B hB'))
    rw [← hKey] at hs
    exact ⟨hs, hFormedS B hB'⟩
  have hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G (max R R') B ∧
      TSFormed n (tsSymSigOps hexec.gidSeed) G B := by
    intro B hB
    have hB' : B ∈ stripSigs (sb' :: sbrest') := hB
    have hs := symSignedAtNonGen_mono (Nat.le_max_right R R')
      (hSigsSym' B hB' (ne_genesis_of_tsChainLinks hexec.hGFormed.1 hlinks' B hB'))
    rw [← hKey] at hs
    exact ⟨hs, hFormedS' B hB'⟩
  have hcMax : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G (max R R') B ∧
        TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl c := by
    have hc1 : GroundedHistory n
        (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧
          TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl c := by
      simpa [hKey] using hc
    exact sym_groundedHistory_mono
      (fun B hB => ⟨symSignedAtNonGen_mono (Nat.le_max_left R R') hB.1, hB.2⟩) hc1
  have hcMax' : GroundedHistory n
      (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G (max R R') B ∧
        TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl' c' := by
    have hc1' : GroundedHistory n
        (fun B => SymSignedAtNonGen hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B ∧
          TSFormed n (tsSymSigOps hexec.gidSeed) G B) G cl' c' := by
      simpa [hKey] using hc'
    exact sym_groundedHistory_mono
      (fun B hB => ⟨symSignedAtNonGen_mono (Nat.le_max_right R R') hB.1, hB.2⟩) hc1'
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.keyOf hexec.events) G B (max R R') := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hcMax.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.keyOf hexec.events) G B (max R R') := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hcMax'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weakenTS (fun _ hB => hFormedAdm hB.2))
    (hClock.weakenTS (fun _ hB => hFormedAdm hB.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hcMax hcMax' hAvail hAvail' hDeep hDeep'

end MoltPetit.Model
