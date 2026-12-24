import Rust.Deployed
import MoltPetit.Model.KeyStealingLockstepTheft

/-!
# Mode 3 deployed Rust client under key theft and timed rentals (`NOTE.md`)

Proves `MoltPaper.thm_rust_deployed_lock_theft_finality` by extracting `ValidChain`,
`lockstepOk`, `DSigned`, tip slot/height, and recency from `validate_deployed_lock` and
`AttestsLock` via `Rust.Deployed` helpers, and invoking
`MoltPetit.Model.lockstep_theft_chain_finality`.
-/

namespace Rust

open Aeneas Std Result molt_petit

private lemma rust_deployed_lock_extract
    {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {G : Block}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {now : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed_lock I n now Δ lead crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {bs : List (Block × Hash)} {ts : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts)
    {stO : CertStateG U64} {gO : U64}
    (hst : I.cert_state crypto cert = ok stO)
    (hgen : I.cert_gen crypto cert = ok gO)
    (hA : AttestsLock I crypto n q G sG bs stO gO ts) :
    MoltPetit.Model.ValidChain n.val (fullChain G bs tl) ∧
    MoltPetit.Model.lockstepOk n.val (fullChain G bs tl) = true ∧
    MoltPetit.Model.blockAt? (fullChain G bs tl) 0 = some (toModelBlock G) ∧
    (∀ B ∈ fullChain G bs tl, DSigned I crypto n G B) ∧
    (∃ sTip : MoltPetit.Model.Block,
      (fullChain G bs tl).getLast? = some sTip ∧ now.val ≤ sTip.slot + Δ.val) := by
  obtain ⟨hval_dep, st1, g1, str1, hst1, hg1, hstr1, hlock1⟩ :=
    validate_deployed_lock_sound hval
  rw [hst] at hst1; injection hst1 with hst1; subst hst1
  rw [hgen] at hg1; injection hg1 with hg1; subst hg1
  rw [hstr] at hstr1; injection hstr1 with hstr1; subst hstr1
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0,
          hst_val, hcl, hstrip, hcons, htip, hverify, hsig, hts_sig, hids, hsuf, hrecent, _⟩ :=
    validate_deployed_sound hval_dep
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip; subst hcons
  rw [hst] at hst_val; injection hst_val with hst_val; subst hst_val
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  have htip_rw : molt_petit.tip_slot_from cl.tip_slot (molt_petit.Chain.Cons s1 tl_sub) =
                 molt_petit.tip_slot_from s1.slot tl_sub := by
    rw [molt_petit.tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, hts_slot⟩ :=
    tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  obtain ⟨_, hhist, _, hview⟩ := attestsLock_history hn hq hG hSigG hA
  have hcv : MoltPetit.Model.claimView
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      MoltPetit.Model.claimView (toModelClaim cl) := by
    rw [← hview, claim_of_state_sound hcl]
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  have ⟨_hh, _hs, hp⟩ := hLink
  have ⟨_, T, hT, hSigT, hstO_id, _, _⟩ := foldLockOut_history_formed hSigG hA.1 hA.2
  have h_tipId :
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipId =
        hashToNat T.id := by
    have h1 :
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipId =
          hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hview.symm
    rw [h1, hstO_id, hashGToNat_toHashG]
  have hprev_T : (toModelBlock s1).prev = some (hashToNat T.id) := by rw [hp, h_tipId]
  have hlinks : ChainLinks T.id (.Cons s1 tl_sub) :=
    chainLinks_of_toModel_linksOk tl_sub hprev_T hLinks
  have hSigned_ds := dsigned_of_sigs_ok_ids_ok hT hSigT hsig hstr hids hlinks
  have hLockS_st := lockstep_from_sound (.Cons s1 tl_sub) hlock1
  have hts_eq :
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot =
        stO.tip_slot.val :=
    (congr_arg (fun v => v.2.1) hview).symm
  have hLockS : MoltPetit.Model.lockstepFrom n.val
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot gO.val
      (toModelBlock s1 :: toModelChain tl_sub) = true := by
    rw [hts_eq]
    exact hLockS_st
  obtain ⟨hV, hLock, hHead, _, hSigFull, _, _⟩ :=
    MoltPetit.Model.groundedHistoryLock_suffix_history hn hhist hTipS hLink hLinks hDense
      hLockS hSigned_ds
  have hTipFull : (fullChain G bs (.Cons s1 tl_sub)).getLast? = some sTip := by
    unfold fullChain
    rw [toModelChain_cons, List.getLast?_append, hTipS]
    rfl
  have hrec := recent_ok_sound hrecent
  refine ⟨MoltPetit.Model.validChain_sound hV, hLock, hHead, hSigFull, sTip, hTipFull, ?_⟩
  rw [hts_slot]
  exact hrec

/-- **Deployed Rust client finality for mode 3 under key theft and timed rentals (`NOTE.md` §3).**
-/
theorem rust_deployed_lock_theft_finality : MoltPaper.thm_rust_deployed_lock_theft_finality := by
  intro σ δ_s ℓ p φ n q Δ lead hn hq C I crypto crypto' rosterGen rentedAt Stolen
        log G R R' hG sG hSigG hSigG' hexec hLagLt hBudget hLookback hPushback
        now now' hClk hClk' cert cert' suffix suffix' hval hval'
        tl tl' hstr hstr' bs bs' ts ts' hts hts' stO stO' gO gO'
        hst hst' hgen hgen' hA hA' hAvail hAvail' hHeightLe h hDeep
  obtain ⟨hVS, hLock, hHead, hAdm0, sTip, hTip, hRec0⟩ :=
    rust_deployed_lock_extract hn hq I crypto hG hSigG hval hstr hts hst hgen hA
  obtain ⟨hVS', hLock', hHead', hAdm0', sTip', hTip', hRec0'⟩ :=
    rust_deployed_lock_extract hn hq I crypto' hG hSigG' hval' hstr' hts' hst' hgen' hA'
  have hGSlot : (toModelBlock G).slot = 0 := (cert_genesis_ok_be_sound hG).2
  have hAdm : ∀ B ∈ fullChain G bs tl, B ≠ toModelBlock G →
      DSigned I crypto n G B ∨ DSigned I crypto' n G B :=
    fun B hB _ => Or.inl (hAdm0 B hB)
  have hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G →
      DSigned I crypto n G B ∨ DSigned I crypto' n G B :=
    fun B hB _ => Or.inr (hAdm0' B hB)
  have hRecent : R ≤ sTip.slot + φ := by omega
  have hRecent' : R' ≤ sTip'.slot + φ := by omega
  have hTH : MoltPetit.Model.tipHeightD (fullChain G bs tl) = sTip.height := by
    simp [MoltPetit.Model.tipHeightD, hTip]
  have hTH' : MoltPetit.Model.tipHeightD (fullChain G bs' tl') = sTip'.height := by
    simp [MoltPetit.Model.tipHeightD, hTip']
  rw [hTH, hTH'] at hHeightLe
  rw [hTH] at hDeep
  exact MoltPetit.Model.lockstep_theft_chain_finality hn hGSlot hexec hLagLt hBudget
    hLookback hPushback hVS hVS' hLock hLock' hHead hHead' hAdm hAdm' hAvail hAvail'
    hTip hTip' hRecent hRecent' hHeightLe hDeep

end Rust
