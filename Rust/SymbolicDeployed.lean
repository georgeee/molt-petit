import Spec.Statements
import Rust.TimedResults_rust
import Rust.SymbolicCrypto256
import MoltPetit.TS.AttestsBridge

/-!
# 256-bit Symbolic Deployed Rust & TS-State Corollaries

Proves all 11 deployed/certified/lock symbolic corollaries:
- `symbolic_rust_timed_certified_agreement`
- `symbolic_rust_deployed_agreement`, `symbolic_rust_deployed_k_agreement`,
  `symbolic_rust_deployed_sched_agreement`, `symbolic_rust_deployed_sched_loss_agreement`,
  `symbolic_rust_deployed_lock_loss_agreement`, `symbolic_rust_deployed_no_early_signing`
- `symbolic_ts_deployed_state_agreement`
- `symbolic_rust_deployed_lock_agreement`, `symbolic_rust_deployed_lock_timed_agreement`,
  `symbolic_rust_deployed_lock_lifetime_agreement`
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

private lemma groundedHistory_mono_mem {n : Nat} {S₁ S₂ : MoltPetit.Model.Block → Prop}
    {G : MoltPetit.Model.Block} {cl : MoltPetit.Model.CertClaim} {c : MoltPetit.Model.Chain}
    (hc : MoltPetit.Model.GroundedHistory n S₁ G cl c)
    (hmem : ∀ B ∈ c, B ≠ G → S₂ B) :
    MoltPetit.Model.GroundedHistory n S₂ G cl c :=
  ⟨hc.valid, hc.head, hc.tip, hc.tail_eq, hc.len_eq, fun B hB =>
    if hBG : B = G then Or.inl hBG else Or.inr (hmem B hB hBG)⟩

private lemma linksOk_slot_le_of_head_last :
    ∀ (c : MoltPetit.Model.Chain) (a b : MoltPetit.Model.Block),
      MoltPetit.Model.linksOk c = true →
      c.head? = some a →
      c.getLast? = some b →
      a.slot ≤ b.slot
  | [], _, _, _, hhd, _ => by simp at hhd
  | [x], a, b, _, hhd, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhd, ← hlast]
  | x :: y :: rest, a, b, hlinks, hhd, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [MoltPetit.Model.linksOk, Bool.and_eq_true] at hlinks
    have hxy : x.slot < y.slot := by
      have hc := hlinks.1
      simp only [MoltPetit.Model.childOk, decide_eq_true_eq] at hc
      exact hc.2.1
    have hlast' : (y :: rest).getLast? = some b := by
      simpa [List.getLast?_cons] using hlast
    have hyb := linksOk_slot_le_of_head_last (y :: rest) y b hlinks.2 rfl hlast'
    omega

private lemma linksOk_head_le_mem :
    ∀ (c : MoltPetit.Model.Chain) (a B : MoltPetit.Model.Block),
      MoltPetit.Model.linksOk c = true →
      c.head? = some a →
      B ∈ c →
      a.slot ≤ B.slot
  | [], _, _, _, hhd, _ => by simp at hhd
  | [x], a, B, _, hhd, hmem => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.mem_singleton] at hmem
    rw [← hhd, hmem]
  | x :: y :: rest, a, B, hlinks, hhd, hmem => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact le_rfl
    · simp only [MoltPetit.Model.linksOk, Bool.and_eq_true] at hlinks
      have hxy : x.slot < y.slot := by
        have hc := hlinks.1
        simp only [MoltPetit.Model.childOk, decide_eq_true_eq] at hc
        exact hc.2.1
      have hyB := linksOk_head_le_mem (y :: rest) y B hlinks.2 rfl hmem'
      omega

private lemma mem_suffix_ne_G {n : Nat} {S : MoltPetit.Model.Block → Prop}
    {G : MoltPetit.Model.Block} {cl : MoltPetit.Model.CertClaim} {c : MoltPetit.Model.Chain}
    (hc : MoltPetit.Model.GroundedHistory n S G cl c)
    {s₁ : MoltPetit.Model.Block} {srest : MoltPetit.Model.Chain}
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : MoltPetit.Model.linksOk (s₁ :: srest) = true) :
    ∀ B ∈ s₁ :: srest, B ≠ G := by
  intro B hB hEq
  have hh := hc.head
  cases c with
  | nil => simp [MoltPetit.Model.blockAt?] at hh
  | cons g rest =>
    have hHead' : g = G := by simpa [MoltPetit.Model.blockAt?] using hh
    subst g
    have hValidLinks : MoltPetit.Model.linksOk (G :: rest) = true := by
      have hv := hc.valid
      simp only [MoltPetit.Model.validChain, Bool.and_eq_true] at hv
      exact hv.1.2
    obtain ⟨t, htLast, _, _, _⟩ := hc.tip
    have hGLeT : G.slot ≤ t.slot :=
      linksOk_slot_le_of_head_last (G :: rest) G t hValidLinks rfl htLast
    have hs1LeB : s₁.slot ≤ B.slot := linksOk_head_le_mem (s₁ :: srest) s₁ B hLinks rfl hB
    rw [hEq] at hs1LeB
    omega

/-- 256-bit symbolic corollary of `rust_timed_certified_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_timed_certified_agreement :
    MoltPaper.thm_symbolic_rust_timed_certified_agreement := by
  intro σ ℓ φ n hn C I crypto crypto' exposed G R Adm Formed hexec hKey hClock hBudget hL'
    hFormedAdm sigOfHash hVerify hVerify' cert cert' suffix suffix' hUnf hUnf'
    hval hval' hHeld hHeld' sr1 sr1' srtl srtl' hstr hstr' sTip sTip' hTipS hTipS'
    hFormedS hFormedS' hRecent hRecent' cl cl' hcl hcl' c c' hc hc' h hDeep hDeep'
  obtain ⟨cl0, stripped, hcl0, hstrip, hcv, hsg, hsfx⟩ :=
    validate_certified_chain_sound hval
  obtain ⟨cl0', stripped', hcl0', hstrip', hcv', hsg', hsfx'⟩ :=
    validate_certified_chain_sound hval'
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip
  rw [hstr'] at hstrip'; injection hstrip' with hstrip'; subst hstrip'
  rw [hcl] at hcl0; injection hcl0 with hcl0; subst hcl0
  rw [hcl'] at hcl0'; injection hcl0' with hcl0'; subst hcl0'
  obtain ⟨clm, hclEq, _⟩ := hUnf hcv
  obtain ⟨clm', hclEq', _⟩ := hUnf' hcv'
  rw [hcl] at hclEq; injection hclEq with hclEq; subst hclEq
  rw [hcl'] at hclEq'; injection hclEq' with hclEq'; subst hclEq'
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound hTipS hsfx
  obtain ⟨hLink', hLinks', hDense'⟩ := validate_suffix_sound hTipS' hsfx'
  have hNeG := mem_suffix_ne_G hc hLink hLinks
  have hNeG' := mem_suffix_ne_G hc' hLink' hLinks'
  have hSigS0 := symSignedAtNonGen256_of_sigs_ok_held hVerify suffix hsg hstr
    (fun B hB _ => by
      have hF := hexec.hAdm (hFormedAdm (hFormedS B hB))
      rwa [hKey] at hF)
    hHeld
  have hSigS0' := symSignedAtNonGen256_of_sigs_ok_held hVerify' suffix' hsg' hstr'
    (fun B hB _ => by
      have hF := hexec.hAdm (hFormedAdm (hFormedS' B hB))
      rwa [hKey] at hF)
    hHeld'
  rw [toModelChain_cons] at hSigS0 hSigS0'
  have hSigned : ∀ B ∈ toModelBlock sr1 :: toModelChain srtl,
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B := by
    intro B hB
    refine ⟨?_, hFormedAdm (hFormedS B hB)⟩
    rw [hKey]
    exact hSigS0 B hB (hNeG B hB)
  have hSigned' : ∀ B ∈ toModelBlock sr1' :: toModelChain srtl',
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B := by
    intro B hB
    refine ⟨?_, hFormedAdm (hFormedS' B hB)⟩
    rw [hKey]
    exact hSigS0' B hB (hNeG' B hB)
  have hc0 : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
      G (toModelClaim cl) c := by
    have hmono : ∀ B ∈ c, B ≠ G →
        SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
          hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B := by
      intro B hB hBG
      rcases hc.signed B hB with hEq | ⟨hS, hF⟩
      · exact absurd hEq hBG
      · exact ⟨by simpa [hKey] using hS, hFormedAdm hF⟩
    exact groundedHistory_mono_mem hc hmono
  have hc0' : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
      G (toModelClaim cl') c' := by
    have hmono : ∀ B ∈ c', B ≠ G →
        SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
          hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B := by
      intro B hB hBG
      rcases hc'.signed B hB with hEq | ⟨hS, hF⟩
      · exact absurd hEq hBG
      · exact ⟨by simpa [hKey] using hS, hFormedAdm hF⟩
    exact groundedHistory_mono_mem hc' hmono
  exact sym256_exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc0 hc0' hDeep hDeep'

private lemma hist_symSigned_of_suffix_head
    {C : Type} {I : CryptoD C} {crypto : C}
    {n : U64} {G : molt_petit.Block} (cfg : RustDeploySym256 I crypto n G)
    {S_hist : MoltPetit.Model.Block → Prop} {cl : MoltPetit.Model.CertClaim}
    {bs : List (molt_petit.Block × Hash)}
    (hhist : GroundedHistory n.val S_hist (toModelBlock G) cl
      ((G :: bs.map Prod.fst).map toModelBlock))
    {s₁ : MoltPetit.Model.Block} {srest : MoltPetit.Model.Chain} {sTip : MoltPetit.Model.Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : MoltPetit.Model.linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n.val ≤ (u : Int) → u + n.val ≤ sTip.slot + 1 →
      MoltPetit.Model.quorum n.val ≤ windowCount (cl.tail ++ s₁ :: srest) u n.val)
    (hAdm : ∀ B ∈ ((G :: bs.map Prod.fst).map toModelBlock) ++ (s₁ :: srest),
      B ≠ toModelBlock G → cfg.Adm B)
    {R : Nat}
    (hSig1 : SymSignedAtNonGen256 cfg.h256
      (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
      (symKeyOf n.val) cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R s₁) :
    ∀ B ∈ (bs.map Prod.fst).map toModelBlock, B ≠ toModelBlock G →
      SymSignedAtNonGen256 cfg.h256
        (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R B := by
  have hc_valid : ValidChain n.val (((G :: bs.map Prod.fst).map toModelBlock) ++ (s₁ :: srest)) :=
    validChain_sound (grounded_suffix_history_of hhist hTipS hLink hLinks hDense)
  let c := (G :: bs.map Prod.fst).map toModelBlock
  let full := c ++ (s₁ :: srest)
  have hj : blockAt? full c.length = some s₁ := by
    unfold blockAt?
    dsimp only [full]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  intro B hB hBG
  have hBc : B ∈ c := List.mem_cons_of_mem _ hB
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hBc
  have hi : blockAt? full i = some B := by
    unfold blockAt?
    dsimp only [full]
    rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]
  exact (sym256_chain_signedAt_before cfg.h256InjOn
    (fun r ev hev t' ht' => Or.inr (Or.inl ⟨r, ev, hev, ht'⟩))
    (Or.inl rfl) cfg.toSymbolicExecution256.hGFormed cfg.hValidEv cfg.h256PreKnow
    hc_valid.2.2.1 (fun X hX hXG => cfg.hAdmFormed (hAdm X hX hXG))
    hi hj (Nat.le_of_lt hi_lt) hSig1).resolve_left hBG

private theorem symbolic_rust_deployed_agreement_one_time :
  ∀ {σ ℓ φ : Nat} {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : molt_petit.quorum n = ok q)
    {C} (I : CryptoD C) (crypto crypto' : C)
    {G : molt_petit.Block} {R : Nat}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSigG' : SigOn I.CryptoInst crypto' n G sG)
    (cfg : RustDeploySym256 I crypto n G)
    (hVerify256' : RustVerify256 I.CryptoInst crypto' n cfg.h256 cfg.sigOfHash)
    (hClock : HonestClockOn cfg.Adm σ cfg.exposed
      (traceLog256 cfg.h256 (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events))
    (hBudget : ExposureBounded n.val ℓ φ cfg.exposed)
    (hL' : n.val + maxByzantine n.val + σ + 1 ≤ MoltPetit.Model.quorum n.val + ℓ)
    {now now' : U64}
    (hClk : R + Δ.val ≤ now.val + φ) (hClk' : R + Δ.val ≤ now'.val + φ)
    {cert cert' : Hash} {suffix suffix' : SignedChain}
    (hval  : validate_deployed I n now  Δ lead crypto  cert  suffix  = ok true)
    (hval' : validate_deployed I n now' Δ lead crypto' cert' suffix' = ok true)
    {tl tl' : molt_petit.Chain} (hstr : strip_sigs suffix = ok tl) (hstr' : strip_sigs suffix' = ok tl')
    {bs bs' : List (molt_petit.Block × Hash)} {ts ts' : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts) (hts' : I.cert_tip_sig crypto' cert' = ok ts')
    {stO stO' : CertStateG U64}
    (hst  : I.cert_state crypto  cert  = ok stO) (hst' : I.cert_state crypto' cert' = ok stO')
    (hA  : AttestsCore I crypto  n q G sG bs  stO  ts)
    (hA' : AttestsCore I crypto' n q G sG bs' stO' ts')
    (hHeld  : SymHeldRustSuffixAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R suffix)
    (hHeld' : SymHeldRustSuffixAt cfg.sigOfHash n.val cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R suffix')
    (hAdm  : ∀ B ∈ fullChain G bs  tl,  B ≠ toModelBlock G → cfg.Adm B)
    (hAdm' : ∀ B ∈ fullChain G bs' tl', B ≠ toModelBlock G → cfg.Adm B)
    {h : Nat}
    (hDeep  : h + n.val < (fullChain G bs  tl ).length)
    (hDeep' : h + n.val < (fullChain G bs' tl').length),
    blockAt? (fullChain G bs tl) h = blockAt? (fullChain G bs' tl') h := by
  intro σ ℓ φ n q Δ lead hn hq C I crypto crypto' G R hG sG hSigG hSigG' cfg hVerify256'
    hClock hBudget hL' now now' hClk hClk' cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' h hDeep hDeep'
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0,
          hst_val, hcl, hstrip, hcons, htip, hverify, hsig, hts_sig, hids, hsuf, hrecent, _⟩ :=
    validate_deployed_sound hval
  obtain ⟨st', cl', stripped', tip', s1', tl_sub', ts0',
          hst_val', hcl', hstrip', hcons', htip', hverify', hsig', hts_sig', hids', hsuf', hrecent', _⟩ :=
    validate_deployed_sound hval'
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip; subst hcons
  rw [hstr'] at hstrip'; injection hstrip' with hstrip'; subst hstrip'; subst hcons'
  rw [hst] at hst_val; injection hst_val with hst_val; subst hst_val
  rw [hst'] at hst_val'; injection hst_val' with hst_val'; subst hst_val'
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  rw [hts'] at hts_sig'; injection hts_sig' with hts_sig'; subst hts_sig'
  have htip_rw : molt_petit.tip_slot_from cl.tip_slot (molt_petit.Chain.Cons s1 tl_sub) =
      molt_petit.tip_slot_from s1.slot tl_sub := by rw [molt_petit.tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, _⟩ := tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  have htip_rw' : molt_petit.tip_slot_from cl'.tip_slot (molt_petit.Chain.Cons s1' tl_sub') =
      molt_petit.tip_slot_from s1'.slot tl_sub' := by rw [molt_petit.tip_slot_from]
  rw [htip_rw'] at htip'
  obtain ⟨sTip', hTipS', _⟩ := tip_slot_from_eq_getLast tl_sub' s1'.slot (toModelBlock s1') rfl htip'
  obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hA
  obtain ⟨_, hhist', hview'⟩ := attestsCore_history hn hq hG hSigG' hA'
  have hcv : claimView (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      claimView (toModelClaim cl) := by rw [← hview, claim_of_state_sound hcl]
  have hcv' : claimView (modelClaimOf n.val (toModelBlock G) ((bs'.map Prod.fst).map toModelBlock)) =
      claimView (toModelClaim cl') := by rw [← hview', claim_of_state_sound hcl']
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  obtain ⟨hLink', hLinks', hDense'⟩ := validate_suffix_sound_view hTipS' hsuf' hcv'
  have hNeG := mem_suffix_ne_G hhist hLink hLinks
  have hNeG' := mem_suffix_ne_G hhist' hLink' hLinks'
  have hSfxSig := symSignedAtNonGen256_of_sigs_ok_held cfg.hVerify256 suffix hsig hstr
    (fun B hB hBG => cfg.hAdmFormed (hAdm B (by rw [fullChain]; exact List.mem_append.mpr (Or.inr hB)) hBG))
    hHeld
  have hSfxSig' := symSignedAtNonGen256_of_sigs_ok_held hVerify256' suffix' hsig' hstr'
    (fun B hB hBG => cfg.hAdmFormed (hAdm' B (by rw [fullChain]; exact List.mem_append.mpr (Or.inr hB)) hBG))
    hHeld'
  rw [toModelChain_cons] at hSfxSig hSfxSig'
  have hHistSig := hist_symSigned_of_suffix_head cfg hhist hTipS hLink hLinks hDense
    (fun B hB hBG => hAdm B (by rw [fullChain, toModelChain_cons]; exact hB) hBG)
    (hSfxSig (toModelBlock s1) (by simp) (hNeG _ (by simp)))
  have hHistSig' := hist_symSigned_of_suffix_head cfg hhist' hTipS' hLink' hLinks' hDense'
    (fun B hB hBG => hAdm' B (by rw [fullChain, toModelChain_cons]; exact hB) hBG)
    (hSfxSig' (toModelBlock s1') (by simp) (hNeG' _ (by simp)))
  let hexec := cfg.toSymbolicExecution256
  have hhist_sym : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B)
      (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
      ((G :: bs.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist
    intro B hB hBG
    have hAdmB := hAdm B (by rw [fullChain]; exact List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig B hB_bs hBG, hAdmB⟩
  have hhist_sym' : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B)
      (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) ((bs'.map Prod.fst).map toModelBlock))
      ((G :: bs'.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist'
    intro B hB hBG
    have hAdmB := hAdm' B (by rw [fullChain]; exact List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig' B hB_bs hBG, hAdmB⟩
  have hSigned : ∀ B ∈ toModelBlock s1 :: toModelChain tl_sub,
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B := by
    intro B hB
    have hBG := hNeG B hB
    refine ⟨hSfxSig B hB hBG, hAdm B ?_ hBG⟩
    rw [fullChain, List.mem_append, toModelChain_cons]
    exact Or.inr hB
  have hSigned' : ∀ B ∈ toModelBlock s1' :: toModelChain tl_sub',
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B := by
    intro B hB
    have hBG := hNeG' B hB
    refine ⟨hSfxSig' B hB hBG, hAdm' B ?_ hBG⟩
    rw [fullChain, List.mem_append, toModelChain_cons]
    exact Or.inr hB
  have hRecent : R ≤ sTip.slot + φ := by have hrec := recent_ok_sound hrecent; omega
  have hRecent' : R ≤ sTip'.slot + φ := by have hrec' := recent_ok_sound hrecent'; omega
  exact sym256_exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hhist_sym hhist_sym' hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_agreement : MoltPaper.thm_symbolic_rust_deployed_agreement := by
  intro σ ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG' cfg hVerify256'
    hClock hBudget hL' now now' hClk hClk' cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' h hDeep hDeep'
  exact symbolic_rust_deployed_agreement_one_time hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hBudget hL'
    hClk hClk' hval hval' hstr hstr' hts hts' hst hst' hA hA'
    (symHeldRustSuffixAt_mono (le_max_left R R') hHeld)
    (symHeldRustSuffixAt_mono (le_max_right R R') hHeld')
    hAdm hAdm' hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_finality` (`thm:lc`, cross-time finality by tip height). -/
theorem symbolic_rust_deployed_finality : MoltPaper.thm_symbolic_rust_deployed_finality := by
  intro σ δ_s ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' hHeightLe h hDeep
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0,
          hst_val, hcl, hstrip, hcons, htip, hverify, hsig, hts_sig, hids, hsuf, hrecent, _⟩ :=
    validate_deployed_sound hval
  obtain ⟨st', cl', stripped', tip', s1', tl_sub', ts0',
          hst_val', hcl', hstrip', hcons', htip', hverify', hsig', hts_sig', hids', hsuf', hrecent', _⟩ :=
    validate_deployed_sound hval'
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip; subst hcons
  rw [hstr'] at hstrip'; injection hstrip' with hstrip'; subst hstrip'; subst hcons'
  rw [hst] at hst_val; injection hst_val with hst_val; subst hst_val
  rw [hst'] at hst_val'; injection hst_val' with hst_val'; subst hst_val'
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  rw [hts'] at hts_sig'; injection hts_sig' with hts_sig'; subst hts_sig'
  have htip_rw : molt_petit.tip_slot_from cl.tip_slot (molt_petit.Chain.Cons s1 tl_sub) =
      molt_petit.tip_slot_from s1.slot tl_sub := by rw [molt_petit.tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, _⟩ := tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  have htip_rw' : molt_petit.tip_slot_from cl'.tip_slot (molt_petit.Chain.Cons s1' tl_sub') =
      molt_petit.tip_slot_from s1'.slot tl_sub' := by rw [molt_petit.tip_slot_from]
  rw [htip_rw'] at htip'
  obtain ⟨sTip', hTipS', _⟩ := tip_slot_from_eq_getLast tl_sub' s1'.slot (toModelBlock s1') rfl htip'
  obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hA
  obtain ⟨_, hhist', hview'⟩ := attestsCore_history hn hq hG hSigG' hA'
  have hcv : claimView (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      claimView (toModelClaim cl) := by rw [← hview, claim_of_state_sound hcl]
  have hcv' : claimView (modelClaimOf n.val (toModelBlock G) ((bs'.map Prod.fst).map toModelBlock)) =
      claimView (toModelClaim cl') := by rw [← hview', claim_of_state_sound hcl']
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  obtain ⟨hLink', hLinks', hDense'⟩ := validate_suffix_sound_view hTipS' hsuf' hcv'
  have hNeG := mem_suffix_ne_G hhist hLink hLinks
  have hNeG' := mem_suffix_ne_G hhist' hLink' hLinks'
  have hSfxSig := symSignedAtNonGen256_of_sigs_ok_held cfg.hVerify256 suffix hsig hstr
    (fun B hB hBG => cfg.hAdmFormed (hAdm B (by rw [fullChain]; exact List.mem_append.mpr (Or.inr hB)) hBG))
    hHeld
  have hSfxSig' := symSignedAtNonGen256_of_sigs_ok_held hVerify256' suffix' hsig' hstr'
    (fun B hB hBG => cfg.hAdmFormed (hAdm' B (by rw [fullChain]; exact List.mem_append.mpr (Or.inr hB)) hBG))
    hHeld'
  rw [toModelChain_cons] at hSfxSig hSfxSig'
  have hHistSig := hist_symSigned_of_suffix_head cfg hhist hTipS hLink hLinks hDense
    (fun B hB hBG => hAdm B (by rw [fullChain, toModelChain_cons]; exact hB) hBG)
    (hSfxSig (toModelBlock s1) (by simp) (hNeG _ (by simp)))
  have hHistSig' := hist_symSigned_of_suffix_head cfg hhist' hTipS' hLink' hLinks' hDense'
    (fun B hB hBG => hAdm' B (by rw [fullChain, toModelChain_cons]; exact hB) hBG)
    (hSfxSig' (toModelBlock s1') (by simp) (hNeG' _ (by simp)))
  let hexec := cfg.toSymbolicExecution256
  have hhist_sym : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B)
      (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))
      ((G :: bs.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist
    intro B hB hBG
    have hAdmB := hAdm B (by rw [fullChain]; exact List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig B hB_bs hBG, hAdmB⟩
  have hhist_sym' : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R' B ∧ cfg.Adm B)
      (toModelBlock G)
      (modelClaimOf n.val (toModelBlock G) ((bs'.map Prod.fst).map toModelBlock))
      ((G :: bs'.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist'
    intro B hB hBG
    have hAdmB := hAdm' B (by rw [fullChain]; exact List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig' B hB_bs hBG, hAdmB⟩
  have hSigned : ∀ B ∈ toModelBlock s1 :: toModelChain tl_sub,
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R B ∧ cfg.Adm B := by
    intro B hB
    have hBG := hNeG B hB
    refine ⟨hSfxSig B hB hBG, hAdm B ?_ hBG⟩
    rw [fullChain, List.mem_append, toModelChain_cons]
    exact Or.inr hB
  have hSigned' : ∀ B ∈ toModelBlock s1' :: toModelChain tl_sub',
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) R' B ∧ cfg.Adm B := by
    intro B hB
    have hBG := hNeG' B hB
    refine ⟨hSfxSig' B hB hBG, hAdm' B ?_ hBG⟩
    rw [fullChain, List.mem_append, toModelChain_cons]
    exact Or.inr hB
  have hRecent : R ≤ sTip.slot + φ := by have hrec := recent_ok_sound hrecent; omega
  have hRecent' : R' ≤ sTip'.slot + φ := by have hrec' := recent_ok_sound hrecent'; omega
  have hTipFull : (fullChain G bs (.Cons s1 tl_sub)).getLast? = some sTip := by
    rw [fullChain, toModelChain_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hTipS
  have hTipFull' : (fullChain G bs' (.Cons s1' tl_sub')).getLast? = some sTip' := by
    rw [fullChain, toModelChain_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hTipS'
  have hTH : tipHeightD (fullChain G bs (.Cons s1 tl_sub)) = sTip.height := by
    simp [tipHeightD, hTipFull]
  have hTH' : tipHeightD (fullChain G bs' (.Cons s1' tl_sub')) = sTip'.height := by
    simp [tipHeightD, hTipFull']
  rw [hTH, hTH'] at hHeightLe
  rw [hTH] at hDeep
  exact sym256_exposure_certified_finality_on hn hexec hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hhist_sym hhist_sym' hHeightLe hDeep

/-- 256-bit symbolic corollary of `rust_deployed_k_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_k_agreement : MoltPaper.thm_symbolic_rust_deployed_k_agreement := by
  intro σ ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG' cfg hVerify256'
    hClock hBudget hL' now now' hClk hClk' cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' out out' hst hst' hfl hfl' hA hA' hHeld hHeld' hAdm hAdm'
    h hDeep hDeep'
  obtain ⟨hval_dep, _⟩ := validate_deployed_k_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_k_sound hval'
  have hagree := symbolic_rust_deployed_agreement hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldKOut_to_coreOut hA.2⟩ ⟨hA'.1, foldKOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hDeep hDeep'
  have hmono := rust_deployed_k_mono I crypto hn hq hG hSigG hval hstr hfl hA
  have hmono' := rust_deployed_k_mono I crypto' hn hq hG hSigG' hval' hstr' hfl' hA'
  exact ⟨hagree, hmono, hmono'⟩

/-- 256-bit symbolic corollary of `rust_deployed_k_finality` (cross-time finality by tip height). -/
theorem symbolic_rust_deployed_k_finality : MoltPaper.thm_symbolic_rust_deployed_k_finality := by
  intro σ δ_s ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' out out' hst hst' hfl hfl' hA hA'
    hHeld hHeld' hAdm hAdm' hHeightLe h hDeep
  obtain ⟨hval_dep, _⟩ := validate_deployed_k_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_k_sound hval'
  have hagree := symbolic_rust_deployed_finality hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldKOut_to_coreOut hA.2⟩ ⟨hA'.1, foldKOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hHeightLe hDeep
  have hmono := rust_deployed_k_mono I crypto hn hq hG hSigG hval hstr hfl hA
  have hmono' := rust_deployed_k_mono I crypto' hn hq hG hSigG' hval' hstr' hfl' hA'
  exact ⟨hagree, hmono, hmono'⟩

/-- 256-bit symbolic corollary of `rust_deployed_sched_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_sched_agreement :
    MoltPaper.thm_symbolic_rust_deployed_sched_agreement := by
  intro σ ℓ φ n q era Δ lead hn hq hera C I crypto crypto' Controlled Stolen G R R'
    hG sG hSigG hSigG' cfg hVerify256' _hExp hClock hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr' bs bs' ts ts' hts hts'
    stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' h hDeep hDeep'
  obtain ⟨hval_dep, stripped, hstrip_sched, hpin⟩ := validate_deployed_sched_sound hval
  obtain ⟨hval'_dep, stripped', hstrip_sched', hpin'⟩ := validate_deployed_sched_sound hval'
  rw [hstr] at hstrip_sched; injection hstrip_sched with hstrip_sched; subst hstrip_sched
  rw [hstr'] at hstrip_sched'; injection hstrip_sched' with hstrip_sched'; subst hstrip_sched'
  obtain ⟨_, _, _, hPin_hist⟩ := attestsSched_history hn hq hera hG hSigG hA
  obtain ⟨_, _, _, hPin_hist'⟩ := attestsSched_history hn hq hera hG hSigG' hA'
  have hPinS := sched_pin_ok_sound tl hpin
  have hPinS' := sched_pin_ok_sound tl' hpin'
  have hPin_tl : ∀ B ∈ toModelChain tl, B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [schedPinned, List.all_eq_true] at hPinS
    exact decide_eq_true_iff.mp (hPinS B hB)
  have hPin_tl' : ∀ B ∈ toModelChain tl', B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [schedPinned, List.all_eq_true] at hPinS'
    exact decide_eq_true_iff.mp (hPinS' B hB)
  have hPin_full : ∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [fullChain, List.mem_append] at hB
    exact hB.elim (hPin_hist B) (hPin_tl B)
  have hPin_full' : ∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [fullChain, List.mem_append] at hB
    exact hB.elim (hPin_hist' B) (hPin_tl' B)
  have hagree := symbolic_rust_deployed_agreement hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldSchedOut_to_coreOut hA.2⟩ ⟨hA'.1, foldSchedOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hDeep hDeep'
  exact ⟨hagree, hPin_full, hPin_full'⟩

/-- 256-bit symbolic corollary of `rust_deployed_sched_finality` (cross-time finality by tip height). -/
theorem symbolic_rust_deployed_sched_finality :
    MoltPaper.thm_symbolic_rust_deployed_sched_finality := by
  intro σ δ_s ℓ φ n q era Δ lead hn hq hera C I crypto crypto' Controlled Stolen G R R'
    hG sG hSigG hSigG' cfg hVerify256' _hExp hClock hLag hLagLt hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr' bs bs' ts ts' hts hts'
    stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' hHeightLe h hDeep
  obtain ⟨hval_dep, stripped, hstrip_sched, hpin⟩ := validate_deployed_sched_sound hval
  obtain ⟨hval'_dep, stripped', hstrip_sched', hpin'⟩ := validate_deployed_sched_sound hval'
  rw [hstr] at hstrip_sched; injection hstrip_sched with hstrip_sched; subst hstrip_sched
  rw [hstr'] at hstrip_sched'; injection hstrip_sched' with hstrip_sched'; subst hstrip_sched'
  obtain ⟨_, _, _, hPin_hist⟩ := attestsSched_history hn hq hera hG hSigG hA
  obtain ⟨_, _, _, hPin_hist'⟩ := attestsSched_history hn hq hera hG hSigG' hA'
  have hPinS := sched_pin_ok_sound tl hpin
  have hPinS' := sched_pin_ok_sound tl' hpin'
  have hPin_tl : ∀ B ∈ toModelChain tl, B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [schedPinned, List.all_eq_true] at hPinS
    exact decide_eq_true_iff.mp (hPinS B hB)
  have hPin_tl' : ∀ B ∈ toModelChain tl', B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [schedPinned, List.all_eq_true] at hPinS'
    exact decide_eq_true_iff.mp (hPinS' B hB)
  have hPin_full : ∀ B ∈ fullChain G bs tl, B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [fullChain, List.mem_append] at hB
    exact hB.elim (hPin_hist B) (hPin_tl B)
  have hPin_full' : ∀ B ∈ fullChain G bs' tl', B.slot / era.val ≤ B.keyIndex := by
    intro B hB
    rw [fullChain, List.mem_append] at hB
    exact hB.elim (hPin_hist' B) (hPin_tl' B)
  have hagree := symbolic_rust_deployed_finality hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldSchedOut_to_coreOut hA.2⟩ ⟨hA'.1, foldSchedOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hHeightLe hDeep
  exact ⟨hagree, hPin_full, hPin_full'⟩

/-- 256-bit symbolic corollary of `rust_deployed_sched_loss_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_sched_loss_agreement :
    MoltPaper.thm_symbolic_rust_deployed_sched_loss_agreement := by
  intro σ ℓ φ n q era Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG' cfg hVerify256'
    hClock hBudget hL' now now' hClk hClk' cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' h hDeep hDeep'
  obtain ⟨hval_dep, _⟩ := validate_deployed_sched_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_sched_sound hval'
  exact symbolic_rust_deployed_agreement hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldSchedOut_to_coreOut hA.2⟩ ⟨hA'.1, foldSchedOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_sched_loss_finality` (cross-time finality by tip height). -/
theorem symbolic_rust_deployed_sched_loss_finality :
    MoltPaper.thm_symbolic_rust_deployed_sched_loss_finality := by
  intro σ δ_s ℓ φ n q era Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' hst hst' hA hA' hHeld hHeld' hAdm hAdm' hHeightLe h hDeep
  obtain ⟨hval_dep, _⟩ := validate_deployed_sched_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_sched_sound hval'
  exact symbolic_rust_deployed_finality hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldSchedOut_to_coreOut hA.2⟩ ⟨hA'.1, foldSchedOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hHeightLe hDeep

/-- 256-bit symbolic corollary of `rust_deployed_lock_loss_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_lock_loss_agreement :
    MoltPaper.thm_symbolic_rust_deployed_lock_loss_agreement := by
  intro σ ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG' cfg hVerify256'
    hClock hBudget hL' now now' hClk hClk' cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' gO gO' hst hst' hgen hgen' hA hA' hHeld hHeld' hAdm hAdm'
    h hDeep hDeep'
  obtain ⟨hval_dep, _⟩ := validate_deployed_lock_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_lock_sound hval'
  exact symbolic_rust_deployed_agreement hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldLockOut_to_coreOut hA.2⟩ ⟨hA'.1, foldLockOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_lock_loss_finality` (cross-time finality by tip height). -/
theorem symbolic_rust_deployed_lock_loss_finality :
    MoltPaper.thm_symbolic_rust_deployed_lock_loss_finality := by
  intro σ δ_s ℓ φ n q Δ lead hn hq C I crypto crypto' G R R' hG sG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL' now now' hClk hClk'
    cert cert' suffix suffix' hval hval' tl tl' hstr hstr'
    bs bs' ts ts' hts hts' stO stO' gO gO' hst hst' hgen hgen' hA hA'
    hHeld hHeld' hAdm hAdm' hHeightLe h hDeep
  obtain ⟨hval_dep, _⟩ := validate_deployed_lock_sound hval
  obtain ⟨hval'_dep, _⟩ := validate_deployed_lock_sound hval'
  exact symbolic_rust_deployed_finality hn hq I crypto crypto' hG hSigG hSigG'
    cfg hVerify256' hClock hLag hLagLt hBudget hL'
    hClk hClk' hval_dep hval'_dep hstr hstr' hts hts' hst hst'
    ⟨hA.1, foldLockOut_to_coreOut hA.2⟩ ⟨hA'.1, foldLockOut_to_coreOut hA'.2⟩
    hHeld hHeld' hAdm hAdm' hHeightLe hDeep

/-- 256-bit symbolic corollary of `rust_deployed_no_early_signing`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_rust_deployed_no_early_signing :
    MoltPaper.thm_symbolic_rust_deployed_no_early_signing := by
  intro σ ℓ φ n q Δ lead hn hq C I crypto G R hG sG hSigG cfg hClock hBudget hL hL'
    now cert suffix hval tl hstr bs ts hts stO hst hA hHeld hAdm B hB hBG r hr
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0,
          hst_val, hcl, hstrip, hcons, htip, _, hsig, hts_sig, hids, hsuf, _, _⟩ :=
    validate_deployed_sound hval
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip; subst hcons
  rw [hst] at hst_val; injection hst_val with hst_val; subst hst_val
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  have htip_rw : molt_petit.tip_slot_from cl.tip_slot (molt_petit.Chain.Cons s1 tl_sub) =
      molt_petit.tip_slot_from s1.slot tl_sub := by rw [molt_petit.tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, _⟩ := tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hA
  have hcv : claimView (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      claimView (toModelClaim cl) := by rw [← hview, claim_of_state_sound hcl]
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  have hNeG := mem_suffix_ne_G hhist hLink hLinks
  have hc_valid : ValidChain n.val (fullChain G bs (.Cons s1 tl_sub)) :=
    validChain_sound (grounded_suffix_history_of hhist hTipS hLink hLinks hDense)
  have hHead : blockAt? (fullChain G bs (.Cons s1 tl_sub)) 0 = some (toModelBlock G) := by
    unfold fullChain blockAt?
    rw [List.getElem?_append_left (by simp)]
    exact hhist.head
  have hSfxSig := symSignedAtNonGen256_of_sigs_ok_held cfg.hVerify256 suffix hsig hstr
    (fun B hB hBG => cfg.hAdmFormed (hAdm B (by rw [fullChain]; exact List.mem_append.mpr (Or.inr hB)) hBG))
    hHeld
  rw [toModelChain_cons] at hSfxSig
  have hHistSig := hist_symSigned_of_suffix_head cfg hhist hTipS hLink hLinks hDense
    (fun B hB hBG => hAdm B (by rw [fullChain, toModelChain_cons]; exact hB) hBG)
    (hSfxSig (toModelBlock s1) (by simp) (hNeG _ (by simp)))
  have hSigned : ∀ X ∈ fullChain G bs (.Cons s1 tl_sub), X ≠ toModelBlock G →
      SymSignedAtNonGen256 cfg.h256
        (OccPreimages256 cfg.events cfg.gidSeed (toModelBlock G) cfg.extra)
        (symKeyOf n.val) cfg.events cfg.gidSeed cfg.gRand (toModelBlock G) R X := by
    intro X hX hXG
    rw [fullChain, List.mem_append, List.map_cons, List.mem_cons] at hX
    rcases hX with (rfl | hX_bs) | hX_tl
    · exact absurd rfl hXG
    · exact hHistSig X hX_bs hXG
    · rw [toModelChain_cons] at hX_tl
      exact hSfxSig X hX_tl hXG
  exact sym256_exposure_no_early_signing_on hn cfg.toSymbolicExecution256 hClock hBudget hL hL'
    hc_valid hHead hAdm hSigned hB hBG hr

/-- 256-bit symbolic corollary of `ts_deployed_state_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived. -/
theorem symbolic_ts_deployed_state_agreement :
    MoltPaper.thm_symbolic_ts_deployed_state_agreement := by
  intro σ ℓ φ n q hn hq C I crypto G R R' hG sG hSigG cfg hClock hBudget hL'
    Δ now now' lead hClk hClk' certOps certOps' stateOf stateOf' h h' sc sc'
    hval hval' bs bs' stO stO' ts ts' hA hA' hAttest hAttest'
    hHeldSc hHeldSc' hAdm hAdm' k hDeep hDeep'
  let sigOps := tsSymSigOps256 cfg.h256 cfg.sigOfHash
  let decCertOps : MoltPetit.CertOps :=
    { certOps with claim := fun c => MoltPetit.claimOfState (n.val : Int) (stateOf c) }
  let decCertOps' : MoltPetit.CertOps :=
    { certOps' with claim := fun c => MoltPetit.claimOfState (n.val : Int) (stateOf' c) }
  have hval_old : MoltPetit.validateDeployed (n.val : Int) now Δ lead sigOps decCertOps
      (.cc h (toTSSigned sc)) = true :=
    (ts_validate_deployed_state_eq n.val now Δ lead sigOps certOps stateOf
      (.cc h (toTSSigned sc))).symm.trans hval
  have hval'_old : MoltPetit.validateDeployed (n.val : Int) now' Δ lead sigOps decCertOps'
      (.cc h' (toTSSigned sc')) = true :=
    (ts_validate_deployed_state_eq n.val now' Δ lead sigOps certOps' stateOf'
      (.cc h' (toTSSigned sc'))).symm.trans hval'
  dsimp [MoltPetit.validateDeployed] at hval_old hval'_old
  simp only [Bool.and_eq_true] at hval_old hval'_old
  obtain ⟨⟨⟨⟨hvalCC, hlen⟩, _⟩, hrec⟩, -⟩ := hval_old
  obtain ⟨⟨⟨⟨hvalCC', hlen'⟩, _⟩, hrec'⟩, -⟩ := hval'_old
  have hlen_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc) := of_decide_eq_true hlen
  rw [lengthOfSigned_toTSSigned] at hlen_int
  have hlen_sc : 0 < sc.length := by omega
  have hsc_ne : sc ≠ [] := by intro h_nil; subst h_nil; simp at hlen_sc
  obtain ⟨sb, sbrest, rfl⟩ := List.exists_cons_of_ne_nil hsc_ne
  have hlen'_int : 0 < MoltPetit.lengthOfSigned (toTSSigned sc') := of_decide_eq_true hlen'
  rw [lengthOfSigned_toTSSigned] at hlen'_int
  have hlen'_sc : 0 < sc'.length := by omega
  have hsc'_ne : sc' ≠ [] := by intro h_nil; subst h_nil; simp at hlen'_sc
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
  obtain ⟨_, hsig, hsfx⟩ := ts_validateCertifiedChain_sound hvalCC
  obtain ⟨_, hsig', hsfx'⟩ := ts_validateCertifiedChain_sound hvalCC'
  obtain ⟨mcl, hmcl_eq, hmcl_view⟩ :=
    ts_claim_of_state_sound (n := n.val) hAttest.1 hAttest.2.1 hAttest.2.2.1
  obtain ⟨mcl', hmcl'_eq, hmcl'_view⟩ :=
    ts_claim_of_state_sound (n := n.val) hAttest'.1 hAttest'.2.1 hAttest'.2.2.1
  obtain ⟨_, hhist, hview⟩ := attestsCore_history hn hq hG hSigG hA
  obtain ⟨_, hhist', hview'⟩ := attestsCore_history hn hq hG hSigG hA'
  let cl₀ := modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)
  let cl₀' := modelClaimOf n.val (toModelBlock G) ((bs'.map Prod.fst).map toModelBlock)
  have hcv : claimView mcl = claimView cl₀ :=
    hmcl_view.trans (hAttest.2.2.2.trans hview)
  have hcv' : claimView mcl' = claimView cl₀' :=
    hmcl'_view.trans (hAttest'.2.2.2.trans hview')
  have hsfx_cl : MoltPetit.validateSuffix n.val (toTSClaim mcl)
      (toTSChain (s₁ :: srest)) = true := by
    change MoltPetit.validateSuffix n.val (MoltPetit.claimOfState (n.val : Int) (stateOf h))
      (toTSChain (stripSigs (sb :: sbrest))) = true at hsfx
    rw [hmcl_eq] at hsfx; exact hsfx
  have hsfx'_cl : MoltPetit.validateSuffix n.val (toTSClaim mcl')
      (toTSChain (s₁' :: srest')) = true := by
    change MoltPetit.validateSuffix n.val (MoltPetit.claimOfState (n.val : Int) (stateOf' h'))
      (toTSChain (stripSigs (sb' :: sbrest'))) = true at hsfx'
    rw [hmcl'_eq] at hsfx'; exact hsfx'
  obtain ⟨hLink, hLinks, hDense⟩ := ts_validateSuffix_sound_view hTipS hsfx_cl hcv.symm
  obtain ⟨hLink', hLinks', hDense'⟩ := ts_validateSuffix_sound_view hTipS' hsfx'_cl hcv'.symm
  have hNeG := mem_suffix_ne_G hhist hLink hLinks
  have hNeG' := mem_suffix_ne_G hhist' hLink' hLinks'
  have hSfxSig := symSignedAtNonGen256_of_ts_sigsOk_held
    hsig (symHeldTSChainAt256_mono (le_max_left R R') hHeldSc)
    (fun B hB hBG => cfg.hAdmFormed (hAdm B (List.mem_append.mpr (Or.inr hB)) hBG))
  have hSfxSig' := symSignedAtNonGen256_of_ts_sigsOk_held
    hsig' (symHeldTSChainAt256_mono (le_max_right R R') hHeldSc')
    (fun B hB hBG => cfg.hAdmFormed (hAdm' B (List.mem_append.mpr (Or.inr hB)) hBG))
  have hHistSig := hist_symSigned_of_suffix_head cfg hhist hTipS hLink hLinks hDense hAdm
    (hSfxSig s₁ (by change s₁ ∈ s₁ :: srest; simp) (hNeG s₁ (by simp)))
  have hHistSig' := hist_symSigned_of_suffix_head cfg hhist' hTipS' hLink' hLinks' hDense' hAdm'
    (hSfxSig' s₁' (by change s₁' ∈ s₁' :: srest'; simp) (hNeG' s₁' (by simp)))
  let hexec := cfg.toSymbolicExecution256
  have hhist_sym : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) (max R R') B ∧ cfg.Adm B)
      (toModelBlock G) cl₀ ((G :: bs.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist
    intro B hB hBG
    have hAdmB := hAdm B (List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig B hB_bs hBG, hAdmB⟩
  have hhist_sym' : GroundedHistory n.val
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) (max R R') B ∧ cfg.Adm B)
      (toModelBlock G) cl₀' ((G :: bs'.map Prod.fst).map toModelBlock) := by
    apply groundedHistory_mono_mem hhist'
    intro B hB hBG
    have hAdmB := hAdm' B (List.mem_append.mpr (Or.inl hB)) hBG
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_bs
    · exact absurd rfl hBG
    · exact ⟨hHistSig' B hB_bs hBG, hAdmB⟩
  have hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) (max R R') B ∧ cfg.Adm B := by
    intro B hB
    have hB' : B ∈ stripSigs (sb :: sbrest) := hB
    have hBG := hNeG B hB
    exact ⟨hSfxSig B hB' hBG, hAdm B (List.mem_append.mpr (Or.inr hB')) hBG⟩
  have hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed (toModelBlock G) hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand (toModelBlock G) (max R R') B ∧ cfg.Adm B := by
    intro B hB
    have hB' : B ∈ stripSigs (sb' :: sbrest') := hB
    have hBG := hNeG' B hB
    exact ⟨hSfxSig' B hB' hBG, hAdm' B (List.mem_append.mpr (Or.inr hB')) hBG⟩
  have hRecent : max R R' ≤ sTip.slot + φ := by
    simp only [MoltPetit.recentOk, decide_eq_true_eq] at hrec
    rw [ts_stripSigs, show stripSigs (sb :: sbrest) = s₁ :: srest from rfl] at hrec
    change now ≤ MoltPetit.tipSlotFrom (MoltPetit.claimOfState (n.val : Int) (stateOf h)).tipSlot
      (toTSChain (s₁ :: srest)) + Δ at hrec
    rw [hmcl_eq] at hrec
    dsimp [toTSClaim] at hrec
    rw [ts_tipSlotFrom, hTipS] at hrec
    simp only [Option.map_some, Option.getD_some] at hrec
    have hClk_max : ((max R R' : Nat) : Int) + Δ ≤ now + φ := by
      rw [Nat.cast_max]; exact hClk
    omega
  have hRecent' : max R R' ≤ sTip'.slot + φ := by
    simp only [MoltPetit.recentOk, decide_eq_true_eq] at hrec'
    rw [ts_stripSigs, show stripSigs (sb' :: sbrest') = s₁' :: srest' from rfl] at hrec'
    change now' ≤ MoltPetit.tipSlotFrom (MoltPetit.claimOfState (n.val : Int) (stateOf' h')).tipSlot
      (toTSChain (s₁' :: srest')) + Δ at hrec'
    rw [hmcl'_eq] at hrec'
    dsimp [toTSClaim] at hrec'
    rw [ts_tipSlotFrom, hTipS'] at hrec'
    simp only [Option.map_some, Option.getD_some] at hrec'
    have hClk'_max : ((max R R' : Nat) : Int) + Δ ≤ now' + φ := by
      rw [Nat.cast_max]; exact hClk'
    omega
  exact sym256_exposure_certified_agreement_on hn hexec hClock hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hhist_sym hhist_sym' hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_lock_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
theorem symbolic_rust_deployed_lock_agreement :
    MoltPaper.thm_symbolic_rust_deployed_lock_agreement := by
  intro n q Δ lead hn hq C I crypto rosterGen rented Stolen honestSigned G now now'
    tl tl' bs bs' hP hG sG hSigG cert cert' suffix suffix' hval hval' hstr hstr'
    ts ts' hts hts' stO stO' gO gO' hst hst' hgen hgen' hA hA'
    gidSeed h256 sigOfHash hG256 hBlockId256 hDec hDec' h256Inj h hDeep hDeep'
  have hval_dep := (validate_deployed_lock_sound hval).1
  have hval'_dep := (validate_deployed_lock_sound hval').1
  obtain ⟨_, _, _, _, _, _, ts0, _, _, _, _, _, _, _, hts_sig, hids, _, _, _⟩ :=
    validate_deployed_sound hval_dep
  obtain ⟨_, _, _, _, _, _, ts0', _, _, _, _, _, _, _, hts_sig', hids', _, _, _⟩ :=
    validate_deployed_sound hval'_dep
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  rw [hts'] at hts_sig'; injection hts_sig' with hts_sig'; subst hts_sig'
  have hIds := lock_chainsIdInjective_of_256 hG256 hBlockId256 hA.1 hA'.1
    hids hids' hstr hstr' hDec hDec' h256Inj
  exact rust_deployed_lock_agreement hn hq I crypto hP hG hSigG
    hval hval' hstr hstr' hts hts' hst hst' hgen hgen' hA hA' hIds hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_lock_timed_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
theorem symbolic_rust_deployed_lock_timed_agreement :
    MoltPaper.thm_symbolic_rust_deployed_lock_timed_agreement := by
  intro n q Δ lead hn hq C I crypto rosterGen rented stolenAt honestSigned G now now'
    tl tl' bs bs' hP hG sG hSigG cert cert' suffix suffix' hval hval' hstr hstr'
    ts ts' hts hts' stO stO' gO gO' hst hst' hgen hgen' hA hA'
    gidSeed h256 sigOfHash hG256 hBlockId256 hDec hDec' h256Inj h hDeep hDeep'
  exact symbolic_rust_deployed_lock_agreement hn hq I crypto
    (LockstepPackageTimed.toGen hP) hG hSigG
    hval hval' hstr hstr' hts hts' hst hst' hgen hgen' hA hA'
    gidSeed h256 sigOfHash hG256 hBlockId256 hDec hDec' h256Inj hDeep hDeep'

/-- 256-bit symbolic corollary of `rust_deployed_lock_lifetime_agreement`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), equivalent to `ChainsIdInjective` on the two chains. -/
theorem symbolic_rust_deployed_lock_lifetime_agreement :
    MoltPaper.thm_symbolic_rust_deployed_lock_lifetime_agreement := by
  intro n q Δ lead hn hq C I crypto rosterGen rented Stolen honestSigned G now now' R T
    tl tl' bs bs' hP hG sG hSigG cert cert' suffix suffix' hval hval' hstr hstr'
    ts ts' hts hts' stO stO' gO gO' hst hst' hgen hgen' hA hA'
    gidSeed h256 sigOfHash hG256 hBlockId256 hDec hDec' h256Inj h hDeep hDeep'
  have hval_dep := (validate_deployed_lock_sound hval).1
  have hval'_dep := (validate_deployed_lock_sound hval').1
  obtain ⟨_, _, _, _, _, _, ts0, _, _, _, _, _, _, _, hts_sig, hids, _, _, _⟩ :=
    validate_deployed_sound hval_dep
  obtain ⟨_, _, _, _, _, _, ts0', _, _, _, _, _, _, _, hts_sig', hids', _, _, _⟩ :=
    validate_deployed_sound hval'_dep
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  rw [hts'] at hts_sig'; injection hts_sig' with hts_sig'; subst hts_sig'
  have hIds := lock_chainsIdInjective_of_256 hG256 hBlockId256 hA.1 hA'.1
    hids hids' hstr hstr' hDec hDec' h256Inj
  exact rust_deployed_lock_lifetime_agreement hn hq I crypto hP hG hSigG
    hval hval' hstr hstr' hts hts' hst hst' hgen hgen' hA hA' hIds hDeep hDeep'

end Rust
