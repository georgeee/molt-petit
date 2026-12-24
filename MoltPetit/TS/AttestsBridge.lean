import MoltPetit.TS.StateBridge
import Rust.Deployed
import Spec.Statements

/-!
# MoltPetit — view-level bridge from Rust `AttestsCore` to TS deployed grounding

Bridge connecting Rust's core fold-circuit predicate `Rust.AttestsCore`
to the TS deployed safety hypotheses (`GroundedCert`, `GroundedHistory`, `TSTipSigned`,
and `claimView` equivalence with `MoltPetit.claimOfState`).

Main results:

* `groundedCert_mono` / `groundedHistory_mono` — monotonicity in the per-block `Signed`
  predicate, transporting `Rust.DSigned` groundings to `TSSigned ∧ TSFormed`.
* `ts_attestsCore_grounded_view` — derives a grounded `CertClaim` `cl₀` (`GroundedCert`,
  `GroundedHistory`, `TSTipSigned`) and decoded `mcl` (`claimOfState = toTSClaim mcl`)
  with `claimView mcl = claimView cl₀` from `Rust.AttestsCore`, `hEmbed`, and `hSameVerifier`.
* `ts_hUnfView_of_attestsCore` — universal per-certificate wrapper matching the `hUnf`
  premise shape of `ts_deployed_state_agreement_hUnf` (`MoltPetit/TS/StateBridge.lean`).
-/

open Aeneas Std Result

namespace MoltPetit.Model

/-! ## Monotonicity of grounding in `Signed` -/

/--
`GroundedCert` is monotone in its per-block `Signed` predicate.
-/
theorem groundedCert_mono {n : Nat} {Signed Signed' : Block → Prop} {G : Block}
    {cl : CertClaim}
    (hMono : ∀ ⦃B : Block⦄, Signed B → Signed' B)
    (h : GroundedCert n Signed G cl) :
    GroundedCert n Signed' G cl := by
  induction h with
  | genesis hG hSlot => exact GroundedCert.genesis hG hSlot
  | extend cl b _ hH hS hP hSig hD ih =>
    exact GroundedCert.extend cl b ih hH hS hP (hMono hSig) hD

/--
`GroundedHistory` is monotone in its per-block `Signed` predicate.
-/
theorem groundedHistory_mono {n : Nat} {Signed Signed' : Block → Prop} {G : Block}
    {cl : CertClaim} {c : Chain}
    (hMono : ∀ ⦃B : Block⦄, Signed B → Signed' B)
    (h : GroundedHistory n Signed G cl c) :
    GroundedHistory n Signed' G cl c :=
  ⟨h.valid, h.head, h.tip, h.tail_eq, h.len_eq, fun B hB =>
    (h.signed B hB).elim Or.inl fun hSig => Or.inr (hMono hSig)⟩

/-! ## `CertStateG U64` embedding into TS `CertState` -/

/-- Embed a Rust `TailG U64` buffer into the TS `MoltPetit.Tail` representation. -/
def toTSTail : molt_petit.TailG U64 → MoltPetit.Tail
  | .TNil => .tnil
  | .TCons f s tl => .tcons (f.val : Int) (s.val : Int) (toTSTail tl)

/-- Embed a Rust public fold state `CertStateG U64` into the TS `MoltPetit.CertState`. -/
def toTSCertState (st : molt_petit.CertStateG U64) : MoltPetit.CertState :=
  { tipId := (Rust.hashGToNat st.tip_id : Int)
    tipSlot := (st.tip_slot.val : Int)
    tipHeight := (st.tip_height.val : Int)
    tail := toTSTail st.tail }

/-- `tsTailSlots` of an embedded Rust tail buffer equals `Rust.tailSlots`. -/
-- CONFIDENCE: high — simple structural induction on `TailG U64`.
theorem tsTailSlots_toTSTail (t : molt_petit.TailG U64) :
    tsTailSlots (toTSTail t) = Rust.tailSlots t := by
  induction t with
  | TNil => rfl
  | TCons f s tl ih =>
    dsimp [toTSTail, tsTailSlots, Rust.tailSlots]
    by_cases h1 : f.val = 1
    · have h1i : (f.val : Int) = 1 ∧ 0 ≤ (s.val : Int) := ⟨by exact_mod_cast h1, Int.natCast_nonneg _⟩
      rw [if_pos h1i, if_pos h1, ih] <;> rfl
    · have h1i : ¬ ((f.val : Int) = 1 ∧ 0 ≤ (s.val : Int)) := by
        intro h; apply h1; exact_mod_cast h.1
      rw [if_neg h1i, if_neg h1, ih] <;> rfl

/-- `tsStateView` of an embedded Rust state equals `Rust.stateView`. -/
-- CONFIDENCE: high — unfolds `tsStateView`, `toTSCertState`, `Rust.stateView`, rewrites `tsTailSlots_toTSTail`, and closes via `rfl`.
theorem tsStateView_toTSCertState (n : Nat) (st : molt_petit.CertStateG U64) :
    tsStateView n (toTSCertState st) = Rust.stateView n st := by
  dsimp [tsStateView, toTSCertState, Rust.stateView]
  simp only [tsTailSlots_toTSTail] <;> rfl

/-! ## `AttestsCore` to TS grounding & view agreement -/

/--
**View-level TS certificate grounding from Rust `AttestsCore`.**

From a verifying Rust fold-circuit attestation `hA : Rust.AttestsCore I crypto n q G sG bs stO ts`:
* `hEmbed`: decoding the certificate into TS preserves nonnegative tip fields and the public
  `stateView` (discharged whenever `st_ts = toTSCertState stO`).
* `hSameVerifier`: every Rust-`DSigned` block is `TSSigned` and `TSFormed` under TS `sigOps`,
  and a Rust-verifying signature `ts` on a formed tip block `T` yields TS verification of
  `tipSig` on `Rust.toModelBlock T`.

Produces:
* `cl₀` grounded in `Rust.toModelBlock G` under `TSSigned ∧ TSFormed` (both `GroundedCert` and
  `GroundedHistory` for `(G :: bs.map Prod.fst).map Rust.toModelBlock`, plus `TSTipSigned`), and
* `mcl` decoded by `MoltPetit.claimOfState (n.val : Int) st_ts = toTSClaim mcl` with
  `claimView mcl = claimView cl₀`.
-/
-- CONFIDENCE: medium — composes `Rust.attestsCore_history`, `Rust.foldCoreOut_history_formed`,
-- `groundedCert_mono`, `groundedHistory_mono`, and `ts_claim_of_state_sound`; check `foldCoreOut_to_loose`
-- and `Int` cast rewriting under `lake build`.
theorem ts_attestsCore_grounded_view
    {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n q : U64} (hn : 1 ≤ n.val) (hq : molt_petit.quorum n = ok q)
    {G : molt_petit.Block} {sG : molt_petit.Hash}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = ok true)
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    {bs : List (molt_petit.Block × molt_petit.Hash)}
    {stO : molt_petit.CertStateG U64} {ts : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    {sigOps : MoltPetit.SigOps} {st_ts : MoltPetit.CertState} {tipSig : MoltPetit.RawSignature}
    -- A deployment must ensure its TS decoder returns nonnegative tip fields and the same public state view as Rust's decoded `stO`.
    (hEmbed : 0 ≤ st_ts.tipId ∧ 0 ≤ st_ts.tipSlot ∧ 0 ≤ st_ts.tipHeight ∧
      tsStateView n.val st_ts = Rust.stateView n.val stO)
    -- A deployment must ensure Rust's block signatures and id-formation imply TS's (`TSSigned ∧ TSFormed`) and its tip signature verifies TS's tip check on `T`.
    (hSameVerifier :
      (∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
        TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B) ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) tipSig)) :
    ∃ cl₀ mcl : CertClaim,
      MoltPetit.claimOfState (n.val : Int) st_ts = toTSClaim mcl ∧
      claimView mcl = claimView cl₀ ∧
      GroundedCert n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ ∧
      GroundedHistory n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ ((G :: bs.map Prod.fst).map Rust.toModelBlock) ∧
      TSTipSigned n.val sigOps (Rust.toModelBlock G) cl₀ tipSig := by
  obtain ⟨hcert_ds, hhist_ds, hview⟩ := Rust.attestsCore_history hn hq hG hSigG hA
  let cl₀ : CertClaim :=
    Rust.modelClaimOf n.val (Rust.toModelBlock G) ((bs.map Prod.fst).map Rust.toModelBlock)
  have hcert_ts :
      GroundedCert n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ :=
    groundedCert_mono hSameVerifier.1 hcert_ds
  have hhist_ts :
      GroundedHistory n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ ((G :: bs.map Prod.fst).map Rust.toModelBlock) :=
    groundedHistory_mono hSameVerifier.1 hhist_ds
  obtain ⟨mcl, hmcl_eq, hmcl_view⟩ :=
    ts_claim_of_state_sound (n := n.val) hEmbed.1 hEmbed.2.1 hEmbed.2.2.1
  have hcv : claimView mcl = claimView cl₀ :=
    hmcl_view.trans (hEmbed.2.2.2.trans hview)
  have ⟨_, T, hT_formed, hT_sig, hstO_id, hstO_slot, hstO_height⟩ :=
    Rust.foldCoreOut_history_formed hSigG hA.1 (Rust.foldCoreOut_to_loose hA.2)
  have hT_id : (Rust.toModelBlock T).id = cl₀.tipId := by
    have h1 : cl₀.tipId = Rust.hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hview.symm
    have h2 : Rust.hashGToNat (Rust.toHashG T.id) = Rust.hashToNat T.id := rfl
    calc
      (Rust.toModelBlock T).id = Rust.hashToNat T.id := rfl
      _ = Rust.hashGToNat (Rust.toHashG T.id) := h2.symm
      _ = Rust.hashGToNat stO.tip_id := by rw [hstO_id]
      _ = cl₀.tipId := h1.symm
  have hT_slot : (Rust.toModelBlock T).slot = cl₀.tipSlot :=
    (congrArg (fun x : U64 => x.val) hstO_slot.symm).trans (congrArg (fun v => v.2.1) hview)
  have hT_height : (Rust.toModelBlock T).height = cl₀.tipHeight :=
    (congrArg (fun x : U64 => x.val) hstO_height.symm).trans (congrArg (fun v => v.2.2.1) hview)
  have hT_ds : Rust.DSigned I crypto n G (Rust.toModelBlock T) :=
    ⟨Rust.rustSigned_of_sigOn hT_sig, ⟨T, rfl, hT_formed⟩⟩
  have hTipSig : TSTipSigned n.val sigOps (Rust.toModelBlock G) cl₀ tipSig :=
    ⟨Rust.toModelBlock T, hT_id, hT_slot, hT_height, (hSameVerifier.1 hT_ds).2,
      hSameVerifier.2 hT_formed hT_sig⟩
  exact ⟨cl₀, mcl, hmcl_eq, hcv, hcert_ts, hhist_ts, hTipSig⟩

/--
Specialization of `ts_attestsCore_grounded_view` when the TS decoder returns the
exact `Int`-embedded Rust state `toTSCertState stO`.
-/
-- CONFIDENCE: high — discharges `hEmbed` from `st_ts = toTSCertState stO` via `tsStateView_toTSCertState`.
theorem ts_attestsCore_grounded_view_of_stateEq
    {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n q : U64} (hn : 1 ≤ n.val) (hq : molt_petit.quorum n = ok q)
    {G : molt_petit.Block} {sG : molt_petit.Hash}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = ok true)
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    {bs : List (molt_petit.Block × molt_petit.Hash)}
    {stO : molt_petit.CertStateG U64} {ts : molt_petit.Hash}
    (hA : Rust.AttestsCore I crypto n q G sG bs stO ts)
    {sigOps : MoltPetit.SigOps} {st_ts : MoltPetit.CertState} {tipSig : MoltPetit.RawSignature}
    (hEmbedEq : st_ts = toTSCertState stO)
    (hSameVerifier :
      (∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
        TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B) ∧
      (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
        Rust.SigOn I.CryptoInst crypto n T ts →
        TSSigOn n.val sigOps (Rust.toModelBlock T) tipSig)) :
    ∃ cl₀ mcl : CertClaim,
      MoltPetit.claimOfState (n.val : Int) st_ts = toTSClaim mcl ∧
      claimView mcl = claimView cl₀ ∧
      GroundedCert n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ ∧
      GroundedHistory n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
        (Rust.toModelBlock G) cl₀ ((G :: bs.map Prod.fst).map Rust.toModelBlock) ∧
      TSTipSigned n.val sigOps (Rust.toModelBlock G) cl₀ tipSig := by
  subst hEmbedEq
  exact ts_attestsCore_grounded_view hn hq hG hSigG hA
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _,
      tsStateView_toTSCertState n.val stO⟩
    hSameVerifier

/--
**Universal `hUnf` view premise for `ts_deployed_state_agreement_hUnf` from Rust `AttestsCore`.**

For every verifying TS certificate `hc`, from:
* `hAttest`: (1) knowledge soundness (`certOps.verify hc = true` yields a Rust
  `AttestsCore` attestation `(bs, stO, ts)`), (2) nonnegative TS tip fields and matching
  public view (`tsStateView n.val (stateOf hc) = Rust.stateView n.val stO`), and
  (3) tip-signature verifier compatibility (`certOps.tipSig hc` verifies under `sigOps` on
  any Rust-formed tip block `T` verified by `ts`), together with
* `hSameVerifier`: every Rust-`DSigned` block satisfies `TSSigned ∧ TSFormed`,

derives `ts_deployed_state_agreement_hUnf`'s `hUnf` premise.
-/
-- CONFIDENCE: high — applies `ts_attestsCore_grounded_view` per verifying certificate `hc`.
theorem ts_hUnfView_of_attestsCore
    {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n q : U64} (hn : 1 ≤ n.val) (hq : molt_petit.quorum n = ok q)
    {G : molt_petit.Block} {sG : molt_petit.Hash}
    (hG : molt_petit.cert_genesis_ok_be Rust.UB () (Rust.toBlockG G) = ok true)
    (hSigG : Rust.SigOn I.CryptoInst crypto n G sG)
    {sigOps : MoltPetit.SigOps} {certOps : MoltPetit.CertOps}
    {stateOf : MoltPetit.RawCertificate → MoltPetit.CertState}
    -- A deployment must ensure every verifying TS certificate `hc` yields a Rust `AttestsCore` attestation `(bs, stO, ts)` whose decoded TS state `stateOf hc` has nonnegative tip fields and the same `stateView` as `stO`, and whose `certOps.tipSig hc` verifies under `sigOps` on any Rust-formed block verified by `ts`.
    (hAttest : ∀ hc : MoltPetit.RawCertificate, certOps.verify hc = true →
      ∃ bs stO ts, Rust.AttestsCore I crypto n q G sG bs stO ts ∧
        0 ≤ (stateOf hc).tipId ∧ 0 ≤ (stateOf hc).tipSlot ∧ 0 ≤ (stateOf hc).tipHeight ∧
        tsStateView n.val (stateOf hc) = Rust.stateView n.val stO ∧
        (∀ ⦃T : molt_petit.Block⦄, Rust.FormedFrom I crypto n G T →
          Rust.SigOn I.CryptoInst crypto n T ts →
          TSSigOn n.val sigOps (Rust.toModelBlock T) (certOps.tipSig hc)))
    -- A deployment must ensure every Rust-`DSigned` block satisfies TS `TSSigned ∧ TSFormed`.
    (hSameVerifier : ∀ ⦃B : Block⦄, Rust.DSigned I crypto n G B →
      TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B) :
    ∀ hc : MoltPetit.RawCertificate, certOps.verify hc = true →
      ∃ cl₀ mcl : CertClaim,
        MoltPetit.claimOfState (n.val : Int) (stateOf hc) = toTSClaim mcl ∧
        claimView mcl = claimView cl₀ ∧
        GroundedCert n.val (fun B => TSSigned n.val sigOps B ∧ TSFormed n.val sigOps (Rust.toModelBlock G) B)
          (Rust.toModelBlock G) cl₀ ∧
        TSTipSigned n.val sigOps (Rust.toModelBlock G) cl₀ (certOps.tipSig hc) := by
  intro hc hcv
  obtain ⟨bs, stO, ts, hA, hid, hslot, hheight, hview_eq, htip_sig⟩ := hAttest hc hcv
  obtain ⟨cl₀, mcl, hmcl_eq, hcv_eq, hcert, _, hTipSig⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG hA
      ⟨hid, hslot, hheight, hview_eq⟩ ⟨hSameVerifier, htip_sig⟩
  exact ⟨cl₀, mcl, hmcl_eq, hcv_eq, hcert, hTipSig⟩

/--
**TS deployed light-client safety rooted in Rust's `AttestsCore`.**
Composes per-certificate `ts_attestsCore_grounded_view` with
`ts_deployed_state_agreement_of_cert` so no universal certificate premise is
required; proves `MoltPaper.thm_ts_deployed_state_agreement`.
-/
theorem ts_deployed_attests_agreement : MoltPaper.thm_ts_deployed_state_agreement := by
  intro σ ℓ φ n q hn hq C I crypto crypto' exposed log G R R' hG sG hSigG hSigG' sigOps
    hexec hClock hBudget hL' Δ now now' lead hClk hClk'
    certOps certOps' stateOf stateOf' h h' sc sc' hval hval'
    bs bs' stO stO' ts ts' hA hA' hAttest hAttest' hSameVerifier hSameVerifier'
    hAvail hAvail' k hDeep hDeep'
  rcases hAttest with ⟨hid, hslot, hheight, hview, htip⟩
  rcases hAttest' with ⟨hid', hslot', hheight', hview', htip'⟩
  obtain ⟨cl₀, mcl, hmcl_eq, hcv, -, hc, hTipSig⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG hA
      ⟨hid, hslot, hheight, hview⟩ ⟨hSameVerifier, htip⟩
  obtain ⟨cl₀', mcl', hmcl'_eq, hcv', -, hc', hTipSig'⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG' hA'
      ⟨hid', hslot', hheight', hview'⟩ ⟨hSameVerifier', htip'⟩
  exact ts_deployed_state_agreement_of_cert
    hn hexec hClock hBudget hL' hClk hClk'
    hval hval' hmcl_eq hmcl'_eq hcv hcv' hTipSig hTipSig' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Cross-time TS deployed light-client finality (by tip height), rooted in `AttestsCore`.** -/
theorem ts_deployed_attests_finality : MoltPaper.thm_ts_deployed_state_finality := by
  intro σ δ_s ℓ φ n q hn hq C I crypto crypto' exposed log G R R' hG sG hSigG hSigG' sigOps
    hexec hClock hLag hLagLt hBudget hL' Δ now now' lead hClk hClk'
    certOps certOps' stateOf stateOf' h h' sc sc' hval hval'
    bs bs' stO stO' ts ts' hA hA' hAttest hAttest' hSameVerifier hSameVerifier'
    hAvail hAvail' hHeightLe k hDeep
  rcases hAttest with ⟨hid, hslot, hheight, hview, htip⟩
  rcases hAttest' with ⟨hid', hslot', hheight', hview', htip'⟩
  obtain ⟨cl₀, mcl, hmcl_eq, hcv, -, hc, hTipSig⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG hA
      ⟨hid, hslot, hheight, hview⟩ ⟨hSameVerifier, htip⟩
  obtain ⟨cl₀', mcl', hmcl'_eq, hcv', -, hc', hTipSig'⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG' hA'
      ⟨hid', hslot', hheight', hview'⟩ ⟨hSameVerifier', htip'⟩
  exact ts_deployed_state_finality_of_cert
    hn hexec hClock hLag hLagLt hBudget hL' hClk hClk'
    hval hval' hmcl_eq hmcl'_eq hcv hcv' hTipSig hTipSig' hc hc' hAvail hAvail' hHeightLe hDeep

/-- **Symmetric cross-time TS deployed light-client agreement, rooted in `AttestsCore`.** -/
theorem ts_deployed_attests_cross_agreement : MoltPaper.thm_ts_deployed_state_cross_agreement := by
  intro σ δ_s ℓ φ n q hn hq C I crypto crypto' exposed log G R R' hG sG hSigG hSigG' sigOps
    hexec hClock hLag hLagLt hBudget hL' Δ now now' lead hClk hClk'
    certOps certOps' stateOf stateOf' h h' sc sc' hval hval'
    bs bs' stO stO' ts ts' hA hA' hAttest hAttest' hSameVerifier hSameVerifier'
    hAvail hAvail' k hDeep hDeep'
  rcases hAttest with ⟨hid, hslot, hheight, hview, htip⟩
  rcases hAttest' with ⟨hid', hslot', hheight', hview', htip'⟩
  obtain ⟨cl₀, mcl, hmcl_eq, hcv, -, hc, hTipSig⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG hA
      ⟨hid, hslot, hheight, hview⟩ ⟨hSameVerifier, htip⟩
  obtain ⟨cl₀', mcl', hmcl'_eq, hcv', -, hc', hTipSig'⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG' hA'
      ⟨hid', hslot', hheight', hview'⟩ ⟨hSameVerifier', htip'⟩
  exact ts_deployed_state_cross_agreement_of_cert
    hn hexec hClock hLag hLagLt hBudget hL' hClk hClk'
    hval hval' hmcl_eq hmcl'_eq hcv hcv' hTipSig hTipSig' hc hc' hAvail hAvail' hDeep hDeep'

/-- **Slot-order cross-time TS deployed finality companion, rooted in `AttestsCore`.** -/
theorem ts_deployed_attests_finality_slot : MoltPaper.thm_ts_deployed_state_finality_slot := by
  intro σ δ_s ℓ φ n q hn hq C I crypto crypto' exposed log G R R' hG sG hSigG hSigG' sigOps
    hexec hClock hLag hLagLt hBudget hL' Δ now now' lead hClk hClk'
    certOps certOps' stateOf stateOf' h h' sc sc' hval hval'
    bs bs' stO stO' ts ts' hA hA' hAttest hAttest' hSameVerifier hSameVerifier'
    hAvail hAvail' hTipLe k hDeep
  rcases hAttest with ⟨hid, hslot, hheight, hview, htip⟩
  rcases hAttest' with ⟨hid', hslot', hheight', hview', htip'⟩
  obtain ⟨cl₀, mcl, hmcl_eq, hcv, -, hc, hTipSig⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG hA
      ⟨hid, hslot, hheight, hview⟩ ⟨hSameVerifier, htip⟩
  obtain ⟨cl₀', mcl', hmcl'_eq, hcv', -, hc', hTipSig'⟩ :=
    ts_attestsCore_grounded_view hn hq hG hSigG' hA'
      ⟨hid', hslot', hheight', hview'⟩ ⟨hSameVerifier', htip'⟩
  exact ts_deployed_state_finality_slot_of_cert
    hn hexec hClock hLag hLagLt hBudget hL' hClk hClk'
    hval hval' hmcl_eq hmcl'_eq hcv hcv' hTipSig hTipSig' hc hc' hAvail hAvail' hTipLe hDeep

end MoltPetit.Model
