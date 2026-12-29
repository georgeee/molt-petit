import Rust.NodeRunDefs
import Rust.BoxProducer
import MoltPetit.Model.BoxLivenessCore
import MoltPetit.Model.FinalityHorizon

/-!
# Certified-Chain Node Run Simulation, Liveness, Finality, Full Chains, and Impossibility

Core run construction (`toCore`, `toSafetyCore`), simulation lemmas, liveness and finality
theorems (`certified_liveness`, `certified_finality`, `certified_finality_cross`, `_of_N7`),
full-chain corollaries, and `always_rejecting_contradicts_liveness_a`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

/-! ## Construction of `TimedRunCoreH` and simulation lemmas -/

section Simulation

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- Model receive list extracted from a `WireCertifiedChainList` without clock filtering:
    each candidate passing `InRecvList` whose attested prefix (and, when `availAll = true`,
    entire chain) is available in `log` by `r_slot` (with certificate tip slot `≤ H`) contributes
    the unique such model chain it stands for; all failing candidates are dropped. -/
noncomputable def wireListToModelRecv
    (I : CryptoD C) (crypto : C) (n q : U64) (mode : SelectMode) (rosterGen : Nat → Nat)
    (G : Block) (sG : Hash) (log : MoltPetit.Model.TimedLog) (H r_slot : Nat)
    (availAll : Bool) (cands : WireCertifiedChainList) :
    List MoltPetit.Model.Chain :=
  open Classical in
  (wireCertListToList cands).filterMap fun cand =>
    if h : ∃ c, InRecvList I crypto n q mode rosterGen G sG cand ∧
        ∃ cert wsfx sc bs tl stO, cand = .WCC cert wsfx ∧
          I.cert_state crypto cert = ok stO ∧
          stO.tip_slot.val ≤ H ∧
          build_deployed_suffix I crypto cert wsfx = ok sc ∧
          strip_sigs sc = ok tl ∧
          WellFormedWith I crypto n q mode G sG bs (.CC cert sc) ∧
          c = fullChain G bs tl ∧
          (∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot) ∧
          (availAll = true →
            ∀ B ∈ c, MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot)
    then some (Classical.choose h)
    else none

/-- Core `newId` from the run whose seal wrote the box entry for `(p, s)`. -/
def CertifiedNodeRun.coreNewId (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Nat :=
  match writingSealCall (r.sealTrace p) s with
  | some (_, sb) => hashToNat sb.block.id
  | none => 0

/-- Core `ch` from the run whose seal wrote the box entry for `(p, s)`. -/
def CertifiedNodeRun.coreCh (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Nat :=
  match writingSealCall (r.sealTrace p) s with
  | some (_, sb) => hashToNat sb.block.contents_hash
  | none => 0

/-- Core `kiOwn` from the run whose seal wrote the box entry for `(p, s)`. -/
def CertifiedNodeRun.coreKiOwn (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Nat :=
  match writingSealCall (r.sealTrace p) s with
  | some (sc, _) =>
    match (r.runs p s)[sc.runIdx]? with
    | some ρ => ρ.ownKi.val
    | none => 0
  | none => 0

/-- Core `recvPre` extracted from `recvPreWire` (empty outside `1 ≤ s ≤ H`). -/
noncomputable def CertifiedNodeRun.coreRecvPre
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : List MoltPetit.Model.Chain :=
  if 1 ≤ s ∧ s ≤ H then
    wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (r.pre p s / r.K) true
      (r.recvPreWire p s)
  else []

/-- Core `recvPost` extracted from `recvPostWire` (at `s = 0`, requires only prefix availability
    by `H + 1` so `core_hNet` holds at `s' = 0` while `hRecvPostAvail` only asks `1 ≤ s ≤ H`). -/
noncomputable def CertifiedNodeRun.coreRecvPost
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : List MoltPetit.Model.Chain :=
  if 1 ≤ s ∧ s ≤ H then
    wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (r.post p s / r.K) true
      (r.recvPostWire p s)
  else if s = 0 then
    wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (H + 1) false
      (r.recvPostWire p 0)
  else []

/-- Construct the horizon-`H` core run `TimedRunCoreH` from a `CertifiedNodeRun`, given
    `rented`, `advBad`, and `STAY` `honest_mapped` (liveness coverage). -/
noncomputable def CertifiedNodeRun.toCore
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H →
      ¬ (rented s ∨ advBad s ∨ (r.offlineSlot s ∨ r.outOfTSlot s)) →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest
            (fun u => rented u ∨ advBad u ∨ (r.offlineSlot u ∨ r.outOfTSlot u)) (s - 1)
         1 ≤ g → r.inNet p g)) :
    MoltPetit.Model.TimedRunCoreH n.val (toModelMode n.val rosterGen mode) delta.val H where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := r.inNet
  honestNonempty := r.honestNonempty
  gid := hashToNat r.G.id
  Adm := fun B => ModeAdm I crypto n mode r.G B ∧ B.slot ≤ H
  exposed := r.exposed
  rented := rented
  advBad := advBad
  offline := r.offlineSlot
  outOfT := r.outOfTSlot
  honest_mapped := hHonestMapped
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.coreNewId
  ch := r.coreCh
  kiOwn := r.coreKiOwn
  recvPre := r.coreRecvPre
  recvPost := r.coreRecvPost

/-- Safety-only `TimedRunCoreH` used for finality (same `postChain`, `preChain`, `Adm`,
    `exposed`, `offline`, `log`, clocks, `newId`, `ch`, `kiOwn`, `recvPre`, `recvPost`,
    without requiring `rented`, `advBad`, or `honest_mapped`). -/
noncomputable def CertifiedNodeRun.toSafetyCore
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    MoltPetit.Model.TimedRunCoreH n.val (toModelMode n.val rosterGen mode) delta.val H where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := r.inNet
  honestNonempty := r.honestNonempty
  gid := hashToNat r.G.id
  Adm := fun B => ModeAdm I crypto n mode r.G B ∧ B.slot ≤ H
  exposed := r.exposed
  rented := fun _ => True
  advBad := fun _ => False
  offline := r.offlineSlot
  outOfT := r.outOfTSlot
  honest_mapped := fun _ _ _ hNotBad => absurd (Or.inl trivial) hNotBad
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.coreNewId
  ch := r.coreCh
  kiOwn := r.coreKiOwn
  recvPre := r.coreRecvPre
  recvPost := r.coreRecvPost

/-- `toSafetyCore` and `toCore` have identical `postChain`, `preChain`, and `produced`. -/
theorem CertifiedNodeRun.toSafetyCore_chains_eq
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (rented advBad : MoltPetit.Model.ByzantineSlots) (hHonestMapped) :
    (∀ p t, r.toSafetyCore.postChain p t = (r.toCore rented advBad hHonestMapped).postChain p t) ∧
    (∀ p s, r.toSafetyCore.preChain p s = (r.toCore rented advBad hHonestMapped).preChain p s) ∧
    (∀ p s, r.toSafetyCore.produced p s = (r.toCore rented advBad hHonestMapped).produced p s) := by
  have hPost : ∀ p t,
      r.toSafetyCore.postChain p t = (r.toCore rented advBad hHonestMapped).postChain p t := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [MoltPetit.Model.TimedRunCoreH.postChain]
      have hG : r.toSafetyCore.G = (r.toCore rented advBad hHonestMapped).G := rfl
      have hAdm : r.toSafetyCore.Adm = (r.toCore rented advBad hHonestMapped).Adm := rfl
      have hRPre : r.toSafetyCore.recvPre p (t + 1) =
          (r.toCore rented advBad hHonestMapped).recvPre p (t + 1) := rfl
      have hRPost : r.toSafetyCore.recvPost p (t + 1) =
          (r.toCore rented advBad hHonestMapped).recvPost p (t + 1) := rfl
      rw [hG, hAdm, hRPre, hRPost, ih]
  have hPre : ∀ p s,
      r.toSafetyCore.preChain p s = (r.toCore rented advBad hHonestMapped).preChain p s := by
    intro p s
    cases s with
    | zero => rfl
    | succ t =>
      dsimp only [MoltPetit.Model.TimedRunCoreH.preChain]
      have hG : r.toSafetyCore.G = (r.toCore rented advBad hHonestMapped).G := rfl
      have hAdm : r.toSafetyCore.Adm = (r.toCore rented advBad hHonestMapped).Adm := rfl
      have hRPre : r.toSafetyCore.recvPre p (t + 1) =
          (r.toCore rented advBad hHonestMapped).recvPre p (t + 1) := rfl
      rw [hG, hAdm, hRPre, hPost p t]
  refine ⟨hPost, hPre, fun p s => ?_⟩
  rw [MoltPetit.Model.TimedRunCoreH.produced, MoltPetit.Model.TimedRunCoreH.produced, hPre p s]
  rfl

private lemma u64OfNat_val_eq {x : Nat} (hx : x ≤ U64.max) : (u64OfNat x).val = x := by
  have hMax : U64.max = 18446744073709551615 := U64.max_eq
  change (BitVec.ofNat 64 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private lemma pre_div_K_le
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    r.pre p s / r.K ≤ s := by
  have hT := r.hT
  have hKPos : 0 < r.K := by omega
  have hHi := r.hPreHi p s hs1 hsH
  have hLt : r.pre p s < (s + 1) * r.K := by
    calc r.pre p s ≤ s * r.K + r.δ_t := hHi
      _ < s * r.K + r.K := by omega
      _ = (s + 1) * r.K := by ring
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hKPos).mpr hLt)

private lemma post_div_K_le
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    r.post p s / r.K ≤ s + 1 := by
  have hT := r.hT
  have hKPos : 0 < r.K := by omega
  have hHi := r.hPostHi p s hs1 hsH
  have hLt : r.post p s < (s + 2) * r.K := by
    calc r.post p s < (s + 1) * r.K + r.δ_t := by omega
      _ < (s + 1) * r.K + r.K := by omega
      _ = (s + 2) * r.K := by ring
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hKPos).mpr hLt)

private lemma rosterMatches_of_le {n now₁ now₂ : U64} {roster : RosterList}
    {rosterGen : Nat → Nat} (hle : now₁.val ≤ now₂.val)
    (h : RosterMatches n now₂ roster rosterGen) :
    RosterMatches n now₁ roster rosterGen := by
  intro j hj
  exact h j (Nat.le_trans hj (Nat.div_le_div_right hle))

private lemma toModelMode_ok (n : Nat) (rosterGen : Nat → Nat) (mode : SelectMode)
    (hRoster : mode = .Lock → rosterGen 0 = 0 ∧ Monotone rosterGen) :
    MoltPetit.Model.ModeSpecOk (toModelMode n rosterGen mode) := by
  cases mode with
  | Plain => exact MoltPetit.Model.ModeSpec.plain_ok n
  | KeyMono => exact MoltPetit.Model.ModeSpec.mode1_ok n
  | Sched era => exact MoltPetit.Model.ModeSpec.mode2_ok n (fun s => s / era.val) (Nat.zero_div _)
  | Lock => exact MoltPetit.Model.ModeSpec.mode3_ok n rosterGen (hRoster rfl).2 (hRoster rfl).1

private lemma standsFor_genCert
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    StandsFor I crypto n q mode r.G r.sG (.CC r.genCert .SNil) [toModelBlock r.G] := by
  obtain ⟨hG, hGModel, hSigG, hVer, stO, ts, hst, hts, hAttBody⟩ := r.hN1Genesis
  have hSigNil : sigs_ok I.CryptoInst n crypto .SNil = ok true := by rw [sigs_ok]
  have hIdsNil : ids_ok I crypto (some ts) .SNil = ok true := by rw [ids_ok]
  have hStrNil : strip_sigs .SNil = ok .Nil := by rw [strip_sigs]
  have hFull : fullChain r.G [] .Nil = [toModelBlock r.G] := by
    simp [fullChain, toModelChain]
  refine ⟨r.genCert, .SNil, [], .Nil, rfl, hStrNil, ?_, hFull.symm⟩
  cases mode with
  | Plain =>
    exact ⟨r.genCert, .SNil, stO, ts, none, none, rfl, hVer, hst, hts, ⟨rfl, rfl, hAttBody⟩,
      .Nil, hStrNil, hSigNil, hIdsNil, Or.inl rfl, trivial⟩
  | KeyMono =>
    obtain ⟨out, hout, hAttK⟩ := hAttBody
    exact ⟨r.genCert, .SNil, stO, ts, some out, none, rfl, hVer, hst, hts,
      ⟨out, rfl, rfl, hout, hAttK⟩, .Nil, hStrNil, hSigNil, hIdsNil, Or.inl rfl, out, rfl, rfl⟩
  | Sched era =>
    exact ⟨r.genCert, .SNil, stO, ts, none, none, rfl, hVer, hst, hts, ⟨rfl, rfl, hAttBody⟩,
      .Nil, hStrNil, hSigNil, hIdsNil, Or.inl rfl, Or.inl rfl, rfl⟩
  | Lock =>
    obtain ⟨gO, hgO, hAttL⟩ := hAttBody
    exact ⟨r.genCert, .SNil, stO, ts, none, some gO, rfl, hVer, hst, hts,
      ⟨gO, rfl, rfl, hgO, hAttL⟩, .Nil, hStrNil, hSigNil, hIdsNil, Or.inl rfl, gO, rfl, rfl⟩

private lemma wellFormedWith_of_wellFormed_attests
    {n q : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {sc : SignedChain} {bs : List (Block × Hash)}
    (hWF : WellFormed I crypto n q mode G sG (.CC cert sc))
    (hAtt : AttestsMode I crypto n q mode G sG cert bs) :
    WellFormedWith I crypto n q mode G sG bs (.CC cert sc) := by
  obtain ⟨bs₀, cert₀, sc₀, stO₀, ts₀, outOpt₀, gOpt₀, hcc, hver, hst₀, hts₀, hMode₀, hSuf₀⟩ := hWF
  injection hcc with hc hs; subst cert₀ sc₀
  obtain ⟨stO, ts, hst, hts, hAttBody⟩ := hAtt
  rw [hst₀] at hst; injection hst with hstEq; subst hstEq
  rw [hts₀] at hts; injection hts with htsEq; subst htsEq
  have hSufTransport : ∀
      (hView₀ : stateView n.val stO₀ = MoltPetit.Model.claimView
        (modelClaimOf n.val (toModelBlock G) ((bs₀.map Prod.fst).map toModelBlock)))
      (hView : stateView n.val stO₀ = MoltPetit.Model.claimView
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock))),
      SuffixNonClockOk I crypto n mode G bs stO₀ ts₀ outOpt₀ gOpt₀ sc := by
    intro hView₀ hView
    have hcv : MoltPetit.Model.claimView
          (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
        MoltPetit.Model.claimView
          (modelClaimOf n.val (toModelBlock G) ((bs₀.map Prod.fst).map toModelBlock)) :=
      hView.symm.trans hView₀
    have hTipSlot : (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot =
        (modelClaimOf n.val (toModelBlock G) ((bs₀.map Prod.fst).map toModelBlock)).tipSlot :=
      congrArg (fun v => v.2.1) hcv
    have hTail : (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tail.map (·.slot) =
        (modelClaimOf n.val (toModelBlock G) ((bs₀.map Prod.fst).map toModelBlock)).tail.map (·.slot) :=
      congrArg (fun v => v.2.2.2) hcv
    obtain ⟨tl, hstrip, hsig, hids, hnil_or, hModeSuf⟩ := hSuf₀
    refine ⟨tl, hstrip, hsig, hids, ?_, hModeSuf⟩
    rcases hnil_or with rfl | ⟨s1, tl', sTip, rfl, hLast, hHt, hSl, hPrev, hLinks, hDense⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s1, tl', sTip, rfl, hLast, hHt, hSl, hPrev, hLinks, fun u hu1 hu2 => ?_⟩
      rw [hTipSlot] at hu1
      rw [windowCount_append_eq_of_map_slot hTail]
      exact hDense u hu1 hu2
  cases mode with
  | Plain =>
    obtain ⟨rfl, rfl, hA₀⟩ := hMode₀
    obtain ⟨_, _, hv₀⟩ := attestsCore_history hn hq hG hSigG hA₀
    obtain ⟨_, _, hv⟩ := attestsCore_history hn hq hG hSigG hAttBody
    exact ⟨cert, sc, stO₀, ts₀, none, none, rfl, hver, hst₀, hts₀, ⟨rfl, rfl, hAttBody⟩,
      hSufTransport hv₀ hv⟩
  | KeyMono =>
    obtain ⟨out₀, rfl, rfl, hout₀, hA₀⟩ := hMode₀
    obtain ⟨out, hout, hA⟩ := hAttBody
    rw [hout₀] at hout; injection hout with houtEq; subst houtEq
    obtain ⟨_, _, _, hv₀⟩ := attestsK_history hn hq hG hSigG hA₀
    obtain ⟨_, _, _, hv⟩ := attestsK_history hn hq hG hSigG hA
    exact ⟨cert, sc, stO₀, ts₀, some out₀, none, rfl, hver, hst₀, hts₀,
      ⟨out₀, rfl, rfl, hout₀, hA⟩, hSufTransport hv₀ hv⟩
  | Sched era =>
    obtain ⟨rfl, rfl, hA₀⟩ := hMode₀
    have hera := hEra era rfl
    obtain ⟨_, _, hv₀, _⟩ := attestsSched_history hn hq hera hG hSigG hA₀
    obtain ⟨_, _, hv, _⟩ := attestsSched_history hn hq hera hG hSigG hAttBody
    exact ⟨cert, sc, stO₀, ts₀, none, none, rfl, hver, hst₀, hts₀, ⟨rfl, rfl, hAttBody⟩,
      hSufTransport hv₀ hv⟩
  | Lock =>
    obtain ⟨gO₀, rfl, rfl, hgO₀, hA₀⟩ := hMode₀
    obtain ⟨gO, hgO, hA⟩ := hAttBody
    rw [hgO₀] at hgO; injection hgO with hgOEq; subst hgOEq
    obtain ⟨_, _, _, hv₀⟩ := attestsLock_history hn hq hG hSigG hA₀
    obtain ⟨_, _, _, hv⟩ := attestsLock_history hn hq hG hSigG hA
    exact ⟨cert, sc, stO₀, ts₀, none, some gO₀, rfl, hver, hst₀, hts₀,
      ⟨gO₀, rfl, rfl, hgO₀, hA⟩, hSufTransport hv₀ hv⟩

private lemma sel_modeAdm_eq
    (I : CryptoD C) (crypto : C) (n : U64) (Δ now : Nat)
    (rosterGen : Nat → Nat) (mode : SelectMode) (G : Block) (H : Nat)
    (cur cand : MoltPetit.Model.Chain) :
    MoltPetit.Model.sel n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
      (fun B => ModeAdm I crypto n mode G B ∧ B.slot ≤ H) cur cand =
    MoltPetit.Model.sel n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
      (fun B => DSigned I crypto n G B ∧ B.slot ≤ H) cur cand := by
  classical
  unfold MoltPetit.Model.sel
  have hCond :
      MoltPetit.Model.selCond n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
        (fun B => ModeAdm I crypto n mode G B ∧ B.slot ≤ H) cur cand ↔
      MoltPetit.Model.selCond n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
        (fun B => DSigned I crypto n G B ∧ B.slot ≤ H) cur cand := by
    constructor
    · rintro ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hBetter⟩
      refine ⟨hV, hChk, hHead, ?_, hTipLe, hRec, hL1, hBetter⟩
      intro B hB
      rcases hAdm B hB with hG | ⟨⟨hMA, hSl⟩, hFilt⟩
      · exact Or.inl hG
      · exact Or.inr ⟨⟨hMA.1, hSl⟩, hFilt⟩
    · rintro ⟨hV, hChk, hHead, hAdm, hTipLe, hRec, hL1, hBetter⟩
      refine ⟨hV, hChk, hHead, ?_, hTipLe, hRec, hL1, hBetter⟩
      intro B hB
      rcases hAdm B hB with hG | ⟨⟨hDS, hSl⟩, hFilt⟩
      · exact Or.inl hG
      · refine Or.inr ⟨⟨⟨hDS, ?_⟩, hSl⟩, hFilt⟩
        cases mode with
        | Plain | KeyMono | Lock => trivial
        | Sched era =>
          change MoltPetit.Model.schedPinned (fun s => s / era.val) cand = true at hChk
          rw [MoltPetit.Model.schedPinned, List.all_eq_true] at hChk
          exact decide_eq_true_eq.mp (hChk B hB)
  by_cases h : MoltPetit.Model.selCond n.val Δ now (toModelMode n.val rosterGen mode)
      (toModelBlock G) (fun B => DSigned I crypto n G B ∧ B.slot ≤ H) cur cand
  · simp [hCond.mpr h, h]
  · simp [mt hCond.mp h, h]

private lemma foldl_sel_modeAdm_eq
    (I : CryptoD C) (crypto : C) (n : U64) (Δ now : Nat)
    (rosterGen : Nat → Nat) (mode : SelectMode) (G : Block) (H : Nat)
    (cs : List MoltPetit.Model.Chain) (cur : MoltPetit.Model.Chain) :
    cs.foldl (MoltPetit.Model.sel n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
      (fun B => ModeAdm I crypto n mode G B ∧ B.slot ≤ H)) cur =
    cs.foldl (MoltPetit.Model.sel n.val Δ now (toModelMode n.val rosterGen mode) (toModelBlock G)
      (fun B => DSigned I crypto n G B ∧ B.slot ≤ H)) cur := by
  induction cs generalizing cur with
  | nil => rfl
  | cons cand rest ih =>
    simp only [List.foldl_cons, sel_modeAdm_eq]
    exact ih _

private noncomputable def wireListToModelRecvList
    (I : CryptoD C) (crypto : C) (n q : U64) (mode : SelectMode) (rosterGen : Nat → Nat)
    (G : Block) (sG : Hash) (log : MoltPetit.Model.TimedLog) (H r_slot : Nat)
    (availAll : Bool) (cs : List WireCertifiedChain) :
    List MoltPetit.Model.Chain :=
  open Classical in
  cs.filterMap fun cand =>
    if h : ∃ c, InRecvList I crypto n q mode rosterGen G sG cand ∧
        ∃ cert wsfx sc bs tl stO, cand = .WCC cert wsfx ∧
          I.cert_state crypto cert = ok stO ∧
          stO.tip_slot.val ≤ H ∧
          build_deployed_suffix I crypto cert wsfx = ok sc ∧
          strip_sigs sc = ok tl ∧
          WellFormedWith I crypto n q mode G sG bs (.CC cert sc) ∧
          c = fullChain G bs tl ∧
          (∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot) ∧
          (availAll = true →
            ∀ B ∈ c, MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot)
    then some (Classical.choose h)
    else none

private lemma validChain_slot_le_tipSlotD {n : Nat} {c : MoltPetit.Model.Chain}
    {B : MoltPetit.Model.Block} (hV : MoltPetit.Model.validChain n c = true) (hB : B ∈ c) :
    B.slot ≤ MoltPetit.Model.tipSlotD c := by
  have hSound := MoltPetit.Model.validChain_sound hV
  have hNe : c ≠ [] := by intro h; subst h; simp at hB
  obtain ⟨tip, hLast⟩ := Option.ne_none_iff_exists'.mp
    (fun h => hNe (List.getLast?_eq_none_iff.mp h))
  have hTipEq : MoltPetit.Model.tipSlotD c = tip.slot := by simp [MoltPetit.Model.tipSlotD, hLast]
  have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
    unfold MoltPetit.Model.blockAt?
    rw [← List.getLast?_eq_getElem?]
    exact hLast
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hB
  have hAt : MoltPetit.Model.blockAt? c idx = some B := by
    unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
  rw [hTipEq]
  by_cases heq : idx = c.length - 1
  · rw [heq, hLastAt] at hAt; injection hAt with hb; rw [hb]
  · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hSound.2.1 hAt hLastAt (by omega))

private lemma standsFor_select_step
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {now : U64} (hNowH : now.val ≤ H)
    {r_slot : Nat} (hrSlot : r_slot ≤ H + 1)
    {cands : WireCertifiedChainList}
    (hTot : ∀ cand ∈ filterRosterCands n now mode rosterGen (wireCertListToList cands),
      CryptoTotalOn I crypto n mode cand)
    (hN0 : ∀ cert wsfx, .WCC cert wsfx ∈ wireCertListToList cands →
      I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode r.G r.sG cert bs ∧
        (InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) →
          ∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot))
    (hSufAvail : ∀ cand ∈ wireCertListToList cands,
      InRecvList I crypto n q mode rosterGen r.G r.sG cand →
      ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
        build_deployed_suffix I crypto cert wsfx = ok sc →
        strip_sigs sc = ok tl →
        ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot)
    (hPref : mode = .Lock →
      ∀ cand ∈ filterRosterCands n now mode rosterGen (wireCertListToList cands),
        ∀ cert wsfx sc bs,
          cand = .WCC cert wsfx →
          build_deployed_suffix I crypto cert wsfx = ok sc →
          validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
          AttestsMode I crypto n q .Lock r.G r.sG cert bs →
          (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) →
          Mode3PrefixRosterOk n r.G bs rosterGen)
    {cur nextPair : CertifiedChain} {c_cur : MoltPetit.Model.Chain}
    (hCur : StandsFor I crypto n q mode r.G r.sG cur c_cur)
    (hSel : select_node_wire_list I n delta now mode r.roster crypto cur cands = ok nextPair) :
    StandsFor I crypto n q mode r.G r.sG nextPair
      ((wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H r_slot true cands).foldl
        (MoltPetit.Model.sel n.val delta.val now.val (toModelMode n.val rosterGen mode)
          (toModelBlock r.G) r.toSafetyCore.Adm) c_cur) := by
  classical
  let Adm0 : MoltPetit.Model.Block → Prop := fun B => DSigned I crypto n r.G B ∧ B.slot ≤ H
  have hG := r.hN1Genesis.1
  have hSigG := r.hN1Genesis.2.2.1
  have hNowMax : now.val + 1 + n.val ≤ U64.max := by have := r.hHMax; omega
  have hRoster : mode = .Lock → RosterMatches n now r.roster rosterGen := fun hm => by
    have hHVal : (u64OfNat H).val = H := u64OfNat_val_eq (by have := r.hHMax; omega)
    exact rosterMatches_of_le (by rw [hHVal]; exact hNowH) (r.hRosterLookup hm)
  have hRelAux : ∀ (cs : List WireCertifiedChain),
      (∀ cand ∈ filterRosterCands n now mode rosterGen cs, CryptoTotalOn I crypto n mode cand) →
      (∀ cert wsfx, .WCC cert wsfx ∈ cs →
        I.CryptoInst.cert_verify crypto cert = ok true →
        ∃ bs, AttestsMode I crypto n q mode r.G r.sG cert bs ∧
          (InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) →
            ∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot)) →
      (∀ cand ∈ cs, InRecvList I crypto n q mode rosterGen r.G r.sG cand →
        ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
          build_deployed_suffix I crypto cert wsfx = ok sc →
          strip_sigs sc = ok tl →
          ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) →
      (mode = .Lock → ∀ cand ∈ filterRosterCands n now mode rosterGen cs,
        ∀ cert wsfx sc bs, cand = .WCC cert wsfx →
          build_deployed_suffix I crypto cert wsfx = ok sc →
          validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
          AttestsMode I crypto n q .Lock r.G r.sG cert bs →
          (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) →
          Mode3PrefixRosterOk n r.G bs rosterGen) →
      ∃ bss recv,
        RecvPairsRel I crypto n q mode rosterGen r.G r.sG
          (filterRosterCands n now mode rosterGen cs) bss recv ∧
        (mode = .Lock →
          ∀ p ∈ (filterRosterCands n now mode rosterGen cs).zip bss, ∀ cert wsfx sc bs,
            p = (.WCC cert wsfx, some bs) →
            build_deployed_suffix I crypto cert wsfx = ok sc →
            validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
            WireMode3SuffixOk n .Lock rosterGen (.WCC cert wsfx) →
            Mode3PrefixRosterOk n r.G bs rosterGen) ∧
        (∀ c0, recv.foldl (MoltPetit.Model.sel n.val delta.val now.val
            (toModelMode n.val rosterGen mode) (toModelBlock r.G) Adm0) c0 =
          (wireListToModelRecvList I crypto n q mode rosterGen r.G r.sG r.log H r_slot true
            cs).foldl
            (MoltPetit.Model.sel n.val delta.val now.val (toModelMode n.val rosterGen mode)
              (toModelBlock r.G) Adm0) c0) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ _ _
      have hNilF : filterRosterCands n now mode rosterGen [] = [] := by cases mode <;> rfl
      rw [hNilF]
      refine ⟨[], [], .nil, fun _ _ hp => by simp at hp, fun _ => by simp [wireListToModelRecvList]⟩
    | cons cand rest ih =>
      intro hTotC hN0C hSufC hPrefC
      have hTotRest : ∀ cand' ∈ filterRosterCands n now mode rosterGen rest,
          CryptoTotalOn I crypto n mode cand' := by
        intro cand' hc'
        apply hTotC
        cases mode with
        | Plain | KeyMono | Sched _ => exact List.mem_cons_of_mem _ hc'
        | Lock =>
          dsimp [filterRosterCands] at hc' ⊢
          rw [List.filter_cons]
          split_ifs <;> simp [hc']
      have hN0Rest : ∀ cert wsfx, .WCC cert wsfx ∈ rest →
          I.CryptoInst.cert_verify crypto cert = ok true →
          ∃ bs, AttestsMode I crypto n q mode r.G r.sG cert bs ∧
            (InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) →
              ∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
                MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) :=
        fun cert wsfx hc => hN0C cert wsfx (List.mem_cons_of_mem _ hc)
      have hSufRest : ∀ cand' ∈ rest, InRecvList I crypto n q mode rosterGen r.G r.sG cand' →
          ∀ cert wsfx sc tl, cand' = .WCC cert wsfx →
            build_deployed_suffix I crypto cert wsfx = ok sc →
            strip_sigs sc = ok tl →
            ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot :=
        fun cand' hc' => hSufC cand' (List.mem_cons_of_mem _ hc')
      have hPrefRest : mode = .Lock → ∀ cand' ∈ filterRosterCands n now mode rosterGen rest,
          ∀ cert wsfx sc bs, cand' = .WCC cert wsfx →
            build_deployed_suffix I crypto cert wsfx = ok sc →
            validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
            AttestsMode I crypto n q .Lock r.G r.sG cert bs →
            (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) →
            Mode3PrefixRosterOk n r.G bs rosterGen := by
        intro hm cand' hc'
        apply hPrefC hm cand'
        subst hm
        dsimp [filterRosterCands] at hc' ⊢
        rw [List.filter_cons]
        split_ifs <;> simp [hc']
      obtain ⟨bss, recv, hRelR, hPrefR, hFoldR⟩ := ih hTotRest hN0Rest hSufRest hPrefRest
      have hFiltCons : (mode ≠ .Lock ∨ CandPassesRoster n now rosterGen cand) →
          filterRosterCands n now mode rosterGen (cand :: rest) =
            cand :: filterRosterCands n now mode rosterGen rest := by
        intro hPass
        cases mode with
        | Plain | KeyMono | Sched _ => rfl
        | Lock =>
          rcases hPass with hNe | hPR
          · exact absurd rfl hNe
          · dsimp [filterRosterCands]; rw [List.filter_cons, if_pos (decide_eq_true hPR)]
      by_cases hInFilt : mode ≠ .Lock ∨ CandPassesRoster n now rosterGen cand
      · have hFiltEq := hFiltCons hInFilt
        have hCandInFilt : cand ∈ filterRosterCands n now mode rosterGen (cand :: rest) := by
          rw [hFiltEq]; exact List.mem_cons_self
        by_cases hOk : WireNonClockOk I crypto n q mode r.G r.sG cand
        · obtain ⟨cert, wsfx, sc, rfl, hNeNil, hBuild, hWF0⟩ := hOk
          have hVer : I.CryptoInst.cert_verify crypto cert = ok true := by
            obtain ⟨_, cert₀, _, _, _, _, _, hcc₀, hVer, _⟩ := hWF0
            injection hcc₀ with hce _
            subst cert₀
            exact hVer
          obtain ⟨bs, hAtt, hPrefAvail⟩ := hN0C cert wsfx List.mem_cons_self hVer
          have hWF : WellFormedWith I crypto n q mode r.G r.sG bs (.CC cert sc) :=
            wellFormedWith_of_wellFormed_attests r.hn r.hq r.hEra hG hSigG hWF0 hAtt
          have hWFc := hWF
          obtain ⟨cert', sc', _, _, _, _, hcc', _, _, _, _, hSuf⟩ := hWFc
          injection hcc' with _ hse
          subst sc'
          obtain ⟨tl, hStrip, _⟩ := hSuf
          have hInRecv : InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) := by
            refine ⟨⟨cert, wsfx, sc, rfl, hNeNil, hBuild, bs, hWF⟩, ?_⟩
            cases mode with
            | Plain | KeyMono | Sched _ => trivial
            | Lock =>
              rcases hInFilt with hNe | hPR
              · exact absurd rfl hNe
              · exact fun wb hwb => (hPR wb hwb).2
          have hPrefAvail := hPrefAvail hInRecv
          let c := fullChain r.G bs tl
          have hSufAv := hSufC (.WCC cert wsfx) List.mem_cons_self hInRecv cert wsfx sc tl rfl
            hBuild hStrip
          have hCAvail : ∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot := by
            intro B hB
            dsimp only [c] at hB
            rw [fullChain, List.mem_append] at hB
            rcases hB with hB | hB
            · exact hPrefAvail B hB
            · exact hSufAv B hB
          have hRel' : RecvPairsRel I crypto n q mode rosterGen r.G r.sG
              (filterRosterCands n now mode rosterGen (.WCC cert wsfx :: rest))
              (some bs :: bss) (c :: recv) := by
            rw [hFiltEq]
            exact RecvPairsRel.keep hInRecv ⟨cert, wsfx, sc, tl, rfl, hBuild, hStrip, hWF, rfl⟩ hRelR
          refine ⟨some bs :: bss, c :: recv, hRel', ?_, ?_⟩
          · intro hm p hp cert' wsfx' sc' bs' hpEq hB' hV' _
            rw [hFiltEq, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hpRest
            · injection hpEq with hcEq hbEq
              injection hcEq with hc1 hc2; subst hc1 hc2
              injection hbEq with hbEq; subst hbEq
              rw [hBuild] at hB'; injection hB' with hsc'; subst hsc'
              exact hPrefC hm (.WCC cert wsfx) (hm ▸ hCandInFilt) cert wsfx sc bs rfl hBuild
                hV' (hm ▸ hAtt) hPrefAvail
            · exact hPrefR hm p hpRest cert' wsfx' sc' bs' hpEq hB' hV' (by assumption)
          · intro c0
            rw [List.foldl_cons, wireListToModelRecvList, List.filterMap_cons]
            have hWF00 := hWF
            obtain ⟨cert', _, stO, _, _, _, hcc', _, hstO, _⟩ := hWF00
            injection hcc' with hc _; subst cert'
            have hExSF : StandsFor I crypto n q mode r.G r.sG (.CC cert sc) c :=
              ⟨cert, sc, bs, tl, rfl, hStrip, hWF, rfl⟩
            have hProps := standsFor_chain_props r.hn r.hq rosterGen r.hEra hG hSigG hExSF
            have hTipEq := standsFor_tip_eq r.hn r.hq r.hEra hG hSigG hExSF
            obtain ⟨stO', _, _, tipS, _, _, _, tip, hstO', _, _, htipS, _, _, _, _, hLast,
              htipSD, htipSlot, _⟩ := hTipEq
            rw [hstO] at hstO'; injection hstO' with hStEq; subst hStEq
            by_cases hStSlot : stO.tip_slot.val ≤ H
            · have hExCond : ∃ c', InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) ∧
                  ∃ cert' wsfx' sc' bs' tl' stO',
                    WireCertifiedChain.WCC cert wsfx = WireCertifiedChain.WCC cert' wsfx' ∧
                    I.cert_state crypto cert' = ok stO' ∧
                    stO'.tip_slot.val ≤ H ∧
                    build_deployed_suffix I crypto cert' wsfx' = ok sc' ∧
                    strip_sigs sc' = ok tl' ∧
                    WellFormedWith I crypto n q mode r.G r.sG bs' (.CC cert' sc') ∧
                    c' = fullChain r.G bs' tl' ∧
                    (∀ B ∈ (r.G :: bs'.map Prod.fst).map toModelBlock,
                      MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) ∧
                    (true = true →
                      ∀ B ∈ c', MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) :=
                ⟨c, hInRecv, cert, wsfx, sc, bs, tl, stO, rfl, hstO, hStSlot, hBuild, hStrip, hWF,
                  rfl, hPrefAvail, fun _ => hCAvail⟩
              rw [dif_pos hExCond]
              dsimp only
              rw [List.foldl_cons]
              let c' := Classical.choose hExCond
              obtain ⟨_, cert', wsfx', sc', bs', tl', stO', hEqW, hstO', _, hB', hS', hWF', hC', _,
                hC'Av⟩ := Classical.choose_spec hExCond
              injection hEqW with hc1 hc2; subst cert' wsfx'
              rw [hstO] at hstO'; injection hstO' with hStEq'; subst stO'
              rw [hBuild] at hB'; injection hB' with hsc'; subst sc'
              have hC'SF : StandsFor I crypto n q mode r.G r.sG (.CC cert sc) c' :=
                ⟨cert, sc, bs', tl', rfl, hS', hWF', hC'⟩
              have hTipEq' := standsFor_tip_eq r.hn r.hq r.hEra hG hSigG hC'SF
              obtain ⟨stO'', _, _, tipS', _, _, _, _, hstO'', _, _, htipS', _, _, _, _, _, htipSD',
                _⟩ := hTipEq'
              rw [hstO] at hstO''; injection hstO'' with hStEq''; subst stO''
              rw [htipS] at htipS'; injection htipS' with htsEq; subst htsEq
              have hSelEq :
                  MoltPetit.Model.sel n.val delta.val now.val (toModelMode n.val rosterGen mode)
                    (toModelBlock r.G) Adm0 c0 c =
                  MoltPetit.Model.sel n.val delta.val now.val (toModelMode n.val rosterGen mode)
                    (toModelBlock r.G) Adm0 c0 c' := by
                by_cases hTipNow : MoltPetit.Model.tipSlotD c ≤ now.val
                · have hTipNow' : MoltPetit.Model.tipSlotD c' ≤ now.val := by
                    rw [← htipSD', htipSD]; exact hTipNow
                  have hInj : MoltPetit.Model.ChainsIdInjective c c' := by
                    intro B B' hB hB' hId
                    have hProps' := standsFor_chain_props r.hn r.hq rosterGen r.hEra hG hSigG hC'SF
                    have hBAv : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) :=
                      Or.elim hB
                        (fun h => MoltPetit.Model.availableAt_mono hrSlot (hCAvail B h))
                        (fun h => MoltPetit.Model.availableAt_mono hrSlot (hC'Av rfl B h))
                    have hB'Av : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B' (H + 1) :=
                      Or.elim hB'
                        (fun h => MoltPetit.Model.availableAt_mono hrSlot (hCAvail B' h))
                        (fun h => MoltPetit.Model.availableAt_mono hrSlot (hC'Av rfl B' h))
                    have hBSl : B.slot ≤ H :=
                      Or.elim hB
                        (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hProps.2.2.1 h)
                          (Nat.le_trans hTipNow hNowH))
                        (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hProps'.2.2.1 h)
                          (Nat.le_trans hTipNow' hNowH))
                    have hB'Sl : B'.slot ≤ H :=
                      Or.elim hB'
                        (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hProps.2.2.1 h)
                          (Nat.le_trans hTipNow hNowH))
                        (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hProps'.2.2.1 h)
                          (Nat.le_trans hTipNow' hNowH))
                    have hBDS : DSigned I crypto n r.G B :=
                      Or.elim hB
                        (fun h => hProps.2.2.2.2.2.2 B h)
                        (fun h => hProps'.2.2.2.2.2.2 B h)
                    have hB'DS : DSigned I crypto n r.G B' :=
                      Or.elim hB'
                        (fun h => hProps.2.2.2.2.2.2 B' h)
                        (fun h => hProps'.2.2.2.2.2.2 B' h)
                    exact r.hIdInj hBAv hB'Av (Or.inr ⟨hBDS, hBSl⟩) (Or.inr ⟨hB'DS, hB'Sl⟩) hId
                  rw [standsFor_unique r.hn r.hq r.hEra hG hSigG hInj hExSF hC'SF]
                · have hTipNow' : ¬ MoltPetit.Model.tipSlotD c' ≤ now.val := by
                    rw [← htipSD', htipSD]; exact hTipNow
                  rw [MoltPetit.Model.sel, if_neg (fun h => hTipNow h.2.2.2.2.1),
                      MoltPetit.Model.sel, if_neg (fun h => hTipNow' h.2.2.2.2.1)]
              rw [hSelEq]
              exact hFoldR _
            · have hNotEx : ¬ ∃ c', InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) ∧
                  ∃ cert' wsfx' sc' bs' tl' stO',
                    WireCertifiedChain.WCC cert wsfx = WireCertifiedChain.WCC cert' wsfx' ∧
                    I.cert_state crypto cert' = ok stO' ∧
                    stO'.tip_slot.val ≤ H ∧
                    build_deployed_suffix I crypto cert' wsfx' = ok sc' ∧
                    strip_sigs sc' = ok tl' ∧
                    WellFormedWith I crypto n q mode r.G r.sG bs' (.CC cert' sc') ∧
                    c' = fullChain r.G bs' tl' ∧
                    (∀ B ∈ (r.G :: bs'.map Prod.fst).map toModelBlock,
                      MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) ∧
                    (true = true →
                      ∀ B ∈ c', MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) := by
                rintro ⟨_, _, cert', wsfx', _, _, _, stO', hEqW, hst', hLeH, _⟩
                injection hEqW with hc1 hc2; subst cert' wsfx'
                rw [hstO] at hst'; injection hst' with hstEq'; subst stO'
                exact hStSlot hLeH
              rw [dif_neg hNotEx]
              dsimp only
              have hTipGt : now.val < MoltPetit.Model.tipSlotD c := by
                obtain ⟨cert'', sc'', stO'', _, _, _, hcc'', _, hstO'', _, _, hSuf⟩ := hWF
                injection hcc'' with hc'' hsc''; subst cert'' sc''
                rw [hstO] at hstO''; injection hstO'' with hstEq''; subst stO''
                obtain ⟨tl', hStr', _, _, hOr, _⟩ := hSuf
                rw [hStrip] at hStr'; injection hStr' with htl; subst tl'
                rcases hOr with rfl | ⟨s1, tl'', sTip, hTlEq, hLast', _, hStLt, _⟩
                · rw [build_deployed_suffix, hstO, bind_tc_ok] at hBuild
                  obtain ⟨ts', _, hBuild⟩ := bind_inv hBuild
                  cases wsfx with
                  | WNil => exact absurd rfl hNeNil
                  | WCons wb _ rest =>
                    rw [build_signed_chain_from] at hBuild
                    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
                    obtain ⟨_, _, hsc⟩ := bind_inv hBuild
                    injection hsc with hsc; subst hsc
                    rw [strip_sigs] at hStrip
                    obtain ⟨_, _, htl⟩ := bind_inv hStrip
                    cases htl
                · have hS1Mem : toModelBlock s1 ∈ c := by
                    dsimp [c]; rw [fullChain, List.mem_append, hTlEq, toModelChain_cons]
                    exact Or.inr List.mem_cons_self
                  have hS1Le : (toModelBlock s1).slot ≤ MoltPetit.Model.tipSlotD c := by
                    rw [← htipSD, ← htipSlot]
                    have hStrict := (MoltPetit.Model.validChain_sound hProps.2.2.1).2.1
                    have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
                      unfold MoltPetit.Model.blockAt?
                      rw [List.getLast?_eq_getElem?] at hLast
                      simpa [hProps.1] using hLast
                    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hS1Mem
                    have hAt : MoltPetit.Model.blockAt? c idx = some (toModelBlock s1) := by
                      unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
                    by_cases heq : idx = c.length - 1
                    · rw [heq, hLastAt] at hAt; injection hAt with hB'; rw [hB']
                    · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
                  omega
              rw [MoltPetit.Model.sel, if_neg (fun h => by have := h.2.2.2.2.1; omega)]
              exact hFoldR c0
        · have hRel' : RecvPairsRel I crypto n q mode rosterGen r.G r.sG
              (filterRosterCands n now mode rosterGen (cand :: rest)) (none :: bss) recv := by
            rw [hFiltEq]
            exact RecvPairsRel.drop hOk hRelR
          refine ⟨none :: bss, recv, hRel', ?_, ?_⟩
          · intro hm p hp cert' wsfx' sc' bs' hpEq
            rw [hFiltEq, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with hEq | hpRest
            · rw [hEq] at hpEq; cases hpEq
            · exact hPrefR hm p hpRest cert' wsfx' sc' bs' hpEq
          · intro c0
            have hNotEx : ¬ ∃ c', InRecvList I crypto n q mode rosterGen r.G r.sG cand ∧
                ∃ cert wsfx sc bs tl stO, cand = .WCC cert wsfx ∧
                  I.cert_state crypto cert = ok stO ∧
                  stO.tip_slot.val ≤ H ∧
                  build_deployed_suffix I crypto cert wsfx = ok sc ∧
                  strip_sigs sc = ok tl ∧
                  WellFormedWith I crypto n q mode r.G r.sG bs (.CC cert sc) ∧
                  c' = fullChain r.G bs tl ∧
                  (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
                    MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) ∧
                  (true = true →
                    ∀ B ∈ c', MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) := by
              rintro ⟨_, hIn, _⟩; exact hOk hIn.1
            rw [wireListToModelRecvList, List.filterMap_cons, dif_neg hNotEx]
            exact hFoldR c0
      · have hLock : mode = .Lock := by
          by_contra hNe; exact hInFilt (Or.inl hNe)
        have hNotPR : ¬ CandPassesRoster n now rosterGen cand := fun h => hInFilt (Or.inr h)
        have hFiltEq : filterRosterCands n now mode rosterGen (cand :: rest) =
            filterRosterCands n now mode rosterGen rest := by
          subst hLock; dsimp [filterRosterCands]
          rw [List.filter_cons, if_neg (by simp [hNotPR])]
        refine ⟨bss, recv, hFiltEq ▸ hRelR, fun hm => hFiltEq ▸ hPrefR hm, fun c0 => ?_⟩
        rw [wireListToModelRecvList, List.filterMap_cons]
        split_ifs with hEx
        · obtain ⟨hIn, cert, wsfx, sc, bs, tl, _, rfl, _, _, hBuild, hStrip, hWF, hEqC, _⟩ :=
            Classical.choose_spec hEx
          let c' := Classical.choose hEx
          have hDrop1 : (.WCC cert wsfx : WireCertifiedChain) ∉
              filterRosterCands n now .Lock rosterGen [.WCC cert wsfx] := by
            dsimp [filterRosterCands]
            simp [hNotPR]
          have hSF' : StandsFor I crypto n q .Lock r.G r.sG (.CC cert sc) c' :=
            ⟨cert, sc, bs, tl, rfl, hStrip, hLock ▸ hWF, hEqC⟩
          have hNoop := (inRecvList_dropped_by_filterRosterCands_sel_noop r.hn r.hq hG hSigG
            List.mem_cons_self hDrop1 (hLock ▸ hIn) rfl hBuild hSF').2 delta Adm0 c0
          have hModeEq : toModelMode n.val rosterGen mode = toModelMode n.val rosterGen .Lock :=
            congrArg (toModelMode n.val rosterGen) hLock
          dsimp only
          rw [List.foldl_cons]
          rw [← hModeEq] at hNoop
          rw [hNoop]
          exact hFoldR c0
        · dsimp only; exact hFoldR c0
  obtain ⟨bss, recv, hRel, hPrefRel, hFoldEq⟩ := hRelAux (wireCertListToList cands) hTot hN0 hSufAvail hPref
  obtain ⟨res, hSelRes, hResSF⟩ := select_node_wire_list_foldlM_equiv r.hn r.hnMax r.hq hNowMax
    r.hEra hRoster hG hSigG hTot (fun cert wsfx hc hv => by
      obtain ⟨bs, hA, _⟩ := hN0 cert wsfx (by
        cases mode with
        | Plain | KeyMono | Sched _ => exact hc
        | Lock =>
          dsimp [filterRosterCands] at hc
          exact (List.mem_filter.mp hc).1) hv
      exact ⟨bs, hA⟩)
    (Adm := Adm0) (fun B _ hB hDS => ⟨hDS, Nat.le_trans hB hNowH⟩) hRel hPrefRel hCur
  rw [hSel] at hSelRes; injection hSelRes with hResEq; subst res
  have hEqRecv : (wireListToModelRecvList I crypto n q mode rosterGen r.G r.sG r.log H r_slot true
      (wireCertListToList cands)) =
      wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H r_slot true cands := rfl
  rw [hFoldEq c_cur, hEqRecv, ← foldl_sel_modeAdm_eq] at hResSF
  exact hResSF

/-- **Node chains equal core chains (`preChain` / `postChain`)**: up to slot `H`, every honest
    node's `postPair p t` stands for `postChain p t`, every `prePair p s` stands for
    `preChain p s`, and every `signedPre p s` (for own slot `1 ≤ s ≤ H`) stands for
    `preChain p s`. -/
theorem CertifiedNodeRun.S3_chains_eq
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty) :
    (∀ (p : r.Owner) (t : Nat), t ≤ H →
      StandsFor I crypto n q mode r.G r.sG (r.postPair p t) (r.toSafetyCore.postChain p t)) ∧
    (∀ (p : r.Owner) (s : Nat), s ≤ H →
      StandsFor I crypto n q mode r.G r.sG (r.prePair p s) (r.toSafetyCore.preChain p s)) ∧
    (∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
      StandsFor I crypto n q mode r.G r.sG (r.signedPre p s) (r.toSafetyCore.preChain p s)) := by
  have hPost : ∀ (p : r.Owner) (t : Nat), t ≤ H →
      StandsFor I crypto n q mode r.G r.sG (r.postPair p t) (r.toSafetyCore.postChain p t) := by
    intro p t htH
    induction t with
    | zero =>
      rw [(r.hN1Start p).1]
      change StandsFor I crypto n q mode r.G r.sG (.CC r.genCert .SNil)
        [MoltPetit.Model.genesisBlock (hashToNat r.G.id)]
      rw [← r.hN1Genesis.2.1]
      exact standsFor_genCert r
    | succ t ih =>
      have htH' : t ≤ H := Nat.le_trans (Nat.le_succ t) htH
      have hPostT := ih htH'
      have hPreStart : StandsFor I crypto n q mode r.G r.sG (r.preStartPair p (t + 1))
          (r.toSafetyCore.postChain p t) :=
        (r.hN6PreUpdate p (t + 1) (Nat.succ_pos t) htH).2 _ hPostT
      have hNowPre : (u64OfNat t).val ≤ H := by
        rw [u64OfNat_val_eq (by have := r.hHMax; omega)]; exact htH'
      have hPreStep : StandsFor I crypto n q mode r.G r.sG (r.prePair p (t + 1))
          (r.toSafetyCore.preChain p (t + 1)) := by
        have hStep := standsFor_select_step r hNowPre
          (Nat.le_trans (pre_div_K_le r (Nat.succ_pos t) htH) (Nat.le_trans htH (Nat.le_succ H)))
          (r.hRecvCryptoTotal p (t + 1) (Nat.succ_pos t) htH).1
          (fun cert wsfx hc hv => r.hN0RecvPre p (t + 1) cert wsfx (Nat.succ_pos t) htH hc hv)
          (fun cand hc hIn cert wsfx sc tl hEq hB hS =>
            r.hRecvPreSuffixAvail p (t + 1) cand (Nat.succ_pos t) htH hc hIn cert wsfx sc tl
              hEq hB hS)
          (fun hm cand hc cert wsfx sc bs hEq hB hV hA hAv =>
            hPrefix hm p (t + 1) false (Nat.succ_pos t) htH cand hc cert wsfx sc bs hEq hB hV hA
              (by simpa using hAv))
          hPreStart (r.hN6PreSelect p (t + 1) (Nat.succ_pos t) htH)
        have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
        have hRec : r.toSafetyCore.recvPre p (t + 1) =
            wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (r.pre p (t + 1) / r.K)
              true (r.recvPreWire p (t + 1)) := by
          dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPre]
          rw [if_pos ⟨Nat.succ_pos t, htH⟩]
        have htVal : (u64OfNat t).val = t := u64OfNat_val_eq (by have := r.hHMax; omega)
        rw [MoltPetit.Model.TimedRunCoreH.preChain, hGCore, hRec]
        simpa [htVal] using hStep
      have hPostStart : StandsFor I crypto n q mode r.G r.sG (r.postStartPair p (t + 1))
          (r.toSafetyCore.preChain p (t + 1)) :=
        (r.hN6PostUpdate p (t + 1) (Nat.succ_pos t) htH).2 _ hPreStep
      have hNowPost : (u64OfNat (t + 1)).val ≤ H := by
        rw [u64OfNat_val_eq (by have := r.hHMax; omega)]; exact htH
      have hPostStep := standsFor_select_step r hNowPost
        (Nat.le_trans (post_div_K_le r (Nat.succ_pos t) htH) (Nat.succ_le_succ htH))
        (r.hRecvCryptoTotal p (t + 1) (Nat.succ_pos t) htH).2
        (fun cert wsfx hc hv => r.hN0RecvPost p (t + 1) cert wsfx (Nat.succ_pos t) htH hc hv)
        (fun cand hc hIn cert wsfx sc tl hEq hB hS => by
          simpa using r.hRecvPostSuffixAvail p (t + 1) cand (Nat.succ_pos t) htH hc hIn cert wsfx sc tl
            hEq hB hS)
        (fun hm cand hc cert wsfx sc bs hEq hB hV hA hAv =>
          hPrefix hm p (t + 1) true (Nat.succ_pos t) htH cand hc cert wsfx sc bs hEq hB hV hA
            (by simpa using hAv))
        hPostStart (r.hN6PostSelect p (t + 1) (Nat.succ_pos t) htH)
      have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
      have hRec : r.toSafetyCore.recvPost p (t + 1) =
          wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (r.post p (t + 1) / r.K)
            true (r.recvPostWire p (t + 1)) := by
          dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPost]
          rw [if_pos ⟨Nat.succ_pos t, htH⟩]
      have htVal : (u64OfNat (t + 1)).val = t + 1 := u64OfNat_val_eq (by have := r.hHMax; omega)
      rw [MoltPetit.Model.TimedRunCoreH.postChain, ← MoltPetit.Model.TimedRunCoreH.preChain,
        hGCore, hRec]
      simpa [htVal] using hPostStep
  have hPre : ∀ (p : r.Owner) (s : Nat), s ≤ H →
      StandsFor I crypto n q mode r.G r.sG (r.prePair p s) (r.toSafetyCore.preChain p s) := by
    intro p s hsH
    cases s with
    | zero =>
      rw [(r.hN1Start p).2]
      change StandsFor I crypto n q mode r.G r.sG (.CC r.genCert .SNil)
        [MoltPetit.Model.genesisBlock (hashToNat r.G.id)]
      rw [← r.hN1Genesis.2.1]
      exact standsFor_genCert r
    | succ t =>
      have hPostT := hPost p t (Nat.le_trans (Nat.le_succ t) hsH)
      have hPreStart : StandsFor I crypto n q mode r.G r.sG (r.preStartPair p (t + 1))
          (r.toSafetyCore.postChain p t) :=
        (r.hN6PreUpdate p (t + 1) (Nat.succ_pos t) hsH).2 _ hPostT
      have hNowPre : (u64OfNat t).val ≤ H := by
        rw [u64OfNat_val_eq (by have := r.hHMax; omega)]
        exact Nat.le_trans (Nat.le_succ t) hsH
      have hStep := standsFor_select_step r hNowPre
        (Nat.le_trans (pre_div_K_le r (Nat.succ_pos t) hsH) (Nat.le_trans hsH (Nat.le_succ H)))
        (r.hRecvCryptoTotal p (t + 1) (Nat.succ_pos t) hsH).1
        (fun cert wsfx hc hv => r.hN0RecvPre p (t + 1) cert wsfx (Nat.succ_pos t) hsH hc hv)
        (fun cand hc hIn cert wsfx sc tl hEq hB hS =>
          r.hRecvPreSuffixAvail p (t + 1) cand (Nat.succ_pos t) hsH hc hIn cert wsfx sc tl
            hEq hB hS)
        (fun hm cand hc cert wsfx sc bs hEq hB hV hA hAv =>
          hPrefix hm p (t + 1) false (Nat.succ_pos t) hsH cand hc cert wsfx sc bs hEq hB hV hA
            (by simpa using hAv))
        hPreStart (r.hN6PreSelect p (t + 1) (Nat.succ_pos t) hsH)
      have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
      have hRec : r.toSafetyCore.recvPre p (t + 1) =
          wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H (r.pre p (t + 1) / r.K)
            true (r.recvPreWire p (t + 1)) := by
          dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPre]
          rw [if_pos ⟨Nat.succ_pos t, hsH⟩]
      have htVal : (u64OfNat t).val = t := u64OfNat_val_eq (by have := r.hHMax; omega)
      rw [MoltPetit.Model.TimedRunCoreH.preChain, hGCore, hRec]
      simpa [htVal] using hStep
  refine ⟨hPost, hPre, fun p s hs1 hsH hOwn => ?_⟩
  rw [r.hN6StoredPre p s hs1 hsH hOwn]
  exact hPre p s hsH

private lemma safetyCore_chains_avail
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    (∀ (p : r.Owner) (t : Nat), t ≤ H →
      ∀ B ∈ r.toSafetyCore.postChain p t, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) ∧
    (∀ (p : r.Owner) (s : Nat), s ≤ H →
      ∀ B ∈ r.toSafetyCore.preChain p s, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) := by
  classical
  have hFoldAvail : ∀ (now r_slot : Nat) (cs : List MoltPetit.Model.Chain)
      (cur : MoltPetit.Model.Chain),
      (∀ B ∈ cur, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) →
      (∀ c ∈ cs, ∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) →
      ∀ B ∈ cs.foldl (MoltPetit.Model.sel n.val delta.val now (toModelMode n.val rosterGen mode)
        (toModelBlock r.G) r.toSafetyCore.Adm) cur,
        MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
    intro now _ cs
    induction cs with
    | nil => intro cur hCur _; exact hCur
    | cons cand rest ih =>
      intro cur hCur hCs
      apply ih
      · unfold MoltPetit.Model.sel
        split_ifs
        · exact hCs cand List.mem_cons_self
        · exact hCur
      · intro c hc; exact hCs c (List.mem_cons_of_mem _ hc)
  have hRecvAvail : ∀ (r_slot : Nat) (hr : r_slot ≤ H + 1) (cands : WireCertifiedChainList)
      (c : MoltPetit.Model.Chain),
      c ∈ wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H r_slot true cands →
      ∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
    intro r_slot hr cands c hc B hB
    rw [wireListToModelRecv, List.mem_filterMap] at hc
    obtain ⟨cand, _, hIf⟩ := hc
    split_ifs at hIf with hEx
    injection hIf with hCEq; subst c
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAv⟩ := Classical.choose_spec hEx
    exact MoltPetit.Model.availableAt_mono hr (hAv rfl B hB)
  have hPost : ∀ (p : r.Owner) (t : Nat), t ≤ H →
      ∀ B ∈ r.toSafetyCore.postChain p t,
        MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
    intro p t htH
    have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
    induction t with
    | zero =>
      intro B hB
      change B ∈ [MoltPetit.Model.genesisBlock (hashToNat r.G.id)] at hB
      rw [← r.hN1Genesis.2.1, List.mem_singleton] at hB
      subst hB; exact Or.inl rfl
    | succ t ih =>
      have htH' : t ≤ H := Nat.le_trans (Nat.le_succ t) htH
      have hPreAvail : ∀ B ∈ r.toSafetyCore.preChain p (t + 1),
          MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
        rw [MoltPetit.Model.TimedRunCoreH.preChain, hGCore]
        apply hFoldAvail t (r.pre p (t + 1) / r.K) _ _ (ih htH')
        intro c hc
        dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPre] at hc
        rw [if_pos ⟨Nat.succ_pos t, htH⟩] at hc
        exact hRecvAvail _ (Nat.le_trans (pre_div_K_le r (Nat.succ_pos t) htH)
          (Nat.le_trans htH (Nat.le_succ H))) _ c hc
      rw [MoltPetit.Model.TimedRunCoreH.postChain, ← MoltPetit.Model.TimedRunCoreH.preChain, hGCore]
      apply hFoldAvail (t + 1) (r.post p (t + 1) / r.K) _ _ hPreAvail
      intro c hc
      dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPost] at hc
      rw [if_pos ⟨Nat.succ_pos t, htH⟩] at hc
      exact hRecvAvail _ (Nat.le_trans (post_div_K_le r (Nat.succ_pos t) htH)
        (Nat.succ_le_succ htH)) _ c hc
  refine ⟨hPost, fun p s hsH => ?_⟩
  have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
  cases s with
  | zero =>
    intro B hB
    change B ∈ [MoltPetit.Model.genesisBlock (hashToNat r.G.id)] at hB
    rw [← r.hN1Genesis.2.1, List.mem_singleton] at hB
    subst hB; exact Or.inl rfl
  | succ t =>
    have htH : t ≤ H := Nat.le_trans (Nat.le_succ t) hsH
    rw [MoltPetit.Model.TimedRunCoreH.preChain, hGCore]
    apply hFoldAvail t (r.pre p (t + 1) / r.K) _ _ (hPost p t htH)
    intro c hc
    dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPre] at hc
    rw [if_pos ⟨Nat.succ_pos t, hsH⟩] at hc
    exact hRecvAvail _ (Nat.le_trans (pre_div_K_le r (Nat.succ_pos t) hsH)
      (Nat.le_trans hsH (Nat.le_succ H))) _ c hc

/-- **Node chain existence and uniqueness**: for every honest node `v` and every
    slot `t ≤ H` (including `t = 0`, via `hN1Start` and `hN1Genesis`), there exists a unique
    model chain `c` with `r.NodeChain v t c` (existence from `S3_chains_eq` and `N0`/`N1`,
    uniqueness from `hIdInj`). Uses only finality premises (`Mode3PrefixDuty`), nothing from
    liveness only. -/
theorem CertifiedNodeRun.node_chain_exists_unique
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (v : r.Owner) {t : Nat} (ht : t ≤ H) :
    ∃! c : MoltPetit.Model.Chain, r.NodeChain v t c := by
  have hS3 := (r.S3_chains_eq hPrefix).1 v t ht
  have hAv := (safetyCore_chains_avail r).1 v t ht
  refine ⟨r.toSafetyCore.postChain v t, ⟨hS3, hAv⟩, ?_⟩
  intro c ⟨hSF, hCAv⟩
  have hProps1 := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
    r.hN1Genesis.2.2.1 hSF
  have hProps2 := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
    r.hN1Genesis.2.2.1 hS3
  have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
  have hInv2 := r.toSafetyCore.postChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 v t
  have hTipLeH : MoltPetit.Model.tipSlotD (r.toSafetyCore.postChain v t) ≤ H :=
    Nat.le_trans hInv2.2.2.2.2.2 ht
  have hTip1LeH : MoltPetit.Model.tipSlotD c ≤ H := by
    have hSF0 := hSF
    have hS30 := hS3
    obtain ⟨cert₁, sfx₁, _, _, hcc₁, _⟩ := hSF0
    obtain ⟨cert₂, sfx₂, _, _, hcc₂, _⟩ := hS30
    have h1 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 (hcc₁ ▸ hSF)
    have h2 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 (hcc₂ ▸ hS3)
    obtain ⟨_, _, _, tipS₁, _, _, _, _, hst₁, _, _, hts₁, _, _, _, _, _, hSD₁, _⟩ := h1
    obtain ⟨_, _, _, tipS₂, _, _, _, _, hst₂, _, _, hts₂, _, _, _, _, _, hSD₂, _⟩ := h2
    have hPairEq : CertifiedChain.CC cert₁ sfx₁ = CertifiedChain.CC cert₂ sfx₂ :=
      hcc₁.symm.trans hcc₂
    injection hPairEq with hcEq hsEq
    subst hcEq hsEq
    rw [hst₁] at hst₂; injection hst₂ with hstEq; subst hstEq
    rw [hts₁] at hts₂; injection hts₂ with htsEq
    rw [← hSD₁, htsEq, hSD₂]; exact hTipLeH
  have hInj : MoltPetit.Model.ChainsIdInjective c (r.toSafetyCore.postChain v t) := by
    intro B B' hB hB' hId
    have hBAv : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
      rcases hB with h | h
      · exact hCAv B h
      · exact hAv B h
    have hB'Av : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B' (H + 1) := by
      rcases hB' with h | h
      · exact hCAv B' h
      · exact hAv B' h
    have hBDS : DSigned I crypto n r.G B := by
      rcases hB with h | h
      · exact hProps1.2.2.2.2.2.2 B h
      · exact hProps2.2.2.2.2.2.2 B h
    have hB'DS : DSigned I crypto n r.G B' := by
      rcases hB' with h | h
      · exact hProps1.2.2.2.2.2.2 B' h
      · exact hProps2.2.2.2.2.2.2 B' h
    have hBSl : B.slot ≤ H := by
      rcases hB with h | h
      · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps1.2.2.1 h) hTip1LeH
      · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps2.2.2.1 h) hTipLeH
    have hB'Sl : B'.slot ≤ H := by
      rcases hB' with h | h
      · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps1.2.2.1 h) hTip1LeH
      · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps2.2.2.1 h) hTipLeH
    exact r.hIdInj hBAv hB'Av (Or.inr ⟨hBDS, hBSl⟩) (Or.inr ⟨hB'DS, hB'Sl⟩) hId
  exact standsFor_unique r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hInj hSF hS3

private lemma chain_linksOk_height_le_slot_aux :
    ∀ (b₀ : MoltPetit.Model.Block) (tl : MoltPetit.Model.Chain),
      b₀.height ≤ b₀.slot →
      MoltPetit.Model.linksOk (b₀ :: tl) = true →
      ∀ b ∈ b₀ :: tl, b.height ≤ b.slot
  | b₀, [], hle, _, _, hb => by rcases List.mem_singleton.mp hb with rfl; exact hle
  | b₀, b₁ :: tl, hle0, hLinks, b, hb => by
    have hLinks' : MoltPetit.Model.childOk b₀ b₁ = true ∧
        MoltPetit.Model.linksOk (b₁ :: tl) = true := by
      rw [MoltPetit.Model.linksOk, Bool.and_eq_true] at hLinks
      exact hLinks
    have hChild : b₁.height = b₀.height + 1 ∧ b₀.slot < b₁.slot ∧ b₁.prev = some b₀.id := by
      simpa [MoltPetit.Model.childOk, decide_eq_true_eq] using hLinks'.1
    have hle1 : b₁.height ≤ b₁.slot := by omega
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hle0
    · exact chain_linksOk_height_le_slot_aux b₁ tl hle1 hLinks'.2 b hb'

private lemma standsFor_chain_height_le_slot
    {n q : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (rosterGen : Nat → Nat)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cc : CertifiedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG cc c) :
    ∀ b ∈ c, b.height ≤ b.slot := by
  have hProps := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSF
  cases hc : c with
  | nil => exact absurd hc hProps.1
  | cons g rest =>
    have hHead := hProps.2.2.2.1; rw [hc] at hHead
    simp only [List.head?_cons, Option.some.injEq] at hHead; subst hHead
    have hv := hProps.2.2.1
    rw [hc, MoltPetit.Model.validChain, Bool.and_eq_true, Bool.and_eq_true] at hv
    have hg : (toModelBlock G).height ≤ (toModelBlock G).slot := by
      have hge := hv.1.1; simp [MoltPetit.Model.genesisOk, decide_eq_true_eq] at hge; omega
    intro b hb
    exact chain_linksOk_height_le_slot_aux (toModelBlock G) rest hg hv.1.2 b (hc ▸ hb)

private lemma standsFor_state_bounds
    {n q : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {mode : SelectMode} (rosterGen : Nat → Nat)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {G : Block} (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {cert : Hash} {suffix : SignedChain} {c : MoltPetit.Model.Chain}
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hValid : MoltPetit.Model.validChain n.val c = true)
    {stO : CertStateG U64} {tipS tipH : U64}
    {tip : MoltPetit.Model.Block}
    (hCertSt : I.cert_state crypto cert = ok stO)
    (hTipS : signed_tip_slot_from stO.tip_slot suffix = ok tipS)
    (hTipH : signed_tip_height_from stO.tip_height suffix = ok tipH)
    (hLast : c.getLast? = some tip)
    (hTipSlot : tip.slot = tipS.val)
    (hTipHt : tip.height = tipH.val)
    {H : Nat} (hTipLeH : tipS.val ≤ H) (hHMax : H + 1 + n.val ≤ U64.max) :
    stO.tip_slot.val ≤ tipS.val ∧
    stO.tip_height.val ≤ stO.tip_slot.val ∧
    ¬ stO.tip_slot > 18446744073709551613#u64 ∧
    stO.tip_height ≠ 18446744073709551615#u64 ∧
    tipH ≠ 18446744073709551615#u64 ∧
    ∃ tipH1 : U64, tipH + 1#u64 = ok tipH1 ∧ tipH1.val = tipH.val + 1 := by
  have hSF0 := hSF
  obtain ⟨cert', sfx', bs, tl, hcc, hStrip, hWF, hcEq⟩ := hSF
  injection hcc with hc1 hc2; subst cert' sfx'
  obtain ⟨cert0, sfx0, stO', _, _, _, hcc2, _, hSt', _, hAtt, hSuf⟩ := hWF
  injection hcc2 with hc3 hc4; subst cert0 sfx0
  rw [hCertSt] at hSt'; injection hSt' with hStEq; subst stO'
  have hProps := standsFor_chain_props hn hq rosterGen hEra hG hSigG hSF0
  have hcHtLe := standsFor_chain_height_le_slot hn hq rosterGen hEra hG hSigG hSF0
  have hLeTip : tip.height ≤ tip.slot := hcHtLe tip (List.mem_of_getLast? hLast)
  have hStrict := (MoltPetit.Model.validChain_sound hValid).2.1
  have hLastAt : MoltPetit.Model.blockAt? c (c.length - 1) = some tip := by
    unfold MoltPetit.Model.blockAt?
    rw [List.getLast?_eq_getElem?] at hLast
    simpa [hProps.1] using hLast
  have hHistTip : ∃ t₀, ((G :: bs.map Prod.fst).map toModelBlock).getLast? = some t₀ ∧
      stO.tip_slot.val = t₀.slot ∧ stO.tip_height.val = t₀.height := by
    cases mode with
    | Plain =>
      obtain ⟨_, hHist, hView⟩ := attestsCore_history hn hq hG hSigG hAtt.2.2
      obtain ⟨t₀, ht₀L, _, ht₀S, ht₀H⟩ := hHist.tip
      exact ⟨t₀, ht₀L, ht₀S ▸ congrArg (fun v => v.2.1) hView,
        ht₀H ▸ congrArg (fun v => v.2.2.1) hView⟩
    | KeyMono =>
      obtain ⟨out, _, _, _, hA⟩ := hAtt
      obtain ⟨_, hHist, _, hView⟩ := attestsK_history hn hq hG hSigG hA
      obtain ⟨t₀, ht₀L, _, ht₀S, ht₀H⟩ := hHist.tip
      exact ⟨t₀, ht₀L, ht₀S ▸ congrArg (fun v => v.2.1) hView,
        ht₀H ▸ congrArg (fun v => v.2.2.1) hView⟩
    | Sched era =>
      obtain ⟨_, hHistS, hView, _⟩ := attestsSched_history hn hq (hEra era rfl) hG hSigG hAtt.2.2
      obtain ⟨t₀, ht₀L, _, ht₀S, ht₀H⟩ := hHistS.tip
      exact ⟨t₀, ht₀L, ht₀S ▸ congrArg (fun v => v.2.1) hView,
        ht₀H ▸ congrArg (fun v => v.2.2.1) hView⟩
    | Lock =>
      obtain ⟨gO, _, _, _, hA⟩ := hAtt
      obtain ⟨_, _, hHist, hView⟩ := attestsLock_history hn hq hG hSigG hA
      obtain ⟨t₀, ht₀L, _, ht₀S, ht₀H⟩ := hHist.tip
      exact ⟨t₀, ht₀L, ht₀S ▸ congrArg (fun v => v.2.1) hView,
        ht₀H ▸ congrArg (fun v => v.2.2.1) hView⟩
  obtain ⟨t₀, ht₀Last, hStSlotT, hStHtT⟩ := hHistTip
  have ht₀Mem : t₀ ∈ c := by
    rw [hcEq, fullChain, List.mem_append]; exact Or.inl (List.mem_of_getLast? ht₀Last)
  have hStHtLe : stO.tip_height.val ≤ stO.tip_slot.val := by
    rw [hStHtT, hStSlotT]; exact hcHtLe t₀ ht₀Mem
  have hStSlotLe : stO.tip_slot.val ≤ tipS.val := by
    obtain ⟨tl', hStr', _, _, hOr, _⟩ := hSuf
    rw [hStrip] at hStr'; injection hStr' with htl; subst tl'
    rcases hOr with rfl | ⟨s1, tl'', _, hTlEq, _, _, hS1, _⟩
    · have hcPref : c = (G :: bs.map Prod.fst).map toModelBlock := by
        rw [hcEq, fullChain, toModelChain, List.append_nil]
      rw [hcPref, ht₀Last] at hLast; injection hLast with hEq; subst hEq
      rw [hStSlotT, ← hTipSlot]
    · have hS1Mem : toModelBlock s1 ∈ c := by
        rw [hcEq, fullChain, hTlEq, toModelChain_cons, List.mem_append]
        exact Or.inr List.mem_cons_self
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hS1Mem
      have hAt : MoltPetit.Model.blockAt? c idx = some (toModelBlock s1) := by
        unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
      have hS1Le : (toModelBlock s1).slot ≤ tip.slot := by
        by_cases heq : idx = c.length - 1
        · rw [heq, hLastAt] at hAt; injection hAt with hB'; rw [hB']
        · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
      rw [← hTipSlot]; exact Nat.le_trans (Nat.le_of_lt hS1) hS1Le
  have hMax : U64.max = 18446744073709551615 := U64.max_eq
  have hStSlotMax : ¬ stO.tip_slot > 18446744073709551613#u64 := by
    have : (18446744073709551613#u64 : U64).val = 18446744073709551613 := rfl
    scalar_tac
  have hStHtNotMax : stO.tip_height ≠ 18446744073709551615#u64 := by
    have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    intro h; have : stO.tip_height.val = U64.max := by rw [h, hV, hMax]
    omega
  have hTipHNotMax : tipH ≠ 18446744073709551615#u64 := by
    have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    intro h; have : tipH.val = U64.max := by rw [h, hV, hMax]
    omega
  obtain ⟨tipH1, hTipH1, hTipH1V⟩ := u64_add_ok (x := tipH) (y := 1#u64) (by
    have : (1#u64 : U64).val = 1 := rfl
    change tipH.val + 1 < 2 ^ 64; omega)
  have hTipH1Val : tipH1.val = tipH.val + 1 := by
    have : (1#u64 : U64).val = 1 := rfl; rw [hTipH1V, this]
  exact ⟨hStSlotLe, hStHtLe, hStSlotMax, hStHtNotMax, hTipHNotMax, ⟨tipH1, hTipH1, hTipH1Val⟩⟩

private lemma propose_none_implies_produceBlock_none
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    {cert : Hash} {suffix : SignedChain} (hPre : r.signedPre p s = .CC cert suffix)
    {ρ : ProducerRun} (hRhoMem : ρ ∈ r.runs p s)
    (hPropNone : propose_block_deployed I n
      (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
      (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok none) :
    ∀ newId ch' ki',
      MoltPetit.Model.produceBlock? n.val (MoltPetit.Model.producerForSlot n.val s) s
        newId ch' ki' (r.toSafetyCore.preChain p s) = none := by
  have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
  have hSF0 := hSF
  have hSFAux : StandsFor I crypto n q mode r.G r.sG (.CC cert suffix)
      (r.toSafetyCore.preChain p s) := hPre ▸ hSF0
  have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
  have hInv := r.toSafetyCore.preChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 p s
  have hPreFilt := r.toSafetyCore.preChain_blockFilter hModeOk p s
  have hSlotMax : (u64OfNat s).val + 1 + n.val ≤ U64.max := by
    rw [u64OfNat_val_eq (by have := r.hHMax; omega)]; have := r.hHMax; omega
  have hAtVal : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
  have hMeVal : (u64OfNat (MoltPetit.Model.producerForSlot n.val s)).val =
      MoltPetit.Model.producerForSlot n.val s := by
    apply u64OfNat_val_eq
    have : MoltPetit.Model.producerForSlot n.val s = s % n.val := rfl
    have := Nat.mod_lt s (by have := r.hn; omega : 0 < n.val)
    have := r.hHMax; omega
  have hBoxEmpty : BoxSlotCompatible I crypto n (u64OfNat s) mode rosterGen cert suffix .Empty :=
    fun _ hLook => by rw [seal_lookup] at hLook; cases hLook
  have hN2Witness : ∀ stO ts tipSig tipH tipId tipH1 k,
      I.cert_state crypto cert = ok stO →
      I.cert_tip_sig crypto cert = ok ts →
      signed_tip_sig_from ts suffix = ok tipSig →
      signed_tip_height_from stO.tip_height suffix = ok tipH →
      signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
      tipH1.val = tipH.val + 1 →
      k.val = (toModelMode n.val rosterGen mode).chooseKi (fun _ => ρ.ownKi.val)
        (u64OfNat s).val (r.toSafetyCore.preChain p s) →
      MoltPetit.Model.producerForSlot n.val (u64OfNat s).val =
        (u64OfNat (MoltPetit.Model.producerForSlot n.val s)).val →
      MoltPetit.Model.tipSlotD (r.toSafetyCore.preChain p s) < (u64OfNat s).val →
      ∃ id : Hash, I.block_id crypto (u64OfNat s) tipH1 (some tipId) (some tipSig)
        ρ.contentsHash k = ok id := by
    intro stO ts tipSig tipH tipId tipH1 k hSt hTs hSig hH hId hH1 hkVal _ hTipLt
    have hTipEq := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux
    obtain ⟨stO', ts', tipSig', tipS', tipH', tipId', _, tip', hSt', hTs', hSig', hS',
      hH', hId', _, _, hLast', hSD', hSlot', _, hHt', _⟩ := hTipEq
    rw [hSt] at hSt'; injection hSt' with hStEq; subst stO'
    rw [hTs] at hTs'; injection hTs' with hTsEq; subst ts'
    rw [hSig] at hSig'; injection hSig' with hSigEq; subst tipSig'
    rw [hH] at hH'; injection hH' with hHEq; subst tipH'
    rw [hId] at hId'; injection hId' with hIdEq; subst tipId'
    have hTipLeH : tipS'.val ≤ H := by
      have : tipS'.val < s := by rw [hSD']; omega
      omega
    obtain ⟨_, _, hStSlotMax, hStHtNotMax, hTipHNotMax, ⟨tipH1', hTipH1', hTipH1Val'⟩⟩ :=
      standsFor_state_bounds r.hn r.hq rosterGen r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
        hSFAux hInv.2.2.1 hSt hS' hH hLast' hSlot' hHt' hTipLeH r.hHMax
    have hH1Eq : tipH1 = tipH1' := UScalar.eq_of_val_eq (by rw [hH1, hTipH1Val'])
    subst hH1Eq
    have hChoose : ∃ k' : U64,
        (match mode with
         | .Plain => choose_key_deployed n (u64OfNat s) .Plain ρ.ownKi FloorsG.FNil suffix = ok (some k')
         | .KeyMono => ∃ fl, I.cert_floors_state crypto cert = ok fl ∧
             choose_key_deployed n (u64OfNat s) .KeyMono ρ.ownKi fl suffix = ok (some k')
         | .Sched era => choose_key_deployed n (u64OfNat s) (.Sched era) ρ.ownKi FloorsG.FNil suffix = ok (some k')
         | .Lock => choose_key_deployed n (u64OfNat s) .Lock ρ.ownKi FloorsG.FNil suffix = ok (some k')) ∧
        k'.val = (toModelMode n.val rosterGen mode).chooseKi (fun _ => ρ.ownKi.val)
          (u64OfNat s).val (r.toSafetyCore.preChain p s) := by
      cases mode with
      | Plain | Sched _ | Lock =>
        obtain ⟨k', hk', hk'v⟩ := choose_key_deployed_eq r.hn r.hq r.hEra r.hN1Genesis.1
          r.hN1Genesis.2.2.1 hSFAux (fun h => by cases h) (kiOwn := fun _ => ρ.ownKi.val)
          (fun _ => rfl) (fun hm => by rw [hAtVal]; exact hN4 hm p s ρ hs1 hsH hOwn hRhoMem)
        exact ⟨k', hk', hk'v⟩
      | KeyMono =>
        have hSFCopy := hSFAux
        obtain ⟨cert0, sfx0, _, _, hcc0, _, hWF, _⟩ := hSFCopy
        injection hcc0 with hce hse; subst cert0 sfx0
        obtain ⟨cert1, sfx1, _, _, _, _, hcc1, _, _, _, hAtt, _⟩ := hWF
        injection hcc1 with hce1 hse1; subst cert1 sfx1
        obtain ⟨out, _, _, hout, _⟩ := hAtt
        obtain ⟨k', hk', hk'v⟩ := choose_key_deployed_eq r.hn r.hq r.hEra r.hN1Genesis.1
          r.hN1Genesis.2.2.1 hSFAux (fun _ => hout) (kiOwn := fun _ => ρ.ownKi.val)
          (fun _ => rfl) (fun h => by cases h)
        exact ⟨k', ⟨out, hout, hk'⟩, hk'v⟩
    obtain ⟨k', hk', hk'v⟩ := hChoose
    have hkEq : k = k' := UScalar.eq_of_val_eq (hkVal.trans hk'v.symm)
    subst hkEq
    have hn0 : n ≠ 0#u64 := by
      intro h; have : n.val = 0 := congrArg UScalar.val h; have := r.hn; omega
    have hNMax9 : ¬ n > 9223372036854775806#u64 := by
      have : (9223372036854775806#u64 : U64).val = 9223372036854775806 := rfl
      have hMax : U64.max = 18446744073709551615 := U64.max_eq
      have := r.hnMax; scalar_tac
    have hSlot0 : u64OfNat s ≠ 0#u64 := by
      intro h; have : (u64OfNat s).val = 0 := congrArg UScalar.val h; omega
    have hSlotNotMax : u64OfNat s ≠ 18446744073709551615#u64 := by
      have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
      have hMax : U64.max = 18446744073709551615 := U64.max_eq
      intro h; have : (u64OfNat s).val = U64.max := by rw [h, hV, hMax]
      have := r.hHMax; omega
    obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
      (by change 1 ≤ 18446744073709551615; omega)
    have hi0' : i0.val = U64.max - 1 := by
      have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
      have hMax : U64.max = 18446744073709551615 := U64.max_eq
      have h2 : (1#u64 : U64).val = 1 := rfl
      rw [hi0v, h1, h2, hMax]
    obtain ⟨i1, hi1, hi1v⟩ := u64_sub_ok (x := i0) (y := u64OfNat s) (by have := r.hHMax; omega)
    have hNotGt : ¬ n > i1 := by
      have : i1.val = U64.max - 1 - (u64OfNat s).val := by rw [hi1v, hi0']
      have := r.hHMax; scalar_tac
    obtain ⟨i2, hRem2, hRem2V⟩ := u64_rem_tot (x := u64OfNat s) (y := n) (by have := r.hn; omega)
    have hProd2 : producer_for_slot n (u64OfNat s) = ok i2 := by rw [producer_for_slot]; exact hRem2
    have hi2Eq : i2 = u64OfNat (MoltPetit.Model.producerForSlot n.val s) :=
      UScalar.eq_of_val_eq (by rw [hRem2V, hAtVal, hMeVal]; rfl)
    have hBneFalse : ¬ ((i2 != u64OfNat (MoltPetit.Model.producerForSlot n.val s)) = true) := by
      simp [hi2Eq]
    have hNotAtLe : ¬ u64OfNat s ≤ tipS' := by
      intro hLe
      have : (u64OfNat s).val ≤ tipS'.val := hLe
      rw [hSD'] at this; omega
    have hId' : signed_tip_id_from
        { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d } suffix =
        ok tipId := hId
    rw [propose_block_deployed, if_neg hn0, if_neg hNMax9, if_neg hSlot0, if_neg hSlotNotMax,
      hi0, bind_tc_ok, hi1, bind_tc_ok, if_neg hNotGt, hProd2, bind_tc_ok, if_neg hBneFalse,
      hSt, bind_tc_ok, hS', bind_tc_ok, if_neg hNotAtLe] at hPropNone
    cases mode with
    | Plain | Sched _ | Lock =>
      dsimp only at hk'
      rw [hk', bind_tc_ok] at hPropNone
      dsimp only at hPropNone
      rw [if_neg hStSlotMax, if_neg hStHtNotMax, hH, bind_tc_ok, if_neg hTipHNotMax,
        hId', bind_tc_ok, hTs, bind_tc_ok, hSig, bind_tc_ok, hTipH1', bind_tc_ok] at hPropNone
      obtain ⟨bid, hBid, _⟩ := bind_inv hPropNone
      exact ⟨bid, hBid⟩
    | KeyMono =>
      obtain ⟨out, hout, hk''⟩ := hk'
      dsimp only at hPropNone
      rw [hout, bind_tc_ok, hk'', bind_tc_ok] at hPropNone
      dsimp only at hPropNone
      rw [if_neg hStSlotMax, if_neg hStHtNotMax, hH, bind_tc_ok, if_neg hTipHNotMax,
        hId', bind_tc_ok, hTs, bind_tc_ok, hSig, bind_tc_ok, hTipH1', bind_tc_ok] at hPropNone
      obtain ⟨bid, hBid, _⟩ := bind_inv hPropNone
      exact ⟨bid, hBid⟩
  have hMod := (box_slot_entry_eq_produceBlock r.hn r.hnMax r.hq hSlotMax r.hEra
    (fun hm => (r.hRosterMono hm).2) r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux
    hInv.2.2.1 hInv.2.2.2.1 hPreFilt hBoxEmpty).2
    (u64OfNat (MoltPetit.Model.producerForSlot n.val s)) ρ.ownKi ρ.contentsHash
    (fun _ => ρ.ownKi.val) (fun _ => rfl)
    (fun hm => by rw [hAtVal]; exact hN4 hm p s ρ hs1 hsH hOwn hRhoMem)
    hN2Witness hPropNone
  intro newId ch' ki'
  have := hMod newId ch' ki'
  rwa [hMeVal, hAtVal] at this

/-- **No rejection when the core produces a block**: under `Mode3PrefixDuty` and
    `N4RosterInput`, if `r.toSafetyCore.produced p s` is `some b`, then `propose_block_deployed`
    never rejects any run in `(p, s)`. -/
theorem CertifiedNodeRun.no_rejection_of_produced
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    {b : MoltPetit.Model.Block} (hProd : r.toSafetyCore.produced p s = some b) :
    ∀ ρ ∈ r.runs p s, ¬ ρ.isRejected := by
  intro ρ hRhoMem hRej
  have hSpec := r.hRunsSpec p s ρ hs1 hsH hOwn hRhoMem
  have hPropNone : ∃ cert suffix, r.signedPre p s = .CC cert suffix ∧
      propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
        (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok none := by
    cases hSt : ρ.stage with
    | beforePropose => exact absurd hSt hRej.1
    | afterPropose =>
      rw [hSt] at hSpec
      obtain ⟨⟨cert, suffix, hcc, hPb⟩, _⟩ := hSpec
      rw [hRej.2] at hPb
      exact ⟨cert, suffix, hcc, hPb⟩
    | afterSeal =>
      rw [hSt] at hSpec
      obtain ⟨⟨_, _, b', _, hSome, _⟩, _⟩ := hSpec
      rw [hRej.2] at hSome; cases hSome
    | afterAttach =>
      rw [hSt] at hSpec
      obtain ⟨_, _, b', _, hSome, _⟩ := hSpec
      rw [hRej.2] at hSome; cases hSome
  obtain ⟨cert, suffix, hcc, hPbNone⟩ := hPropNone
  have hNone := propose_none_implies_produceBlock_none r hPrefix hN4 hs1 hsH hOwn hcc hRhoMem
    hPbNone
  rw [MoltPetit.Model.TimedRunCoreH.produced] at hProd
  split_ifs at hProd
  rw [hNone _ _ _] at hProd
  cases hProd

private lemma append_block_eq_aux : ∀ (tl : Chain) (b : Block),
    append_block tl b = ok (chain_append tl b)
  | .Nil, _ => by rw [append_block, chain_append]
  | .Cons x rest, b => by
    rw [append_block, append_block_eq_aux rest b, bind_tc_ok, chain_append]

private lemma toModelChain_chain_append_aux : ∀ (tl : Chain) (b : Block),
    toModelChain (chain_append tl b) = toModelChain tl ++ [toModelBlock b]
  | .Nil, _ => rfl
  | .Cons x rest, b => by
    simp [chain_append, toModelChain_cons, toModelChain_chain_append_aux rest b]

private lemma propose_block_deployed_lock_returns
    (r : CertifiedNodeRun I crypto n q delta .Lock rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN2Hash : r.N2HashOk)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (ownKi : U64) (contentsHash : Hash) :
    ∃ cert suffix opt, r.signedPre p s = .CC cert suffix ∧
      propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
        (u64OfNat s) .Lock ownKi contentsHash crypto cert suffix = ok opt := by
  have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
  have hModeOk := toModelMode_ok n.val rosterGen .Lock r.hRosterMono
  have hInv := r.toSafetyCore.preChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 p s
  have hValid := hInv.2.2.1
  have hSF0 := hSF
  obtain ⟨cert, suffix, bs, tl, hcc, hStrip, hWF, hcEq⟩ := hSF
  have hSFAux : StandsFor I crypto n q .Lock r.G r.sG (.CC cert suffix)
      (r.toSafetyCore.preChain p s) := by rw [hcc] at hSF0; exact hSF0
  have hTipEq := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux
  obtain ⟨stO, ts, tipSig, tipS, tipH, tipId, _, tip, hCertSt, hCertTs, hTipSig, hTipS,
    hTipH, hTipId, _, _, hLast, hTipSD, hTipSlot, hLen, hTipHt, hTipIdEq⟩ := hTipEq
  have hn0 : n ≠ 0#u64 := by
    intro h; have : n.val = 0 := congrArg UScalar.val h; have := r.hn; omega
  have hNMax9 : ¬ n > 9223372036854775806#u64 := by
    have : (9223372036854775806#u64 : U64).val = 9223372036854775806 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    have := r.hnMax; scalar_tac
  let at_slot := u64OfNat s
  let me := u64OfNat (MoltPetit.Model.producerForSlot n.val s)
  have hAtVal : at_slot.val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
  have hMeVal : me.val = MoltPetit.Model.producerForSlot n.val s := by
    apply u64OfNat_val_eq
    have := Nat.mod_lt s (by have := r.hn; omega : 0 < n.val)
    have : MoltPetit.Model.producerForSlot n.val s = s % n.val := rfl
    have := r.hHMax; omega
  have hSlot0 : at_slot ≠ 0#u64 := by
    intro h; have : at_slot.val = 0 := congrArg UScalar.val h; omega
  have hSlotNotMax : at_slot ≠ 18446744073709551615#u64 := by
    have hV : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    intro h; have : at_slot.val = U64.max := by rw [h, hV, hMax]
    have := r.hHMax; omega
  obtain ⟨i0, hi0, hi0v⟩ := u64_sub_ok (x := 18446744073709551615#u64) (y := 1#u64)
    (by change 1 ≤ 18446744073709551615; omega)
  have hi0' : i0.val = U64.max - 1 := by
    have h1 : (18446744073709551615#u64 : U64).val = 18446744073709551615 := rfl
    have hMax : U64.max = 18446744073709551615 := U64.max_eq
    have h2 : (1#u64 : U64).val = 1 := rfl
    rw [hi0v, h1, h2, hMax]
  obtain ⟨i1, hi1, hi1v⟩ := u64_sub_ok (x := i0) (y := at_slot) (by have := r.hHMax; omega)
  have hNotGt : ¬ n > i1 := by
    have : i1.val = U64.max - 1 - at_slot.val := by rw [hi1v, hi0']
    have := r.hHMax; scalar_tac
  obtain ⟨i2, hRem2, hRem2V⟩ := u64_rem_tot (x := at_slot) (y := n) (by have := r.hn; omega)
  have hProd2 : producer_for_slot n at_slot = ok i2 := by rw [producer_for_slot]; exact hRem2
  have hi2Eq : i2 = me := UScalar.eq_of_val_eq (by
    rw [hRem2V, hAtVal, hMeVal]; rfl)
  have hBneFalse : ¬ ((i2 != me) = true) := by simp [hi2Eq]
  have hGoal : ∃ opt : Option Block,
      propose_block_deployed I n me at_slot .Lock ownKi contentsHash crypto cert suffix =
        ok opt := by
    rw [propose_block_deployed, if_neg hn0, if_neg hNMax9, if_neg hSlot0, if_neg hSlotNotMax,
      hi0, bind_tc_ok, hi1, bind_tc_ok, if_neg hNotGt, hProd2, bind_tc_ok, if_neg hBneFalse,
      hCertSt, bind_tc_ok, hTipS, bind_tc_ok]
    by_cases hAtLe : at_slot ≤ tipS
    · rw [if_pos hAtLe]
      exact ⟨none, rfl⟩
    · rw [if_neg hAtLe]
      have hTipLeH : tipS.val ≤ H := by
        have : tipS.val < at_slot.val := by scalar_tac
        omega
      obtain ⟨hStSlotLe, _, hStSlotMax, hStHtNotMax, hTipHNotMax, ⟨tipH1, hTipH1, hTipH1Val⟩⟩ :=
        standsFor_state_bounds r.hn r.hq rosterGen r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
          hSFAux hValid hCertSt hTipS hTipH hLast hTipSlot hTipHt hTipLeH r.hHMax
      obtain ⟨bid, hBid⟩ := hN2Hash p s cert suffix stO ts tipSig tipH tipH1 ownKi tipId contentsHash
        hs1 hsH hOwn hcc hCertSt hCertTs hTipSig hTipH hTipId hTipH1Val
      let nb : Block :=
        { slot := at_slot, height := tipH1, prev := some tipId, id := bid,
          contents_hash := contentsHash, key_index := ownKi }
      have hApp : append_block tl nb = ok (chain_append tl nb) := append_block_eq_aux tl nb
      obtain ⟨cl, hCl⟩ := claim_of_state_total n stO (by
        have hMax : U64.max = 18446744073709551615 := U64.max_eq
        have := r.hn
        have := hTipSlot
        have := hTipLeH
        have := hStSlotLe
        have := r.hHMax; omega)
      obtain ⟨sfx_ext, hAppSfx⟩ := append_signed_total suffix nb ts
      have hStrExt : strip_sigs sfx_ext = ok (chain_append tl nb) :=
        strip_sigs_append_signed_eq suffix nb ts tl sfx_ext hStrip hAppSfx
      obtain ⟨c_ext, hc_ext, hStripModel⟩ := strip_sigs_eq sfx_ext
      rw [hStrExt] at hc_ext; injection hc_ext with hce; subst c_ext
      have hProps := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hSFAux
      have hcHtLe := standsFor_chain_height_le_slot r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hSFAux
      have hLeTip : tip.height ≤ tip.slot := hcHtLe tip (List.mem_of_getLast? hLast)
      have hLastAt : MoltPetit.Model.blockAt? (r.toSafetyCore.preChain p s)
          ((r.toSafetyCore.preChain p s).length - 1) = some tip := by
        unfold MoltPetit.Model.blockAt?
        rw [List.getLast?_eq_getElem?] at hLast
        simpa [hProps.1] using hLast
      obtain ⟨cert', sfx', stO', _, _, _, hcc', _, hSt', _, ⟨gO, _, _, hgO, hAttL⟩, _⟩ := hWF
      injection hcc' with hc1 hc2; subst cert' sfx'
      rw [hCertSt] at hSt'; injection hSt' with hStEq; subst stO'
      have hOv : SuffixNoOverflow n (toModelClaim cl) (toModelSignedChain sfx_ext) := by
        obtain ⟨_, _, hHist, hView⟩ := attestsLock_history r.hn r.hq r.hN1Genesis.1
          r.hN1Genesis.2.2.1 hAttL
        have hClSound := claim_of_state_sound hCl
        let cl₀ := modelClaimOf n.val (toModelBlock r.G) ((bs.map Prod.fst).map toModelBlock)
        have hCv : MoltPetit.Model.claimView (toModelClaim cl) = MoltPetit.Model.claimView cl₀ := by
          rw [hClSound, hView]
        have hClSlot : (toModelClaim cl).tipSlot = cl₀.tipSlot := congrArg (fun v => v.2.1) hCv
        have hClHeight : (toModelClaim cl).tipHeight = cl₀.tipHeight := congrArg (fun v => v.2.2.1) hCv
        have hClTail : (toModelClaim cl).tail.map (·.slot) = cl₀.tail.map (·.slot) :=
          congrArg (fun v => v.2.2.2) hCv
        obtain ⟨t₀, ht₀Last, _, ht₀Slot, ht₀Ht⟩ := hHist.tip
        have ht₀Mem : t₀ ∈ r.toSafetyCore.preChain p s := by
          rw [hcEq, fullChain, List.mem_append]; exact Or.inl (List.mem_of_getLast? ht₀Last)
        have hStrict := (MoltPetit.Model.validChain_sound hValid).2.1
        have hcSlotLe : ∀ b ∈ r.toSafetyCore.preChain p s, b.slot ≤ tip.slot := fun b hb => by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hb
          have hAt : MoltPetit.Model.blockAt? (r.toSafetyCore.preChain p s) idx = some b := by
            unfold MoltPetit.Model.blockAt?; simpa [hidx] using congrArg some hget
          by_cases heq : idx = (r.toSafetyCore.preChain p s).length - 1
          · rw [heq, hLastAt] at hAt; injection hAt with hb'; subst hb'; exact le_rfl
          · exact Nat.le_of_lt (MoltPetit.Model.strictSlots_lt hStrict hAt hLastAt (by omega))
        have ht₀Le : cl₀.tipSlot ≤ tip.slot := by
          rw [← ht₀Slot]; exact hcSlotLe t₀ ht₀Mem
        have hMax : U64.max = 18446744073709551615 := U64.max_eq
        have hcLenLe : (r.toSafetyCore.preChain p s).length ≤ tip.slot + 1 := by
          rw [← hLen, ← hTipHt]; exact Nat.succ_le_succ hLeTip
        have hsfxLen : (toModelSignedChain sfx_ext).length = (toModelChain tl).length + 1 := by
          have h1 : (MoltPetit.Model.stripSigs (toModelSignedChain sfx_ext)).length =
              (toModelSignedChain sfx_ext).length := by
            clear hAppSfx hStrExt hStripModel
            induction sfx_ext with
            | SNil => rfl
            | SCons _ _ _ ih => simp [MoltPetit.Model.stripSigs, ih]
          rw [← h1, ← hStripModel, toModelChain_chain_append_aux, List.length_append,
            List.length_singleton]
        have hTailLen : (toModelClaim cl).tail.length = cl₀.tail.length := by
          simpa using congrArg List.length hClTail
        let c_pref := (r.G :: bs.map Prod.fst).map toModelBlock
        have hClTailSub : cl₀.tail.length ≤ c_pref.length := by
          rw [hHist.tail_eq]; exact List.length_filter_le _ _
        have hChainLen : (r.toSafetyCore.preChain p s).length =
            c_pref.length + (toModelChain tl).length := by
          rw [hcEq, fullChain, List.length_append]
        have := r.hn
        have := hTipSlot
        have := hTipLeH
        have := hStSlotLe
        have := r.hHMax
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hTailLen, hsfxLen]; omega
        · rw [hClSlot]; omega
        · rw [hClHeight, ← ht₀Ht]
          have := hcHtLe t₀ ht₀Mem
          have := hcSlotLe t₀ ht₀Mem
          have := hMax
          omega
        · intro b hb
          have hbm : b.slot ∈ (toModelClaim cl).tail.map (·.slot) := List.mem_map_of_mem hb
          rw [hClTail, List.mem_map] at hbm
          obtain ⟨b₀, hb₀, _⟩ := hbm
          rw [hHist.tail_eq, List.mem_filter] at hb₀
          have hb₀c : b₀ ∈ r.toSafetyCore.preChain p s := by
            rw [hcEq, fullChain, List.mem_append]; exact Or.inl hb₀.1
          have := hcSlotLe b₀ hb₀c
          omega
        · intro sb hsb
          have hbs : sb.block ∈ MoltPetit.Model.stripSigs (toModelSignedChain sfx_ext) := by
            unfold MoltPetit.Model.stripSigs; exact List.mem_map.mpr ⟨sb, hsb, rfl⟩
          rw [← hStripModel, toModelChain_chain_append_aux, List.mem_append, List.mem_singleton] at hbs
          rcases hbs with hb_tl | hb_nb
          · have hbc : sb.block ∈ r.toSafetyCore.preChain p s := by
              rw [hcEq, fullChain, List.mem_append]; exact Or.inr hb_tl
            have hsle := hcSlotLe sb.block hbc
            have hhle := hcHtLe sb.block hbc
            omega
          · rw [hb_nb]
            have : (toModelBlock nb).slot = s := hAtVal
            have : (toModelBlock nb).height = tipH.val + 1 := hTipH1Val
            have := hsH
            have := hTipHt
            have := hLeTip
            have := hMax
            omega
      have hValSuf := validate_suffix_eq r.hn r.hnMax hStripModel hOv
      have hChoose : choose_key_deployed n at_slot .Lock ownKi FloorsG.FNil suffix =
          ok (some ownKi) := by
        rw [choose_key_deployed.eq_def, if_neg hn0]
      have hClone : clone_block nb = ok nb := rfl
      have hLockTotal : ∃ bL : Bool,
          lockstep_from n stO.tip_slot gO (chain_append tl nb) = ok bL := by
        rw [lockstep_from_iff n (by have := r.hn; omega)]; exact ⟨_, rfl⟩
      obtain ⟨bL, hBL⟩ := hLockTotal
      have hModeOk : ∃ bSuf : Bool,
          suffix_and_mode_ok I n .Lock crypto cert stO (chain_append tl nb) = ok bSuf := by
        rw [suffix_and_mode_ok, hCl, bind_tc_ok, hValSuf, bind_tc_ok]
        split_ifs
        · rw [mode_deployed_ok, hgO, bind_tc_ok, hBL]
          exact ⟨bL, rfl⟩
        · exact ⟨false, rfl⟩
      obtain ⟨bSuf, hBSuf⟩ := hModeOk
      have hTipId' : signed_tip_id_from
          { a := stO.tip_id.a, b := stO.tip_id.b, c := stO.tip_id.c, d := stO.tip_id.d } suffix =
          ok tipId := hTipId
      dsimp only
      rw [hChoose, bind_tc_ok]
      dsimp only
      rw [if_neg hStSlotMax, if_neg hStHtNotMax, hTipH, bind_tc_ok, if_neg hTipHNotMax,
        hTipId', bind_tc_ok, hCertTs, bind_tc_ok, hTipSig, bind_tc_ok, hTipH1, bind_tc_ok,
        hBid, bind_tc_ok, hStrip, bind_tc_ok, hClone, bind_tc_ok, hApp, bind_tc_ok, hBSuf,
        bind_tc_ok]
      cases bSuf <;> exact ⟨_, rfl⟩
  obtain ⟨opt, hOpt⟩ := hGoal
  exact ⟨cert, suffix, opt, hcc, hOpt⟩

private lemma propose_block_deployed_nonlock_returns
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN2Hash : r.N2HashOk)
    (hNeLock : mode ≠ .Lock)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (ownKi : U64) (contentsHash : Hash) :
    ∃ cert suffix opt, r.signedPre p s = .CC cert suffix ∧
      propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
        (u64OfNat s) mode ownKi contentsHash crypto cert suffix = ok opt := by
  have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
  have hSF0 := hSF
  obtain ⟨cert, suffix, _, _, hcc, _⟩ := hSF
  have hSFAux : StandsFor I crypto n q mode r.G r.sG (.CC cert suffix)
      (r.toSafetyCore.preChain p s) := by rw [hcc] at hSF0; exact hSF0
  have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
  have hInv := r.toSafetyCore.preChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 p s
  have hPreFilt := r.toSafetyCore.preChain_blockFilter hModeOk p s
  have hSlotMax : (u64OfNat s).val + 1 + n.val ≤ U64.max := by
    rw [u64OfNat_val_eq (by have := r.hHMax; omega)]
    have := r.hHMax; omega
  obtain ⟨optB, hProp, _⟩ := propose_block_deployed_equiv r.hn r.hnMax r.hq hSlotMax r.hEra
    (fun hm => absurd hm hNeLock) r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux hInv.2.2.1
    hInv.2.2.2.1 hPreFilt (kiOwn := fun _ => ownKi.val) (fun _ => rfl)
    (fun hm => absurd hm hNeLock)
    (fun stO ts tipSig tipH tipId tipH1 k h1 h2 h3 h4 h5 h6 _ _ _ =>
      hN2Hash p s cert suffix stO ts tipSig tipH tipH1 k tipId contentsHash hs1 hsH hOwn hcc
        h1 h2 h3 h4 h5 h6) 0
  exact ⟨cert, suffix, optB, hcc, hProp⟩

/-- **`N2` (`propose_returns`, proposal call totality)**: under `Mode3PrefixDuty` and `N2HashOk`,
    for every honest owner's slot `1 ≤ s ≤ H`, every `contentsHash`, and every version input
    `ownKi : U64` (across all four modes, every `0 ≤ ownKi.val ≤ U64.max` is accepted by
    `choose_key_deployed` and `propose_block_deployed` without overflow or failure),
    `propose_block_deployed` on `r.signedPre p s` returns a value `ok opt`. -/
theorem CertifiedNodeRun.propose_returns
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN2Hash : r.N2HashOk)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (ownKi : U64)
    (contentsHash : Hash) :
    ∃ cert suffix opt, r.signedPre p s = .CC cert suffix ∧
      propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
        (u64OfNat s) mode ownKi contentsHash crypto cert suffix = ok opt := by
  cases mode with
  | Lock =>
    exact propose_block_deployed_lock_returns r hPrefix hN2Hash hs1 hsH hOwn ownKi contentsHash
  | Plain =>
    exact propose_block_deployed_nonlock_returns r hPrefix hN2Hash (by intro h; cases h)
      hs1 hsH hOwn ownKi contentsHash
  | KeyMono =>
    exact propose_block_deployed_nonlock_returns r hPrefix hN2Hash (by intro h; cases h)
      hs1 hsH hOwn ownKi contentsHash
  | Sched _ =>
    exact propose_block_deployed_nonlock_returns r hPrefix hN2Hash (by intro h; cases h)
      hs1 hsH hOwn ownKi contentsHash

private lemma propose_block_deployed_some_unwrap
    {C : Type} {I : CryptoD C} {crypto : C} {n me at_slot : U64}
    {mode : SelectMode} {own_ki : U64} {ch : Hash} {cert : Hash} {suffix : SignedChain}
    {b : Block}
    (h : propose_block_deployed I n me at_slot mode own_ki ch crypto cert suffix = ok (some b)) :
    ∃ (st : CertStateG U64) (k : U64),
      I.cert_state crypto cert = ok st ∧
      (match mode with
       | .Plain => choose_key_deployed n at_slot .Plain own_ki FloorsG.FNil suffix
       | .KeyMono => do
           let floors ← I.cert_floors_state crypto cert
           choose_key_deployed n at_slot .KeyMono own_ki floors suffix
       | .Sched era => choose_key_deployed n at_slot (.Sched era) own_ki FloorsG.FNil suffix
       | .Lock => choose_key_deployed n at_slot .Lock own_ki FloorsG.FNil suffix) = ok (some k) ∧
      b.slot = at_slot ∧ b.key_index = k := by
  rw [propose_block_deployed] at h
  by_cases h1 : n = 0#u64
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : n > 9223372036854775806#u64
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : at_slot = 0#u64
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : at_slot = 18446744073709551615#u64
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  obtain ⟨i0, _, h⟩ := bind_inv h
  obtain ⟨i1, _, h⟩ := bind_inv h
  by_cases h5 : n > i1
  · rw [if_pos h5] at h; cases h
  rw [if_neg h5] at h
  obtain ⟨i2, _, h⟩ := bind_inv h
  by_cases h6 : (i2 != me) = true
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  obtain ⟨st, hSt, h⟩ := bind_inv h
  obtain ⟨tip_s, _, h⟩ := bind_inv h
  by_cases h7 : at_slot ≤ tip_s
  · rw [if_pos h7] at h; cases h
  rw [if_neg h7] at h
  have hTail : ∀ (k : U64),
      (if st.tip_slot > 18446744073709551613#u64 then ok none
       else if st.tip_height = 18446744073709551615#u64 then ok none
       else do
         let tip_h ← signed_tip_height_from st.tip_height suffix
         if tip_h = 18446744073709551615#u64 then ok none
         else do
           let tip_i ← signed_tip_id_from
             { a := st.tip_id.a, b := st.tip_id.b, c := st.tip_id.c, d := st.tip_id.d } suffix
           let h ← I.cert_tip_sig crypto cert
           let parent_sig ← signed_tip_sig_from h suffix
           let i3 ← tip_h + 1#u64
           let id ← I.block_id crypto at_slot i3 (some tip_i) (some parent_sig) ch k
           let c ← strip_sigs suffix
           let blk ← clone_block
             { slot := at_slot, height := i3, prev := some tip_i, id := id,
               contents_hash := ch, key_index := k }
           let extended ← append_block c blk
           let b1 ← suffix_and_mode_ok I n mode crypto cert st extended
           if b1 then ok (some blk) else ok none) = ok (some b) →
      b.slot = at_slot ∧ b.key_index = k := by
    intro k hk
    by_cases ha : st.tip_slot > 18446744073709551613#u64
    · rw [if_pos ha] at hk; cases hk
    rw [if_neg ha] at hk
    by_cases hb : st.tip_height = 18446744073709551615#u64
    · rw [if_pos hb] at hk; cases hk
    rw [if_neg hb] at hk
    obtain ⟨tip_h, _, hk⟩ := bind_inv hk
    by_cases hc : tip_h = 18446744073709551615#u64
    · rw [if_pos hc] at hk; cases hk
    rw [if_neg hc] at hk
    obtain ⟨tip_i, _, hk⟩ := bind_inv hk
    obtain ⟨hsig, _, hk⟩ := bind_inv hk
    obtain ⟨psig, _, hk⟩ := bind_inv hk
    obtain ⟨i3, _, hk⟩ := bind_inv hk
    obtain ⟨id, _, hk⟩ := bind_inv hk
    obtain ⟨_, _, hk⟩ := bind_inv hk
    obtain ⟨blk, hCl, hk⟩ := bind_inv hk
    obtain ⟨_, _, hk⟩ := bind_inv hk
    obtain ⟨b1, _, hk⟩ := bind_inv hk
    change ok _ = ok blk at hCl
    injection hCl with hBlk
    cases b1 with
    | false => simp at hk
    | true =>
      injection hk with hEq; injection hEq with hEq'; subst hEq'; rw [← hBlk]; exact ⟨rfl, rfl⟩
  cases mode with
  | Plain | Sched _ | Lock =>
    obtain ⟨o, ho, h⟩ := bind_inv h
    cases o with
    | none => simp at h
    | some k => exact ⟨st, k, hSt, ho, hTail k h⟩
  | KeyMono =>
    obtain ⟨fl, hfl, h⟩ := bind_inv h
    obtain ⟨o, ho, h⟩ := bind_inv h
    cases o with
    | none => simp at h
    | some k =>
      exact ⟨st, k, hSt, by dsimp only; rw [hfl, bind_tc_ok]; exact ho, hTail k h⟩

private lemma propose_block_deployed_slot_eq
    {C : Type} {I : CryptoD C} {crypto : C} {n me at_slot : U64}
    {mode : SelectMode} {own_ki : U64} {ch : Hash} {cert : Hash} {suffix : SignedChain}
    {b : Block}
    (h : propose_block_deployed I n me at_slot mode own_ki ch crypto cert suffix = ok (some b)) :
    b.slot = at_slot ∧ (mode = .Lock → b.key_index = own_ki) := by
  obtain ⟨_, k, _, hk, hsl, hki⟩ := propose_block_deployed_some_unwrap h
  refine ⟨hsl, fun hm => ?_⟩
  subst hm
  dsimp only at hk
  rw [choose_key_deployed.eq_def] at hk
  split_ifs at hk
  · simp at hk
  · injection hk with hEq; cases hEq; exact hki

private lemma seal_block_step_props {C : Type} {I : Crypto C} {n me : U64} {windowOpen : Bool}
    {sk : Option Hash} {crypto : C} {store : SealStore} {block : Block} {res : SealResult}
    (hSeal : seal_block I n me windowOpen sk crypto store block = ok res) :
    (∀ sb, seal_lookup store block.slot = ok (some sb) →
      res.store = store ∧ res.entry = some sb) ∧
    (res.entry = none → res.store = store) ∧
    (∀ sb, seal_lookup store block.slot = ok none → res.entry = some sb →
      windowOpen = true ∧ sk.isSome = true ∧ sb.block = block ∧
      SigOn I crypto n sb.block sb.sig ∧
      res.store = SealStore.Entry sb store ∧
      seal_lookup res.store block.slot = ok (some sb)) ∧
    (∀ slot, slot ≠ block.slot → seal_lookup res.store slot = seal_lookup store slot) := by
  obtain ⟨o, ho⟩ := seal_lookup_total store block.slot
  cases o with
  | some sb0 =>
    rw [seal_block_of_full I n me windowOpen sk crypto ho] at hSeal
    injection hSeal with hRes; subst hRes
    refine ⟨fun sb hLook => by { rw [ho] at hLook; injection hLook with h; exact ⟨rfl, h⟩ },
      fun hNone => by { cases hNone },
      fun _ hNone => by { rw [ho] at hNone; cases hNone },
      fun _ _ => rfl⟩
  | none =>
    rw [seal_block, ho, bind_tc_ok] at hSeal
    by_cases hn0 : n = 0#u64
    · rw [if_pos hn0] at hSeal; injection hSeal with hRes; subst hRes
      exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
        fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩
    rw [if_neg hn0] at hSeal
    by_cases hs0 : block.slot = 0#u64
    · rw [if_pos hs0] at hSeal; injection hSeal with hRes; subst hRes
      exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
        fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩
    rw [if_neg hs0] at hSeal
    obtain ⟨i, hRem, _⟩ := u64_rem_tot (x := block.slot) (y := n) (by
      have : n.val ≠ 0 := fun h0 => hn0 (UScalar.eq_of_val_eq (by simp [h0]))
      omega)
    have hProd : producer_for_slot n block.slot = ok i := by rw [producer_for_slot]; exact hRem
    rw [hProd, bind_tc_ok] at hSeal
    by_cases hMe : (i != me) = true
    · rw [if_pos hMe] at hSeal; injection hSeal with hRes; subst hRes
      exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
        fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩
    rw [if_neg hMe] at hSeal
    by_cases hw : windowOpen = true
    · rw [if_pos hw] at hSeal
      cases sk with
      | none =>
        injection hSeal with hRes; subst hRes
        exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
          fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩
      | some k =>
        obtain ⟨sig, _, hSeal⟩ := bind_inv hSeal
        obtain ⟨pk, hPk, hSeal⟩ := bind_inv hSeal
        obtain ⟨bv, hBv, hSeal⟩ := bind_inv hSeal
        cases bv with
        | false =>
          injection hSeal with hRes; subst hRes
          exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
            fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩
        | true =>
          rw [if_pos rfl, seal_with_eq_of_none ho] at hSeal
          injection hSeal with hRes; subst hRes
          refine ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome },
            fun hNone => by { cases hNone },
            fun sb _ hEnt => ?_, fun slot hNe => ?_⟩
          · injection hEnt with hSb; subst sb
            exact ⟨hw, rfl, rfl, ⟨_, pk, hProd, hPk, hBv⟩, rfl, by
              rw [seal_lookup, if_pos rfl, clone_signed_block_eq]; rfl⟩
          · dsimp only; rw [seal_lookup, if_neg hNe.symm]
    · rw [if_neg hw] at hSeal; injection hSeal with hRes; subst hRes
      exact ⟨fun _ hSome => by { rw [ho] at hSome; cases hSome }, fun _ => rfl,
        fun _ _ hEnt => by { cases hEnt }, fun _ _ => rfl⟩

private def lastStoreForSlot (trace : List SealCall) (s : Nat) : SealStore :=
  trace.foldl (fun acc sc => if sc.slot = s then sc.res.store else acc) .Empty

private lemma sealTrace_run_props
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) {k : Nat} {sc : SealCall}
    (hk : (r.sealTrace p)[k]? = some sc) :
    1 ≤ sc.slot ∧ sc.slot ≤ H ∧
    r.ownerOf (MoltPetit.Model.producerForSlot n.val sc.slot) = some p ∧
    (∃ ρ : ProducerRun, (r.runs p sc.slot)[sc.runIdx]? = some ρ ∧
      (ρ.stage = .afterSeal ∨ ρ.stage = .afterAttach) ∧
      ρ.proposed = some sc.block ∧ ρ.sealedEntry = sc.res.entry) ∧
    sc.block.slot = u64OfNat sc.slot := by
  have hMem : sc ∈ r.sealTrace p := List.mem_of_getElem? hk
  obtain ⟨hs1, hsH, hOwn, ρ, hRunIdx, hStage, hProp, _, _, _, hEnt⟩ :=
    (r.hRunSealMatch p).1 sc hMem
  have hRhoMem : ρ ∈ r.runs p sc.slot := List.mem_of_getElem? hRunIdx
  have hSpec := r.hRunsSpec p sc.slot ρ hs1 hsH hOwn hRhoMem
  have hPropCall : ∃ cert suffix, r.signedPre p sc.slot = .CC cert suffix ∧
      propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val sc.slot))
        (u64OfNat sc.slot) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok (some sc.block) := by
    rcases hStage with hs | hs <;> rw [hs] at hSpec
    · obtain ⟨⟨cert, suffix, b, hcc, hPb, hCall⟩, _⟩ := hSpec
      rw [hProp] at hPb; injection hPb with hEq; subst b
      exact ⟨cert, suffix, hcc, hCall⟩
    · obtain ⟨cert, suffix, b, hcc, hPb, hCall, _⟩ := hSpec
      rw [hProp] at hPb; injection hPb with hEq; subst b
      exact ⟨cert, suffix, hcc, hCall⟩
  obtain ⟨_, _, _, hCall⟩ := hPropCall
  exact ⟨hs1, hsH, hOwn, ⟨ρ, hRunIdx, hStage, hProp, hEnt⟩, (propose_block_deployed_slot_eq hCall).1⟩

private lemma sealTrace_box_inv
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) :
    (∀ (k : Nat) (sc : SealCall), (r.sealTrace p)[k]? = some sc →
      ∀ (slot : U64) (sb : SignedBlock), seal_lookup sc.storeBefore slot = ok (some sb) →
        ∃ j < k, ∃ (sc_j : SealCall), (r.sealTrace p)[j]? = some sc_j ∧
          sc_j.slot = sb.block.slot.val ∧ sb.block.slot = slot ∧
          sc_j.res.entry = some sb ∧ sc_j.block = sb.block ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ (m : Nat), j < m → m ≤ k → ∀ (sc_m : SealCall), (r.sealTrace p)[m]? = some sc_m →
            sc_m.isNewBox = false)) ∧
    (∀ sc₁ ∈ r.sealTrace p, ∀ sc₂ ∈ r.sealTrace p,
      sc₁.slot = sc₂.slot → ∀ sb₁ sb₂,
      sc₁.res.entry = some sb₁ → sc₂.res.entry = some sb₂ → sb₁ = sb₂) ∧
    (∀ s, 1 ≤ s → s ≤ H →
      seal_lookup (lastStoreForSlot (r.sealTrace p) s) (u64OfNat s) = ok (r.boxEntry p s)) ∧
    (∀ s sb, 1 ≤ s → s ≤ H → r.boxEntry p s = some sb →
      ∃ sc_w ∈ r.sealTrace p,
        sc_w.slot = s ∧ sc_w.res.entry = some sb ∧
        seal_lookup sc_w.storeBefore (u64OfNat s) = ok none ∧
        sc_w.block = sb.block ∧ SigOn I.CryptoInst crypto n sb.block sb.sig) := by
  have hBefore : ∀ (k : Nat) (sc : SealCall), (r.sealTrace p)[k]? = some sc →
      ∀ (slot : U64) (sb : SignedBlock), seal_lookup sc.storeBefore slot = ok (some sb) →
        ∃ j < k, ∃ (sc_j : SealCall), (r.sealTrace p)[j]? = some sc_j ∧
          sc_j.slot = sb.block.slot.val ∧ sb.block.slot = slot ∧
          sc_j.res.entry = some sb ∧ sc_j.block = sb.block ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ (m : Nat), j < m → m ≤ k → ∀ (sc_m : SealCall), (r.sealTrace p)[m]? = some sc_m →
            sc_m.isNewBox = false) := by
    intro k
    induction k with
    | zero =>
      intro sc hk slot sb hLook
      rw [r.hX0 p 0 sc hk (Or.inl rfl), seal_lookup] at hLook
      cases hLook
    | succ k ih =>
      intro sc hk slot sb hLook
      by_cases hNew : sc.isNewBox = true
      · rw [r.hX0 p (k + 1) sc hk (Or.inr hNew), seal_lookup] at hLook
        cases hLook
      · have hFalse : sc.isNewBox = false := Bool.eq_false_iff.mpr hNew
        have hkLt : k < (r.sealTrace p).length :=
          Nat.lt_of_succ_lt ((List.getElem?_eq_some_iff.mp hk).1)
        have hk_p : (r.sealTrace p)[k]? = some (r.sealTrace p)[k] :=
          List.getElem?_eq_getElem hkLt
        let sc_p := (r.sealTrace p)[k]
        have hStoreEq := r.hX2 p k sc_p sc hk_p hk hFalse
        rw [hStoreEq] at hLook
        have hPropsP := sealTrace_run_props r p hk_p
        have hSealP := r.hX1 p sc_p (List.mem_of_getElem? hk_p)
        obtain ⟨hFullP, hNoneP, hNewP, hOtherP⟩ := seal_block_step_props hSealP
        by_cases hEqSl : slot = sc_p.block.slot
        · subst hEqSl
          obtain ⟨o, ho⟩ := seal_lookup_total sc_p.storeBefore sc_p.block.slot
          cases o with
          | some sb₀ =>
            obtain ⟨hStP, _⟩ := hFullP sb₀ ho
            rw [hStP] at hLook
            obtain ⟨j, hj, sc_j, hj_eq, h1, h2, h3, h4, h5, hNoNew⟩ := ih sc_p hk_p _ sb hLook
            refine ⟨j, Nat.lt_succ_of_lt hj, sc_j, hj_eq, h1, h2, h3, h4, h5,
              fun m hm1 hm2 sc_m hm_eq => ?_⟩
            by_cases hmEnd : m = k + 1
            · subst hmEnd; rw [hk] at hm_eq; injection hm_eq with hmeq; rw [← hmeq]; exact hFalse
            · exact hNoNew m hm1 (by omega) sc_m hm_eq
          | none =>
            cases hEnt : sc_p.res.entry with
            | none =>
              rw [hNoneP hEnt] at hLook
              obtain ⟨j, hj, sc_j, hj_eq, h1, h2, h3, h4, h5, hNoNew⟩ := ih sc_p hk_p _ sb hLook
              refine ⟨j, Nat.lt_succ_of_lt hj, sc_j, hj_eq, h1, h2, h3, h4, h5,
                fun m hm1 hm2 sc_m hm_eq => ?_⟩
              by_cases hmEnd : m = k + 1
              · subst hmEnd; rw [hk] at hm_eq; injection hm_eq with hmeq; rw [← hmeq]; exact hFalse
              · exact hNoNew m hm1 (by omega) sc_m hm_eq
            | some sb₀ =>
              obtain ⟨_, _, hBlk₀, hSig₀, _, hLookRes⟩ := hNewP sb₀ ho hEnt
              rw [hLookRes] at hLook; injection hLook with hSbEq; injection hSbEq with hSbEq'
              cases hSbEq'
              have hSlEq : sc_p.slot = sb.block.slot.val := by
                rw [hBlk₀, hPropsP.2.2.2.2, u64OfNat_val_eq (by have := r.hHMax; omega)]
              refine ⟨k, Nat.lt_succ_self k, sc_p, hk_p, hSlEq, hBlk₀ ▸ rfl, hEnt, hBlk₀.symm,
                hSig₀, fun m hm1 hm2 sc_m hm_eq => ?_⟩
              have : m = k + 1 := by omega
              subst this; rw [hk] at hm_eq; injection hm_eq with hmeq; rw [← hmeq]; exact hFalse
        · rw [hOtherP slot hEqSl] at hLook
          obtain ⟨j, hj, sc_j, hj_eq, h1, h2, h3, h4, h5, hNoNew⟩ := ih sc_p hk_p slot sb hLook
          refine ⟨j, Nat.lt_succ_of_lt hj, sc_j, hj_eq, h1, h2, h3, h4, h5,
            fun m hm1 hm2 sc_m hm_eq => ?_⟩
          by_cases hmEnd : m = k + 1
          · subst hmEnd; rw [hk] at hm_eq; injection hm_eq with hmeq; rw [← hmeq]; exact hFalse
          · exact hNoNew m hm1 (by omega) sc_m hm_eq
  have hPers : ∀ (i j : Nat), i ≤ j → ∀ (sc_i sc_j : SealCall),
      (r.sealTrace p)[i]? = some sc_i → (r.sealTrace p)[j]? = some sc_j →
      (∀ (m : Nat), i < m → m ≤ j → ∀ (sc_m : SealCall), (r.sealTrace p)[m]? = some sc_m → sc_m.isNewBox = false) →
      ∀ (slot : U64) (sb : SignedBlock), seal_lookup sc_i.res.store slot = ok (some sb) →
        seal_lookup sc_j.storeBefore slot = ok (some sb) ∨ i = j := by
    intro i j hij
    induction hij with
    | refl => intro _ _ hi hj _ _ _ _; exact Or.inr rfl
    | @step k hk ih =>
      intro sc_i sc_k hi hkk hNoNew slot sb hLookI
      have hkLt : k < (r.sealTrace p).length :=
        Nat.lt_of_succ_lt ((List.getElem?_eq_some_iff.mp hkk).1)
      have hkp : (r.sealTrace p)[k]? = some (r.sealTrace p)[k] :=
        List.getElem?_eq_getElem hkLt
      let sc_prev := (r.sealTrace p)[k]
      have hFalseK : sc_k.isNewBox = false :=
        hNoNew (k + 1) (Nat.lt_succ_of_le hk) le_rfl sc_k hkk
      rw [r.hX2 p k sc_prev sc_k hkp hkk hFalseK]
      rcases ih sc_i sc_prev hi hkp (fun m hm1 hm2 => hNoNew m hm1 (Nat.le_succ_of_le hm2))
          slot sb hLookI with hPrevBefore | hik
      · left
        have hSealP := r.hX1 p sc_prev (List.mem_of_getElem? hkp)
        obtain ⟨hFullP, _, _, hOtherP⟩ := seal_block_step_props hSealP
        by_cases hEqSl : slot = sc_prev.block.slot
        · subst hEqSl
          obtain ⟨hStP, _⟩ := hFullP sb hPrevBefore
          rw [hStP]; exact hPrevBefore
        · rw [hOtherP slot hEqSl]; exact hPrevBefore
      · left
        subst hik
        have hEq : sc_i = sc_prev := by
          have : (some sc_i : Option SealCall) = some sc_prev := by rw [← hi, ← hkp]
          injection this
        rw [← hEq]; exact hLookI
  have hUniqIdx : ∀ (i j : Nat) (sc₁ sc₂ : SealCall),
      (r.sealTrace p)[i]? = some sc₁ → (r.sealTrace p)[j]? = some sc₂ →
      sc₁.slot = sc₂.slot → ∀ (sb₁ sb₂ : SignedBlock),
      sc₁.res.entry = some sb₁ → sc₂.res.entry = some sb₂ → sb₁ = sb₂ := by
    have hOrd : ∀ (i j : Nat) (sc₁ sc₂ : SealCall), i ≤ j →
        (r.sealTrace p)[i]? = some sc₁ → (r.sealTrace p)[j]? = some sc₂ →
        sc₁.slot = sc₂.slot → ∀ (sb₁ sb₂ : SignedBlock),
        sc₁.res.entry = some sb₁ → sc₂.res.entry = some sb₂ → sb₁ = sb₂ := by
      intro i j sc₁ sc₂ hij hi hj hSlEq sb₁ sb₂ he₁ he₂
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rw [hi] at hj; injection hj with hEq; subst sc₂; rw [he₁] at he₂; injection he₂
      · have hNoNew : ∀ m, i < m → m ≤ j → ∀ sc_m, (r.sealTrace p)[m]? = some sc_m →
            sc_m.isNewBox = false := by
          intro m hm1 hm2 sc_m hm_eq
          by_contra hNotF
          have hTrue : sc_m.isNewBox = true := Bool.eq_true_of_not_eq_false hNotF
          have hLt := r.hX5 p m sc_m hm_eq hTrue i hm1 sc₁ hi j hm2 sc₂ hj
          omega
        have hProps₁ := sealTrace_run_props r p hi
        have hProps₂ := sealTrace_run_props r p hj
        have hSlotEq : sc₁.block.slot = sc₂.block.slot := by
          rw [hProps₁.2.2.2.2, hProps₂.2.2.2.2, hSlEq]
        have hSeal₁ := r.hX1 p sc₁ (List.mem_of_getElem? hi)
        obtain ⟨hFull₁, _, hNew₁, _⟩ := seal_block_step_props hSeal₁
        have hLook₁ : seal_lookup sc₁.res.store sc₁.block.slot = ok (some sb₁) := by
          obtain ⟨o, ho⟩ := seal_lookup_total sc₁.storeBefore sc₁.block.slot
          cases o with
          | some sb₀ =>
            obtain ⟨hSt, hEn⟩ := hFull₁ sb₀ ho
            rw [he₁] at hEn; injection hEn with hSb; subst sb₀
            rw [hSt]; exact ho
          | none =>
            exact (hNew₁ sb₁ ho he₁).2.2.2.2.2
        rcases hPers i j hij sc₁ sc₂ hi hj hNoNew sc₁.block.slot sb₁ hLook₁ with
          hBef₂ | hijEq
        · have hSeal₂ := r.hX1 p sc₂ (List.mem_of_getElem? hj)
          obtain ⟨hFull₂, _⟩ := seal_block_step_props hSeal₂
          rw [hSlotEq] at hBef₂
          obtain ⟨_, hEn₂⟩ := hFull₂ sb₁ hBef₂
          rw [he₂] at hEn₂; injection hEn₂ with hSb1; exact hSb1.symm
        · exact absurd hijEq (Nat.ne_of_lt hlt)
    intro i j sc₁ sc₂ hi hj hSlEq sb₁ sb₂ he₁ he₂
    rcases Nat.le_total i j with hij | hji
    · exact hOrd i j sc₁ sc₂ hij hi hj hSlEq sb₁ sb₂ he₁ he₂
    · exact (hOrd j i sc₂ sc₁ hji hj hi hSlEq.symm sb₂ sb₁ he₂ he₁).symm
  have hUniq : ∀ sc₁ ∈ r.sealTrace p, ∀ sc₂ ∈ r.sealTrace p,
      sc₁.slot = sc₂.slot → ∀ sb₁ sb₂,
      sc₁.res.entry = some sb₁ → sc₂.res.entry = some sb₂ → sb₁ = sb₂ := by
    intro sc₁ h1 sc₂ h2
    obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h2
    exact hUniqIdx i j sc₁ sc₂ (by simp [hi, hgi]) (by simp [hj, hgj])
  have hLastStore : ∀ s, 1 ≤ s → s ≤ H →
      seal_lookup (lastStoreForSlot (r.sealTrace p) s) (u64OfNat s) = ok (r.boxEntry p s) := by
    intro s hs1 hsH
    have hPref : ∀ k ≤ (r.sealTrace p).length,
        seal_lookup (((r.sealTrace p).take k).foldl
          (fun acc sc => if sc.slot = s then sc.res.store else acc) .Empty) (u64OfNat s) =
        ok (boxEntryOfTrace ((r.sealTrace p).take k) s) := by
      intro k hk
      induction k with
      | zero => simp [seal_lookup, CertifiedNodeRun.boxEntry, boxEntryOfTrace]
      | succ k ih =>
        have hkLt : k < (r.sealTrace p).length := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hkLt)
        have hsc : (r.sealTrace p)[k]? = some (r.sealTrace p)[k] :=
          List.getElem?_eq_getElem hkLt
        let sc := (r.sealTrace p)[k]
        rw [List.take_add_one, hsc, Option.toList_some, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        change seal_lookup (if sc.slot = s then sc.res.store else _) (u64OfNat s) =
          ok (boxEntryOfTrace ((r.sealTrace p).take k ++ [sc]) s)
        have hBoxApp : boxEntryOfTrace ((r.sealTrace p).take k ++ [sc]) s =
            match boxEntryOfTrace ((r.sealTrace p).take k) s with
            | some sb => some sb
            | none => if sc.slot = s then sc.res.entry else none := by
          unfold boxEntryOfTrace
          induction ((r.sealTrace p).take k) with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.cons_append, List.findSome?_cons]
            cases hFx : (if x.slot = s then x.res.entry else none) with
            | some v => simp
            | none => simpa using ihx
        rw [hBoxApp]
        by_cases hSl : sc.slot = s
        · rw [if_pos hSl, if_pos hSl]
          have hProps := sealTrace_run_props r p hsc
          have hBlkSl : sc.block.slot = u64OfNat s := by rw [hProps.2.2.2.2, hSl]
          have hSeal := r.hX1 p sc (List.mem_of_getElem? hsc)
          obtain ⟨hFull, hNone, hNew, _⟩ := seal_block_step_props hSeal
          cases hBoxK : boxEntryOfTrace ((r.sealTrace p).take k) s with
          | some sb0 =>
            have hBoxMem : ∃ j < k, ∃ sc_j, (r.sealTrace p)[j]? = some sc_j ∧
                sc_j.slot = s ∧ sc_j.res.entry = some sb0 := by
              clear hBoxApp ih ih' hFull hNone hNew
              have : ∀ (m : Nat), m ≤ k →
                  boxEntryOfTrace ((r.sealTrace p).take m) s = some sb0 →
                  ∃ j < m, ∃ sc_j, (r.sealTrace p)[j]? = some sc_j ∧
                    sc_j.slot = s ∧ sc_j.res.entry = some sb0 := by
                intro m hm hBm
                induction m with
                | zero => simp [boxEntryOfTrace] at hBm
                | succ m ihm =>
                  have hmLt : m < (r.sealTrace p).length := by omega
                  have hscm : (r.sealTrace p)[m]? = some (r.sealTrace p)[m] :=
                    List.getElem?_eq_getElem hmLt
                  let scm := (r.sealTrace p)[m]
                  rw [List.take_add_one, hscm, Option.toList_some] at hBm
                  have hBmApp : boxEntryOfTrace ((r.sealTrace p).take m ++ [scm]) s =
                      match boxEntryOfTrace ((r.sealTrace p).take m) s with
                      | some v => some v
                      | none => if scm.slot = s then scm.res.entry else none := by
                    unfold boxEntryOfTrace
                    induction ((r.sealTrace p).take m) with
                    | nil => simp
                    | cons x xs ihx =>
                      simp only [List.cons_append, List.findSome?_cons]
                      cases (if x.slot = s then x.res.entry else none) <;> simp_all
                  rw [hBmApp] at hBm
                  cases hPrevB : boxEntryOfTrace ((r.sealTrace p).take m) s with
                  | some v =>
                    rw [hPrevB] at hBm; injection hBm with hve; subst v
                    obtain ⟨j, hj, sc_j, h1, h2, h3⟩ := ihm (Nat.le_of_lt hm) hPrevB
                    exact ⟨j, Nat.lt_succ_of_lt hj, sc_j, h1, h2, h3⟩
                  | none =>
                    rw [hPrevB] at hBm
                    split_ifs at hBm with hsm
                    exact ⟨m, Nat.lt_succ_self m, scm, hscm, hsm, hBm⟩
              exact this k le_rfl hBoxK
            obtain ⟨j, hj, sc_j, hj_eq, hSlJ, hEntJ⟩ := hBoxMem
            have hNoNew : ∀ m, j < m → m ≤ k → ∀ sc_m, (r.sealTrace p)[m]? = some sc_m →
                sc_m.isNewBox = false := by
              intro m hm1 hm2 sc_m hm_eq
              by_contra hNotF
              have hLt := r.hX5 p m sc_m hm_eq (Bool.eq_true_of_not_eq_false hNotF)
                j hm1 sc_j hj_eq k hm2 sc hsc
              omega
            have hPropsJ := sealTrace_run_props r p hj_eq
            have hSealJ := r.hX1 p sc_j (List.mem_of_getElem? hj_eq)
            obtain ⟨hFullJ, _, hNewJ, _⟩ := seal_block_step_props hSealJ
            have hLookJ : seal_lookup sc_j.res.store (u64OfNat s) = ok (some sb0) := by
              have hBSlJ : sc_j.block.slot = u64OfNat s := by rw [hPropsJ.2.2.2.2, hSlJ]
              obtain ⟨o, ho⟩ := seal_lookup_total sc_j.storeBefore sc_j.block.slot
              cases o with
              | some sb' =>
                obtain ⟨hStJ, hEnJ⟩ := hFullJ sb' ho
                rw [hEntJ] at hEnJ; injection hEnJ with hSb; subst sb'
                rw [hStJ, ← hBSlJ]; exact ho
              | none =>
                rw [← hBSlJ]; exact (hNewJ sb0 ho hEntJ).2.2.2.2.2
            rcases hPers j k (Nat.le_of_lt hj) sc_j sc hj_eq hsc hNoNew (u64OfNat s) sb0
                hLookJ with hBef | _
            · rw [← hBlkSl] at hBef
              obtain ⟨hSt, _⟩ := hFull sb0 hBef
              rw [hSt, ← hBlkSl]; exact hBef
            · omega
          | none =>
            have hBefNone : seal_lookup sc.storeBefore (u64OfNat s) = ok none := by
              obtain ⟨o, ho⟩ := seal_lookup_total sc.storeBefore (u64OfNat s)
              cases o with
              | none => exact ho
              | some sb' =>
                obtain ⟨j, hj, sc_j, hj_eq, _, hSlSlot, hEntJ, _⟩ :=
                  hBefore k sc hsc (u64OfNat s) sb' ho
                have hSlJ' : sc_j.slot = s := by
                  have h1 : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
                  have h2 : sb'.block.slot.val = (u64OfNat s).val := congrArg UScalar.val hSlSlot
                  omega
                have hMemJ : boxEntryOfTrace ((r.sealTrace p).take k) s ≠ none := by
                  clear hBoxApp ih ih' hFull hNone hNew
                  have : ∀ m ≤ k, j < m →
                      boxEntryOfTrace ((r.sealTrace p).take m) s ≠ none := by
                    intro m hm hjm
                    induction m with
                    | zero => omega
                    | succ m ihm =>
                      have hmLt : m < (r.sealTrace p).length := by omega
                      have hscm : (r.sealTrace p)[m]? = some (r.sealTrace p)[m] :=
                        List.getElem?_eq_getElem hmLt
                      let scm := (r.sealTrace p)[m]
                      rw [List.take_add_one, hscm, Option.toList_some]
                      have hBmApp : boxEntryOfTrace ((r.sealTrace p).take m ++ [scm]) s =
                          match boxEntryOfTrace ((r.sealTrace p).take m) s with
                          | some v => some v
                          | none => if scm.slot = s then scm.res.entry else none := by
                        unfold boxEntryOfTrace
                        induction ((r.sealTrace p).take m) with
                        | nil => simp
                        | cons x xs ihx =>
                          simp only [List.cons_append, List.findSome?_cons]
                          cases hFx : (if x.slot = s then x.res.entry else none) with
                          | some v => simp
                          | none => simpa using ihx
                      rw [hBmApp]
                      cases hPrevB : boxEntryOfTrace ((r.sealTrace p).take m) s with
                      | some v => simp
                      | none =>
                        by_cases hjm' : j < m
                        · exact absurd hPrevB (ihm (Nat.le_of_lt hm) hjm')
                        · have hjmEq : j = m := by omega
                          subst hjmEq
                          rw [hj_eq] at hscm; injection hscm with hEq
                          simp [scm, ← hEq, hSlJ', hEntJ]
                  exact this k le_rfl hj
                exact absurd hBoxK hMemJ
            cases hEnt : sc.res.entry with
            | none =>
              rw [hNone hEnt]; exact hBefNone
            | some sb =>
              rw [← hBlkSl] at hBefNone
              obtain ⟨_, _, _, _, _, hLookRes⟩ := hNew sb hBefNone hEnt
              rw [hBlkSl] at hLookRes; exact hLookRes
        · rw [if_neg hSl, if_neg hSl]
          cases hBk : boxEntryOfTrace ((r.sealTrace p).take k) s <;> simpa [hBk] using ih'
    have hFull := hPref (r.sealTrace p).length le_rfl
    simpa [lastStoreForSlot, CertifiedNodeRun.boxEntry] using hFull
  have hWrite : ∀ s sb, 1 ≤ s → s ≤ H → r.boxEntry p s = some sb →
      ∃ sc_w ∈ r.sealTrace p,
        sc_w.slot = s ∧ sc_w.res.entry = some sb ∧
        seal_lookup sc_w.storeBefore (u64OfNat s) = ok none ∧
        sc_w.block = sb.block ∧ SigOn I.CryptoInst crypto n sb.block sb.sig := by
    intro s sb hs1 hsH hBox
    have hEx : ∃ k < (r.sealTrace p).length, ∃ sc, (r.sealTrace p)[k]? = some sc ∧
        sc.slot = s ∧ sc.res.entry = some sb ∧
        (∀ j < k, ∀ sc_j, (r.sealTrace p)[j]? = some sc_j → sc_j.slot = s →
          sc_j.res.entry = none) := by
      have hAux : ∀ (tr : List SealCall), boxEntryOfTrace tr s = some sb →
          ∃ k < tr.length, ∃ sc, tr[k]? = some sc ∧
            sc.slot = s ∧ sc.res.entry = some sb ∧
            (∀ j < k, ∀ (sc_j : SealCall), tr[j]? = some sc_j → sc_j.slot = s →
              sc_j.res.entry = none) := by
        intro tr hB
        induction tr with
        | nil => simp [boxEntryOfTrace] at hB
        | cons x xs ih =>
          rw [boxEntryOfTrace, List.findSome?_cons] at hB
          by_cases hFx : x.slot = s ∧ x.res.entry.isSome
          · have hxSl : x.slot = s := hFx.1
            obtain ⟨sb', hEnt⟩ := Option.isSome_iff_exists.mp hFx.2
            simp [hxSl, hEnt] at hB; subst hB
            exact ⟨0, Nat.succ_pos _, x, rfl, hxSl, hEnt, fun j hj => by omega⟩
          · have hNone : (if x.slot = s then x.res.entry else none) = none := by
              by_cases hxs : x.slot = s
              · rw [if_pos hxs]; cases hxE : x.res.entry with
                | none => rfl
                | some _ => exact absurd ⟨hxs, by simp [hxE]⟩ hFx
              · rw [if_neg hxs]
            rw [hNone] at hB
            obtain ⟨k, hk, sc, hsc, hSl, hEnt, hMin⟩ := ih hB
            refine ⟨k + 1, Nat.succ_lt_succ hk, sc, hsc, hSl, hEnt, fun j hj sc_j hscj hSlj => ?_⟩
            cases j with
            | zero =>
              injection hscj with hEq; subst sc_j
              by_contra hNotNone
              obtain ⟨_, hIs⟩ := Option.ne_none_iff_exists'.mp hNotNone
              exact hFx ⟨hSlj, by simp [hIs]⟩
            | succ j' => exact hMin j' (Nat.lt_of_succ_lt_succ hj) sc_j hscj hSlj
      exact hAux (r.sealTrace p) hBox
    obtain ⟨k, _, sc_w, hsc_w, hSl_w, hEnt_w, hMin_w⟩ := hEx
    have hBefNone : seal_lookup sc_w.storeBefore (u64OfNat s) = ok none := by
      obtain ⟨o, ho⟩ := seal_lookup_total sc_w.storeBefore (u64OfNat s)
      cases o with
      | none => exact ho
      | some sb' =>
        obtain ⟨j, hj, sc_j, hj_eq, _, hSlSlot, hEntJ, _⟩ :=
          hBefore k sc_w hsc_w (u64OfNat s) sb' ho
        have hSlJ' : sc_j.slot = s := by
          have h1 : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
          have h2 : sb'.block.slot.val = (u64OfNat s).val := congrArg UScalar.val hSlSlot
          omega
        have := hMin_w j hj sc_j hj_eq hSlJ'
        rw [hEntJ] at this; cases this
    have hProps := sealTrace_run_props r p hsc_w
    have hBlkSl : sc_w.block.slot = u64OfNat s := by rw [hProps.2.2.2.2, hSl_w]
    have hSeal := r.hX1 p sc_w (List.mem_of_getElem? hsc_w)
    obtain ⟨_, _, hNew, _⟩ := seal_block_step_props hSeal
    rw [← hBlkSl] at hBefNone
    obtain ⟨_, _, hBlk, hSig, _⟩ := hNew sb hBefNone hEnt_w
    rw [hBlkSl] at hBefNone
    exact ⟨sc_w, List.mem_of_getElem? hsc_w, hSl_w, hEnt_w, hBefNone, hBlk.symm, hSig⟩
  exact ⟨hBefore, hUniq, hLastStore, hWrite⟩

private lemma writingSealCall_of_boxEntry
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    {sb : SignedBlock} (hBox : r.boxEntry p s = some sb) :
    ∃ sc_w ∈ r.sealTrace p,
      writingSealCall (r.sealTrace p) s = some (sc_w, sb) ∧
      sc_w.slot = s ∧ sc_w.res.entry = some sb ∧
      seal_lookup sc_w.storeBefore (u64OfNat s) = ok none ∧
      sc_w.block = sb.block ∧ SigOn I.CryptoInst crypto n sb.block sb.sig := by
  have hEx : ∃ k < (r.sealTrace p).length, ∃ sc, (r.sealTrace p)[k]? = some sc ∧
      sc.slot = s ∧ sc.res.entry = some sb ∧
      (∀ j < k, ∀ sc_j, (r.sealTrace p)[j]? = some sc_j → sc_j.slot = s →
        sc_j.res.entry = none) ∧
      writingSealCall (r.sealTrace p) s = some (sc, sb) := by
    have hAux : ∀ tr : List SealCall, boxEntryOfTrace tr s = some sb →
        ∃ k < tr.length, ∃ sc, tr[k]? = some sc ∧
          sc.slot = s ∧ sc.res.entry = some sb ∧
          (∀ j < k, ∀ sc_j, tr[j]? = some sc_j → sc_j.slot = s → sc_j.res.entry = none) ∧
          writingSealCall tr s = some (sc, sb) := by
      intro tr hB
      induction tr with
      | nil => simp [boxEntryOfTrace] at hB
      | cons x xs ih =>
        rw [boxEntryOfTrace, List.findSome?_cons] at hB
        by_cases hx : x.slot = s ∧ x.res.entry.isSome
        · obtain ⟨sb', hEnt'⟩ := Option.isSome_iff_exists.mp hx.2
          simp [hx.1, hEnt'] at hB; subst hB
          refine ⟨0, Nat.succ_pos _, x, rfl, hx.1, hEnt', fun j hj => by omega, ?_⟩
          simp [writingSealCall, hx.1, hEnt']
        · have hNone : (if x.slot = s then x.res.entry else none) = none := by
            by_cases hxs : x.slot = s
            · rw [if_pos hxs]; cases hxe : x.res.entry with
              | none => rfl
              | some _ => exact absurd ⟨hxs, by simp [hxe]⟩ hx
            · rw [if_neg hxs]
          have hbF : (x.slot == s && x.res.entry.isSome) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hxs : x.slot = s
            · right; cases hxe : x.res.entry <;> simp_all
            · left; simp [hxs]
          rw [hNone] at hB
          obtain ⟨k, hk, sc, hsc, hSl, hEnt, hMin, hW⟩ := ih hB
          refine ⟨k + 1, Nat.succ_lt_succ hk, sc, hsc, hSl, hEnt, fun j hj sc_j hscj hSlj => ?_, ?_⟩
          · cases j with
            | zero =>
              injection hscj with hEq; subst sc_j
              by_contra hNotNone
              obtain ⟨_, hIs⟩ := Option.ne_none_iff_exists'.mp hNotNone
              exact hx ⟨hSlj, by simp [hIs]⟩
            | succ j' => exact hMin j' (Nat.lt_of_succ_lt_succ hj) sc_j hscj hSlj
          · simp [writingSealCall, hbF]; exact hW
    exact hAux (r.sealTrace p) hBox
  obtain ⟨k, _, sc_w, hsc_w, hSl_w, hEnt_w, hMin_w, hW⟩ := hEx
  obtain ⟨hBefore, _⟩ := sealTrace_box_inv r p
  have hBefNone : seal_lookup sc_w.storeBefore (u64OfNat s) = ok none := by
    obtain ⟨o, ho⟩ := seal_lookup_total sc_w.storeBefore (u64OfNat s)
    cases o with
    | none => exact ho
    | some sb' =>
      obtain ⟨j, hj, sc_j, hj_eq, _, hSlSlot, hEntJ, _⟩ :=
        hBefore k sc_w hsc_w (u64OfNat s) sb' ho
      have hSlJ' : sc_j.slot = s := by
        have h1 : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
        have h2 : sb'.block.slot.val = (u64OfNat s).val := congrArg UScalar.val hSlSlot
        omega
      have := hMin_w j hj sc_j hj_eq hSlJ'
      rw [hEntJ] at this; cases this
  have hProps := sealTrace_run_props r p hsc_w
  have hBlkSl : sc_w.block.slot = u64OfNat s := by rw [hProps.2.2.2.2, hSl_w]
  have hSeal := r.hX1 p sc_w (List.mem_of_getElem? hsc_w)
  obtain ⟨_, _, hNew, _⟩ := seal_block_step_props hSeal
  rw [← hBlkSl] at hBefNone
  obtain ⟨_, _, hBlk, hSig, _⟩ := hNew sb hBefNone hEnt_w
  rw [hBlkSl] at hBefNone
  exact ⟨sc_w, List.mem_of_getElem? hsc_w, hW, hSl_w, hEnt_w, hBefNone, hBlk.symm, hSig⟩

private lemma boxSlotCompatible_lastStore
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (hKi : mode = .Lock → ∀ sb, r.boxEntry p s = some sb →
      sb.block.key_index.val = rosterGen (s / n.val))
    {cert : Hash} {suffix : SignedChain} (hPre : r.signedPre p s = .CC cert suffix) :
    BoxSlotCompatible I crypto n (u64OfNat s) mode rosterGen cert suffix
      (lastStoreForSlot (r.sealTrace p) s) := by
  intro sb hLook
  obtain ⟨_, _, hLastStore, hWrite⟩ := sealTrace_box_inv r p
  rw [hLastStore s hs1 hsH] at hLook
  injection hLook with hBox
  obtain ⟨sc_w, hMem, hSl, _, _, hBlk, hSig⟩ := hWrite s sb hs1 hsH hBox
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hMem
  have hProps := sealTrace_run_props r p (by rw [List.getElem?_eq_getElem hk, hget])
  obtain ⟨ρ, hRunIdx, hStage, hProp, _⟩ := hProps.2.2.2.1
  have hRhoMem : ρ ∈ r.runs p s := by rw [← hSl]; exact List.mem_of_getElem? hRunIdx
  have hSpec := r.hRunsSpec p s ρ hs1 hsH hOwn hRhoMem
  have hCall : propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
      (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok (some sb.block) := by
    rcases hStage with hs | hs <;> rw [hs] at hSpec
    · obtain ⟨⟨cert', suffix', b, hcc', hPb, hC⟩, _⟩ := hSpec
      rw [hPre] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
      rw [hProp] at hPb; injection hPb with hbEq; subst b
      rw [← hBlk]; exact hC
    · obtain ⟨cert', suffix', b, hcc', hPb, hC, _⟩ := hSpec
      rw [hPre] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
      rw [hProp] at hPb; injection hPb with hbEq; subst b
      rw [← hBlk]; exact hC
  refine ⟨u64OfNat (MoltPetit.Model.producerForSlot n.val s), ρ.ownKi, ρ.contentsHash,
    fun hm => ?_, hCall, hSig⟩
  have hKiEq := propose_block_deployed_slot_eq hCall
  rw [← hKiEq.2 hm]
  have hAt : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
  rw [hAt]
  exact hKi hm sb hBox

private lemma propose_block_deployed_some_ki
    {C : Type} {I : CryptoD C} {crypto : C} {n q me at_slot own_ki : U64}
    {ch cert : Hash} {suffix : SignedChain} {mode : SelectMode} {rosterGen : Nat → Nat}
    {G : Block} {sG : Hash} {c : MoltPetit.Model.Chain} {b : Block}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert suffix) c)
    (hProp : propose_block_deployed I n me at_slot mode own_ki ch crypto cert suffix = ok (some b)) :
    b.slot = at_slot ∧
    (mode ≠ .Lock →
      b.key_index.val = (toModelMode n.val rosterGen mode).chooseKi (fun _ => own_ki.val)
        at_slot.val c) ∧
    (mode = .Lock → b.key_index = own_ki) := by
  have hSlKi := propose_block_deployed_slot_eq hProp
  refine ⟨hSlKi.1, fun hNeLock => ?_, hSlKi.2⟩
  cases mode with
  | Lock => exact absurd rfl hNeLock
  | Plain =>
    obtain ⟨_, k, _, hk, _, hki⟩ := propose_block_deployed_some_unwrap hProp
    rw [hki]
    change choose_key_deployed n at_slot .Plain own_ki FloorsG.FNil suffix = ok (some k) at hk
    obtain ⟨k', hk', hkv⟩ := choose_key_deployed_eq hn hq hEra hG hSigG hSF
      (fun h => by cases h) (kiOwn := fun _ => own_ki.val) (fun _ => rfl)
      (fun h => by cases h)
    rw [hk'] at hk; injection hk with hkEq; cases hkEq; exact hkv
  | Sched era =>
    obtain ⟨_, k, _, hk, _, hki⟩ := propose_block_deployed_some_unwrap hProp
    rw [hki]
    change choose_key_deployed n at_slot (.Sched era) own_ki FloorsG.FNil suffix = ok (some k) at hk
    obtain ⟨k', hk', hkv⟩ := choose_key_deployed_eq hn hq hEra hG hSigG hSF
      (fun h => by cases h) (kiOwn := fun _ => own_ki.val) (fun _ => rfl)
      (fun h => by cases h)
    rw [hk'] at hk; injection hk with hkEq; cases hkEq; exact hkv
  | KeyMono =>
    obtain ⟨_, k, _, hk, _, hki⟩ := propose_block_deployed_some_unwrap hProp
    rw [hki]
    change (do let fl ← I.cert_floors_state crypto cert
               choose_key_deployed n at_slot .KeyMono own_ki fl suffix) = ok (some k) at hk
    obtain ⟨fl, hFl, hk'⟩ := bind_inv hk
    obtain ⟨k', hk0, hkv⟩ := choose_key_deployed_eq hn hq hEra hG hSigG hSF
      (fun _ => hFl) (kiOwn := fun _ => own_ki.val) (fun _ => rfl)
      (fun h => by cases h)
    rw [hk0] at hk'; injection hk' with hkEq; cases hkEq; exact hkv

private lemma entry_eq_produced_of_boxKi
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (hBoxKi : mode = .Lock → ∀ sb, r.boxEntry p s = some sb →
      sb.block.key_index.val = rosterGen (s / n.val))
    {sb : SignedBlock} (hBox : r.boxEntry p s = some sb) :
    r.toSafetyCore.produced p s = some (toModelBlock sb.block) ∧
    DSigned I crypto n r.G (toModelBlock sb.block) ∧
    (toModelMode n.val rosterGen mode).blockFilter (toModelBlock sb.block) ∧
    sb.block.slot = u64OfNat s ∧
    (∀ era, mode = .Sched era →
      (toModelBlock sb.block).slot / era.val ≤ (toModelBlock sb.block).keyIndex) := by
  have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
  have hSF0 := hSF
  obtain ⟨cert, suffix, _, _, hcc, _⟩ := hSF
  have hSFAux : StandsFor I crypto n q mode r.G r.sG (.CC cert suffix)
      (r.toSafetyCore.preChain p s) := by rw [hcc] at hSF0; exact hSF0
  have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
  have hInv := r.toSafetyCore.preChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 p s
  have hPreFilt := r.toSafetyCore.preChain_blockFilter hModeOk p s
  have hSlotMax : (u64OfNat s).val + 1 + n.val ≤ U64.max := by
    rw [u64OfNat_val_eq (by have := r.hHMax; omega)]; have := r.hHMax; omega
  have hBoxCompat := boxSlotCompatible_lastStore r hs1 hsH hOwn hBoxKi hcc
  obtain ⟨_, _, hLastStore, _⟩ := sealTrace_box_inv r p
  have hLook := hLastStore s hs1 hsH
  rw [hBox] at hLook
  obtain ⟨me₀, _, ch₀, _, hMeEq, _, hSlotEq, hChEq, _, hProdModel, hDS, hFilt, _⟩ :=
    (box_slot_entry_eq_produceBlock r.hn r.hnMax r.hq hSlotMax r.hEra
      (fun hm => (r.hRosterMono hm).2) r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux
      hInv.2.2.1 hInv.2.2.2.1 hPreFilt hBoxCompat).1 sb hLook
  obtain ⟨sc_w, hMem_w, hW, hSl_w, _, _, hBlk_w, _⟩ := writingSealCall_of_boxEntry r p hs1 hsH hBox
  obtain ⟨_, _, _, ρ_w, hRunIdx_w, hStage_w, hProp_w, _⟩ := (r.hRunSealMatch p).1 sc_w hMem_w
  have hRhoMem_w : ρ_w ∈ r.runs p s := by rw [← hSl_w]; exact List.mem_of_getElem? hRunIdx_w
  have hSpec_w := r.hRunsSpec p s ρ_w hs1 hsH hOwn hRhoMem_w
  have hCall_w : propose_block_deployed I n
      (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
      (u64OfNat s) mode ρ_w.ownKi ρ_w.contentsHash crypto cert suffix = ok (some sb.block) := by
    rcases hStage_w with hs | hs <;> rw [hs] at hSpec_w
    · obtain ⟨⟨cert', suffix', b, hcc', hPb, hC⟩, _⟩ := hSpec_w
      rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
      rw [hProp_w] at hPb; injection hPb with hbEq; subst b
      rw [← hBlk_w]; exact hC
    · obtain ⟨cert', suffix', b, hcc', hPb, hC, _⟩ := hSpec_w
      rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
      rw [hProp_w] at hPb; injection hPb with hbEq; subst b
      rw [← hBlk_w]; exact hC
  have hKiW := propose_block_deployed_some_ki (rosterGen := rosterGen) r.hn r.hq r.hEra
    r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAux hCall_w
  have hAtVal : (u64OfNat s).val = s := u64OfNat_val_eq (by have := r.hHMax; omega)
  have hMeVal : me₀.val = MoltPetit.Model.producerForSlot n.val s := by
    rw [hMeEq, hAtVal]
  rw [hSl_w] at hRunIdx_w
  have hKiOwnVal : r.coreKiOwn p s = ρ_w.ownKi.val := by
    simp [CertifiedNodeRun.coreKiOwn, hW, hRunIdx_w]
  have hChooseEq : (toModelMode n.val rosterGen mode).chooseKi (r.coreKiOwn p) s
      (r.toSafetyCore.preChain p s) = sb.block.key_index.val := by
    cases mode with
    | Plain =>
      simpa [toModelMode, MoltPetit.Model.ModeSpec.plain, hKiOwnVal, hAtVal] using
        (hKiW.2.1 (fun h => by cases h)).symm
    | KeyMono =>
      simpa [toModelMode, MoltPetit.Model.ModeSpec.mode1, hKiOwnVal, hAtVal] using
        (hKiW.2.1 (fun h => by cases h)).symm
    | Sched era =>
      simpa [toModelMode, MoltPetit.Model.ModeSpec.mode2, hAtVal] using
        (hKiW.2.1 (fun h => by cases h)).symm
    | Lock =>
      simpa [toModelMode, MoltPetit.Model.ModeSpec.mode3] using (hBoxKi rfl sb hBox).symm
  have hNotOff : ¬ r.offlineSlot s := by
    simp only [CertifiedNodeRun.offlineSlot, hs1, hsH, and_self,
      ite_true, hOwn, CertifiedNodeRun.isOffline, hBox]
    intro h; cases h.1
  have hProdEq : r.toSafetyCore.produced p s = some (toModelBlock sb.block) := by
    rw [MoltPetit.Model.TimedRunCoreH.produced]
    dsimp only [CertifiedNodeRun.toSafetyCore]
    rw [if_pos ⟨hs1, hNotOff, hOwn⟩]
    change MoltPetit.Model.produceBlock? n.val (MoltPetit.Model.producerForSlot n.val s) s
        (r.coreNewId p s) (r.coreCh p s)
        ((toModelMode n.val rosterGen mode).chooseKi (r.coreKiOwn p) s
          (r.toSafetyCore.preChain p s))
        (r.toSafetyCore.preChain p s) =
      some (toModelBlock sb.block)
    have hNewId : r.coreNewId p s = hashToNat sb.block.id := by
      simp [CertifiedNodeRun.coreNewId, hW]
    have hChCore : r.coreCh p s = hashToNat ch₀ := by
      simp [CertifiedNodeRun.coreCh, hW, hChEq]
    rw [hNewId, hChCore, hChooseEq, ← hMeVal]
    rwa [hAtVal] at hProdModel
  refine ⟨hProdEq, hDS, hFilt, hSlotEq, fun era hm => ?_⟩
  subst hm
  have hKiSched : sb.block.key_index.val = s / era.val := by
    simpa [toModelMode, MoltPetit.Model.ModeSpec.mode2, hAtVal] using hKiW.2.1 (fun h => by cases h)
  have hBlSl : (toModelBlock sb.block).slot = s := by
    change sb.block.slot.val = s; rw [hSlotEq, hAtVal]
  change (toModelBlock sb.block).slot / era.val ≤ sb.block.key_index.val
  rw [hBlSl, hKiSched]

/-- **Box entry equals core produced block**: for every honest-owner slot `1 ≤ s ≤ H`, the
    box entry's block equals `produced p s` as an `Option MoltPetit.Model.Block`. -/
theorem CertifiedNodeRun.entry_eq_produced
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p) :
    (r.boxEntry p s).map (fun sb => toModelBlock sb.block) = r.toSafetyCore.produced p s := by
  have hBoxKi : mode = .Lock → ∀ sb, r.boxEntry p s = some sb →
      sb.block.key_index.val = rosterGen (s / n.val) := by
    intro hm sb hBox
    obtain ⟨sc_w, hMem_w, _, hSl_w, _, _, hBlk_w, _⟩ := writingSealCall_of_boxEntry r p hs1 hsH hBox
    obtain ⟨_, _, _, ρ_w, hRunIdx_w, hStage_w, hProp_w, _⟩ := (r.hRunSealMatch p).1 sc_w hMem_w
    have hRhoMem_w : ρ_w ∈ r.runs p s := by rw [← hSl_w]; exact List.mem_of_getElem? hRunIdx_w
    have hSpec_w := r.hRunsSpec p s ρ_w hs1 hsH hOwn hRhoMem_w
    have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
    obtain ⟨cert, suffix, _, _, hcc, _⟩ := hSF
    have hCall_w : propose_block_deployed I n
        (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
        (u64OfNat s) mode ρ_w.ownKi ρ_w.contentsHash crypto cert suffix = ok (some sb.block) := by
      rcases hStage_w with hs | hs <;> rw [hs] at hSpec_w
      · obtain ⟨⟨cert', suffix', b, hcc', hPb, hC⟩, _⟩ := hSpec_w
        rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
        rw [hProp_w] at hPb; injection hPb with hbEq; subst b
        rw [← hBlk_w]; exact hC
      · obtain ⟨cert', suffix', b, hcc', hPb, hC, _⟩ := hSpec_w
        rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
        rw [hProp_w] at hPb; injection hPb with hbEq; subst b
        rw [← hBlk_w]; exact hC
    have hKiEq := (propose_block_deployed_slot_eq hCall_w).2 hm
    change sb.block.key_index.val = rosterGen (s / n.val)
    rw [hKiEq]
    exact hN4 hm p s ρ_w hs1 hsH hOwn hRhoMem_w
  cases hBox : r.boxEntry p s with
  | some sb =>
    simp only [Option.map_some]
    exact (entry_eq_produced_of_boxKi r hPrefix hs1 hsH hOwn hBoxKi hBox).1.symm
  | none =>
    simp only [Option.map_none]
    rcases (r.slot_classification p s).1 with hS | hR | hO
    · simp [CertifiedNodeRun.isSealed, hBox] at hS
    · obtain ⟨_, ρ, hRhoMem, hRej⟩ := hR
      have hSpec := r.hRunsSpec p s ρ hs1 hsH hOwn hRhoMem
      have hPropNone : ∃ cert suffix, r.signedPre p s = .CC cert suffix ∧
          propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
            (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok none := by
        cases hSt : ρ.stage with
        | beforePropose => exact absurd hSt hRej.1
        | afterPropose =>
          rw [hSt] at hSpec
          obtain ⟨⟨cert, suffix, hcc, hPb⟩, _⟩ := hSpec
          rw [hRej.2] at hPb
          exact ⟨cert, suffix, hcc, hPb⟩
        | afterSeal =>
          rw [hSt] at hSpec
          obtain ⟨⟨_, _, b, _, hSome, _⟩, _⟩ := hSpec
          rw [hRej.2] at hSome; cases hSome
        | afterAttach =>
          rw [hSt] at hSpec
          obtain ⟨_, _, b, _, hSome, _⟩ := hSpec
          rw [hRej.2] at hSome; cases hSome
      obtain ⟨cert, suffix, hcc, hPbNone⟩ := hPropNone
      have hNone := propose_none_implies_produceBlock_none r hPrefix hN4 hs1 hsH hOwn hcc hRhoMem
        hPbNone
      rw [MoltPetit.Model.TimedRunCoreH.produced]
      split_ifs
      · exact (hNone _ _ _).symm
      · rfl
    · have hOff : r.offlineSlot s := by
        simp [CertifiedNodeRun.offlineSlot, hs1, hsH, hOwn, hO]
      rw [MoltPetit.Model.TimedRunCoreH.produced]
      dsimp only [CertifiedNodeRun.toSafetyCore]
      rw [if_neg (fun h => h.2.1 hOff)]

/-- **`hHonAdm` (Derived)**: every block produced by an honest node at `1 ≤ s ≤ H` is
    admissible (`ModeAdm` and `slot ≤ H`). -/
theorem CertifiedNodeRun.core_hHonAdm
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (rented advBad : MoltPetit.Model.ByzantineSlots) (hHonestMapped) :
    ∀ (p : r.Owner) (s : Nat) (b : MoltPetit.Model.Block), 1 ≤ s → s ≤ H →
      (r.toCore rented advBad hHonestMapped).produced p s = some b →
      (r.toCore rented advBad hHonestMapped).Adm b := by
  intro p s b hs1 hsH hProd
  rw [← (r.toSafetyCore_chains_eq rented advBad hHonestMapped).2.2 p s] at hProd
  have hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := by
    by_contra hNe
    rw [MoltPetit.Model.TimedRunCoreH.produced, if_neg (fun h => hNe h.2.2)] at hProd
    cases hProd
  have hEq := r.entry_eq_produced hPrefix hN4 hs1 hsH hOwn
  rw [hProd] at hEq
  cases hBox : r.boxEntry p s with
  | none => rw [hBox] at hEq; cases hEq
  | some sb =>
    rw [hBox, Option.map_some] at hEq
    injection hEq with hBeq
    have hBoxKi : mode = .Lock → ∀ sb', r.boxEntry p s = some sb' →
        sb'.block.key_index.val = rosterGen (s / n.val) := by
      intro hm sb' hBox'
      obtain ⟨sc_w, hMem_w, _, hSl_w, _, _, hBlk_w, _⟩ :=
        writingSealCall_of_boxEntry r p hs1 hsH hBox'
      obtain ⟨_, _, _, ρ_w, hRunIdx_w, hStage_w, hProp_w, _⟩ := (r.hRunSealMatch p).1 sc_w hMem_w
      have hRhoMem_w : ρ_w ∈ r.runs p s := by rw [← hSl_w]; exact List.mem_of_getElem? hRunIdx_w
      have hSpec_w := r.hRunsSpec p s ρ_w hs1 hsH hOwn hRhoMem_w
      have hSF := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
      obtain ⟨cert, suffix, _, _, hcc, _⟩ := hSF
      have hCall_w : propose_block_deployed I n
          (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
          (u64OfNat s) mode ρ_w.ownKi ρ_w.contentsHash crypto cert suffix = ok (some sb'.block) := by
        rcases hStage_w with hs | hs <;> rw [hs] at hSpec_w
        · obtain ⟨⟨cert', suffix', b', hcc', hPb, hC⟩, _⟩ := hSpec_w
          rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
          rw [hProp_w] at hPb; injection hPb with hbEq; subst b'
          rw [← hBlk_w]; exact hC
        · obtain ⟨cert', suffix', b', hcc', hPb, hC, _⟩ := hSpec_w
          rw [hcc] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
          rw [hProp_w] at hPb; injection hPb with hbEq; subst b'
          rw [← hBlk_w]; exact hC
      have hKiEq := (propose_block_deployed_slot_eq hCall_w).2 hm
      change sb'.block.key_index.val = rosterGen (s / n.val)
      rw [hKiEq]
      exact hN4 hm p s ρ_w hs1 hsH hOwn hRhoMem_w
    obtain ⟨_, hDS, _, hSl, hSched⟩ := entry_eq_produced_of_boxKi r hPrefix hs1 hsH hOwn hBoxKi hBox
    rw [← hBeq]
    refine ⟨⟨hDS, ?_⟩, ?_⟩
    · cases mode with
      | Plain | KeyMono | Lock => trivial
      | Sched era => exact hSched era rfl
    · change sb.block.slot.val ≤ H
      rw [hSl, u64OfNat_val_eq (by have := r.hHMax; omega)]
      exact hsH

/-- **`hUnforge` (Derived)**: any admissible non-genesis block `B` (`slot ≤ H`) logged at
    `r_sig ≤ H + 1` satisfying the mode's block filter while `B.slot` is unexposed at `r_sig`
    was honestly produced (`HonestPart`). Does NOT require `N4`, `N2HashOk`, or `N5`. -/
theorem CertifiedNodeRun.core_hUnforge
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty) :
    ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      B ∈ r.log r_sig → r.toSafetyCore.Adm B →
      (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ r.toSafetyCore.G → ¬ r.exposed B.slot r_sig →
      r.toSafetyCore.HonestPart r_sig B := by
  intro r_sig B hr hB hLog hAdm hFilt hNeG hUnexp
  have hNeG' : B ≠ toModelBlock r.G := by
    change B ≠ MoltPetit.Model.genesisBlock (hashToNat r.G.id) at hNeG
    rwa [r.hN1Genesis.2.1]
  obtain ⟨hs1, p, sb, τ, hOwn, hBox, hBlkEq, sc, hScMem, hScSl, hScEnt, hScBef, hScTick, hDiv⟩ :=
    r.hN3 hr hB hNeG' hLog hAdm.1 hFilt hUnexp
  have hSeal := r.hX1 p sc hScMem
  obtain ⟨_, _, hNew, _⟩ := seal_block_step_props hSeal
  have hScBlkSl : sc.block.slot = u64OfNat B.slot := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hScMem
    have hProps := sealTrace_run_props r p (by rw [List.getElem?_eq_getElem hk, hget])
    rw [hProps.2.2.2.2, hScSl]
  rw [← hScBlkSl] at hScBef
  obtain ⟨hWinOpen, _⟩ := hNew sb hScBef hScEnt
  have hX4 := r.hX4 p sc hScMem hWinOpen
  rw [hScSl, hScTick] at hX4
  have hBoxKi : mode = .Lock → ∀ sb', r.boxEntry p B.slot = some sb' →
      sb'.block.key_index.val = rosterGen (B.slot / n.val) := by
    intro hm sb' hBox'
    change boxEntryOfTrace (r.sealTrace p) B.slot = some sb' at hBox'
    rw [hBox] at hBox'; injection hBox' with hEq; subst sb'
    have hFiltL := hFilt
    rw [hm] at hFiltL
    simp only [toModelMode, MoltPetit.Model.ModeSpec.mode3] at hFiltL
    have : sb.block.key_index.val = B.keyIndex := by rw [← hBlkEq]; rfl
    rw [this]; exact hFiltL
  obtain ⟨hProdEq, _⟩ := entry_eq_produced_of_boxKi r hPrefix hs1 hB hOwn hBoxKi hBox
  rw [hBlkEq] at hProdEq
  exact ⟨p, B.slot, τ, hs1, hB, hProdEq, hX4.1, hX4.2.1, hDiv⟩

private lemma standsFor_snil_of_wellFormedWith
    {n q : U64} {mode : SelectMode} {G : Block} {sG : Hash}
    {cert : Hash} {sc : SignedChain} {bs : List (Block × Hash)}
    (hWF : WellFormedWith I crypto n q mode G sG bs (.CC cert sc)) :
    StandsFor I crypto n q mode G sG (.CC cert .SNil) ((G :: bs.map Prod.fst).map toModelBlock) := by
  obtain ⟨cert', sc', stO, ts, outOpt, gOpt, hcc, hver, hst, hts, hMode, _⟩ := hWF
  injection hcc with hc1 hc2; subst cert' sc'
  have hSigNil : sigs_ok I.CryptoInst n crypto .SNil = ok true := by rw [sigs_ok]
  have hIdsNil : ids_ok I crypto (some ts) .SNil = ok true := by rw [ids_ok]
  have hStrNil : strip_sigs .SNil = ok .Nil := by rw [strip_sigs]
  have hFull : fullChain G bs .Nil = (G :: bs.map Prod.fst).map toModelBlock := by
    simp [fullChain, toModelChain]
  refine ⟨cert, .SNil, bs, .Nil, rfl, hStrNil, ?_, hFull.symm⟩
  refine ⟨cert, .SNil, stO, ts, outOpt, gOpt, rfl, hver, hst, hts, hMode,
    .Nil, hStrNil, hSigNil, hIdsNil, Or.inl rfl, ?_⟩
  cases mode with
  | Plain => trivial
  | KeyMono => obtain ⟨out, rfl, _⟩ := hMode; exact ⟨out, rfl, rfl⟩
  | Sched era => exact ⟨Or.inl rfl, rfl⟩
  | Lock => obtain ⟨gO, _, hgOpt, _⟩ := hMode; exact ⟨gO, hgOpt, rfl⟩

/-- **`hNet` (Derived)**: if slot `s` (`1 ≤ s ≤ H`) is not late (`¬ outOfTSlot s`) and
    `produced p s = some b`, then `preChain p s ++ [b]` is in `recvPost v s'` for every
    connected node `v` with `pre p s + d_net ≤ post v s'`. -/
theorem CertifiedNodeRun.core_hNet
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (rented advBad : MoltPetit.Model.ByzantineSlots) (hHonestMapped) :
    ∀ (p : r.Owner) (s : Nat) (b : MoltPetit.Model.Block), 1 ≤ s → s ≤ H →
      ¬ (r.toCore rented advBad hHonestMapped).outOfT s →
      (r.toCore rented advBad hHonestMapped).produced p s = some b →
      ∀ (v : r.Owner) (s' : Nat), s' ≤ H → r.inNet v s' →
        r.pre p s + r.d_net ≤ r.post v s' →
        (r.toCore rented advBad hHonestMapped).preChain p s ++ [b] ∈
          (r.toCore rented advBad hHonestMapped).recvPost v s' := by
  classical
  intro p s b hs1 hsH hNotLateCore hProdCore v s' hs'H hInNet hTime
  rw [← (r.toSafetyCore_chains_eq rented advBad hHonestMapped).2.1]
  rw [← (r.toSafetyCore_chains_eq rented advBad hHonestMapped).2.2] at hProdCore
  have hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := by
    by_contra hNe
    rw [MoltPetit.Model.TimedRunCoreH.produced, if_neg (fun h => hNe h.2.2)] at hProdCore
    cases hProdCore
  have hEq := r.entry_eq_produced hPrefix hN4 hs1 hsH hOwn
  rw [hProdCore] at hEq
  cases hBox : r.boxEntry p s with
  | none => rw [hBox] at hEq; cases hEq
  | some sb =>
    rw [hBox, Option.map_some] at hEq
    injection hEq with hBeq
    have hSealed : r.isSealed p s := by simp [CertifiedNodeRun.isSealed, hBox]
    have hNotLate : ¬ r.isLate p s := by
      intro hL
      apply hNotLateCore
      simp [CertifiedNodeRun.toCore, CertifiedNodeRun.outOfTSlot, hs1, hsH, hOwn, hL]
    have hDeliv := r.n5_delivery hSealed hNotLate
    obtain ⟨ρ_del, cc_ret, c_ret, hRhoMem, hRet, hSFCret, hAvBefore, hRecvAll⟩ := hDeliv
    obtain ⟨sb', hSealedEnt, hBox'⟩ := r.hX3 p s ρ_del cc_ret hs1 hsH hOwn hRhoMem hRet
    change r.boxEntry p s = some sb' at hBox'
    rw [hBox] at hBox'; injection hBox' with hSbEq; subst sb'
    have hSpec_del := r.hRunsSpec p s ρ_del hs1 hsH hOwn hRhoMem
    have hStageAttach : ρ_del.stage = .afterAttach := by
      cases hSt : ρ_del.stage with
      | beforePropose => rw [hSt] at hSpec_del; rw [hSpec_del.2.2] at hRet; cases hRet
      | afterPropose => rw [hSt] at hSpec_del; rw [hSpec_del.2.2] at hRet; cases hRet
      | afterSeal => rw [hSt] at hSpec_del; rw [hSpec_del.2] at hRet; cases hRet
      | afterAttach => rfl
    rw [hStageAttach] at hSpec_del
    obtain ⟨cert_p, suffix_p, _, hcc_p, _, _, hAttach⟩ := hSpec_del
    rw [hSealedEnt] at hAttach
    dsimp only at hAttach
    have hSFP := (r.S3_chains_eq hPrefix).2.2 p s hs1 hsH hOwn
    rw [hcc_p] at hSFP
    have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
    have hInv := r.toSafetyCore.preChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 p s
    have hPreFilt := r.toSafetyCore.preChain_blockFilter hModeOk p s
    have hSlotMax : (u64OfNat s).val + 1 + n.val ≤ U64.max := by
      rw [u64OfNat_val_eq (by have := r.hHMax; omega)]; have := r.hHMax; omega
    have hBoxKi : mode = .Lock → ∀ sb'', r.boxEntry p s = some sb'' →
        sb''.block.key_index.val = rosterGen (s / n.val) := by
      intro hm sb'' hBox''
      obtain ⟨sc_w, hMem_w, _, hSl_w, _, _, hBlk_w, _⟩ :=
        writingSealCall_of_boxEntry r p hs1 hsH hBox''
      obtain ⟨_, _, _, ρ_w, hRunIdx_w, hStage_w, hProp_w, _⟩ := (r.hRunSealMatch p).1 sc_w hMem_w
      have hRhoMem_w : ρ_w ∈ r.runs p s := by rw [← hSl_w]; exact List.mem_of_getElem? hRunIdx_w
      have hSpec_w := r.hRunsSpec p s ρ_w hs1 hsH hOwn hRhoMem_w
      have hCall_w : propose_block_deployed I n
          (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
          (u64OfNat s) mode ρ_w.ownKi ρ_w.contentsHash crypto cert_p suffix_p =
          ok (some sb''.block) := by
        rcases hStage_w with hs | hs <;> rw [hs] at hSpec_w
        · obtain ⟨⟨cert', suffix', b', hcc', hPb, hC⟩, _⟩ := hSpec_w
          rw [hcc_p] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
          rw [hProp_w] at hPb; injection hPb with hbEq; subst b'
          rw [← hBlk_w]; exact hC
        · obtain ⟨cert', suffix', b', hcc', hPb, hC, _⟩ := hSpec_w
          rw [hcc_p] at hcc'; injection hcc' with hc1 hc2; subst cert' suffix'
          rw [hProp_w] at hPb; injection hPb with hbEq; subst b'
          rw [← hBlk_w]; exact hC
      have hKiEq := (propose_block_deployed_slot_eq hCall_w).2 hm
      change sb''.block.key_index.val = rosterGen (s / n.val)
      rw [hKiEq]; exact hN4 hm p s ρ_w hs1 hsH hOwn hRhoMem_w
    have hBoxCompat := boxSlotCompatible_lastStore r hs1 hsH hOwn hBoxKi hcc_p
    obtain ⟨_, _, hLastStore, _⟩ := sealTrace_box_inv r p
    have hLook := hLastStore s hs1 hsH
    rw [hBox] at hLook
    obtain ⟨_, _, _, new_suffix, _, _, hSlotEq, _, _, _, _, _, hApp, _, hAttachOk, hSFNew⟩ :=
      (box_slot_entry_eq_produceBlock r.hn r.hnMax r.hq hSlotMax r.hEra
        (fun hm => (r.hRosterMono hm).2) r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFP
        hInv.2.2.1 hInv.2.2.2.1 hPreFilt hBoxCompat).1 sb hLook
    rw [hAttachOk] at hAttach; injection hAttach with hOptEq; rw [hRet] at hOptEq
    injection hOptEq with hCcEq; subst cc_ret
    have hCRetEq : c_ret = r.toSafetyCore.preChain p s ++ [b] := by
      rw [hBeq] at hSFNew
      have hSFCret0 := hSFCret
      obtain ⟨cert₁, sfx₁, bs₁, tl₁, hcc₁, hStr₁, hWF₁, hEq₁⟩ := hSFCret
      obtain ⟨cert₂, sfx₂, bs₂, tl₂, hcc₂, hStr₂, hWF₂, hEq₂⟩ := hSFNew
      injection hcc₁ with hc1 hs1'; subst cert₁ sfx₁
      injection hcc₂ with hc2 hs2'; subst cert₂ sfx₂
      rw [hStr₁] at hStr₂; injection hStr₂ with hTlEq; subst tl₂
      obtain ⟨_, _, _, tl_pre, hcc_pre, hStr_pre, _, _⟩ := hSFP
      injection hcc_pre with _ hsp; subst hsp
      have hStrExt := strip_sigs_append_signed_eq suffix_p sb.block sb.sig tl_pre new_suffix
        hStr_pre hApp
      rw [hStr₁] at hStrExt; injection hStrExt with hTl1Eq
      have hPref1SF := standsFor_snil_of_wellFormedWith hWF₁
      have hPref2SF := standsFor_snil_of_wellFormedWith hWF₂
      have hCretProps := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hSFCret0
      have hPref1Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref1SF
      have hPref2Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref2SF
      have hCretLen : c_ret = (r.G :: bs₁.map Prod.fst).map toModelBlock ++
          toModelChain tl_pre ++ [b] := by
        rw [hEq₁, fullChain, hTl1Eq, toModelChain_chain_append_aux, ← hBeq, List.append_assoc]
      have hPreLen : r.toSafetyCore.preChain p s ++ [b] =
          (r.G :: bs₂.map Prod.fst).map toModelBlock ++ toModelChain tl_pre ++ [b] := by
        rw [hEq₂, fullChain, hTl1Eq, toModelChain_chain_append_aux, ← hBeq, List.append_assoc]
      have hStrict := (MoltPetit.Model.validChain_sound hCretProps.2.2.1).2.1
      have hBAtLast : MoltPetit.Model.blockAt? c_ret (c_ret.length - 1) = some b := by
        rw [hCretLen]
        unfold MoltPetit.Model.blockAt?
        simp [List.getElem?_append_right]
      have hPref1Av : ∀ B ∈ (r.G :: bs₁.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
        intro B hB
        have hBMem : B ∈ c_ret := by
          rw [hCretLen, List.mem_append, List.mem_append]
          exact Or.inl (Or.inl hB)
        have hBSlotLt : B.slot < s := by
          obtain ⟨i0, hi0, hg0⟩ := List.mem_iff_getElem.mp hB
          have hAt0 : MoltPetit.Model.blockAt? c_ret i0 = some B := by
            have hLenL : i0 < ((r.G :: bs₁.map Prod.fst).map toModelBlock ++ toModelChain tl_pre).length := by
              rw [List.length_append]; omega
            rw [hCretLen]; unfold MoltPetit.Model.blockAt?
            rw [List.getElem?_append_left hLenL, List.getElem?_append_left hi0,
              List.getElem?_eq_getElem hi0]
            exact congrArg some hg0
          have hLtLast : i0 < c_ret.length - 1 := by
            rw [hCretLen]; simp only [List.length_append, List.length_singleton]; omega
          have hLtB := MoltPetit.Model.strictSlots_lt hStrict hAt0 hBAtLast hLtLast
          have hBSl : b.slot = s := by
            rw [← hBeq]; change sb.block.slot.val = s
            rw [hSlotEq, u64OfNat_val_eq (by have := r.hHMax; omega)]
          omega
        exact hAvBefore B hBMem hBSlotLt
      have hPref2Av : ∀ B ∈ (r.G :: bs₂.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
        intro B hB
        have hBMem : B ∈ r.toSafetyCore.preChain p s := by
          have : r.toSafetyCore.preChain p s =
              (r.G :: bs₂.map Prod.fst).map toModelBlock ++ toModelChain tl_pre :=
            List.dropLast_concat.symm.trans ((congrArg List.dropLast hPreLen).trans List.dropLast_concat)
          rw [this, List.mem_append]; exact Or.inl hB
        exact (safetyCore_chains_avail r).2 p s hsH B hBMem
      have hTip1Le : MoltPetit.Model.tipSlotD ((r.G :: bs₁.map Prod.fst).map toModelBlock) ≤ H := by
        have hTipEq₁ := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
          hPref1SF
        obtain ⟨_, _, _, _, _, _, _, tip₁, _, _, _, _, _, _, _, _, hL₁, _⟩ := hTipEq₁
        have hMem₁ := List.mem_of_getLast? hL₁
        obtain ⟨i0, hi0, hg0⟩ := List.mem_iff_getElem.mp hMem₁
        have hAt0 : MoltPetit.Model.blockAt? c_ret i0 = some tip₁ := by
          have hLenL : i0 < ((r.G :: bs₁.map Prod.fst).map toModelBlock ++ toModelChain tl_pre).length := by
            rw [List.length_append]; omega
          rw [hCretLen]; unfold MoltPetit.Model.blockAt?
          rw [List.getElem?_append_left hLenL, List.getElem?_append_left hi0,
            List.getElem?_eq_getElem hi0]
          exact congrArg some hg0
        have hLtLast : i0 < c_ret.length - 1 := by
          rw [hCretLen]; simp only [List.length_append, List.length_singleton]; omega
        have hLtB := MoltPetit.Model.strictSlots_lt hStrict hAt0 hBAtLast hLtLast
        have hBSl : b.slot = s := by
          rw [← hBeq]; change sb.block.slot.val = s
          rw [hSlotEq, u64OfNat_val_eq (by have := r.hHMax; omega)]
        rw [MoltPetit.Model.tipSlotD, hL₁]; dsimp; omega
      have hTip2Le : MoltPetit.Model.tipSlotD ((r.G :: bs₂.map Prod.fst).map toModelBlock) ≤ H := by
        have hTipEq₂ := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
          hPref2SF
        obtain ⟨_, _, _, _, _, _, _, tip₂, _, _, _, _, _, _, _, _, hL₂, _⟩ := hTipEq₂
        have hMem₂ := List.mem_of_getLast? hL₂
        have hMemP : tip₂ ∈ r.toSafetyCore.preChain p s := by
          have : r.toSafetyCore.preChain p s =
              (r.G :: bs₂.map Prod.fst).map toModelBlock ++ toModelChain tl_pre :=
            List.dropLast_concat.symm.trans ((congrArg List.dropLast hPreLen).trans List.dropLast_concat)
          rw [this, List.mem_append]; exact Or.inl hMem₂
        have hSlLe := validChain_slot_le_tipSlotD hInv.2.2.1 hMemP
        have hTipLt := r.toSafetyCore.preChain_tipSlot_lt p hs1
        rw [MoltPetit.Model.tipSlotD, hL₂]; dsimp; omega
      have hInjPref : MoltPetit.Model.ChainsIdInjective
          ((r.G :: bs₁.map Prod.fst).map toModelBlock)
          ((r.G :: bs₂.map Prod.fst).map toModelBlock) := by
        intro B₁ B₂ hB₁ hB₂ hId
        have hAv₁ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₁ (H + 1) :=
          Or.elim hB₁ (fun h => hPref1Av B₁ h) (fun h => hPref2Av B₁ h)
        have hAv₂ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₂ (H + 1) :=
          Or.elim hB₂ (fun h => hPref1Av B₂ h) (fun h => hPref2Av B₂ h)
        have hSl₁ : B₁.slot ≤ H :=
          Or.elim hB₁
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Le)
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Le)
        have hSl₂ : B₂.slot ≤ H :=
          Or.elim hB₂
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Le)
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Le)
        have hDS₁ : DSigned I crypto n r.G B₁ :=
          Or.elim hB₁
            (fun h => hPref1Props.2.2.2.2.2.2 B₁ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₁ h)
        have hDS₂ : DSigned I crypto n r.G B₂ :=
          Or.elim hB₂
            (fun h => hPref1Props.2.2.2.2.2.2 B₂ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₂ h)
        exact r.hIdInj hAv₁ hAv₂ (Or.inr ⟨hDS₁, hSl₁⟩) (Or.inr ⟨hDS₂, hSl₂⟩) hId
      have hPrefEq := standsFor_unique r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
        hInjPref hPref1SF hPref2SF
      rw [hCretLen, hPreLen, hPrefEq]
    obtain ⟨cand, cert_r, wsfx_r, sc_r, bs_r, tl_r, hMemCand, hCandEq, _, hInRecv,
        hBuildR, hStripR, hWFR, hPrefAvR, hFullR⟩ := hRecvAll v s' hs'H hInNet hTime
    rw [hCRetEq] at hFullR
    have hSFR : StandsFor I crypto n q mode r.G r.sG (.CC cert_r sc_r)
        (r.toSafetyCore.preChain p s ++ [b]) :=
      ⟨cert_r, sc_r, bs_r, tl_r, rfl, hStripR, hWFR, hFullR.symm⟩
    have hTipEqR := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFR
    obtain ⟨stO_r, _, _, tipS_r, tipH_r, _, _, tip_r, hstO_r, _, _, htipS_r, htipH_r, _, _, _,
        hLast_r, htipSDR, htipSlotR, _, htipHtR, _⟩ := hTipEqR
    have hTipLeS : tipS_r.val ≤ H := by
      have hPreLen : (r.toSafetyCore.preChain p s ++ [b]).getLast? = some b := by simp
      rw [hPreLen] at hLast_r; injection hLast_r with hbEq; rw [← hbEq] at htipSlotR
      have hBSl : b.slot = s := by
        rw [← hBeq]; change sb.block.slot.val = s
        rw [hSlotEq, u64OfNat_val_eq (by have := r.hHMax; omega)]
      omega
    have hStSlotLeH : stO_r.tip_slot.val ≤ H := by
      have hPropsR := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hSFR
      have := standsFor_state_bounds r.hn r.hq rosterGen r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
        hSFR hPropsR.2.2.1 hstO_r htipS_r htipH_r hLast_r htipSlotR htipHtR hTipLeS r.hHMax
      omega
    by_cases hs'Pos : 1 ≤ s'
    · dsimp only [CertifiedNodeRun.toCore, CertifiedNodeRun.coreRecvPost]
      rw [if_pos ⟨hs'Pos, hs'H⟩, wireListToModelRecv, List.mem_filterMap]
      have hVerR : I.CryptoInst.cert_verify crypto cert_r = ok true := by
        have hWFR0 := hWFR
        obtain ⟨cert', _, _, _, _, _, hcc', hVer, _⟩ := hWFR0
        injection hcc' with hce _; subst cert'; exact hVer
      obtain ⟨bs_av, hAtt_av, hPref_av⟩ := r.hN0RecvPost v s' cert_r wsfx_r hs'Pos hs'H
        (hCandEq ▸ hMemCand) hVerR
      replace hPref_av := hPref_av (hCandEq ▸ hInRecv)
      have hWF_av := wellFormedWith_of_wellFormed_attests r.hn r.hq r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 ⟨bs_r, hWFR⟩ hAtt_av
      have hSuf_av := r.hRecvPostSuffixAvail v s' cand hs'Pos hs'H hMemCand hInRecv
        cert_r wsfx_r sc_r tl_r hCandEq hBuildR hStripR
      have hAvAll : ∀ B ∈ fullChain r.G bs_av tl_r,
          MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (r.post v s' / r.K) := by
        intro B hB
        rw [fullChain, List.mem_append] at hB
        rcases hB with hB | hB
        · exact hPref_av B hB
        · exact hSuf_av B hB
      have hEx : ∃ c', InRecvList I crypto n q mode rosterGen r.G r.sG cand ∧
          ∃ cert' wsfx' sc' bs' tl' stO', cand = .WCC cert' wsfx' ∧
            I.cert_state crypto cert' = ok stO' ∧
            stO'.tip_slot.val ≤ H ∧
            build_deployed_suffix I crypto cert' wsfx' = ok sc' ∧
            strip_sigs sc' = ok tl' ∧
            WellFormedWith I crypto n q mode r.G r.sG bs' (.CC cert' sc') ∧
            c' = fullChain r.G bs' tl' ∧
            (∀ B ∈ (r.G :: bs'.map Prod.fst).map toModelBlock,
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (r.post v s' / r.K)) ∧
            (true = true → ∀ B ∈ c',
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (r.post v s' / r.K)) :=
        ⟨fullChain r.G bs_av tl_r, hInRecv, cert_r, wsfx_r, sc_r, bs_av, tl_r, stO_r, hCandEq,
          hstO_r, hStSlotLeH, hBuildR, hStripR, hWF_av, rfl, hPref_av, fun _ => hAvAll⟩
      refine ⟨cand, hMemCand, ?_⟩
      rw [dif_pos hEx]
      congr 1
      obtain ⟨_, cert', wsfx', sc', bs', tl', _, hEqW, _, _, hB', hS', hWF', hC', _, hCAv'⟩ :=
        Classical.choose_spec hEx
      rw [hCandEq] at hEqW; injection hEqW with hc1 hc2; subst cert' wsfx'
      rw [hBuildR] at hB'; injection hB' with hsc'; subst sc'
      rw [hStripR] at hS'; injection hS' with htl'; subst tl'
      have hSFAv : StandsFor I crypto n q mode r.G r.sG (.CC cert_r sc_r)
          (fullChain r.G bs_av tl_r) :=
        ⟨cert_r, sc_r, bs_av, tl_r, rfl, hStripR, hWF_av, rfl⟩
      have hSF' : StandsFor I crypto n q mode r.G r.sG (.CC cert_r sc_r)
          (Classical.choose hEx) :=
        ⟨cert_r, sc_r, bs', tl_r, rfl, hStripR, hWF', hC'⟩
      have hrSlotLe : r.post v s' / r.K ≤ H + 1 :=
        Nat.le_trans (post_div_K_le r hs'Pos hs'H) (Nat.succ_le_succ hs'H)
      have hEq12 : Classical.choose hEx = fullChain r.G bs_av tl_r := by
        have hProps1 := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
          r.hN1Genesis.2.2.1 hSF'
        have hProps2 := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
          r.hN1Genesis.2.2.1 hSFAv
        have hT1 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSF'
        have hT2 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hSFAv
        obtain ⟨stO₁, _, _, ts1, _, _, _, _, h1, _, _, hs1', _, _, _, _, _, hSD1, _⟩ := hT1
        obtain ⟨stO₂, _, _, ts2, _, _, _, _, h2, _, _, hs2', _, _, _, _, _, hSD2, _⟩ := hT2
        rw [hstO_r] at h1; injection h1 with hStEq1; subst stO₁
        rw [hstO_r] at h2; injection h2 with hStEq2; subst stO₂
        rw [htipS_r] at hs1'; injection hs1' with hTsEq1; subst ts1
        rw [htipS_r] at hs2'; injection hs2' with hTsEq2; subst ts2
        have hInj : MoltPetit.Model.ChainsIdInjective (Classical.choose hEx)
            (fullChain r.G bs_av tl_r) := by
          intro B₁ B₂ hB₁ hB₂ hId
          have hAv₁ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₁ (H + 1) := by
            rcases hB₁ with h | h
            · exact MoltPetit.Model.availableAt_mono hrSlotLe (hCAv' rfl B₁ h)
            · exact MoltPetit.Model.availableAt_mono hrSlotLe (hAvAll B₁ h)
          have hAv₂ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₂ (H + 1) := by
            rcases hB₂ with h | h
            · exact MoltPetit.Model.availableAt_mono hrSlotLe (hCAv' rfl B₂ h)
            · exact MoltPetit.Model.availableAt_mono hrSlotLe (hAvAll B₂ h)
          have hSl₁ : B₁.slot ≤ H := by
            rcases hB₁ with h | h
            · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps1.2.2.1 h) (by rw [← hSD1]; exact hTipLeS)
            · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps2.2.2.1 h) (by rw [← hSD2]; exact hTipLeS)
          have hSl₂ : B₂.slot ≤ H := by
            rcases hB₂ with h | h
            · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps1.2.2.1 h) (by rw [← hSD1]; exact hTipLeS)
            · exact Nat.le_trans (validChain_slot_le_tipSlotD hProps2.2.2.1 h) (by rw [← hSD2]; exact hTipLeS)
          have hDS₁ : DSigned I crypto n r.G B₁ :=
            Or.elim hB₁
              (fun h => hProps1.2.2.2.2.2.2 B₁ h)
              (fun h => hProps2.2.2.2.2.2.2 B₁ h)
          have hDS₂ : DSigned I crypto n r.G B₂ :=
            Or.elim hB₂
              (fun h => hProps1.2.2.2.2.2.2 B₂ h)
              (fun h => hProps2.2.2.2.2.2.2 B₂ h)
          exact r.hIdInj hAv₁ hAv₂ (Or.inr ⟨hDS₁, hSl₁⟩) (Or.inr ⟨hDS₂, hSl₂⟩) hId
        exact standsFor_unique r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1 hInj hSF' hSFAv
      have hPref1SF := standsFor_snil_of_wellFormedWith hWF_av
      have hPref2SF := standsFor_snil_of_wellFormedWith hWFR
      have hPref1Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref1SF
      have hPref2Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref2SF
      have hInjPref : MoltPetit.Model.ChainsIdInjective
          ((r.G :: bs_av.map Prod.fst).map toModelBlock)
          ((r.G :: bs_r.map Prod.fst).map toModelBlock) := by
        intro B₁ B₂ hB₁ hB₂ hId
        have hTip1Bd : MoltPetit.Model.tipSlotD ((r.G :: bs_av.map Prod.fst).map toModelBlock) ≤ H := by
          have hT1 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
            hPref1SF
          obtain ⟨stO₁, _, _, tipS₁, _, _, _, _, h1, _, _, h1', _, _, _, _, _, hSD₁, _⟩ := hT1
          rw [hstO_r] at h1; injection h1 with hstEq; subst stO₁
          have : tipS₁ = stO_r.tip_slot := by
            rw [signed_tip_slot_from] at h1'; injection h1' with h; exact h.symm
          rw [← hSD₁, this]; exact hStSlotLeH
        have hTip2Bd : MoltPetit.Model.tipSlotD ((r.G :: bs_r.map Prod.fst).map toModelBlock) ≤ H := by
          have hT2 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
            hPref2SF
          obtain ⟨stO₂, _, _, tipS₂, _, _, _, _, h2, _, _, h2', _, _, _, _, _, hSD₂, _⟩ := hT2
          rw [hstO_r] at h2; injection h2 with hstEq; subst stO₂
          have : tipS₂ = stO_r.tip_slot := by
            rw [signed_tip_slot_from] at h2'; injection h2' with h; exact h.symm
          rw [← hSD₂, this]; exact hStSlotLeH
        have hAv₁ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₁ (H + 1) := by
          rcases hB₁ with h | h
          · exact MoltPetit.Model.availableAt_mono hrSlotLe (hPref_av B₁ h)
          · exact hPrefAvR B₁ h
        have hAv₂ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₂ (H + 1) := by
          rcases hB₂ with h | h
          · exact MoltPetit.Model.availableAt_mono hrSlotLe (hPref_av B₂ h)
          · exact hPrefAvR B₂ h
        have hSl₁ : B₁.slot ≤ H := by
          rcases hB₁ with h | h
          · exact Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Bd
          · exact Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Bd
        have hSl₂ : B₂.slot ≤ H := by
          rcases hB₂ with h | h
          · exact Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Bd
          · exact Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Bd
        have hDS₁ : DSigned I crypto n r.G B₁ :=
          Or.elim hB₁
            (fun h => hPref1Props.2.2.2.2.2.2 B₁ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₁ h)
        have hDS₂ : DSigned I crypto n r.G B₂ :=
          Or.elim hB₂
            (fun h => hPref1Props.2.2.2.2.2.2 B₂ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₂ h)
        exact r.hIdInj hAv₁ hAv₂ (Or.inr ⟨hDS₁, hSl₁⟩) (Or.inr ⟨hDS₂, hSl₂⟩) hId
      have hPrefEq := standsFor_unique r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
        hInjPref hPref1SF hPref2SF
      rw [hEq12, ← hFullR, fullChain, fullChain, hPrefEq]
    · have hs'0 : s' = 0 := by omega
      subst hs'0
      dsimp only [CertifiedNodeRun.toCore, CertifiedNodeRun.coreRecvPost]
      rw [if_neg (by omega), if_pos rfl, wireListToModelRecv, List.mem_filterMap]
      have hEx : ∃ c', InRecvList I crypto n q mode rosterGen r.G r.sG cand ∧
          ∃ cert' wsfx' sc' bs' tl' stO', cand = .WCC cert' wsfx' ∧
            I.cert_state crypto cert' = ok stO' ∧
            stO'.tip_slot.val ≤ H ∧
            build_deployed_suffix I crypto cert' wsfx' = ok sc' ∧
            strip_sigs sc' = ok tl' ∧
            WellFormedWith I crypto n q mode r.G r.sG bs' (.CC cert' sc') ∧
            c' = fullChain r.G bs' tl' ∧
            (∀ B ∈ (r.G :: bs'.map Prod.fst).map toModelBlock,
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) ∧
            (false = true → ∀ B ∈ c',
              MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) :=
        ⟨r.toSafetyCore.preChain p s ++ [b], hInRecv, cert_r, wsfx_r, sc_r, bs_r, tl_r, stO_r,
          hCandEq, hstO_r, hStSlotLeH, hBuildR, hStripR, hWFR, hFullR.symm, hPrefAvR,
          fun h => by cases h⟩
      refine ⟨cand, hMemCand, ?_⟩
      rw [dif_pos hEx]
      congr 1
      obtain ⟨_, cert', wsfx', sc', bs', tl', stO', hEqW, _, _, hB', hS', hWF', hC', hPrefAv', _⟩ :=
        Classical.choose_spec hEx
      rw [hCandEq] at hEqW; injection hEqW with hc1 hc2; subst cert' wsfx'
      rw [hBuildR] at hB'; injection hB' with hsc'; subst sc'
      rw [hStripR] at hS'; injection hS' with htl'; subst tl'
      have hPref1SF := standsFor_snil_of_wellFormedWith hWF'
      have hPref2SF := standsFor_snil_of_wellFormedWith hWFR
      have hPref1Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref1SF
      have hPref2Props := standsFor_chain_props r.hn r.hq rosterGen r.hEra r.hN1Genesis.1
        r.hN1Genesis.2.2.1 hPref2SF
      have hInjPref : MoltPetit.Model.ChainsIdInjective
          ((r.G :: bs'.map Prod.fst).map toModelBlock)
          ((r.G :: bs_r.map Prod.fst).map toModelBlock) := by
        intro B₁ B₂ hB₁ hB₂ hId
        have hTip1Bd : MoltPetit.Model.tipSlotD ((r.G :: bs'.map Prod.fst).map toModelBlock) ≤ H := by
          have hT1 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
            hPref1SF
          obtain ⟨stO₁, _, _, tipS₁, _, _, _, _, h1, _, _, h1', _, _, _, _, _, hSD₁, _⟩ := hT1
          rw [hstO_r] at h1; injection h1 with hstEq; subst stO₁
          have : tipS₁ = stO_r.tip_slot := by
            rw [signed_tip_slot_from] at h1'; injection h1' with h; exact h.symm
          rw [← hSD₁, this]; exact hStSlotLeH
        have hTip2Bd : MoltPetit.Model.tipSlotD ((r.G :: bs_r.map Prod.fst).map toModelBlock) ≤ H := by
          have hT2 := standsFor_tip_eq r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
            hPref2SF
          obtain ⟨stO₂, _, _, tipS₂, _, _, _, _, h2, _, _, h2', _, _, _, _, _, hSD₂, _⟩ := hT2
          rw [hstO_r] at h2; injection h2 with hstEq; subst stO₂
          have : tipS₂ = stO_r.tip_slot := by
            rw [signed_tip_slot_from] at h2'; injection h2' with h; exact h.symm
          rw [← hSD₂, this]; exact hStSlotLeH
        have hAv₁ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₁ (H + 1) :=
          Or.elim hB₁ (fun h => hPrefAv' B₁ h) (fun h => hPrefAvR B₁ h)
        have hAv₂ : MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B₂ (H + 1) :=
          Or.elim hB₂ (fun h => hPrefAv' B₂ h) (fun h => hPrefAvR B₂ h)
        have hSl₁ : B₁.slot ≤ H :=
          Or.elim hB₁
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Bd)
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Bd)
        have hSl₂ : B₂.slot ≤ H :=
          Or.elim hB₂
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref1Props.2.2.1 h) hTip1Bd)
            (fun h => Nat.le_trans (validChain_slot_le_tipSlotD hPref2Props.2.2.1 h) hTip2Bd)
        have hDS₁ : DSigned I crypto n r.G B₁ :=
          Or.elim hB₁
            (fun h => hPref1Props.2.2.2.2.2.2 B₁ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₁ h)
        have hDS₂ : DSigned I crypto n r.G B₂ :=
          Or.elim hB₂
            (fun h => hPref1Props.2.2.2.2.2.2 B₂ h)
            (fun h => hPref2Props.2.2.2.2.2.2 B₂ h)
        exact r.hIdInj hAv₁ hAv₂ (Or.inr ⟨hDS₁, hSl₁⟩) (Or.inr ⟨hDS₂, hSl₂⟩) hId
      have hPrefEq := standsFor_unique r.hn r.hq r.hEra r.hN1Genesis.1 r.hN1Genesis.2.2.1
        hInjPref hPref1SF hPref2SF
      rw [hC', ← hFullR, fullChain, fullChain, hPrefEq]

/-- Build `TimedSafetyCondH` on `toSafetyCore` (for finality; requires NO liveness-only
    premises, NO `N4`, NO `hN2Hash`, NO `N5`). -/
theorem CertifiedNodeRun.toSafetyCondH
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty) :
    MoltPetit.Model.TimedSafetyCondH r.toSafetyCore := by
  classical
  refine
    { hIdInj := fun _ _ hA hB hGA hGB hid => by
        dsimp only [CertifiedNodeRun.toSafetyCore, MoltPetit.Model.TimedRunCoreH.G] at hA hB hGA hGB
        have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
          r.hN1Genesis.2.1.symm
        rw [hGeq] at hA hB hGA hGB
        exact r.hIdInj hA hB (hGA.elim Or.inl (fun h => Or.inr ⟨h.1.1.1, h.1.2⟩))
          (hGB.elim Or.inl (fun h => Or.inr ⟨h.1.1.1, h.1.2⟩)) hid
      hChainOrder := fun _ _ _ hr hB hAdm hBSlot hC hCor hPrev => by
        dsimp only [CertifiedNodeRun.toSafetyCore, MoltPetit.Model.TimedRunCoreH.G] at hB hAdm hC hCor ⊢
        have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
          r.hN1Genesis.2.1.symm
        rw [hGeq] at hC hCor ⊢
        exact r.hChainOrder hr hB hAdm.1.1 hBSlot hC
          (hCor.elim Or.inl (fun h => Or.inr ⟨h.1.1.1, h.1.2⟩)) hPrev
      hT := r.hT
      hPreLo := r.hPreLo
      hPreHi := r.hPreHi
      hPostHi := r.hPostHi
      hRecvPreAvail := fun p s c hs1 hsH hc => by
        dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPre] at hc
        rw [if_pos ⟨hs1, hsH⟩, wireListToModelRecv, List.mem_filterMap] at hc
        obtain ⟨cand, _, hIf⟩ := hc
        split_ifs at hIf with hEx
        injection hIf with hCEq; subst c
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAv⟩ := Classical.choose_spec hEx
        have hAv0 := hAv rfl
        have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
        rw [hGCore]; exact hAv0
      hRecvPostAvail := fun p s c hs1 hsH hc => by
        dsimp only [CertifiedNodeRun.toSafetyCore, CertifiedNodeRun.coreRecvPost] at hc
        rw [if_pos ⟨hs1, hsH⟩, wireListToModelRecv, List.mem_filterMap] at hc
        obtain ⟨cand, _, hIf⟩ := hc
        split_ifs at hIf with hEx
        injection hIf with hCEq; subst c
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAv⟩ := Classical.choose_spec hEx
        have hAv0 := hAv rfl
        have hGCore : r.toSafetyCore.G = toModelBlock r.G := r.hN1Genesis.2.1.symm
        rw [hGCore]; exact hAv0
      hUnforge := r.core_hUnforge hPrefix }

private lemma mem_wireListToModelRecv_availAll
    {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {rosterGen : Nat → Nat}
    {G : Block} {sG : Hash} {log : MoltPetit.Model.TimedLog}
    {H r_slot : Nat} {cands : WireCertifiedChainList} {c : MoltPetit.Model.Chain}
    (hc : c ∈ wireListToModelRecv I crypto n q mode rosterGen G sG log H r_slot true cands) :
    ∀ B ∈ c, MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot := by
  classical
  unfold wireListToModelRecv at hc
  rcases List.mem_filterMap.mp hc with ⟨cand, _, hSome⟩
  split_ifs at hSome with h
  · injection hSome with hEq
    subst hEq
    rcases Classical.choose_spec h with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAvail⟩
    exact hAvail rfl

/-- Build `TimedSyncRunH` on `toCore` (for liveness). -/
noncomputable def CertifiedNodeRun.toSyncRunH
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H →
      ¬ (rented s ∨ advBad s ∨ (r.offlineSlot s ∨ r.outOfTSlot s)) →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest
            (fun u => rented u ∨ advBad u ∨ (r.offlineSlot u ∨ r.outOfTSlot u)) (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1)
    (hExpDecomp : ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      ModeAdm I crypto n mode r.G B → (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ toModelBlock r.G → r.exposed B.slot r_sig →
      (rented r_sig ∧ r_sig % n.val = B.slot % n.val) ∨ advBad B.slot) :
    MoltPetit.Model.TimedSyncRunH n.val (toModelMode n.val rosterGen mode) delta.val H :=
  { r.toCore rented advBad hHonestMapped with
    hMode := toModelMode_ok n.val rosterGen mode r.hRosterMono
    hIdInj := fun _ _ hA hB hGA hGB hid => by
      dsimp only [CertifiedNodeRun.toCore] at hA hB hGA hGB
      have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
        r.hN1Genesis.2.1.symm
      rw [hGeq] at hA hB hGA hGB
      exact r.hIdInj hA hB (hGA.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩))
        (hGB.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩)) hid
    hChainOrder := fun _ _ _ hr hB hAdm hAvC hC hPrev => by
      dsimp only [CertifiedNodeRun.toCore] at hB hAdm hAvC hC ⊢
      have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
        r.hN1Genesis.2.1.symm
      rw [hGeq] at hAvC hC ⊢
      exact r.hChainOrder hr hB hAdm.1.1 hAdm.2 hAvC
        (hC.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩)) hPrev
    hT := r.hT
    hPreLo := r.hPreLo
    hPreHi := r.hPreHi
    hPostLo := hPostLo
    hPostHi := r.hPostHi
    hRecvPreAvail := fun p s c hs1 hsH hc B hB => by
      dsimp only [CertifiedNodeRun.toCore] at hc ⊢
      have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
        r.hN1Genesis.2.1.symm
      have hc' : c ∈ wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H
          (r.pre p s / r.K) true (r.recvPreWire p s) := by
        simpa [CertifiedNodeRun.coreRecvPre, hs1, hsH] using hc
      rw [hGeq]
      exact mem_wireListToModelRecv_availAll hc' B hB
    hRecvPostAvail := fun p s c hs1 hsH hc B hB => by
      dsimp only [CertifiedNodeRun.toCore] at hc ⊢
      have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
        r.hN1Genesis.2.1.symm
      have hc' : c ∈ wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H
          (r.post p s / r.K) true (r.recvPostWire p s) := by
        simpa [CertifiedNodeRun.coreRecvPost, hs1, hsH] using hc
      rw [hGeq]
      exact mem_wireListToModelRecv_availAll hc' B hB
    hHonAdm := r.core_hHonAdm hPrefix hN4 rented advBad hHonestMapped
    hUnforge := fun r_sig B hr hb hLog hAdm hFilt hNeG hExp => by
      have hUnf := r.core_hUnforge hPrefix r_sig B hr hb hLog hAdm hFilt hNeG hExp
      rcases hUnf with ⟨p, s, τ, hs1, hsH, hProd, hLe1, hLe2, hDiv⟩
      rw [(r.toSafetyCore_chains_eq rented advBad hHonestMapped).2.2 p s] at hProd
      exact ⟨p, s, τ, hs1, hsH, hProd, hLe1, hLe2, hDiv⟩
    hExpDecomp := fun r_sig B hr hB hAdm hFilt hNeG hExp => by
      dsimp only [CertifiedNodeRun.toCore] at hAdm hNeG
      have hGeq : MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G :=
        r.hN1Genesis.2.1.symm
      rw [hGeq] at hNeG
      exact hExpDecomp r_sig B hr hB hAdm.1 hFilt hNeG hExp
    hNet := r.core_hNet hPrefix hN4 rented advBad hHonestMapped }

/-- **No rejection in a good honest slot under liveness** (also part of `LIVENESS (a)`):
    under the liveness premises, no run is rejected in an honest owner's slot `1 ≤ s ≤ H` that
    is not bad (`¬ r.badSlots rented advBad s`). -/
theorem CertifiedNodeRun.no_rejection_of_not_bad
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ u, 1 ≤ u → u ≤ H →
      ¬ (rented u ∨ advBad u ∨ (r.offlineSlot u ∨ r.outOfTSlot u)) →
      ∃ p' : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val u) = some p' ∧
        r.inNet p' u ∧
        (let g := MoltPetit.Model.lastHonest
            (fun w => rented w ∨ advBad w ∨ (r.offlineSlot w ∨ r.outOfTSlot w)) (u - 1)
         1 ≤ g → r.inNet p' g))
    (hPostLo : ∀ (p' : r.Owner) (u : Nat), 1 ≤ u → u ≤ H →
      (u + 1) * r.K ≤ r.post p' u + r.σ_t + 1)
    (hExpDecomp : ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      ModeAdm I crypto n mode r.G B → (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ toModelBlock r.G → r.exposed B.slot r_sig →
      (rented r_sig ∧ r_sig % n.val = B.slot % n.val) ∨ advBad B.slot)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo (r.badSlots rented advBad) H))
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (hNotBad : ¬ r.badSlots rented advBad s) :
    ∀ ρ ∈ r.runs p s, ¬ ρ.isRejected := by
  let tsr := r.toSyncRunH hPrefix hN4 rented advBad hHonestMapped hPostLo hExpDecomp
  have hLive := MoltPetit.Model.liveness_global_timedH tsr hn4 hΔ hBudget s hsH
  obtain ⟨p', b, hOwn', _, hProd', _⟩ := hLive.1 hs1 hNotBad
  change r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p' at hOwn'
  rw [hOwn] at hOwn'
  injection hOwn' with hP
  subst hP
  have hProdSafety : r.toSafetyCore.produced p s = some b := by
    rw [(r.toSafetyCore_chains_eq rented advBad hHonestMapped).2.2 p s]
    exact hProd'
  exact r.no_rejection_of_produced hPrefix hN4 hs1 hsH hOwn hProdSafety

end Simulation

/-! ## Target theorems: liveness, finality, and mode-3 prefix duty from `N7` -/

section TargetTheorems

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

private lemma build_signed_chain_from_key_index {C : Type} (I : CryptoD C) (crypto : C) :
    ∀ (wsfx : WireSignedChain) (pid psig : Hash) (sc : SignedChain) (tl : Chain),
      build_signed_chain_from I crypto pid psig wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ B ∈ toModelChain tl, ∃ wb ∈ wireBlocks wsfx,
        B.slot = wb.slot.val ∧ B.keyIndex = wb.key_index.val
  | .WNil, _, _, sc, tl, hB, hS, B, hMem => by
    rw [build_signed_chain_from] at hB; injection hB with hsc; subst sc
    rw [strip_sigs] at hS; injection hS with htl; subst tl
    simp [toModelChain] at hMem
  | .WCons wb0 sig rest, pid, psig, sc, tl, hB, hS, B, hMem => by
    rw [build_signed_chain_from] at hB
    obtain ⟨id, _, hB⟩ := bind_inv hB
    obtain ⟨sc', hB', hsc⟩ := bind_inv hB
    injection hsc with hsc; subst sc
    rw [strip_sigs] at hS
    obtain ⟨tl', hS', htl⟩ := bind_inv hS
    injection htl with htl; subst tl
    rw [toModelChain_cons, List.mem_cons] at hMem
    rcases hMem with rfl | hMemRest
    · exact ⟨wb0, by simp [wireBlocks], rfl, rfl⟩
    · obtain ⟨wb, hwbMem, hSl, hKi⟩ :=
        build_signed_chain_from_key_index I crypto rest id sig sc' tl' hB' hS' B hMemRest
      exact ⟨wb, by simp [wireBlocks, hwbMem], hSl, hKi⟩

private lemma chain_getLast?_cons_exists :
    ∀ (s1 : Block) (tl : Chain),
      ∃ sTip, (toModelBlock s1 :: toModelChain tl).getLast? = some sTip
  | s1, .Nil => ⟨toModelBlock s1, rfl⟩
  | _, .Cons x xs => by
    obtain ⟨sT, hT⟩ := chain_getLast?_cons_exists x xs
    refine ⟨sT, ?_⟩
    simpa [toModelChain_cons, List.getLast?_cons_cons] using hT

/-- **`mode3_prefix_duty_of_N7`**: `Mode3N7` discharges `Mode3PrefixDuty` on any
    `CertifiedNodeRun` (via `mode3_prefix_roster_of_N7`). -/
theorem CertifiedNodeRun.mode3_prefix_duty_of_N7
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ p φ : Nat}
    (hN7 : mode = .Lock →
      Mode3N7 I crypto n delta r.G rosterGen r.exposed r.log r.K r.σ_t H
        rentedAt Stolen σ ℓ p φ) :
    r.Mode3PrefixDuty := by
  classical
  intro hm p_own s isPost hs1 hsH now r_slot cands cand hMem cert wsfx sc bs hCandEq hBuild hVal
    hAtt hPrefAv
  have hN7' := hN7 hm
  have hGki : r.G.key_index = 0#u64 := UScalar.eq_of_val_eq (by
    have h1 : (toModelBlock r.G).keyIndex = (MoltPetit.Model.genesisBlock (hashToNat r.G.id)).keyIndex :=
      congrArg MoltPetit.Model.Block.keyIndex r.hN1Genesis.2.1
    exact h1)
  have hNowH : now.val ≤ H := by
    cases isPost with
    | false =>
      dsimp only [now]
      rw [if_neg (by decide), u64OfNat_val_eq (by have := r.hHMax; omega)]
      omega
    | true =>
      dsimp only [now]
      rw [if_pos rfl, u64OfNat_val_eq (by have := r.hHMax; omega)]
      exact hsH
  have hR : r_slot ≤ now.val + 1 := by
    cases isPost with
    | false =>
      dsimp only [r_slot, now]
      rw [if_neg (by decide), if_neg (by decide), u64OfNat_val_eq (by have := r.hHMax; omega)]
      have := pre_div_K_le r (p := p_own) hs1 hsH
      omega
    | true =>
      dsimp only [r_slot, now]
      rw [if_pos rfl, if_pos rfl, u64OfNat_val_eq (by have := r.hHMax; omega)]
      exact post_div_K_le r (p := p_own) hs1 hsH
  have hN3' : ∀ ⦃r_sig : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r_sig ≤ H + 1 → B.slot ≤ H →
      B ≠ toModelBlock r.G → B ∈ r.log r_sig → DSigned I crypto n r.G B →
      B.keyIndex = rosterGen (B.slot / n.val) → ¬ r.exposed B.slot r_sig →
      1 ≤ B.slot ∧ ∃ (owner : r.Owner) (τ : Nat),
        r.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some owner ∧
        (r.boxEntry owner B.slot).map (fun sb => toModelBlock sb.block) = some B ∧
        τ / r.K = r_sig ∧ r.pre owner B.slot ≤ τ ∧ τ ≤ r.pre owner B.slot + r.d_net := by
    intro r_sig B hr hB hNeG hLog hDS hFiltB hUnexp
    have hMA : ModeAdm I crypto n mode r.G B := ⟨hDS, by rw [hm]; trivial⟩
    have hFilt : (toModelMode n.val rosterGen mode).blockFilter B := by
      rw [hm]; exact hFiltB
    obtain ⟨hs1B, owner, sb, τ, hOwn, hBox, hBlk, sc_b, hScMem, hScSl, hScEnt, hScBef,
        hScTick, hDiv⟩ := r.hN3 hr hB hNeG hLog hMA hFilt hUnexp
    have hSeal := r.hX1 owner sc_b hScMem
    obtain ⟨_, _, hNew, _⟩ := seal_block_step_props hSeal
    have hScBlkSl : sc_b.block.slot = u64OfNat B.slot := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hScMem
      have hProps := sealTrace_run_props r owner (by rw [List.getElem?_eq_getElem hk, hget])
      rw [hProps.2.2.2.2, hScSl]
    rw [← hScBlkSl] at hScBef
    obtain ⟨hWinOpen, _⟩ := hNew sb hScBef hScEnt
    have hX4 := r.hX4 owner sc_b hScMem hWinOpen
    rw [hScSl, hScTick] at hX4
    refine ⟨hs1B, owner, τ, hOwn, ?_, hDiv, hX4.1, hX4.2.1⟩
    change (boxEntryOfTrace (r.sealTrace owner) B.slot).map (fun sb => toModelBlock sb.block) =
      some B
    rw [hBox, Option.map_some, hBlk]
  obtain ⟨hValD, st', g', tl, hst', hg', hStrip, hLock⟩ := validate_deployed_lock_sound hVal
  obtain ⟨st, cl, stripped', _, s1, tl_sub, ts, hst, hcl, hstrip', hcons, _, hver, hsig,
      hts, hids, hsuf, _, _⟩ := validate_deployed_sound hValD
  rw [hStrip] at hstrip'; injection hstrip' with hstEq
  have hcons' : tl = .Cons s1 tl_sub := by rw [← hstEq] at hcons; exact hcons
  have hFiltMem : cand ∈ wireCertListToList cands ∧ CandPassesRoster n now rosterGen cand := by
    have hM := hMem
    rw [hm] at hM
    dsimp [filterRosterCands] at hM
    rw [List.mem_filter] at hM
    exact ⟨hM.1, decide_eq_true_eq.mp hM.2⟩
  have hWsfxNe : wsfx ≠ .WNil := by
    intro hNil; subst hCandEq hNil
    rw [build_deployed_suffix] at hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    rw [build_signed_chain_from] at hBuild
    injection hBuild with hsc; subst sc
    rw [strip_sigs] at hStrip; injection hStrip with htl; rw [← htl] at hcons'; cases hcons'
  have hWF_lock : WellFormed I crypto n q mode r.G r.sG (.CC cert sc) := by
    obtain ⟨stO, ts0, hstO, hts0, gO, hgO, hAttL⟩ := hAtt
    rw [hstO] at hst'; injection hst' with heq; subst st'
    rw [hgO] at hg'; injection hg' with heq; subst g'
    rw [hstO] at hst; injection hst with heq; subst st
    rw [hts0] at hts; injection hts with heq; subst ts
    obtain ⟨_, _, hHist, hView⟩ := attestsLock_history r.hn r.hq r.hN1Genesis.1
      r.hN1Genesis.2.2.1 hAttL
    have hcv_cl := claim_of_state_sound hcl
    let cl₀ := modelClaimOf n.val (toModelBlock r.G) ((bs.map Prod.fst).map toModelBlock)
    have hcv : MoltPetit.Model.claimView cl₀ = MoltPetit.Model.claimView (toModelClaim cl) := by
      rw [← hView, hcv_cl]
    rw [hcons] at hsuf
    obtain ⟨sTip, hTipS⟩ := chain_getLast?_cons_exists s1 tl_sub
    obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
    have hTipId_eq : cl₀.tipId = hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hView.symm
    have hTipSlot_eq : cl₀.tipSlot = stO.tip_slot.val :=
      congrArg (fun v => v.2.1) hView.symm
    have hTipHeight_eq : cl₀.tipHeight = stO.tip_height.val :=
      congrArg (fun v => v.2.2.1) hView.symm
    have hLockM : MoltPetit.Model.lockstepFrom n.val stO.tip_slot.val gO.val (toModelChain tl) =
        true := by
      rw [lockstep_from_iff n (by have := r.hn; omega)] at hLock
      injection hLock
    refine ⟨bs, cert, sc, stO, ts0, none, some gO, rfl, hver, hstO, hts0, ?_, ?_⟩
    · simp only [hm]; exact ⟨gO, trivial, rfl, hgO, hAttL⟩
    · refine ⟨tl, hStrip, hsig, hids, Or.inr ⟨s1, tl_sub, sTip, hcons', hTipS, ?_, ?_, ?_,
        hLinks, hDense⟩, ?_⟩
      · rw [← hTipHeight_eq]; exact hLink.1
      · rw [← hTipSlot_eq]; exact hLink.2.1
      · rw [← hTipId_eq]; exact hLink.2.2
      · simp only [hm]; exact ⟨gO, rfl, hLockM⟩
  have hInRecv : InRecvList I crypto n q mode rosterGen r.G r.sG cand := by
    refine ⟨⟨cert, wsfx, sc, hCandEq, hWsfxNe, hBuild, hWF_lock⟩, ?_⟩
    rw [hm, hCandEq]
    intro wb hwb
    have hPR := hFiltMem.2
    rw [hCandEq] at hPR
    exact (hPR wb hwb).2
  have hSufAvail : ∀ B ∈ toModelChain tl,
      MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot := by
    cases isPost with
    | false =>
      dsimp only [r_slot, cands] at hFiltMem ⊢
      rw [if_neg (by decide)] at hFiltMem ⊢
      exact r.hRecvPreSuffixAvail p_own s cand hs1 hsH hFiltMem.1 hInRecv cert wsfx sc tl
        hCandEq hBuild hStrip
    | true =>
      dsimp only [r_slot, cands] at hFiltMem ⊢
      rw [if_pos rfl] at hFiltMem ⊢
      exact r.hRecvPostSuffixAvail p_own s cand hs1 hsH hFiltMem.1 hInRecv cert wsfx sc tl
        hCandEq hBuild hStrip
  have hAvail : ∀ B ∈ fullChain r.G bs tl,
      MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot := by
    intro B hB
    rw [fullChain, List.mem_append] at hB
    rcases hB with hB | hB
    · exact hPrefAv B hB
    · exact hSufAvail B hB
  have hSuffixRoster : ∀ B ∈ toModelChain tl, B.keyIndex = rosterGen (B.slot / n.val) := by
    intro B hB
    rw [build_deployed_suffix] at hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨_, _, hBuild⟩ := bind_inv hBuild
    obtain ⟨wb, hwbMem, hSl, hKi⟩ :=
      build_signed_chain_from_key_index I crypto wsfx _ _ sc tl hBuild hStrip B hB
    have hPR := hFiltMem.2
    rw [hCandEq] at hPR
    rw [hSl, hKi]
    exact (hPR wb hwbMem).2
  exact mode3_prefix_roster_of_N7 r.hn r.hq hNowH r.hN1Genesis.1 hGki r.hN1Genesis.2.2.1
    (r.hRosterMono hm).1 r.ownerOf (fun o s => (r.boxEntry o s).map (fun sb => toModelBlock sb.block))
    r.pre r.hT r.hPreLo r.hPreHi r.hIdInj r.hChainOrder hN3'
    hN7'.hSigma hN7'.hPhi hN7'.hBudget hN7'.hLookback hN7'.hPushback hN7'.hRotHonest
    hN7'.hExpLink hAtt hVal hStrip hR hAvail hSuffixRoster

private lemma toSafetyCore_postChain_nodeChain
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (v : r.Owner) {t : Nat} (ht : t ≤ H) :
    r.NodeChain v t (r.toSafetyCore.postChain v t) :=
  ⟨(r.S3_chains_eq hPrefix).1 v t ht, (safetyCore_chains_avail r).1 v t ht⟩

/-- **LIVENESS (general form taking `Mode3PrefixDuty`)**:
    Under the liveness conditions and budget (without requiring `N2HashOk`), for every `t ≤ H`:
    (a) if `1 ≤ t` and `t` is not bad: the box of the honest producer `p` of `t` holds exactly
        one signed block `(b, sig)`; no run of slot `t` is rejected; at least one run returns
        `signedPre(p, t)` extended by `(b, sig)`, every run that returns a pair returns this one,
        and the chain it stands for is valid and follows the mode's rule;
    (b) every honest node's chain `c` after slot `t` (`r.NodeChain v t c`) is valid, consists
        of blocks available by `H + 1`, follows the mode's rule, and under the connection
        condition of `liveness_global_timedH` has at least
        `1 + (slots in 1..t that are not bad)` blocks. -/
theorem certified_liveness
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H →
      ¬ (rented s ∨ advBad s ∨ (r.offlineSlot s ∨ r.outOfTSlot s)) →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest
            (fun u => rented u ∨ advBad u ∨ (r.offlineSlot u ∨ r.outOfTSlot u)) (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1)
    (hExpDecomp : ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      ModeAdm I crypto n mode r.G B → (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ toModelBlock r.G → r.exposed B.slot r_sig →
      (rented r_sig ∧ r_sig % n.val = B.slot % n.val) ∨ advBad B.slot)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo (r.badSlots rented advBad) H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ r.badSlots rented advBad t →
        ∃ (p : r.Owner) (sb : SignedBlock) (cc_ret : CertifiedChain)
          (c_ret : MoltPetit.Model.Chain),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧
          r.inNet p t ∧
          r.boxEntry p t = some sb ∧
          (∀ sc ∈ r.sealTrace p, sc.slot = t → ∀ sb', sc.res.entry = some sb' → sb' = sb) ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ ρ ∈ r.runs p t, ¬ ρ.isRejected) ∧
          (∃ cert suffix new_suffix,
            r.signedPre p t = .CC cert suffix ∧
            append_signed suffix sb.block sb.sig = ok new_suffix ∧
            new_suffix ≠ .SNil ∧
            cc_ret = .CC cert new_suffix) ∧
          (∃ ρ ∈ r.runs p t, ρ.returned = some cc_ret) ∧
          (∀ ρ ∈ r.runs p t, ∀ cc', ρ.returned = some cc' → cc' = cc_ret) ∧
          StandsFor I crypto n q mode r.G r.sG cc_ret c_ret ∧
          MoltPetit.Model.validChain n.val c_ret = true ∧
          (toModelMode n.val rosterGen mode).chainCheck c_ret = true ∧
          (∀ B ∈ c_ret, (toModelMode n.val rosterGen mode).blockFilter B)) ∧
      ∀ v : r.Owner, ∃ c : MoltPetit.Model.Chain,
        r.NodeChain v t c ∧
        MoltPetit.Model.validChain n.val c = true ∧
        (toModelMode n.val rosterGen mode).chainCheck c = true ∧
        (∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B) ∧
        ((1 ≤ MoltPetit.Model.lastHonest (r.badSlots rented advBad) t →
            r.inNet v (MoltPetit.Model.lastHonest (r.badSlots rented advBad) t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn (r.badSlots rented advBad) 1 t) := by
  let tsr := r.toSyncRunH hPrefix hN4 rented advBad hHonestMapped hPostLo hExpDecomp
  have hEqs := r.toSafetyCore_chains_eq rented advBad hHonestMapped
  intro t ht
  have hLive := MoltPetit.Model.liveness_global_timedH tsr hn4 hΔ hBudget t ht
  refine ⟨?_, ?_⟩
  · intro ht1 hNotBad
    obtain ⟨p, b, hOwn, hInNet, hProd, _⟩ := hLive.1 ht1 hNotBad
    change r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p at hOwn
    change r.inNet p t at hInNet
    have hProdSafety : r.toSafetyCore.produced p t = some b := by
      rw [hEqs.2.2 p t]
      exact hProd
    have hEnt := r.entry_eq_produced hPrefix hN4 ht1 ht hOwn
    rw [hProdSafety] at hEnt
    cases hBox : r.boxEntry p t with
    | none => rw [hBox] at hEnt; cases hEnt
    | some sb =>
      have hNoRej := r.no_rejection_of_not_bad hPrefix hN4 hn4 hΔ rented advBad
        hHonestMapped hPostLo hExpDecomp hBudget ht1 ht hOwn hNotBad
      obtain ⟨sc_w, hMem_w, _, hSl_w, hEnt_w, _, hBlk_w, hSig⟩ :=
        writingSealCall_of_boxEntry r p ht1 ht hBox
      have hUniqTrace :
          ∀ sc ∈ r.sealTrace p, sc.slot = t → ∀ sb', sc.res.entry = some sb' → sb' = sb :=
        fun sc hMem hSl sb' hEnt' =>
          (sealTrace_box_inv r p).2.1 sc hMem sc_w hMem_w (hSl.trans hSl_w.symm) sb' sb hEnt' hEnt_w
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hMem_w
      have hRunProps := sealTrace_run_props r p (by rw [List.getElem?_eq_getElem hk, hget])
      obtain ⟨ρ₀, hIdx₀, hStage₀, hProp₀, _⟩ := hRunProps.2.2.2.1
      have hRhoMem₀ : ρ₀ ∈ r.runs p t := by rw [← hSl_w]; exact List.mem_of_getElem? hIdx₀
      have hSpec₀ := r.hRunsSpec p t ρ₀ ht1 ht hOwn hRhoMem₀
      have hPropCall : ∃ cert suffix, r.signedPre p t = .CC cert suffix ∧
          propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val t))
            (u64OfNat t) mode ρ₀.ownKi ρ₀.contentsHash crypto cert suffix =
            ok (some sb.block) := by
        rcases hStage₀ with hs | hs <;> rw [hs] at hSpec₀
        · obtain ⟨⟨cert, suffix, b₀, hSP, hPr, hCall⟩, _⟩ := hSpec₀
          rw [hProp₀] at hPr; injection hPr with hBeq; subst b₀
          rw [← hBlk_w]; exact ⟨cert, suffix, hSP, hCall⟩
        · obtain ⟨cert, suffix, b₀, hSP, hPr, hCall, _⟩ := hSpec₀
          rw [hProp₀] at hPr; injection hPr with hBeq; subst b₀
          rw [← hBlk_w]; exact ⟨cert, suffix, hSP, hCall⟩
      obtain ⟨cert, suffix, hSP, hProp₀Call⟩ := hPropCall
      have hPreSF : StandsFor I crypto n q mode r.G r.sG (.CC cert suffix)
          (r.toSafetyCore.preChain p t) := by
        rw [← hSP]
        exact (r.S3_chains_eq hPrefix).2.2 p t ht1 ht hOwn
      have hPreInv := tsr.toTimedRunCoreH.preChain_chainInv (tsr.hMode.genesis_ok tsr.gid).1 p t
      have hPreFilt := tsr.toTimedRunCoreH.preChain_blockFilter tsr.hMode p t
      have hPreEq : r.toSafetyCore.preChain p t = tsr.preChain p t := hEqs.2.1 p t
      rw [← hPreEq] at hPreInv hPreFilt
      have hSlotMax : (u64OfNat t).val + 1 + n.val ≤ U64.max := by
        rw [u64OfNat_val_eq (by have := r.hHMax; omega)]
        have := r.hHMax
        omega
      have hN4₀ : mode = .Lock → ρ₀.ownKi.val = rosterGen ((u64OfNat t).val / n.val) := by
        intro hm
        rw [u64OfNat_val_eq (by have := r.hHMax; omega)]
        exact hN4 hm p t ρ₀ ht1 ht hOwn hRhoMem₀
      obtain ⟨new_suffix, hApp, hNewNe, hAttach, hSFNew, hValNew, hChkNew, hFiltNew, _⟩ :=
        attach_sealed_deployed_of_proposal r.hn r.hnMax r.hq hSlotMax r.hEra
          (fun hm _ _ h => (r.hRosterMono hm).2 _ _ h)
          r.hN1Genesis.1 r.hN1Genesis.2.2.1 hPreSF
          hPreInv.2.2.1 hPreInv.2.2.2.1 hPreFilt hN4₀ hProp₀Call hSig
      have hNotLate : ¬ r.isLate p t := by
        intro hL
        apply hNotBad
        refine Or.inr (Or.inr (Or.inr ?_))
        unfold CertifiedNodeRun.outOfTSlot
        rw [if_pos ⟨ht1, ht⟩, hOwn]
        exact hL
      have hDeliv := r.n5_delivery (by simp [CertifiedNodeRun.isSealed, hBox]) hNotLate
      obtain ⟨ρ_deliv, cc_deliv, _, hMemDeliv, hRetDeliv, _⟩ := hDeliv
      have hAllRet : ∀ ρ ∈ r.runs p t, ∀ cc', ρ.returned = some cc' →
          cc' = .CC cert new_suffix := by
        intro ρ' hMem' cc' hRet'
        obtain ⟨sb', hEnt', hBox'⟩ := r.hX3 p t ρ' cc' ht1 ht hOwn hMem' hRet'
        change r.boxEntry p t = some sb' at hBox'
        rw [hBox] at hBox'
        injection hBox' with hSbEq
        subst hSbEq
        have hSpec' := r.hRunsSpec p t ρ' ht1 ht hOwn hMem'
        cases hStage' : ρ'.stage <;> rw [hStage'] at hSpec'
        · rw [hSpec'.2.2] at hRet'; cases hRet'
        · rw [hSpec'.2.2] at hRet'; cases hRet'
        · rw [hSpec'.2] at hRet'; cases hRet'
        · obtain ⟨cert', suffix', b', hSP', _, _, hMatch'⟩ := hSpec'
          rw [hSP] at hSP'
          injection hSP' with hCertEq hSufEq
          subst hCertEq hSufEq
          rw [hEnt'] at hMatch'
          dsimp at hMatch'
          rw [hRet'] at hMatch'
          rw [hAttach] at hMatch'
          injection hMatch' with hOpt
          exact (Option.some.inj hOpt).symm
      have hCcEq : cc_deliv = .CC cert new_suffix := hAllRet ρ_deliv hMemDeliv cc_deliv hRetDeliv
      rw [hCcEq] at hRetDeliv
      exact ⟨p, sb, .CC cert new_suffix, r.toSafetyCore.preChain p t ++ [toModelBlock sb.block],
        hOwn, hInNet, hBox, hUniqTrace, hSig, hNoRej,
        ⟨cert, suffix, new_suffix, hSP, hApp, hNewNe, rfl⟩,
        ⟨ρ_deliv, hMemDeliv, hRetDeliv⟩, hAllRet, hSFNew, hValNew, hChkNew, hFiltNew⟩
  · intro v
    obtain ⟨hV, hChk, hLen⟩ := hLive.2 v
    have hPostInv := tsr.toTimedRunCoreH.postChain_chainInv (tsr.hMode.genesis_ok tsr.gid).1 v t
    have hFilt : ∀ B ∈ tsr.postChain v t, (toModelMode n.val rosterGen mode).blockFilter B := by
      intro B hB
      by_cases hEq : B = tsr.G
      · rw [hEq]
        exact (tsr.hMode.genesis_ok tsr.gid).2
      · exact (hPostInv.2.2.2.2.1 B hB hEq).2
    have hNC : r.NodeChain v t (tsr.postChain v t) := by
      have hPostEq : r.toSafetyCore.postChain v t = tsr.postChain v t := hEqs.1 v t
      rw [← hPostEq]
      exact toSafetyCore_postChain_nodeChain r hPrefix v ht
    exact ⟨tsr.postChain v t, hNC, hV, hChk, hFilt, hLen⟩

/-- **LIVENESS (with `N7` discharging mode 3)**. -/
theorem certified_liveness_of_N7
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ p φ : Nat}
    (hN7 : mode = .Lock →
      Mode3N7 I crypto n delta r.G rosterGen r.exposed r.log r.K r.σ_t H
        rentedAt Stolen σ ℓ p φ)
    (hN4 : r.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H →
      ¬ (rented s ∨ advBad s ∨ (r.offlineSlot s ∨ r.outOfTSlot s)) →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest
            (fun u => rented u ∨ advBad u ∨ (r.offlineSlot u ∨ r.outOfTSlot u)) (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1)
    (hExpDecomp : ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      ModeAdm I crypto n mode r.G B → (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ toModelBlock r.G → r.exposed B.slot r_sig →
      (rented r_sig ∧ r_sig % n.val = B.slot % n.val) ∨ advBad B.slot)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo (r.badSlots rented advBad) H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ r.badSlots rented advBad t →
        ∃ (p : r.Owner) (sb : SignedBlock) (cc_ret : CertifiedChain)
          (c_ret : MoltPetit.Model.Chain),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧
          r.inNet p t ∧
          r.boxEntry p t = some sb ∧
          (∀ sc ∈ r.sealTrace p, sc.slot = t → ∀ sb', sc.res.entry = some sb' → sb' = sb) ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ ρ ∈ r.runs p t, ¬ ρ.isRejected) ∧
          (∃ cert suffix new_suffix,
            r.signedPre p t = .CC cert suffix ∧
            append_signed suffix sb.block sb.sig = ok new_suffix ∧
            new_suffix ≠ .SNil ∧
            cc_ret = .CC cert new_suffix) ∧
          (∃ ρ ∈ r.runs p t, ρ.returned = some cc_ret) ∧
          (∀ ρ ∈ r.runs p t, ∀ cc', ρ.returned = some cc' → cc' = cc_ret) ∧
          StandsFor I crypto n q mode r.G r.sG cc_ret c_ret ∧
          MoltPetit.Model.validChain n.val c_ret = true ∧
          (toModelMode n.val rosterGen mode).chainCheck c_ret = true ∧
          (∀ B ∈ c_ret, (toModelMode n.val rosterGen mode).blockFilter B)) ∧
      ∀ v : r.Owner, ∃ c : MoltPetit.Model.Chain,
        r.NodeChain v t c ∧
        MoltPetit.Model.validChain n.val c = true ∧
        (toModelMode n.val rosterGen mode).chainCheck c = true ∧
        (∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B) ∧
        ((1 ≤ MoltPetit.Model.lastHonest (r.badSlots rented advBad) t →
            r.inNet v (MoltPetit.Model.lastHonest (r.badSlots rented advBad) t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn (r.badSlots rented advBad) 1 t) :=
  certified_liveness r (r.mode3_prefix_duty_of_N7 hN7) hN4 hn4 hΔ rented advBad
    hHonestMapped hPostLo hExpDecomp hBudget

/-- **FINALITY (same node, general form taking `Mode3PrefixDuty`)**:
    for slots up to `H`, once a block is at depth `n` on an honest node's chain at the end of
    slot `t`, it stays on that node's chain at every later slot `t' ≤ H` (the node's chain exists
    and is unique by `CertifiedNodeRun.node_chain_exists_unique`). Does NOT ask for `N2HashOk`
    or liveness-only premises (`hN4`, `N5`, `hPostLo`, `hHonestMapped`, `hExpDecomp`,
    `livenessBudget`, `4 ≤ n`, `Δ + 1 ≤ c_max n`). -/
theorem certified_finality
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {c_t c_t' : MoltPetit.Model.Chain}
    (hNC_t : r.NodeChain v t c_t)
    (hNC_t' : r.NodeChain v t' c_t')
    {k : Nat} (hDeep : k + n.val < c_t.length) :
    MoltPetit.Model.blockAt? c_t k = MoltPetit.Model.blockAt? c_t' k := by
  have htH : t ≤ H := Nat.le_trans ht ht'
  have hEq1 : c_t = r.toSafetyCore.postChain v t :=
    (r.node_chain_exists_unique hPrefix v htH).unique hNC_t
      (toSafetyCore_postChain_nodeChain r hPrefix v htH)
  have hEq2 : c_t' = r.toSafetyCore.postChain v t' :=
    (r.node_chain_exists_unique hPrefix v ht').unique hNC_t'
      (toSafetyCore_postChain_nodeChain r hPrefix v ht')
  rw [hEq1, hEq2]
  exact MoltPetit.Model.timed_safety_finalityH r.toSafetyCore (r.toSafetyCondH hPrefix)
    r.hn hφ hBudget hL' v ht ht' (by rwa [← hEq1])

/-- **FINALITY (two nodes, general form taking `Mode3PrefixDuty`)**:
    the chains of two honest nodes, at the ends of any two slots `t, t' ≤ H`, agree on every
    block at least `n` blocks below both tips (each node's chain exists and is unique by
    `CertifiedNodeRun.node_chain_exists_unique`). -/
theorem certified_finality_cross
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (hPrefix : r.Mode3PrefixDuty)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v v' : r.Owner) (t t' : Nat) (ht : t ≤ H) (ht' : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (hNC : r.NodeChain v t c)
    (hNC' : r.NodeChain v' t' c')
    {k : Nat} (hDeep : k + n.val < c.length) (hDeep' : k + n.val < c'.length) :
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k := by
  have hEq1 : c = r.toSafetyCore.postChain v t :=
    (r.node_chain_exists_unique hPrefix v ht).unique hNC
      (toSafetyCore_postChain_nodeChain r hPrefix v ht)
  have hEq2 : c' = r.toSafetyCore.postChain v' t' :=
    (r.node_chain_exists_unique hPrefix v' ht').unique hNC'
      (toSafetyCore_postChain_nodeChain r hPrefix v' ht')
  rw [hEq1, hEq2]
  exact MoltPetit.Model.timed_safety_finality_crossH r.toSafetyCore (r.toSafetyCondH hPrefix)
    r.hn hφ hBudget hL' v v' t t' ht ht' (by rwa [← hEq1]) (by rwa [← hEq2])

/-- **FINALITY (same node, with `N7` discharging mode 3)** (each node's chain exists and is
    unique by `CertifiedNodeRun.node_chain_exists_unique`). -/
theorem certified_finality_of_N7
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ_N7 p_N7 φ_N7 : Nat}
    (hN7 : mode = .Lock →
      Mode3N7 I crypto n delta r.G rosterGen r.exposed r.log r.K r.σ_t H
        rentedAt Stolen σ ℓ_N7 p_N7 φ_N7)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {c_t c_t' : MoltPetit.Model.Chain}
    (hNC_t : r.NodeChain v t c_t)
    (hNC_t' : r.NodeChain v t' c_t')
    {k : Nat} (hDeep : k + n.val < c_t.length) :
    MoltPetit.Model.blockAt? c_t k = MoltPetit.Model.blockAt? c_t' k :=
  certified_finality r (r.mode3_prefix_duty_of_N7 hN7) hφ hBudget hL' v ht ht' hNC_t hNC_t' hDeep

/-- **FINALITY (two nodes, with `N7` discharging mode 3)** (each node's chain exists and is
    unique by `CertifiedNodeRun.node_chain_exists_unique`). -/
theorem certified_finality_cross_of_N7
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ_N7 p_N7 φ_N7 : Nat}
    (hN7 : mode = .Lock →
      Mode3N7 I crypto n delta r.G rosterGen r.exposed r.log r.K r.σ_t H
        rentedAt Stolen σ ℓ_N7 p_N7 φ_N7)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v v' : r.Owner) (t t' : Nat) (ht : t ≤ H) (ht' : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (hNC : r.NodeChain v t c)
    (hNC' : r.NodeChain v' t' c')
    {k : Nat} (hDeep : k + n.val < c.length) (hDeep' : k + n.val < c'.length) :
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k :=
  certified_finality_cross r (r.mode3_prefix_duty_of_N7 hN7) hφ hBudget hL' v v' t t' ht ht'
    hNC hNC' hDeep hDeep'

end TargetTheorems

/-! ## Full chains — when only the genesis certificate verifies -/

section FullChains

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- **Full chains (`N0` from `N1` when only the genesis certificate verifies)**:
    if `genCert` is the only certificate that verifies, then any verifying certificate equals
    `genCert`, satisfies `AttestsMode` with empty history `[]`, and all blocks behind it (`[G]`)
    are `AvailableAt` by any real slot `r`. -/
theorem L7b_n0_of_only_genCert
    {G : Block} {sG genCert : Hash} {log : MoltPetit.Model.TimedLog}
    (hN1 : cert_genesis_ok_be UB () (toBlockG G) = ok true ∧
      toModelBlock G = MoltPetit.Model.genesisBlock (hashToNat G.id) ∧
      SigOn I.CryptoInst crypto n G sG ∧
      I.CryptoInst.cert_verify crypto genCert = ok true ∧
      AttestsMode I crypto n q mode G sG genCert [])
    (hOnlyGen : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true → cert = genCert)
    (cert : Hash) (hVer : I.CryptoInst.cert_verify crypto cert = ok true) (r_slot : Nat) :
    cert = genCert ∧
    AttestsMode I crypto n q mode G sG cert [] ∧
    ∀ B ∈ (G :: ([] : List (Block × Hash)).map Prod.fst).map toModelBlock,
      MoltPetit.Model.AvailableAt log (toModelBlock G) B r_slot := by
  have hEq := hOnlyGen cert hVer
  subst hEq
  refine ⟨rfl, hN1.2.2.2.2, fun B hB => ?_⟩
  simp only [List.map_nil, List.map_cons, List.mem_singleton] at hB
  subst hB
  exact Or.inl rfl

private lemma cert_step_core_tip_lt {n q : U64} {st : CertStateG U64} {b : Block}
    (h : cert_step_core_be UBK () n q st (toBlockG b) = ok true) :
    st.tip_slot.val < b.slot.val := by
  dsimp [cert_step_core_be, U64Backend.Insts.Molt_petitBackendU64Bool.and] at h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨slot_ok, hslot_ok, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨t1, ht1, h⟩ := bind_inv h
  obtain ⟨links, hlinks, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  obtain ⟨_, _, h⟩ := bind_inv h
  split at h
  · rename_i hlinks_t
    injection h with h; subst h
    subst hlinks_t
    split at hlinks
    · rename_i ht1_t
      injection hlinks with hlinks; subst hlinks
      subst ht1_t
      split at ht1
      · injection ht1 with ht1; subst ht1
        dsimp [UBK, UB, U64Backend.Insts.Molt_petitBackendU64Bool.lt] at hslot_ok
        injection hslot_ok with hslot_ok
        have hLt : st.tip_slot < b.slot := decide_eq_true_eq.mp hslot_ok
        exact hLt
      · simp at ht1
    · simp at hlinks
  · simp at h

private lemma foldCoreOut_tip_slot_le {n q : U64} :
    ∀ {st : CertStateG U64} {bs : List Block} {stO : CertStateG U64},
      FoldCoreOut n q st bs stO → st.tip_slot.val ≤ stO.tip_slot.val
  | _, [], _, rfl => le_rfl
  | st, b :: rest, stO, ⟨hstep, t', _, hrest⟩ => by
    have hlt : st.tip_slot.val < b.slot.val := cert_step_core_tip_lt hstep
    have hle : b.slot.val ≤ stO.tip_slot.val := foldCoreOut_tip_slot_le hrest
    exact Nat.le_trans (Nat.le_of_lt hlt) hle

private lemma foldKOut_to_foldCoreOut {n q : U64} :
    ∀ {st : CertStateG U64} {fl : FloorsG U64} {bs : List Block}
      {stO : CertStateG U64} {out : FloorsG U64},
      FoldKOut n q st fl bs stO out → FoldCoreOut n q st bs stO
  | _, _, [], _, _, ⟨rfl, _⟩ => rfl
  | _, _, _ :: _, _, _, ⟨hstep, t', _, ht', _, hrest⟩ =>
    ⟨cert_step_k_be_core hstep, t', ht', foldKOut_to_foldCoreOut hrest⟩

private lemma foldSchedOut_to_foldCoreOut {n q era : U64} :
    ∀ {st : CertStateG U64} {bs : List Block} {stO : CertStateG U64},
      FoldSchedOut n q era st bs stO → FoldCoreOut n q st bs stO
  | _, [], _, rfl => rfl
  | _, _ :: _, _, ⟨hstep, t', ht', hrest⟩ =>
    ⟨cert_step_sched_be_core hstep, t', ht', foldSchedOut_to_foldCoreOut hrest⟩

private lemma foldLockOut_to_foldCoreOut {n q : U64} :
    ∀ {st : CertStateG U64} {g : U64} {bs : List Block} {stO : CertStateG U64} {gO : U64},
      FoldLockOut n q st g bs stO gO → FoldCoreOut n q st bs stO
  | _, _, [], _, _, ⟨rfl, _⟩ => rfl
  | _, _, _ :: _, _, _, ⟨hstep, t', ht', hrest⟩ =>
    ⟨cert_step_lock_be_core hstep, t', ht', foldLockOut_to_foldCoreOut hrest⟩

/-- **Full chains (empty prefix and mode-3 duty without `N7`)**: when only `genCert` verifies,
    any attested history `bs` for `cert` is empty (`bs = []`) in all four modes, so in mode 3
    (`rosterGen 0 = 0`, `G.key_index = 0#u64`) `Mode3PrefixRosterOk n G bs rosterGen` holds
    without `N7`. -/
theorem L7b_empty_prefix_of_only_genCert
    {G : Block} {sG genCert : Hash}
    (hn : 1 ≤ n.val)
    (hN1 : cert_genesis_ok_be UB () (toBlockG G) = ok true ∧
      toModelBlock G = MoltPetit.Model.genesisBlock (hashToNat G.id) ∧
      SigOn I.CryptoInst crypto n G sG ∧
      I.CryptoInst.cert_verify crypto genCert = ok true ∧
      AttestsMode I crypto n q mode G sG genCert [])
    (hOnlyGen : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true → cert = genCert)
    (hRoster0 : mode = .Lock → rosterGen 0 = 0)
    {cert : Hash} {bs : List (Block × Hash)}
    (hVer : I.CryptoInst.cert_verify crypto cert = ok true)
    (hAtt : AttestsMode I crypto n q mode G sG cert bs) :
    bs = [] ∧ (mode = .Lock → Mode3PrefixRosterOk n G bs rosterGen) := by
  have hEq := hOnlyGen cert hVer
  subst hEq
  obtain ⟨stG, tsG, hstG, _, hAttG⟩ := hN1.2.2.2.2
  obtain ⟨stO, tsO, hstO, _, hAttO⟩ := hAtt
  rw [hstG] at hstO
  injection hstO with hStEq
  have hGenSt : stG = genesisState n.val G := by
    cases mode with
    | Plain => exact hAttG.2
    | KeyMono => obtain ⟨_, _, _, hEqG, _⟩ := hAttG; exact hEqG
    | Sched era => exact hAttG.2
    | Lock => obtain ⟨_, _, _, hEqG, _⟩ := hAttG; exact hEqG
  have hFoldCore : FoldCoreOut n q (genesisState n.val G) (bs.map Prod.fst) stO := by
    cases mode with
    | Plain => exact hAttO.2
    | KeyMono => obtain ⟨_, _, hA⟩ := hAttO; exact foldKOut_to_foldCoreOut hA.2
    | Sched era => exact foldSchedOut_to_foldCoreOut hAttO.2
    | Lock => obtain ⟨_, _, hA⟩ := hAttO; exact foldLockOut_to_foldCoreOut hA.2
  have hBsNil : bs = [] := by
    cases hBs : bs with
    | nil => rfl
    | cons p rest =>
      exfalso
      rw [hBs, List.map_cons] at hFoldCore
      obtain ⟨hstep, t', _, hrest⟩ := hFoldCore
      have hlt : (genesisState n.val G).tip_slot.val < p.1.slot.val := cert_step_core_tip_lt hstep
      have hle : p.1.slot.val ≤ stO.tip_slot.val := foldCoreOut_tip_slot_le hrest
      have hTipEq : stO.tip_slot = (genesisState n.val G).tip_slot := by rw [← hStEq, hGenSt]
      have hTipVal : stO.tip_slot.val = (genesisState n.val G).tip_slot.val :=
        congrArg UScalar.val hTipEq
      omega
  refine ⟨hBsNil, fun hm => ?_⟩
  subst hBsNil
  intro B hB
  simp only [List.map_nil, List.map_cons, List.mem_singleton] at hB
  subst hB
  rw [hN1.2.1]
  simp [MoltPetit.Model.genesisBlock, hRoster0 hm]

/-- **Full chains (deriving `CertifiedNodeRun` from `FullChainNodeRun`)**: `N0` follows from
    `N1` when only `genCert` verifies. -/
def FullChainNodeRun.toCertifiedNodeRun
    (fr : FullChainNodeRun I crypto n q delta mode rosterGen H) :
    CertifiedNodeRun I crypto n q delta mode rosterGen H :=
  { fr.toCertifiedNodeRunBase with
    hN0RecvPre := fun p s cert _ _ _ _ hVer =>
      let h := L7b_n0_of_only_genCert fr.hN1Genesis fr.hOnlyGenCert cert hVer (fr.pre p s / fr.K)
      ⟨[], h.2.1, fun _ => h.2.2⟩
    hN0RecvPost := fun p s cert _ _ _ _ hVer =>
      let h := L7b_n0_of_only_genCert fr.hN1Genesis fr.hOnlyGenCert cert hVer (fr.post p s / fr.K)
      ⟨[], h.2.1, fun _ => h.2.2⟩ }

/-- **Full chains (`Mode3PrefixDuty` without `N7`)**: on a `FullChainNodeRun`, `Mode3PrefixDuty`
    holds unconditionally without `N7`. -/
theorem FullChainNodeRun.mode3_prefix_duty
    (fr : FullChainNodeRun I crypto n q delta mode rosterGen H) :
    fr.toCertifiedNodeRun.Mode3PrefixDuty := by
  intro hm p s isPost _ _ now r_slot cands cand _ cert wsfx sc bs _ _ hVal hAtt _
  have hVer : I.CryptoInst.cert_verify crypto cert = ok true := by
    have hValD := (validate_deployed_lock_sound hVal).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcv, _⟩ := validate_deployed_sound hValD
    exact hcv
  have hE := L7b_empty_prefix_of_only_genCert fr.hn fr.hN1Genesis fr.hOnlyGenCert
    (fun h => (fr.hRosterMono h).1) hVer (by simpa [hm] using hAtt)
  exact hE.2 hm

/-- **Full-chain LIVENESS without `N0` or `N7`**. -/
theorem full_chains_liveness
    (fr : FullChainNodeRun I crypto n q delta mode rosterGen H)
    (hN4 : fr.toCertifiedNodeRun.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H →
      ¬ (rented s ∨ advBad s ∨ (fr.toCertifiedNodeRun.offlineSlot s ∨
          fr.toCertifiedNodeRun.outOfTSlot s)) →
      ∃ p : fr.Owner, fr.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧
        fr.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest
            (fun u => rented u ∨ advBad u ∨ (fr.toCertifiedNodeRun.offlineSlot u ∨
              fr.toCertifiedNodeRun.outOfTSlot u)) (s - 1)
         1 ≤ g → fr.inNet p g))
    (hPostLo : ∀ (p : fr.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * fr.K ≤ fr.post p s + fr.σ_t + 1)
    (hExpDecomp : ∀ (r_sig : Nat) (B : MoltPetit.Model.Block), r_sig ≤ H + 1 → B.slot ≤ H →
      ModeAdm I crypto n mode fr.G B → (toModelMode n.val rosterGen mode).blockFilter B →
      B ≠ toModelBlock fr.G → fr.exposed B.slot r_sig →
      (rented r_sig ∧ r_sig % n.val = B.slot % n.val) ∨ advBad B.slot)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo (fr.toCertifiedNodeRun.badSlots rented advBad) H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ fr.toCertifiedNodeRun.badSlots rented advBad t →
        ∃ (p : fr.Owner) (sb : SignedBlock) (cc_ret : CertifiedChain)
          (c_ret : MoltPetit.Model.Chain),
          fr.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧
          fr.inNet p t ∧
          fr.toCertifiedNodeRun.boxEntry p t = some sb ∧
          (∀ sc ∈ fr.sealTrace p, sc.slot = t → ∀ sb', sc.res.entry = some sb' → sb' = sb) ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ ρ ∈ fr.runs p t, ¬ ρ.isRejected) ∧
          (∃ cert suffix new_suffix,
            fr.signedPre p t = .CC cert suffix ∧
            append_signed suffix sb.block sb.sig = ok new_suffix ∧
            new_suffix ≠ .SNil ∧
            cc_ret = .CC cert new_suffix) ∧
          (∃ ρ ∈ fr.runs p t, ρ.returned = some cc_ret) ∧
          (∀ ρ ∈ fr.runs p t, ∀ cc', ρ.returned = some cc' → cc' = cc_ret) ∧
          StandsFor I crypto n q mode fr.G fr.sG cc_ret c_ret ∧
          MoltPetit.Model.validChain n.val c_ret = true ∧
          (toModelMode n.val rosterGen mode).chainCheck c_ret = true ∧
          (∀ B ∈ c_ret, (toModelMode n.val rosterGen mode).blockFilter B)) ∧
      ∀ v : fr.Owner, ∃ c : MoltPetit.Model.Chain,
        fr.toCertifiedNodeRun.NodeChain v t c ∧
        MoltPetit.Model.validChain n.val c = true ∧
        (toModelMode n.val rosterGen mode).chainCheck c = true ∧
        (∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B) ∧
        ((1 ≤ MoltPetit.Model.lastHonest (fr.toCertifiedNodeRun.badSlots rented advBad) t →
            fr.inNet v
              (MoltPetit.Model.lastHonest (fr.toCertifiedNodeRun.badSlots rented advBad) t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn
            (fr.toCertifiedNodeRun.badSlots rented advBad) 1 t) :=
  certified_liveness fr.toCertifiedNodeRun fr.mode3_prefix_duty hN4 hn4 hΔ rented advBad
    hHonestMapped hPostLo hExpDecomp hBudget

/-- **Full-chain FINALITY (same node, without `N0` or `N7`)** (the node's chain exists
    and is unique by `CertifiedNodeRun.node_chain_exists_unique`). -/
theorem full_chains_finality
    (fr : FullChainNodeRun I crypto n q delta mode rosterGen H)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo fr.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (fr.σ_t + fr.K - 1) / fr.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : fr.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {c_t c_t' : MoltPetit.Model.Chain}
    (hNC_t : fr.toCertifiedNodeRun.NodeChain v t c_t)
    (hNC_t' : fr.toCertifiedNodeRun.NodeChain v t' c_t')
    {k : Nat} (hDeep : k + n.val < c_t.length) :
    MoltPetit.Model.blockAt? c_t k = MoltPetit.Model.blockAt? c_t' k :=
  certified_finality fr.toCertifiedNodeRun fr.mode3_prefix_duty hφ hBudget hL' v ht ht'
    hNC_t hNC_t' hDeep

/-- **Full-chain FINALITY (two nodes, without `N0` or `N7`)** (each node's chain exists
    and is unique by `CertifiedNodeRun.node_chain_exists_unique`). -/
theorem full_chains_finality_cross
    (fr : FullChainNodeRun I crypto n q delta mode rosterGen H)
    {ℓ φ : Nat}
    (hφ : delta.val + 1 ≤ φ)
    (hBudget : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo fr.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (fr.σ_t + fr.K - 1) / fr.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v v' : fr.Owner) (t t' : Nat) (ht : t ≤ H) (ht' : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (hNC : fr.toCertifiedNodeRun.NodeChain v t c)
    (hNC' : fr.toCertifiedNodeRun.NodeChain v' t' c')
    {k : Nat} (hDeep : k + n.val < c.length) (hDeep' : k + n.val < c'.length) :
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k :=
  certified_finality_cross fr.toCertifiedNodeRun fr.mode3_prefix_duty hφ hBudget hL' v v' t t'
    ht ht' hNC hNC' hDeep hDeep'

end FullChains

/-! ## Rejecting-producer contradiction -/

/-- **Always-rejecting producer contradicts LIVENESS (a)**:
    In any `CertifiedNodeRun` with `1 ≤ t ≤ H`, honest producer `p` at slot `t`,
    `¬ rented t`, and `¬ advBad t`, if the producer rejects at slot `t`
    (box entry `r.boxEntry p t = none` and at least one run `ρ ∈ r.runs p t` is rejected),
    then `t` is NOT offline, NOT late, and NOT bad (`¬ r.badSlots rented advBad t`), yet the
    LIVENESS (a) conclusion (`∃ sb, r.boxEntry p t = some sb ∧ ...`) is FALSE. -/
theorem always_rejecting_contradicts_liveness_a
    {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
    {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (rented advBad : MoltPetit.Model.ByzantineSlots)
    {p : r.Owner} {t : Nat} (ht1 : 1 ≤ t) (htH : t ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p)
    (hNotRented : ¬ rented t) (hNotAdv : ¬ advBad t)
    (hRej : r.isRejected p t) :
    ¬ r.badSlots rented advBad t ∧
    ¬ (∃ (p' : r.Owner) (sb : SignedBlock) (cc_ret : CertifiedChain)
        (c_ret : MoltPetit.Model.Chain),
        r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p' ∧
        r.inNet p' t ∧
        r.boxEntry p' t = some sb ∧
        (∀ sc ∈ r.sealTrace p', sc.slot = t → ∀ sb', sc.res.entry = some sb' → sb' = sb) ∧
        SigOn I.CryptoInst crypto n sb.block sb.sig ∧
        (∀ ρ ∈ r.runs p' t, ¬ ρ.isRejected) ∧
        (∃ cert suffix new_suffix,
          r.signedPre p' t = .CC cert suffix ∧
          append_signed suffix sb.block sb.sig = ok new_suffix ∧
          new_suffix ≠ .SNil ∧
          cc_ret = .CC cert new_suffix) ∧
        (∃ ρ ∈ r.runs p' t, ρ.returned = some cc_ret) ∧
        (∀ ρ ∈ r.runs p' t, ∀ cc', ρ.returned = some cc' → cc' = cc_ret) ∧
        StandsFor I crypto n q mode r.G r.sG cc_ret c_ret ∧
        MoltPetit.Model.validChain n.val c_ret = true ∧
        (toModelMode n.val rosterGen mode).chainCheck c_ret = true ∧
        (∀ B ∈ c_ret, (toModelMode n.val rosterGen mode).blockFilter B)) := by
  refine ⟨?_, ?_⟩
  · have hNot := r.rejected_not_bad_by_itself ht1 htH hOwn hRej
    rintro (hR | hA | hO | hL)
    · exact hNotRented hR
    · exact hNotAdv hA
    · exact hNot.1 hO
    · exact hNot.2 hL
  · rintro ⟨p', sb, _, _, hOwn', _, hBox, _⟩
    rw [hOwn] at hOwn'
    injection hOwn' with hP
    subst hP
    rw [hRej.1] at hBox
    cases hBox

end Rust
