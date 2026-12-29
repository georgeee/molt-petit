import Spec.SymbolicRentNodeRun256
import Rust.SymbolicSelectTimedH
import Rust.CertRunSim
import Rust.NodeRunDefs
import Rust.NodeRun

/-!
# Symbolic signatures for a node run with a clock: lemmas

`symSigned_available` (a held signature was signed earlier), `formedLog_id_inj` (equal ids, equal
blocks), `formedLog_order` (a parent is signed before its child) and `recv_chain_available` (a
received chain was signed by the tick of receipt), all from signing events listed per tick.

`NodeRunFrame` is `CertifiedNodeRun` without its log, its exposure and the fields about them, and
`NodeRunFrame.run` puts these back.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open MoltPetit.Model (SymTerm SymEvent Derivable SymEventValid genesisPreimage blockPreimage symKeyOf
  publishedBy msgDigest256 Hash256InjOn Hash256PreimageKnowledgeH OccPreimages256H
  EventSignsBlock256 traceLog256 SymFormed256 AvailableAt TimedLog natToHash256)

/-! ## 1. Certificates -/

/-- Knowledge soundness: behind a verifying certificate there is an attested history whose hash
inputs occur in `S`. It says nothing about when anything was signed. -/
structure CertKnow {C : Type} (I : CryptoD C) (crypto : C) (n q : U64) (mode : SelectMode)
    (G : Block) (sG : Hash) (sigOfHash : Hash → Option SymTerm) (S : Set SymTerm)
    (cert : Hash) : Prop where
  /-- The attested history and its hash inputs, which occur in `S`. -/
  hCert : I.CryptoInst.cert_verify crypto cert = ok true →
    ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
      histPreimages256 sigOfHash sG bs ⊆ S

/-- A certificate history known with published signatures gives `CertKnow`. -/
theorem certKnow_of_known_in_time {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {G : Block} {sG : Hash} {sigOfHash : Hash → Option SymTerm}
    {S pub : Set SymTerm} {cert : Hash}
    (h : I.CryptoInst.cert_verify crypto cert = ok true →
      ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
        (∀ p ∈ bs, HeldIfDecoded sigOfHash pub p.2) ∧ histPreimages256 sigOfHash sG bs ⊆ S) :
    CertKnow I crypto n q mode G sG sigOfHash S cert where
  hCert := fun hv =>
    let ⟨bs, hAtt, _, hSub⟩ := h hv
    ⟨bs, hAtt, hSub⟩

/-- The existing verify rule implies the restricted one. -/
theorem RustVerify256.on {C : Type} {I : Crypto C} {crypto : C} {n : U64}
    {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm}
    (h : RustVerify256 I crypto n h256 sigOfHash) (S : Set SymTerm) :
    RustVerify256On I crypto n h256 sigOfHash S :=
  fun b s pSig _ => h b s pSig

/-! ## 2. Lemmas on signatures, hashes and the log -/

section Preimages

variable {f : Hash → Option SymTerm} {ps s : Hash} {b : Block} {p : SymTerm}

private lemma symHist_head {rest : List (Block × Hash)} (hp : f ps = some p) :
    blockPreimage (toModelBlock b) p ∈ histPreimages256 f ps ((b, s) :: rest) := by
  simp only [histPreimages256]
  exact Or.inl ⟨p, hp, rfl⟩

private lemma symHist_tail {rest : List (Block × Hash)} {t : SymTerm}
    (h : t ∈ histPreimages256 f s rest) : t ∈ histPreimages256 f ps ((b, s) :: rest) := by
  simp only [histPreimages256]
  exact Or.inr h

private lemma symSuffix_head {rest : SignedChain} (hp : f ps = some p) :
    blockPreimage (toModelBlock b) p ∈ suffixPreimages256 f ps (.SCons b s rest) := by
  simp only [suffixPreimages256]
  exact Or.inl ⟨p, hp, rfl⟩

private lemma symSuffix_tail {rest : SignedChain} {t : SymTerm}
    (h : t ∈ suffixPreimages256 f s rest) : t ∈ suffixPreimages256 f ps (.SCons b s rest) := by
  simp only [suffixPreimages256]
  exact Or.inr h

end Preimages

section Lemmas

variable {C : Type} {I : CryptoD C} {crypto : C} {n q : U64} {mode : SelectMode}
  {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm} {S pub : Set SymTerm}
  {gidSeed gRand : Nat} {G : Block} {sG : Hash} {events : Nat → List SymEvent}

/-- One link: if the parent and its signature are good and the child's id is computed from them, a
signature that verifies on the child is good. -/
theorem symSigned_step
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    {P b : Block} {sP s : Hash}
    (hP : SymSigned256 n h256 sigOfHash S gidSeed G P sP)
    (hprev : b.prev = some P.id)
    (hid : I.block_id crypto b.slot b.height b.prev (some sP) b.contents_hash b.key_index = ok b.id)
    (hSig : SigOn I.CryptoInst crypto n b s)
    (hSub : ∀ pSig, sigOfHash sP = some pSig → blockPreimage (toModelBlock b) pSig ∈ S) :
    SymSigned256 n h256 sigOfHash S gidSeed G b s := by
  obtain ⟨⟨idT, hF⟩, msg, ρ, hDig, hDec⟩ := hP
  have hbid := hBlockId b sP b.id _ hDec hid
  have hS := hSub _ hDec
  have hprev' : (toModelBlock b).prev = some (toModelBlock P).id := by
    simp [toModelBlock, hprev]
  exact ⟨⟨_, MoltPetit.Model.SymFormedTerm256.step hF hDig hS hprev' (congrArg hashToNat hbid)⟩,
    hVerify b s _ hS hbid hSig⟩

/-- Along an attested history that starts at a good pair, every block and signature is good, and so
is the tip. -/
theorem sigHist_symSigned
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S) :
    ∀ (bs : List (Block × Hash)) (T : Block) (sT : Hash) (st stO : CertStateG U64) (ts : Hash),
      SymSigned256 n h256 sigOfHash S gidSeed G T sT →
      st.tip_id = toHashG T.id →
      SigHist I crypto n sT bs ts →
      FoldCoreLoose n q st (bs.map Prod.fst) stO →
      histPreimages256 sigOfHash sT bs ⊆ S →
      (∀ p ∈ bs, SymSigned256 n h256 sigOfHash S gidSeed G p.1 p.2) ∧
      ∃ T' : Block, SymSigned256 n h256 sigOfHash S gidSeed G T' ts ∧
        stO.tip_id = toHashG T'.id := by
  intro bs
  induction bs with
  | nil =>
    intro T sT st stO ts hT hst hSig hFold _
    dsimp [SigHist] at hSig
    subst hSig
    dsimp [FoldCoreLoose] at hFold
    subst hFold
    exact ⟨fun p hp => by simp at hp, T, hT, hst⟩
  | cons bsHd rest ih =>
    obtain ⟨b, s⟩ := bsHd
    intro T sT st stO ts hT hst hSig hFold hSub
    dsimp [List.map, FoldCoreLoose] at hFold
    obtain ⟨hstep, t', hrest⟩ := hFold
    dsimp [SigHist] at hSig
    obtain ⟨hSig_b, hid, hSigRest⟩ := hSig
    have hprev := cert_step_core_be_prev hst hstep
    have hb : SymSigned256 n h256 sigOfHash S gidSeed G b s :=
      symSigned_step hBlockId hVerify hT hprev hid hSig_b fun p hp => hSub (symHist_head hp)
    obtain ⟨h1, h2⟩ := ih b s (stepState b t') stO ts hb rfl hSigRest hrest
      fun x hx => hSub (symHist_tail hx)
    refine ⟨fun p hp => ?_, h2⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hb
    · exact h1 p hp

/-- The same along a checked suffix, together with who holds the signatures. -/
theorem suffix_symSigned
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S) :
    ∀ (sc : SignedChain) (T : Block) (ts : Hash) (tl : Chain),
      SymSigned256 n h256 sigOfHash S gidSeed G T ts →
      strip_sigs sc = ok tl →
      sigs_ok I.CryptoInst n crypto sc = ok true →
      ids_ok I crypto (some ts) sc = ok true →
      ChainLinks T.id tl →
      suffixPreimages256 sigOfHash ts sc ⊆ S →
      SuffixHeld sigOfHash pub sc →
      ∀ B ∈ toModelChain tl, ∃ (b : Block) (s : Hash), toModelBlock b = B ∧
        SymSigned256 n h256 sigOfHash S gidSeed G b s ∧ HeldIfDecoded sigOfHash pub s := by
  intro sc
  induction sc with
  | SNil =>
    intro T ts tl hT hstrip hsig hids hlinks hSub hHeld B hB
    rw [strip_sigs] at hstrip
    injection hstrip with hstrip
    subst hstrip
    simp [toModelChain] at hB
  | SCons b s rest ih =>
    intro T ts tl hT hstrip hsig hids hlinks hSub hHeld B hB
    rw [strip_sigs] at hstrip
    obtain ⟨c, hc, hstrip⟩ := bind_inv hstrip
    injection hstrip with hstrip
    subst hstrip
    dsimp [ChainLinks] at hlinks
    obtain ⟨hprev, hlinks_c⟩ := hlinks
    obtain ⟨hSig_b, hsig_rest⟩ := sigs_ok_cons hsig
    dsimp only [SuffixHeld] at hHeld
    obtain ⟨hs, hHeldRest⟩ := hHeld
    rw [molt_petit.ids_ok.eq_def] at hids
    obtain ⟨id, hid, h1⟩ := bind_inv hids
    obtain ⟨b1, hb1, h2⟩ := bind_inv h1
    split at h2
    · rename_i hb1t
      rw [hb1t] at hb1
      have heq := hash_eq_sound hb1
      rw [heq] at hid
      have hb : SymSigned256 n h256 sigOfHash S gidSeed G b s :=
        symSigned_step hBlockId hVerify hT hprev hid hSig_b fun p hp => hSub (symSuffix_head hp)
      rw [toModelChain_cons] at hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨b, s, rfl, hb, hs⟩
      · exact ih b s c hb hc hsig_rest h2 hlinks_c (fun x hx => hSub (symSuffix_tail hx))
          hHeldRest B hB
    · simp at h2

/-- The genesis check and the genesis signature start every induction. -/
theorem genesis_symSigned
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hGenSig : sigOfHash sG = some (.sig (symKeyOf n.val (toModelBlock G)).1
      (symKeyOf n.val (toModelBlock G)).2 (.hash (genesisPreimage gidSeed (toModelBlock G)))
      gRand)) :
    SymSigned256 n h256 sigOfHash S gidSeed G G sG := by
  have hprev : (toModelBlock G).prev = none := by simp [toModelBlock, hG256.1]
  have hDig : msgDigest256 h256 (.hash (genesisPreimage gidSeed (toModelBlock G))) =
      some (hashToNat G.id) :=
    (congrArg (fun x => some (hashToNat x)) hG256.2).symm
  exact ⟨⟨_, MoltPetit.Model.SymFormedTerm256.genesis hGS hprev (congrArg hashToNat hG256.2)⟩,
    _, _, hDig, hGenSig⟩

/-- `sigHist_symSigned` for the attested history of a certificate, in every mode. -/
theorem attests_symSigned
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    (hGen : SymSigned256 n h256 sigOfHash S gidSeed G G sG)
    {cert : Hash} {bs : List (Block × Hash)}
    (hAtt : AttestsMode I crypto n q mode G sG cert bs)
    (hSub : histPreimages256 sigOfHash sG bs ⊆ S) :
    (∀ p ∈ bs, SymSigned256 n h256 sigOfHash S gidSeed G p.1 p.2) ∧
    ∃ (stO : CertStateG U64) (ts : Hash) (T : Block),
      I.cert_state crypto cert = ok stO ∧ I.cert_tip_sig crypto cert = ok ts ∧
      SymSigned256 n h256 sigOfHash S gidSeed G T ts ∧ stO.tip_id = toHashG T.id := by
  obtain ⟨stO, ts, hst, hts, hBody⟩ := hAtt
  have key : SigHist I crypto n sG bs ts ∧
      FoldCoreLoose n q (genesisState n.val G) (bs.map Prod.fst) stO := by
    cases mode with
    | Plain => exact ⟨hBody.1, foldCoreOut_to_loose hBody.2⟩
    | KeyMono =>
      obtain ⟨out, _, hA⟩ := hBody
      exact ⟨hA.1, foldKOut_to_core hA.2⟩
    | Sched era => exact ⟨hBody.1, foldSchedOut_to_core hBody.2⟩
    | Lock =>
      obtain ⟨gO, _, hA⟩ := hBody
      exact ⟨hA.1, foldLockOut_to_core hA.2⟩
  obtain ⟨h1, T, hT, hTid⟩ := sigHist_symSigned hBlockId hVerify bs G sG (genesisState n.val G)
    stO ts hGen rfl key.1 key.2 hSub
  exact ⟨h1, stO, ts, T, hst, hts, hT, hTid⟩

private lemma formed_preimage {keyOf : MoltPetit.Model.Block → Nat × Nat}
    {G B : MoltPetit.Model.Block} (hF : SymFormed256 h256 S keyOf gidSeed G B) (hne : B ≠ G) :
    ∃ pSig, blockPreimage B pSig ∈ S ∧ B.id = hashToNat (h256 (blockPreimage B pSig)) := by
  obtain ⟨idT, hF⟩ := hF
  cases hF with
  | genesis _ _ _ => exact absurd rfl hne
  | step _ _ hS _ hId => exact ⟨_, hS, hId⟩

/-- A block is in the log of a tick iff an event of the tick signs it and it is formed from `G`. -/
theorem mem_formedTraceLog256 {keyOf : MoltPetit.Model.Block → Nat × Nat}
    {G B : MoltPetit.Model.Block} {τ : Nat} :
    B ∈ formedTraceLog256 h256 S keyOf gidSeed G events τ ↔
      B ∈ traceLog256 h256 S keyOf events τ ∧ SymFormed256 h256 S keyOf gidSeed G B := by
  classical
  simp [formedTraceLog256, Finset.mem_filter]

/-- A good block whose signature is held at tick `R` was signed at a tick up to `R`. -/
theorem symSigned_available
    (hInj : Hash256InjOn h256 S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG : G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    {R : Nat} {b : Block} {s : Hash}
    (hb : SymSigned256 n h256 sigOfHash S gidSeed G b s)
    (hHeld : HeldIfDecoded sigOfHash
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) s) :
    AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) (toModelBlock b) R := by
  by_cases hEq : toModelBlock b = toModelBlock G
  · exact Or.inl hEq
  obtain ⟨hF, msg, ρ, hDig, hDec⟩ := hb
  obtain ⟨pSig, hp1, hp2⟩ := formed_preimage hF hEq
  have hSym : MoltPetit.Model.SymSignedAtNonGen256 h256 S (symKeyOf n.val) events gidSeed gRand
      (toModelBlock G) R (toModelBlock b) :=
    ⟨hEq, pSig, msg, ρ, hp1, hp2, hDig, hHeld _ hDec⟩
  obtain ⟨r, hr, hm⟩ :=
    MoltPetit.Model.sym256_hbridge_nonGenH hInj hGS (congrArg hashToNat hG) hSym
  exact Or.inr ⟨r, hr, mem_formedTraceLog256.mpr ⟨hm, hF⟩⟩

private lemma formed_of_available
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    {R : Nat} {B : MoltPetit.Model.Block}
    (hB : AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) B R) :
    SymFormed256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) B := by
  rcases hB with rfl | ⟨r, _, hm⟩
  · have hprev : (toModelBlock G).prev = none := by simp [toModelBlock, hG256.1]
    exact ⟨_, MoltPetit.Model.SymFormedTerm256.genesis hGS hprev (congrArg hashToNat hG256.2)⟩
  · exact (mem_formedTraceLog256.mp hm).2

/-- Logged blocks (and `G`) with equal ids are equal, because no two hash inputs that occur
collide. -/
theorem formedLog_id_inj
    (hInj : Hash256InjOn h256 S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    {R R' : Nat} {B B' : MoltPetit.Model.Block}
    (hB : AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) B R)
    (hB' : AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) B' R')
    (hId : B.id = B'.id) : B = B' := by
  obtain ⟨idT, hF⟩ := formed_of_available hGS hG256 hB
  obtain ⟨idT', hF'⟩ := formed_of_available hGS hG256 hB'
  exact (MoltPetit.Model.symFormedTerm256_id_inj hInj hF hF' hId).1

/-- A formed parent of a logged block was signed no later than the block. -/
theorem formedLog_order_formed {L : Nat}
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    {τ : Nat} {B D : MoltPetit.Model.Block} (hτ : τ ≤ L + 1)
    (hB : B ∈ formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events τ)
    (hDF : SymFormed256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) D)
    (hPrev : B.prev = some D.id) :
    AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) D τ := by
  have hprevG : (toModelBlock G).prev = none := by simp [toModelBlock, hG256.1]
  obtain ⟨hB1, hB2⟩ := mem_formedTraceLog256.mp hB
  have h : AvailableAt (traceLog256 h256 S (symKeyOf n.val) events) (toModelBlock G) D τ :=
    MoltPetit.Model.sym256_parent_signedH hInj
      (Adm := SymFormed256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G))
      (gRand := gRand) (H := L)
      hOcc hGS ⟨hprevG, congrArg hashToNat hG256.2⟩ (by intro B h; exact h) hValidEv hPre
      hτ hB1 hB2 (Or.inr hDF) hPrev
  rcases h with h | ⟨r, hr, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, mem_formedTraceLog256.mpr ⟨hm, hDF⟩⟩

/-- A logged parent of a logged block was signed no later than the block. -/
theorem formedLog_order {L : Nat}
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    {τ : Nat} {B D : MoltPetit.Model.Block} (hτ : τ ≤ L + 1)
    (hB : B ∈ formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events τ)
    (hD : AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) D (L + 1))
    (hPrev : B.prev = some D.id) :
    AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
      (toModelBlock G) D τ :=
  formedLog_order_formed hInj hOcc hGS hG256 hValidEv hPre hτ hB
    (formed_of_available hGS hG256 hD) hPrev

/-- A block is in the log of a real slot iff it was signed at one of its ticks. -/
theorem mem_slotLog {K : Nat} (hK : 0 < K) {tickLog : TimedLog} {ρ : Nat}
    {B : MoltPetit.Model.Block} :
    B ∈ slotLog K tickLog ρ ↔ ∃ τ, τ / K = ρ ∧ B ∈ tickLog τ := by
  classical
  unfold slotLog
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨τ, ⟨_, h1⟩, h2⟩
    exact ⟨τ, h1, h2⟩
  · rintro ⟨τ, h1, h2⟩
    exact ⟨τ, ⟨(Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_of_le (Nat.le_of_eq h1)), h1⟩, h2⟩

/-- The horizon covers exactly the ticks of the real slots up to `H + 1`. -/
theorem tick_le_horizon {H K τ : Nat} (hK : 1 ≤ K) :
    τ / K ≤ H + 1 ↔ τ ≤ tickHorizon H K + 1 := by
  have h1 : τ / K ≤ H + 1 ↔ τ < (H + 2) * K :=
    ⟨fun h => (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_of_le h),
      fun h => Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr h)⟩
  have h2 : 2 * K ≤ (H + 2) * K := Nat.mul_le_mul_right K (by omega)
  rw [h1]
  unfold tickHorizon
  generalize (H + 2) * K = M at h2 ⊢
  omega

/-- Copy of the private lemma `wellFormedWith_of_wellFormed_attests` of `Rust/NodeRun.lean`: a pair
that is well formed for some history is well formed for every history its certificate attests. -/
private lemma symWellFormedWith_of_attests
    (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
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

private lemma availableAt_mono_tick {L : TimedLog} {G B : MoltPetit.Model.Block} {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) (h : AvailableAt L G B r₁) : AvailableAt L G B r₂ := by
  rcases h with h | ⟨r, hr, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, Nat.le_trans hr hle, hm⟩

private lemma sigHist_available {L : Nat}
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    {R : Nat} (hRL : R ≤ L + 1) :
    ∀ (bs : List (Block × Hash)) (T : Block) (sT : Hash) (st stO : CertStateG U64) (ts : Hash),
      SymSigned256 n h256 sigOfHash S gidSeed G T sT →
      st.tip_id = toHashG T.id →
      SigHist I crypto n sT bs ts →
      FoldCoreLoose n q st (bs.map Prod.fst) stO →
      histPreimages256 sigOfHash sT bs ⊆ S →
      ∃ T' : Block, SymSigned256 n h256 sigOfHash S gidSeed G T' ts ∧
        stO.tip_id = toHashG T'.id ∧
        (AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
          (toModelBlock G) (toModelBlock T') R →
          ∀ B ∈ (T :: bs.map Prod.fst).map toModelBlock,
            AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
              (toModelBlock G) B R) := by
  intro bs
  induction bs with
  | nil =>
    intro T sT st stO ts hT hst hSig hFold _
    dsimp [SigHist] at hSig
    subst hSig
    dsimp [FoldCoreLoose] at hFold
    subst hFold
    refine ⟨T, hT, hst, fun hAvT B hB => ?_⟩
    simp only [List.map_nil, List.map_cons, List.mem_singleton] at hB
    subst hB
    exact hAvT
  | cons bsHd rest ih =>
    obtain ⟨b, s⟩ := bsHd
    intro T sT st stO ts hT hst hSig hFold hSub
    dsimp [List.map, FoldCoreLoose] at hFold
    obtain ⟨hstep, t', hrest⟩ := hFold
    dsimp [SigHist] at hSig
    obtain ⟨hSig_b, hid, hSigRest⟩ := hSig
    have hprev := cert_step_core_be_prev hst hstep
    have hb : SymSigned256 n h256 sigOfHash S gidSeed G b s :=
      symSigned_step hBlockId hVerify hT hprev hid hSig_b fun p hp => hSub (symHist_head hp)
    obtain ⟨T', hT', hTid, hAvRest⟩ := ih b s (stepState b t') stO ts hb rfl hSigRest hrest
      fun x hx => hSub (symHist_tail hx)
    refine ⟨T', hT', hTid, fun hAvT' B hB => ?_⟩
    have hAll := hAvRest hAvT'
    have hAvb : AvailableAt
        (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) (toModelBlock b) R :=
      hAll (toModelBlock b) (by simp)
    have hAvT : AvailableAt
        (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) (toModelBlock T) R := by
      have hprevM : (toModelBlock b).prev = some (toModelBlock T).id := by
        simp [toModelBlock, hprev]
      rcases hAvb with hG_eq | ⟨τ, hτR, hτb⟩
      · have hG_prev : (toModelBlock G).prev = none := by simp [toModelBlock, hG256.1]
        rw [hG_eq, hG_prev] at hprevM
        cases hprevM
      · exact availableAt_mono_tick hτR
          (formedLog_order_formed hInj hOcc hGS hG256 hValidEv hPre (Nat.le_trans hτR hRL)
            hτb hT.1 hprevM)
    rw [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB'
    · exact hAvT
    · exact hAll B hB'

private lemma attests_prefix_available {L : Nat}
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    (hGen : SymSigned256 n h256 sigOfHash S gidSeed G G sG)
    {R : Nat} (hRL : R ≤ L + 1) {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {bs : List (Block × Hash)}
    (hSfx : SuffixSym I crypto sigOfHash S
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) cert wsfx)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hAtt : AttestsMode I crypto n q mode G sG cert bs)
    (hSubBs : histPreimages256 sigOfHash sG bs ⊆ S)
    (hW : WellFormedWith I crypto n q mode G sG bs (.CC cert sc))
    (hNeNil : wsfx ≠ .WNil) :
    ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
      AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) B R := by
  obtain ⟨stO, ts, hst, hts, hBody⟩ := hAtt
  have key : SigHist I crypto n sG bs ts ∧
      FoldCoreLoose n q (genesisState n.val G) (bs.map Prod.fst) stO := by
    cases mode with
    | Plain => exact ⟨hBody.1, foldCoreOut_to_loose hBody.2⟩
    | KeyMono =>
      obtain ⟨out, _, hA⟩ := hBody
      exact ⟨hA.1, foldKOut_to_core hA.2⟩
    | Sched era => exact ⟨hBody.1, foldSchedOut_to_core hBody.2⟩
    | Lock =>
      obtain ⟨gO, _, hA⟩ := hBody
      exact ⟨hA.1, foldLockOut_to_core hA.2⟩
  obtain ⟨T', hT', hTid, hAvOfTip⟩ := sigHist_available hInj hOcc hGS hG256 hValidEv hPre
    hBlockId hVerify hRL bs G sG (genesisState n.val G) stO ts hGen rfl key.1 key.2 hSubBs
  obtain ⟨cert₁, sc₁, stO₁, ts₁, outOpt, gOpt, hcc₁, _, hst₁, hts₁, _, hSuf⟩ := hW
  injection hcc₁ with hc₁ hs₁
  subst cert₁ sc₁
  rw [hst] at hst₁
  injection hst₁ with hstEq
  subst hstEq
  rw [hts] at hts₁
  injection hts₁ with htsEq
  subst htsEq
  obtain ⟨tl, hstrip, hsig, hids, hnil, _⟩ := hSuf
  have hTlNeNil : tl ≠ .Nil := by
    cases wsfx with
    | WNil => exact absurd rfl hNeNil
    | WCons wb sig rest =>
      rw [build_deployed_suffix] at hBuild
      obtain ⟨_, _, hBuild1⟩ := bind_inv hBuild
      obtain ⟨_, _, hBuild2⟩ := bind_inv hBuild1
      rw [build_signed_chain_from] at hBuild2
      obtain ⟨_, _, hBuild3⟩ := bind_inv hBuild2
      obtain ⟨_, _, hsc⟩ := bind_inv hBuild3
      injection hsc with hsc'
      rw [← hsc', strip_sigs] at hstrip
      obtain ⟨_, _, htl⟩ := bind_inv hstrip
      injection htl with htl'
      rw [← htl']
      intro h
      cases h
  rcases hnil with h | ⟨s1, tl', sTip, h, _, _, _, hPrev, hLk, _⟩
  · exact absurd h hTlNeNil
  · subst h
    rw [hTid, hashGToNat_toHashG] at hPrev
    obtain ⟨hHeld, hSub⟩ := hSfx.hSuffix sc ts hBuild hts
    have hLinks : ChainLinks T'.id (.Cons s1 tl') :=
      chainLinks_of_toModel_linksOk tl' hPrev hLk
    obtain ⟨b, s, hbB, hb, hs⟩ :=
      suffix_symSigned hBlockId hVerify sc T' ts (.Cons s1 tl') hT' hstrip hsig hids hLinks hSub
        hHeld (toModelBlock s1) (by rw [toModelChain_cons]; exact List.mem_cons_self)
    have hAvS1 : AvailableAt
        (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) (toModelBlock s1) R := by
      rw [← hbB]
      exact symSigned_available hInj hGS hG256.2 hb hs
    have hAvT' : AvailableAt
        (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) (toModelBlock T') R := by
      have hPrevM : (toModelBlock s1).prev = some (toModelBlock T').id := hPrev
      rcases hAvS1 with hG_eq | ⟨τ, hτR, hτS1⟩
      · have hG_prev : (toModelBlock G).prev = none := by simp [toModelBlock, hG256.1]
        rw [hG_eq, hG_prev] at hPrevM
        cases hPrevM
      · exact availableAt_mono_tick hτR
          (formedLog_order_formed hInj hOcc hGS hG256 hValidEv hPre (Nat.le_trans hτR hRL)
            hτS1 hT'.1 hPrevM)
    exact hAvOfTip hAvT'

/-- The blocks behind the certificate of an accepted pair are in the log by tick `R`: the first
suffix block is logged by `R`, and the signing order steps down through the attested history. -/
theorem cert_prefix_available {L : Nat}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q) (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hGok : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    (hGen : SymSigned256 n h256 sigOfHash S gidSeed G G sG)
    {R : Nat} (hRL : R ≤ L + 1) {cert : Hash} {wsfx : WireSignedChain}
    (hSfx : SuffixSym I crypto sigOfHash S
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) cert wsfx)
    (hCk : CertKnow I crypto n q mode G sG sigOfHash S cert)
    (hver : I.CryptoInst.cert_verify crypto cert = ok true) :
    ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
      (wsfx ≠ .WNil → ∀ sc,
        build_deployed_suffix I crypto cert wsfx = ok sc →
        WellFormed I crypto n q mode G sG (.CC cert sc) →
        ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
          AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
            (toModelBlock G) B R) := by
  obtain ⟨bs, hAtt, hSub⟩ := hCk.hCert hver
  refine ⟨bs, hAtt, fun hNeNil sc hBuild hWF => ?_⟩
  have hW := symWellFormedWith_of_attests hn hq hEra hGok hSigG hWF hAtt
  exact attests_prefix_available hInj hOcc hGS hG256 hValidEv hPre hBlockId hVerify hGen hRL
    hSfx hBuild hAtt hSub hW hNeNil

/-- A received pair with a non-empty suffix that stands for some chain also stands for one whose
blocks were all signed by the tick of receipt. -/
theorem recv_good_chain {L : Nat}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q) (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hGok : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    (hGen : SymSigned256 n h256 sigOfHash S gidSeed G G sG)
    {R : Nat} (hRL : R ≤ L + 1) {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    (hNeNil : wsfx ≠ .WNil)
    (hSfx : SuffixSym I crypto sigOfHash S
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) cert wsfx)
    (hCk : CertKnow I crypto n q mode G sG sigOfHash S cert)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hWF : WellFormed I crypto n q mode G sG (.CC cert sc)) :
    ∃ (bs : List (Block × Hash)) (tl : Chain),
      strip_sigs sc = ok tl ∧
      WellFormedWith I crypto n q mode G sG bs (.CC cert sc) ∧
      ∀ B ∈ fullChain G bs tl,
        AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
          (toModelBlock G) B R := by
  have hver : I.CryptoInst.cert_verify crypto cert = ok true := by
    obtain ⟨_, cert₀, sc₀, _, _, _, _, hcc, hver, _⟩ := hWF
    injection hcc with hc hs
    rw [hc]
    exact hver
  obtain ⟨bs, hAtt, hSubBs⟩ := hCk.hCert hver
  obtain ⟨_, stO, ts, T, hst, hts, hT, hTid⟩ :=
    attests_symSigned hBlockId hVerify hGen hAtt hSubBs
  have hW := symWellFormedWith_of_attests hn hq hEra hGok hSigG hWF hAtt
  have hPref := attests_prefix_available hInj hOcc hGS hG256 hValidEv hPre hBlockId hVerify hGen
    hRL hSfx hBuild hAtt hSubBs hW hNeNil
  have hW' := hW
  obtain ⟨cert₁, sc₁, stO₁, ts₁, outOpt, gOpt, hcc₁, _, hst₁, hts₁, _, hSuf⟩ := hW'
  injection hcc₁ with hc₁ hs₁
  subst cert₁ sc₁
  rw [hst] at hst₁
  injection hst₁ with hstEq
  subst hstEq
  rw [hts] at hts₁
  injection hts₁ with htsEq
  subst htsEq
  obtain ⟨tl, hstrip, hsig, hids, hnil, _⟩ := hSuf
  obtain ⟨hHeld, hSub⟩ := hSfx.hSuffix sc ts hBuild hts
  have hLinks : ChainLinks T.id tl := by
    rcases hnil with h | ⟨s1, tl', sTip, h, _, _, _, hPrev, hLk, _⟩
    · subst h
      simp [ChainLinks]
    · subst h
      rw [hTid, hashGToNat_toHashG] at hPrev
      exact chainLinks_of_toModel_linksOk tl' hPrev hLk
  refine ⟨bs, tl, hstrip, hW, fun B hB => ?_⟩
  unfold fullChain at hB
  rcases List.mem_append.mp hB with hB | hB
  · exact hPref B hB
  · obtain ⟨b, s, hbB, hb, hs⟩ :=
      suffix_symSigned hBlockId hVerify sc T ts tl hT hstrip hsig hids hLinks hSub hHeld B hB
    subst hbB
    exact symSigned_available hInj hGS hG256.2 hb hs

/-- **The main step**: any logged chain that an accepted pair stands for was completely signed by
the tick of receipt. -/
theorem recv_chain_available {L : Nat}
    (hn : 1 ≤ n.val) (hq : quorum n = ok q) (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    (hGok : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    (hSigG : SigOn I.CryptoInst crypto n G sG)
    (hInj : Hash256InjOn h256 S)
    (hOcc : ∀ r ≤ L + 1, ∀ ev ∈ events r, ∀ t, ev.msg = .hash t → t ∈ S)
    (hGS : genesisPreimage gidSeed (toModelBlock G) ∈ S)
    (hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hValidEv : ∀ r ≤ L + 1, ∀ k : Fin (events r).length,
      SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) r k)
    (hPre : Hash256PreimageKnowledgeH h256 S events L (symKeyOf n.val) gidSeed gRand
      (toModelBlock G))
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash S)
    (hGen : SymSigned256 n h256 sigOfHash S gidSeed G G sG)
    {R : Nat} (hRL : R ≤ L + 1) {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {c : MoltPetit.Model.Chain}
    (hNeNil : wsfx ≠ .WNil)
    (hSfx : SuffixSym I crypto sigOfHash S
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) cert wsfx)
    (hCk : CertKnow I crypto n q mode G sG sigOfHash S cert)
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hSF : StandsFor I crypto n q mode G sG (.CC cert sc) c)
    (hLogged : ∀ B ∈ c, ∃ R',
      AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) B R') :
    ∀ B ∈ c,
      AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) B R := by
  have hWF : WellFormed I crypto n q mode G sG (.CC cert sc) := by
    obtain ⟨cert', sc', bs', _, hcc, _, hW', _⟩ := hSF
    rw [hcc]
    exact ⟨bs', hW'⟩
  obtain ⟨bs, tl, hstrip, hW, hAv⟩ := recv_good_chain hn hq hEra hGok hSigG hInj hOcc hGS hG256
    hValidEv hPre hBlockId hVerify hGen hRL hNeNil hSfx hCk hBuild hWF
  have hSF₂ : StandsFor I crypto n q mode G sG (.CC cert sc) (fullChain G bs tl) :=
    ⟨cert, sc, bs, tl, rfl, hstrip, hW, rfl⟩
  have key : ∀ D, (D ∈ c ∨ D ∈ fullChain G bs tl) → ∃ R₀,
      AvailableAt (formedTraceLog256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) events)
        (toModelBlock G) D R₀ := by
    rintro D (h | h)
    · exact hLogged D h
    · exact ⟨R, hAv D h⟩
  have hInjC : MoltPetit.Model.ChainsIdInjective c (fullChain G bs tl) := by
    intro B B' hB hB' hId
    obtain ⟨R₁, h₁⟩ := key B hB
    obtain ⟨R₂, h₂⟩ := key B' hB'
    exact formedLog_id_inj hInj hGS hG256 h₁ h₂ hId
  have hEq : c = fullChain G bs tl := standsFor_unique hn hq hEra hGok hSigG hInjC hSF hSF₂
  intro B hB
  rw [hEq] at hB
  exact hAv B hB

end Lemmas

/-! ## 3. The run without its log -/

/-- `CertifiedNodeRunBase` without `log`, `exposed`, `hIdInj`, `hChainOrder`,
`hRecvPreSuffixAvail`, `hRecvPostSuffixAvail` and `hN3`; each field below is copied unchanged. -/
structure NodeRunFrame {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat) where
  Owner : Type
  ownerOf : Nat → Option Owner
  inNet : Owner → Nat → Prop
  honestNonempty : Nonempty Owner
  G : Block
  sG : Hash
  genCert : Hash
  roster : RosterList
  K : Nat
  σ_t : Nat
  δ_t : Nat
  d_net : Nat
  pre : Owner → Nat → Nat
  post : Owner → Nat → Nat
  recvPreWire : Owner → Nat → WireCertifiedChainList
  recvPostWire : Owner → Nat → WireCertifiedChainList
  preStartPair : Owner → Nat → CertifiedChain
  prePair : Owner → Nat → CertifiedChain
  postStartPair : Owner → Nat → CertifiedChain
  postPair : Owner → Nat → CertifiedChain
  signedPre : Owner → Nat → CertifiedChain
  runs : Owner → Nat → List ProducerRun
  sealTrace : Owner → List SealCall
  hn : 1 ≤ n.val
  hnMax : 2 * n.val + 2 ≤ U64.max
  hq : quorum n = ok q
  hHMax : H + 1 + n.val ≤ U64.max
  hEra : ∀ era, mode = .Sched era → 0 < era.val
  hRosterMono : mode = .Lock → rosterGen 0 = 0 ∧ ∀ i j, i ≤ j → rosterGen i ≤ rosterGen j
  hRosterLookup : mode = .Lock → RosterMatches n (u64OfNat H) roster rosterGen
  hT : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → s * K ≤ pre p s + σ_t
  hPreHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → pre p s ≤ s * K + δ_t
  hPostHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvCryptoTotal : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    (∀ cand ∈ filterRosterCands n (u64OfNat (s - 1)) mode rosterGen
      (wireCertListToList (recvPreWire p s)), CryptoTotalOn I crypto n mode cand) ∧
    (∀ cand ∈ filterRosterCands n (u64OfNat s) mode rosterGen
      (wireCertListToList (recvPostWire p s)), CryptoTotalOn I crypto n mode cand)
  hN1Genesis : cert_genesis_ok_be UB () (toBlockG G) = ok true ∧
    toModelBlock G = MoltPetit.Model.genesisBlock (hashToNat G.id) ∧
    SigOn I.CryptoInst crypto n G sG ∧
    I.CryptoInst.cert_verify crypto genCert = ok true ∧
    AttestsMode I crypto n q mode G sG genCert []
  hN1Start : ∀ p : Owner, postPair p 0 = .CC genCert .SNil ∧ prePair p 0 = .CC genCert .SNil
  hN6PreUpdate : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    CertUpdate I crypto n q mode G sG (postPair p (s - 1)) (preStartPair p s)
  hN6PreSelect : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    select_node_wire_list I n delta (u64OfNat (s - 1)) mode roster crypto
      (preStartPair p s) (recvPreWire p s) = ok (prePair p s)
  hN6PostUpdate : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    CertUpdate I crypto n q mode G sG (prePair p s) (postStartPair p s)
  hN6PostSelect : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    select_node_wire_list I n delta (u64OfNat s) mode roster crypto
      (postStartPair p s) (recvPostWire p s) = ok (postPair p s)
  hN6StoredPre : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    signedPre p s = prePair p s
  hRunsSpec : ∀ (p : Owner) (s : Nat) (ρ : ProducerRun),
    1 ≤ s → s ≤ H → ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    ρ ∈ runs p s →
    match ρ.stage with
    | .beforePropose =>
        ρ.proposed = none ∧ ρ.sealedEntry = none ∧ ρ.returned = none
    | .afterPropose =>
        (∃ cert suffix, signedPre p s = .CC cert suffix ∧
          propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
            (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok ρ.proposed) ∧
        ρ.sealedEntry = none ∧ ρ.returned = none
    | .afterSeal =>
        (∃ cert suffix b, signedPre p s = .CC cert suffix ∧ ρ.proposed = some b ∧
          propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
            (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok (some b)) ∧
        ρ.returned = none
    | .afterAttach =>
        ∃ cert suffix b, signedPre p s = .CC cert suffix ∧ ρ.proposed = some b ∧
          propose_block_deployed I n (u64OfNat (MoltPetit.Model.producerForSlot n.val s))
            (u64OfNat s) mode ρ.ownKi ρ.contentsHash crypto cert suffix = ok (some b) ∧
          match ρ.sealedEntry with
          | none => ρ.returned = none
          | some entry =>
              attach_sealed_deployed I n mode crypto cert suffix entry = ok ρ.returned
  hRunSealMatch : ∀ (p : Owner),
    (∀ sc ∈ sealTrace p,
      1 ≤ sc.slot ∧ sc.slot ≤ H ∧
      ownerOf (MoltPetit.Model.producerForSlot n.val sc.slot) = some p ∧
      ∃ (ρ : ProducerRun), (runs p sc.slot)[sc.runIdx]? = some ρ ∧
        (ρ.stage = .afterSeal ∨ ρ.stage = .afterAttach) ∧
        ρ.proposed = some sc.block ∧ ρ.sealTick = sc.tick ∧
        ρ.windowOpen = sc.windowOpen ∧ ρ.sk = sc.sk ∧
        ρ.sealedEntry = sc.res.entry) ∧
    (∀ (s idx : Nat) (ρ : ProducerRun),
      1 ≤ s → s ≤ H → ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
      (runs p s)[idx]? = some ρ →
      (ρ.stage = .afterSeal ∨ ρ.stage = .afterAttach) →
      ∃! (k : Nat), ∃ sc : SealCall, (sealTrace p)[k]? = some sc ∧ sc.slot = s ∧ sc.runIdx = idx)
  hX0 : ∀ (p : Owner) (k : Nat) (sc : SealCall),
    (sealTrace p)[k]? = some sc → (k = 0 ∨ sc.isNewBox = true) → sc.storeBefore = .Empty
  hX1 : ∀ (p : Owner) (sc : SealCall), sc ∈ sealTrace p →
    seal_block I.CryptoInst n (u64OfNat (MoltPetit.Model.producerForSlot n.val sc.slot))
      sc.windowOpen sc.sk crypto sc.storeBefore sc.block = ok sc.res
  hX2 : ∀ (p : Owner) (k : Nat) (sc_prev sc : SealCall),
    (sealTrace p)[k]? = some sc_prev → (sealTrace p)[k + 1]? = some sc →
    sc.isNewBox = false → sc.storeBefore = sc_prev.res.store
  hX3 : ∀ (p : Owner) (s : Nat) (ρ : ProducerRun) (cc_ret : CertifiedChain),
    1 ≤ s → s ≤ H → ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    ρ ∈ runs p s → ρ.returned = some cc_ret →
    ∃ sb, ρ.sealedEntry = some sb ∧ boxEntryOfTrace (sealTrace p) s = some sb
  hX4 : ∀ (p : Owner) (sc : SealCall), sc ∈ sealTrace p →
    sc.windowOpen = true →
    pre p sc.slot ≤ sc.tick ∧ sc.tick ≤ pre p sc.slot + d_net ∧
    pre p sc.slot ≤ sc.slot * K + δ_t
  hX5 : ∀ (p : Owner) (k : Nat) (sc : SealCall),
    (sealTrace p)[k]? = some sc → sc.isNewBox = true →
    ∀ i < k, ∀ sc_i, (sealTrace p)[i]? = some sc_i →
      ∀ j ≥ k, ∀ sc_j, (sealTrace p)[j]? = some sc_j →
        sc_i.slot < sc_j.slot

/-- What `NodeRunFrame` leaves out: the exposure, the log per real slot, and the fields about
them. -/
structure NodeRunCrypto {C : Type} {I : CryptoD C} {crypto : C}
    {n q delta : U64} {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}
    (F : NodeRunFrame I crypto n q delta mode rosterGen H) where
  exposed : MoltPetit.Model.Exposure
  log : MoltPetit.Model.TimedLog
  hIdInj : ∀ ⦃B B' : MoltPetit.Model.Block⦄,
    MoltPetit.Model.AvailableAt log (toModelBlock F.G) B (H + 1) →
    MoltPetit.Model.AvailableAt log (toModelBlock F.G) B' (H + 1) →
    (B = toModelBlock F.G ∨ (DSigned I crypto n F.G B ∧ B.slot ≤ H)) →
    (B' = toModelBlock F.G ∨ (DSigned I crypto n F.G B' ∧ B'.slot ≤ H)) →
    B.id = B'.id → B = B'
  hChainOrder : ∀ ⦃r : Nat⦄ ⦃B C : MoltPetit.Model.Block⦄, r ≤ H + 1 →
    B ∈ log r → DSigned I crypto n F.G B → B.slot ≤ H →
    MoltPetit.Model.AvailableAt log (toModelBlock F.G) C (H + 1) →
    (C = toModelBlock F.G ∨ (DSigned I crypto n F.G C ∧ C.slot ≤ H)) →
    B.prev = some C.id → MoltPetit.Model.AvailableAt log (toModelBlock F.G) C r
  hRecvPreSuffixAvail : ∀ (p : F.Owner) (s : Nat) (cand : WireCertifiedChain),
    1 ≤ s → s ≤ H → cand ∈ wireCertListToList (F.recvPreWire p s) →
    InRecvList I crypto n q mode rosterGen F.G F.sG cand →
    ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ B ∈ toModelChain tl,
        MoltPetit.Model.AvailableAt log (toModelBlock F.G) B (F.pre p s / F.K)
  hRecvPostSuffixAvail : ∀ (p : F.Owner) (s : Nat) (cand : WireCertifiedChain),
    1 ≤ s → s ≤ H → cand ∈ wireCertListToList (F.recvPostWire p s) →
    InRecvList I crypto n q mode rosterGen F.G F.sG cand →
    ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ B ∈ toModelChain tl,
        MoltPetit.Model.AvailableAt log (toModelBlock F.G) B (F.post p s / F.K)
  hN3 : ∀ ⦃r : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r ≤ H + 1 → B.slot ≤ H →
    B ≠ toModelBlock F.G → B ∈ log r → ModeAdm I crypto n mode F.G B →
    (toModelMode n.val rosterGen mode).blockFilter B → ¬ exposed B.slot r →
    1 ≤ B.slot ∧ ∃ (p : F.Owner) (sb : SignedBlock) (τ : Nat),
      F.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (F.sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ F.sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧
        sc.tick = τ ∧ τ / F.K = r
  hN0RecvPre : ∀ (p : F.Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (F.recvPreWire p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    ∃ bs, AttestsMode I crypto n q mode F.G F.sG cert bs ∧
      (InRecvList I crypto n q mode rosterGen F.G F.sG (.WCC cert wsfx) →
        ∀ B ∈ (F.G :: bs.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt log (toModelBlock F.G) B (F.pre p s / F.K))
  hN0RecvPost : ∀ (p : F.Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (F.recvPostWire p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    ∃ bs, AttestsMode I crypto n q mode F.G F.sG cert bs ∧
      (InRecvList I crypto n q mode rosterGen F.G F.sG (.WCC cert wsfx) →
        ∀ B ∈ (F.G :: bs.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt log (toModelBlock F.G) B (F.post p s / F.K))

section Frames

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The certified run with this frame, log and exposure. -/
def NodeRunFrame.run (F : NodeRunFrame I crypto n q delta mode rosterGen H)
    (c : NodeRunCrypto F) : CertifiedNodeRun I crypto n q delta mode rosterGen H :=
  { F with
    exposed := c.exposed
    log := c.log
    hIdInj := c.hIdInj
    hChainOrder := c.hChainOrder
    hRecvPreSuffixAvail := c.hRecvPreSuffixAvail
    hRecvPostSuffixAvail := c.hRecvPostSuffixAvail
    hN3 := c.hN3
    hN0RecvPre := c.hN0RecvPre
    hN0RecvPost := c.hN0RecvPost }

/-- The frame of a certified run. -/
def CertifiedNodeRun.frame (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    NodeRunFrame I crypto n q delta mode rosterGen H :=
  { r with }

/-- The rest of a certified run. -/
def CertifiedNodeRun.cryptoPart (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    NodeRunCrypto r.frame where
  exposed := r.exposed
  log := r.log
  hIdInj := r.hIdInj
  hChainOrder := r.hChainOrder
  hRecvPreSuffixAvail := r.hRecvPreSuffixAvail
  hRecvPostSuffixAvail := r.hRecvPostSuffixAvail
  hN3 := r.hN3
  hN0RecvPre := r.hN0RecvPre
  hN0RecvPost := r.hN0RecvPost

theorem CertifiedNodeRun.frame_run (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    r.frame.run r.cryptoPart = r := rfl

variable (F : NodeRunFrame I crypto n q delta mode rosterGen H) (c c' : NodeRunCrypto F)

/-- Whether a slot is offline does not depend on the log. -/
theorem NodeRunFrame.run_offline_iff (s : Nat) :
    (F.run c).offlineSlot s ↔ (F.run c').offlineSlot s := by
  unfold CertifiedNodeRun.offlineSlot
  by_cases h : 1 ≤ s ∧ s ≤ H
  · rw [if_pos h, if_pos h]
    cases hO : F.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | none =>
      have h1 : (F.run c).ownerOf (MoltPetit.Model.producerForSlot n.val s) = none := hO
      have h2 : (F.run c').ownerOf (MoltPetit.Model.producerForSlot n.val s) = none := hO
      rw [h1, h2]
    | some p =>
      have h1 : (F.run c).ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      have h2 : (F.run c').ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      rw [h1, h2]
      exact (Iff.rfl : (F.run c).isOffline p s ↔ (F.run c').isOffline p s)
  · rw [if_neg h, if_neg h]

variable {c c'}

private lemma availableAt_mono_log {L L' : TimedLog} (hSub : ∀ ρ B, B ∈ L ρ → B ∈ L' ρ)
    {G B : MoltPetit.Model.Block} {R : Nat} (h : AvailableAt L G B R) : AvailableAt L' G B R := by
  rcases h with h | ⟨r, hr, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, hSub r B hm⟩

/-- What was delivered in time is still delivered in time when the log grows. -/
theorem NodeRunFrame.run_delivered_mono (hSub : ∀ ρ B, B ∈ c.log ρ → B ∈ c'.log ρ)
    {p : F.Owner} {s : Nat} (h : (F.run c).deliveredInTime p s) :
    (F.run c').deliveredInTime p s := by
  obtain ⟨ρ, cc, c₀, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ρ, cc, c₀, h1, h2, h3, fun B hB hs => availableAt_mono_log hSub (h4 B hB hs),
    fun v s' hs' hin hle => ?_⟩
  obtain ⟨cand, cert, wsfx, sc, bs, tl, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h5 v s' hs' hin hle
  exact ⟨cand, cert, wsfx, sc, bs, tl, a1, a2, a3, a4, a5, a6, a7,
    fun B hB => availableAt_mono_log hSub (a8 B hB), a9⟩

/-- A slot that is late in the run with the larger log is late in the other one. -/
theorem NodeRunFrame.run_outOfT_of_larger (hSub : ∀ ρ B, B ∈ c.log ρ → B ∈ c'.log ρ) {s : Nat}
    (hL : (F.run c').outOfTSlot s) : (F.run c).outOfTSlot s := by
  unfold CertifiedNodeRun.outOfTSlot at hL ⊢
  by_cases h : 1 ≤ s ∧ s ≤ H
  · rw [if_pos h] at hL
    rw [if_pos h]
    cases hO : F.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | none =>
      have h2 : (F.run c').ownerOf (MoltPetit.Model.producerForSlot n.val s) = none := hO
      rw [h2] at hL
      exact False.elim hL
    | some p =>
      have h1 : (F.run c).ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      have h2 : (F.run c').ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p := hO
      rw [h2] at hL
      rw [h1]
      have hL' : (F.run c').isLate p s := hL
      have goal : (F.run c).isLate p s :=
        ⟨hL'.1, fun h5 => hL'.2 (F.run_delivered_mono hSub h5)⟩
      exact goal
  · rw [if_neg h] at hL
    exact False.elim hL

end Frames

end Rust
