import Rust.NodeRun
import Rust.SymbolicCrypto256
import Rust.SymbolicNodeRunDefs256

/-!
# Theorem 4 with symbolic signatures and hashes: proofs

From a `SymCertNodeRun` (no log, no assumption on ids, on signing order or on held blocks) we build a
`CertifiedNodeRun` and apply the existing finality theorems. Derived, not assumed:

* C1 `SymCertNodeRun.id_inj`: two available blocks with the same id are equal;
* C2 `SymCertNodeRun.chain_order`: a parent was signed no later than its child;
* C3 `SymCertNodeRun.suffix_available_slot`, `SymCertNodeRun.history_available`: for an accepted
  pair whose suffix is held, the blocks of its suffix and certificate history are available by the
  real slot of the check.

Results: `symbolic_certified_finality`, `symbolic_certified_finality_cross`,
`symbolic_node_chain_exists_unique`, `certHistoryKnown_of_only_genCert`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit
open MoltPetit.Model (SymTerm SymEvent SymEventValid Derivable publishedBy genesisPreimage
  blockPreimage symKeyOf msgDigest256 Hash256InjOn OccPreimages256 Hash256PreimageKnowledge
  EventSignsBlock256 traceLog256 SymFormedTerm256 SymFormed256 SymSignedAtNonGen256)

/-! ## 1. The derived logs -/

/-- L1. A block is in the log of real slot `ρ` exactly if it is in the log of one of its ticks. -/
theorem mem_slotLogOf {K : Nat} (hK : 0 < K) {tickLog : MoltPetit.Model.TimedLog} {ρ : Nat}
    {B : MoltPetit.Model.Block} :
    B ∈ slotLogOf K tickLog ρ ↔ ∃ τ, τ / K = ρ ∧ B ∈ tickLog τ := by
  classical
  simp only [slotLogOf, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨τ, ⟨h1, h2⟩, h3⟩
    have hle : ρ ≤ τ / K := (Nat.le_div_iff_mul_le hK).mpr h1
    have hlt : τ / K < ρ + 1 := (Nat.div_lt_iff_lt_mul hK).mpr h2
    exact ⟨τ, by omega, h3⟩
  · rintro ⟨τ, hτ, h3⟩
    have hle : ρ ≤ τ / K := _root_.le_of_eq hτ.symm
    have hlt : τ / K < ρ + 1 := by omega
    exact ⟨τ, ⟨(Nat.le_div_iff_mul_le hK).mp hle, (Nat.div_lt_iff_lt_mul hK).mp hlt⟩, h3⟩

/-- L2. A block available at a tick is available at the real slot of that tick. -/
theorem availableAt_slot_of_tick {K : Nat} (hK : 0 < K) {tickLog : MoltPetit.Model.TimedLog}
    {G B : MoltPetit.Model.Block} {T : Nat} (h : MoltPetit.Model.AvailableAt tickLog G B T) :
    MoltPetit.Model.AvailableAt (slotLogOf K tickLog) G B (T / K) := by
  rcases h with h | ⟨τ, hτ, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ / K, Nat.div_le_div_right hτ, (mem_slotLogOf hK).mpr ⟨τ, rfl, h⟩⟩

/-- A block is in the tick log if an event of the tick signs it and it occurs. -/
theorem mem_symTickLog {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block} {sG : Hash}
    {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm} {S : Set SymTerm}
    {events : Nat → List SymEvent} {τ : Nat} {B : MoltPetit.Model.Block} :
    B ∈ symTickLog I crypto n G sG h256 sigOfHash S events τ ↔
      B ∈ traceLog256 h256 S (symKeyOf n.val) events τ ∧
        OccBlock I crypto n G sG sigOfHash S B := by
  classical
  simp only [symTickLog, Finset.mem_filter]

/-! ## 2. Occurring links -/

/-- The head input of a history is one of its inputs. -/
theorem histPreimages256_head {sigOfHash : Hash → Option SymTerm} {ps s : Hash} {b : Block}
    {rest : List (Block × Hash)} {pt : SymTerm} (h : sigOfHash ps = some pt) :
    blockPreimage (toModelBlock b) pt ∈ histPreimages256 sigOfHash ps ((b, s) :: rest) :=
  Or.inl ⟨pt, h, rfl⟩

/-- The inputs of the rest of a history are inputs of the history. -/
theorem histPreimages256_tail {sigOfHash : Hash → Option SymTerm} {ps s : Hash} {b : Block}
    {rest : List (Block × Hash)} {x : SymTerm} (h : x ∈ histPreimages256 sigOfHash s rest) :
    x ∈ histPreimages256 sigOfHash ps ((b, s) :: rest) :=
  Or.inr h

/-- The head input of a suffix is one of its inputs. -/
theorem suffixPreimages256_head {sigOfHash : Hash → Option SymTerm} {ps s : Hash} {b : Block}
    {rest : SignedChain} {pt : SymTerm} (h : sigOfHash ps = some pt) :
    blockPreimage (toModelBlock b) pt ∈ suffixPreimages256 sigOfHash ps (.SCons b s rest) :=
  Or.inl ⟨pt, h, rfl⟩

/-- The inputs of the rest of a suffix are inputs of the suffix. -/
theorem suffixPreimages256_tail {sigOfHash : Hash → Option SymTerm} {ps s : Hash} {b : Block}
    {rest : SignedChain} {x : SymTerm} (h : x ∈ suffixPreimages256 sigOfHash s rest) :
    x ∈ suffixPreimages256 sigOfHash ps (.SCons b s rest) :=
  Or.inr h

/-- A formed block other than the genesis has its hash input in `S`. -/
theorem symFormed_preimage {h256 : SymTerm → Hash} {S : Set SymTerm}
    {keyOf : MoltPetit.Model.Block → Nat × Nat} {gidSeed : Nat} {G B : MoltPetit.Model.Block}
    {idT : SymTerm} (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) (hne : B ≠ G) :
    ∃ pSig, blockPreimage B pSig ∈ S ∧ B.id = hashToNat (h256 (blockPreimage B pSig)) := by
  cases hF with
  | genesis _ _ _ => exact absurd rfl hne
  | step _ _ hS _ hId => exact ⟨_, hS, hId⟩

/-- The model genesis id is the number of the genesis hash. -/
theorem OccCrypto.genesis_id {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block}
    {sG : Hash} {gidSeed gRand : Nat} {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S) :
    (toModelBlock G).id = hashToNat (h256 (genesisPreimage gidSeed (toModelBlock G))) :=
  congrArg hashToNat hC.hG256.2

/-- The model genesis has no parent. -/
theorem OccCrypto.genesis_prev {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block}
    {sG : Hash} {gidSeed gRand : Nat} {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S) :
    (toModelBlock G).prev = none := by
  simp [toModelBlock, hC.hG256.1]

/-- L3 (key lemma). An occurring link is formed in the symbolic sense, and its signature decodes to
a signature term under the block's key on a message with the block's id as digest. -/
theorem OccLink.decoded {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block} {sG : Hash}
    {gidSeed gRand : Nat} {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S)
    {b : Block} {s : Hash} (h : OccLink I crypto n G sG sigOfHash S b s) :
    ∃ (idT msg : SymTerm) (ρ : Nat),
      SymFormedTerm256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) (toModelBlock b) idT ∧
      msgDigest256 h256 msg = some (toModelBlock b).id ∧
      sigOfHash s = some (.sig (symKeyOf n.val (toModelBlock b)).1
        (symKeyOf n.val (toModelBlock b)).2 msg ρ) := by
  induction h with
  | genesis =>
    exact ⟨_, .hash (genesisPreimage gidSeed (toModelBlock G)), gRand,
      SymFormedTerm256.genesis hC.hGS hC.genesis_prev hC.genesis_id,
      congrArg Option.some hC.genesis_id.symm, hC.hSigGT⟩
  | @step p b sp sb t _ hDec hIn hPrev hBid hSig ih =>
    obtain ⟨idP, msgP, ρP, hFP, hDigP, hDecP⟩ := ih
    have ht : t = .sig (symKeyOf n.val (toModelBlock p)).1 (symKeyOf n.val (toModelBlock p)).2
        msgP ρP := Option.some.inj (hDec.symm.trans hDecP)
    subst ht
    have hId := hC.hBlockId b sp b.id _ hDec hBid
    obtain ⟨msg, ρ, hDig, hDecB⟩ := hC.hVerify b sb _ hId hSig
    have hPrevM : (toModelBlock b).prev = some (toModelBlock p).id := by
      simp [toModelBlock, hPrev]
    exact ⟨_, msg, ρ, SymFormedTerm256.step hFP hDigP hIn hPrevM (congrArg hashToNat hId),
      hDig, hDecB⟩

/-- L4. An occurring block is formed in the sense of the existing 256-bit theorems. -/
theorem OccBlock.symFormed {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block}
    {sG : Hash} {gidSeed gRand : Nat} {h256 : SymTerm → Hash}
    {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S)
    ⦃B : MoltPetit.Model.Block⦄ (h : OccBlock I crypto n G sG sigOfHash S B) :
    SymFormed256 h256 S (symKeyOf n.val) gidSeed (toModelBlock G) B := by
  obtain ⟨b, s, rfl, hL⟩ := h
  obtain ⟨idT, _, _, hF, _⟩ := hL.decoded hC
  exact ⟨idT, hF⟩

/-- L5 (this gives C3). If the signature of an occurring block other than the genesis can be derived
from what was published by tick `R`, the block is in the tick log at or before `R`. -/
theorem OccLink.available_of_held {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block}
    {sG : Hash} {gidSeed gRand : Nat} {h256 : SymTerm → Hash}
    {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S)
    {events : Nat → List SymEvent} {R : Nat} {b : Block} {s : Hash}
    (h : OccLink I crypto n G sG sigOfHash S b s)
    (hHeld : toModelBlock b ≠ toModelBlock G → ∃ sT : SymTerm, sigOfHash s = some sT ∧
      Derivable (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) R) sT) :
    MoltPetit.Model.AvailableAt (symTickLog I crypto n G sG h256 sigOfHash S events)
      (toModelBlock G) (toModelBlock b) R := by
  classical
  by_cases hbG : toModelBlock b = toModelBlock G
  · exact Or.inl hbG
  obtain ⟨sT, hDec, hDer⟩ := hHeld hbG
  obtain ⟨idT, msg, ρ, hF, hDig, hDecB⟩ := h.decoded hC
  have hsT : sT = .sig (symKeyOf n.val (toModelBlock b)).1 (symKeyOf n.val (toModelBlock b)).2
      msg ρ := Option.some.inj (hDec.symm.trans hDecB)
  rw [hsT] at hDer
  obtain ⟨pSig, hS, hId⟩ := symFormed_preimage hF hbG
  have hSym : SymSignedAtNonGen256 h256 S (symKeyOf n.val) events gidSeed gRand
      (toModelBlock G) R (toModelBlock b) :=
    ⟨hbG, pSig, msg, ρ, hS, hId, hDig, hDer⟩
  obtain ⟨τ, hτ, hMem⟩ :=
    MoltPetit.Model.sym256_hbridge_nonGen hC.h256Inj hC.hGS hC.genesis_id hSym
  exact Or.inr ⟨τ, hτ, mem_symTickLog.mpr ⟨hMem, b, s, rfl, h⟩⟩

/-! ## 3. Received pairs consist of occurring links -/

/-- L6. The blocks of a signed history whose hash inputs are in `S` are occurring links, and its tip
is an occurring link with the certificate's tip id and tip signature. -/
theorem occLink_history {C : Type} {I : CryptoD C} {crypto : C} {n q : U64} {G : Block}
    {sG : Hash} {gidSeed gRand : Nat} {h256 : SymTerm → Hash}
    {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S) :
    ∀ (bs : List (Block × Hash)) (T : Block) (sT : Hash) (st stO : CertStateG U64) (ts : Hash),
      OccLink I crypto n G sG sigOfHash S T sT →
      st.tip_id = toHashG T.id →
      SigHist I crypto n sT bs ts →
      FoldCoreLoose n q st (bs.map Prod.fst) stO →
      histPreimages256 sigOfHash sT bs ⊆ S →
      (∀ e ∈ bs, OccLink I crypto n G sG sigOfHash S e.1 e.2) ∧
      ∃ T' : Block, OccLink I crypto n G sG sigOfHash S T' ts ∧ stO.tip_id = toHashG T'.id := by
  intro bs
  induction bs with
  | nil =>
    intro T sT st stO ts hT hst hSig hFold _
    dsimp [SigHist] at hSig
    dsimp [FoldCoreLoose] at hFold
    refine ⟨fun e he => absurd he (List.not_mem_nil), T, ?_, ?_⟩
    · rw [hSig]; exact hT
    · rw [hFold]; exact hst
  | cons e0 rest ih =>
    obtain ⟨b, s⟩ := e0
    intro T sT st stO ts hT hst hSig hFold hSub
    dsimp [List.map, FoldCoreLoose] at hFold
    obtain ⟨hstep, t', hrest⟩ := hFold
    dsimp [SigHist] at hSig
    obtain ⟨hSigb, hid, hSigRest⟩ := hSig
    obtain ⟨_, msg, ρ, _, _, hDec⟩ := hT.decoded hC
    have hb : OccLink I crypto n G sG sigOfHash S b s :=
      OccLink.step hT hDec (hSub (histPreimages256_head hDec)) (cert_step_core_be_prev hst hstep)
        hid hSigb
    obtain ⟨hAll, hTip⟩ := ih b s (stepState b t') stO ts hb rfl hSigRest
      hrest (fun x hx => hSub (histPreimages256_tail hx))
    refine ⟨fun e he => ?_, hTip⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hb
    · exact hAll e he

/-- L7. If a suffix starts at an occurring link, passes the signature and id checks, and its
signatures are held at tick `R`, then its blocks are in the tick log by `R`. -/
theorem suffix_available {C : Type} {I : CryptoD C} {crypto : C} {n : U64} {G : Block} {sG : Hash}
    {gidSeed gRand : Nat} {h256 : SymTerm → Hash} {sigOfHash : Hash → Option SymTerm}
    {S : Set SymTerm} (hC : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash S)
    {events : Nat → List SymEvent} {R : Nat} :
    ∀ (sc : SignedChain) (T : Block) (ts : Hash) (tl : Chain),
      OccLink I crypto n G sG sigOfHash S T ts →
      strip_sigs sc = ok tl →
      sigs_ok I.CryptoInst n crypto sc = ok true →
      ids_ok I crypto (some ts) sc = ok true →
      ChainLinks T.id tl →
      suffixPreimages256 sigOfHash ts sc ⊆ S →
      SymHeldRustSuffixAt sigOfHash n.val events gidSeed gRand (toModelBlock G) R sc →
      ∀ B ∈ toModelChain tl,
        MoltPetit.Model.AvailableAt (symTickLog I crypto n G sG h256 sigOfHash S events)
          (toModelBlock G) B R := by
  intro sc
  induction sc with
  | SNil =>
    intro T ts tl _ hstrip _ _ _ _ _ B hB
    rw [molt_petit.strip_sigs] at hstrip
    injection hstrip with hstrip; subst hstrip
    simp [toModelChain] at hB
  | SCons b s rest ih =>
    intro T ts tl hT hstrip hsig hids hlinks hSub hHeld B hB
    rw [molt_petit.strip_sigs] at hstrip
    obtain ⟨c, hc, hstrip⟩ := molt_petit.bind_inv hstrip
    injection hstrip with hstrip; subst hstrip
    dsimp [ChainLinks] at hlinks
    obtain ⟨hprev, hlinks_c⟩ := hlinks
    obtain ⟨hSigb, hsigr⟩ := sigs_ok_cons hsig
    rw [molt_petit.ids_ok.eq_def] at hids
    obtain ⟨id, hid, h1⟩ := molt_petit.bind_inv hids
    obtain ⟨b1, hb1, h2⟩ := molt_petit.bind_inv h1
    split at h2
    · rename_i hb1t
      rw [hb1t] at hb1
      have heq := hash_eq_sound hb1
      rw [heq] at hid
      obtain ⟨_, msg, ρ, _, _, hDec⟩ := hT.decoded hC
      have hb : OccLink I crypto n G sG sigOfHash S b s :=
        OccLink.step hT hDec (hSub (suffixPreimages256_head hDec)) hprev hid hSigb
      obtain ⟨hHb, hHr⟩ := hHeld
      rw [toModelChain_cons] at hB
      rcases List.mem_cons.mp hB with rfl | hBtl
      · exact hb.available_of_held hC hHb
      · exact ih b s c hb hc hsigr h2 hlinks_c
          (fun x hx => hSub (suffixPreimages256_tail hx)) hHr B hBtl
    · simp at h2

/-- L8. The mode's attestation gives the mode-free history: signatures, ids and the core fold. -/
theorem AttestsMode.core {C : Type} {I : CryptoD C} {crypto : C} {n q : U64} {mode : SelectMode}
    {G : Block} {sG cert : Hash} {bs : List (Block × Hash)}
    (h : AttestsMode I crypto n q mode G sG cert bs) :
    ∃ stO ts, I.cert_state crypto cert = ok stO ∧ I.cert_tip_sig crypto cert = ok ts ∧
      SigHist I crypto n sG bs ts ∧
      FoldCoreLoose n q (genesisState n.val G) (bs.map Prod.fst) stO := by
  obtain ⟨stO, ts, hst, hts, hm⟩ := h
  refine ⟨stO, ts, hst, hts, ?_⟩
  cases mode with
  | Plain => exact ⟨hm.1, foldCoreOut_to_loose hm.2⟩
  | KeyMono => obtain ⟨_, _, hA⟩ := hm; exact ⟨hA.1, foldKOut_to_core hA.2⟩
  | Sched era => exact ⟨hm.1, foldSchedOut_to_core hm.2⟩
  | Lock => obtain ⟨_, _, hA⟩ := hm; exact ⟨hA.1, foldLockOut_to_core hA.2⟩

/-! ## 4. The run -/

namespace SymCertNodeRun

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The crypto assumptions, stated with `y.S`. -/
theorem crypto_S (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    OccCrypto I crypto n y.G y.sG y.gidSeed y.gRand y.h256 y.sigOfHash y.S :=
  y.hCrypto

/-- A real slot has at least one tick. -/
theorem K_pos (y : SymCertNodeRun I crypto n q delta mode rosterGen H) : 0 < y.K := by
  have := y.hT
  omega

/-- A hash that an event signs occurs. -/
theorem event_mem_S (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    ∀ r, ∀ ev ∈ y.events r, ∀ t, ev.msg = .hash t → t ∈ y.S :=
  fun r ev hev _ ht => Or.inr (Or.inl ⟨r, ev, hev, ht⟩)

/-- A block of the slot log is in the tick log at a tick of that slot. -/
theorem mem_log (y : SymCertNodeRun I crypto n q delta mode rosterGen H) {ρ : Nat}
    {B : MoltPetit.Model.Block} :
    B ∈ y.log ρ ↔ ∃ τ, τ / y.K = ρ ∧ B ∈ y.tickLog τ :=
  mem_slotLogOf y.K_pos

/-- A block of the tick log is signed by an event of the tick and occurs. -/
theorem mem_tickLog (y : SymCertNodeRun I crypto n q delta mode rosterGen H) {τ : Nat}
    {B : MoltPetit.Model.Block} :
    B ∈ y.tickLog τ ↔ B ∈ traceLog256 y.h256 y.S (symKeyOf n.val) y.events τ ∧
      OccBlock I crypto n y.G y.sG y.sigOfHash y.S B :=
  mem_symTickLog

/-- Availability per tick gives availability per real slot. -/
theorem log_of_tick (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {B : MoltPetit.Model.Block} {T : Nat}
    (h : MoltPetit.Model.AvailableAt y.tickLog (toModelBlock y.G) B T) :
    MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B (T / y.K) :=
  availableAt_slot_of_tick y.K_pos h

/-- L9a (C2 per tick, without `SignedEver`). If an occurring block is in the tick log at `τ` and
its parent occurs or is the genesis, the parent is available in the tick log at `τ`. -/
theorem tick_parent_signed (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {τ : Nat} {B D : MoltPetit.Model.Block}
    (hB : B ∈ y.tickLog τ)
    (hAdmB : OccBlock I crypto n y.G y.sG y.sigOfHash y.S B)
    (hAdmD : D = toModelBlock y.G ∨ OccBlock I crypto n y.G y.sG y.sigOfHash y.S D)
    (hPrev : B.prev = some D.id) :
    MoltPetit.Model.AvailableAt y.tickLog (toModelBlock y.G) D τ := by
  have hC := y.crypto_S
  have hOrd := MoltPetit.Model.sym256_parent_signed hC.h256Inj y.event_mem_S hC.hGS
    ⟨hC.genesis_prev, hC.genesis_id⟩ (OccBlock.symFormed hC) y.hValidEv y.h256Pre
  rcases hOrd (y.mem_tickLog.mp hB).1 hAdmB hAdmD hPrev with h | ⟨r, hr, h⟩
  · exact Or.inl h
  · rcases hAdmD with hD | hD
    · exact Or.inl hD
    · exact Or.inr ⟨r, hr, y.mem_tickLog.mpr ⟨h, hD⟩⟩

/-- L9 (C2 per tick). The tick log contains a parent before its child. -/
theorem tick_chainOrder (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    MoltPetit.Model.ChainOrderOn (OccBlock I crypto n y.G y.sG y.sigOfHash y.S)
      y.tickLog (toModelBlock y.G) :=
  fun _ _ _ hB hAdmB _ hAdmD hPrev => y.tick_parent_signed hB hAdmB hAdmD hPrev

/-- L10. A block available in the slot log is the genesis or occurs. -/
theorem occ_of_available (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {B : MoltPetit.Model.Block} {R : Nat}
    (h : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B R) :
    B = toModelBlock y.G ∨ OccBlock I crypto n y.G y.sG y.sigOfHash y.S B := by
  rcases h with h | ⟨ρ, _, h⟩
  · exact Or.inl h
  · obtain ⟨τ, _, hτ⟩ := y.mem_log.mp h
    exact Or.inr (y.mem_tickLog.mp hτ).2

/-- An available block is signed at some tick, or is the genesis. -/
theorem signedEver_tick_of_available (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {B : MoltPetit.Model.Block} {R : Nat}
    (h : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B R) :
    MoltPetit.Model.SignedEver y.tickLog (toModelBlock y.G) B := by
  rcases h with h | ⟨ρ, _, h⟩
  · exact Or.inl h
  · obtain ⟨τ, _, hτ⟩ := y.mem_log.mp h
    exact Or.inr ⟨τ, hτ⟩

/-- L11 (C1, field `hIdInj`). Two available blocks with the same id are equal. -/
theorem id_inj (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {B B' : MoltPetit.Model.Block} {R R' : Nat}
    (hA : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B R)
    (hA' : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B' R')
    (hId : B.id = B'.id) : B = B' :=
  have hC := y.crypto_S
  MoltPetit.Model.sym256_id_inj hC.h256Inj hC.hGS ⟨hC.genesis_prev, hC.genesis_id⟩
    (OccBlock.symFormed hC) y.tickLog
    (y.signedEver_tick_of_available hA) (y.signedEver_tick_of_available hA')
    (y.occ_of_available hA) (y.occ_of_available hA') hId

/-- L12 (C2, field `hChainOrder`). A parent is available at the real slot in which its child is
signed. -/
theorem chain_order (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {ρ R : Nat} {B D : MoltPetit.Model.Block} (hB : B ∈ y.log ρ)
    (hD : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) D R)
    (hPrev : B.prev = some D.id) :
    MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) D ρ := by
  obtain ⟨τ, hτ, hBτ⟩ := y.mem_log.mp hB
  have h := y.tick_chainOrder hBτ (y.mem_tickLog.mp hBτ).2
    (y.signedEver_tick_of_available hD) (y.occ_of_available hD) hPrev
  have h2 := y.log_of_tick h
  rw [hτ] at h2
  exact h2

/-- L14 (C3 in a suffix, fields `hRecvPreSuffixAvail` and `hRecvPostSuffixAvail`). The blocks of a
kept suffix whose signatures are held at tick `T` are available at the real slot of `T`. -/
theorem suffix_available_slot (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain} {tl : Chain} {T : Nat}
    (hIn : InRecvList I crypto n q mode rosterGen y.G y.sG (.WCC cert wsfx))
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hStrip : strip_sigs sc = ok tl)
    (hAtt : AttestsMode I crypto n q mode y.G y.sG cert (y.hist cert))
    (hSubH : histPreimages256 y.sigOfHash y.sG (y.hist cert) ⊆ y.S)
    (hSubS : ∀ ts, I.cert_tip_sig crypto cert = ok ts →
      suffixPreimages256 y.sigOfHash ts sc ⊆ y.S)
    (hHeld : SymHeldRustSuffixAt y.sigOfHash n.val y.events y.gidSeed y.gRand (toModelBlock y.G) T
      sc) :
    ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B (T / y.K) := by
  intro B hB
  obtain ⟨stO, ts, hst, hts, hSig, hFold⟩ := hAtt.core
  obtain ⟨_, T', hT', hTip⟩ := occLink_history y.crypto_S (y.hist cert) y.G y.sG
    (genesisState n.val y.G) stO ts OccLink.genesis rfl hSig hFold hSubH
  obtain ⟨⟨cert', wsfx', sc', hEq, _, hBuild', hWF⟩, _⟩ := hIn
  injection hEq with hc hw
  subst hc
  subst hw
  obtain ⟨bs, c, sfx, stO', ts', outOpt, gOpt, hcc, _, hst', hts', _, hSuf⟩ := hWF
  injection hcc with hc2 hs2
  subst hc2
  subst hs2
  obtain ⟨tl', hstrip', hsigs, hids, hlink, _⟩ := hSuf
  have e1 : sc = sc' := by
    rw [hBuild] at hBuild'
    injection hBuild'
  subst e1
  have e2 : tl = tl' := by
    rw [hStrip] at hstrip'
    injection hstrip'
  subst e2
  have e3 : stO = stO' := by
    rw [hst] at hst'
    injection hst'
  subst e3
  have e4 : ts = ts' := by
    rw [hts] at hts'
    injection hts'
  subst e4
  have hLinks : ChainLinks T'.id tl := by
    rcases hlink with h | ⟨s1, tl2, sTip, h, _, _, _, hprev, hlinks, _⟩
    · rw [h]; exact trivial
    · rw [h]
      rw [hTip, hashGToNat_toHashG] at hprev
      exact chainLinks_of_toModel_linksOk tl2 hprev hlinks
  exact y.log_of_tick
    (suffix_available y.crypto_S sc T' ts tl hT' hStrip hsigs hids hLinks (hSubS ts hts) hHeld
      B hB)

/-- If a block is available at real slot `R`, its parent occurs or is the genesis, and the block
points to that parent, then the parent is available at real slot `R`. -/
theorem parent_available_slot (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {R : Nat} {B D : MoltPetit.Model.Block}
    (hB : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B R)
    (hAdmD : D = toModelBlock y.G ∨ OccBlock I crypto n y.G y.sG y.sigOfHash y.S D)
    (hPrev : B.prev = some D.id) :
    MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) D R := by
  rcases hB with rfl | ⟨ρ, hρ, hBρ⟩
  · have hG : (toModelBlock y.G).prev = none := y.crypto_S.genesis_prev
    rw [hG] at hPrev
    cases hPrev
  · obtain ⟨τ, hτ, hBτ⟩ := y.mem_log.mp hBρ
    have hDτ := y.tick_parent_signed hBτ (y.mem_tickLog.mp hBτ).2 hAdmD hPrev
    have hDρ := y.log_of_tick hDτ
    rw [hτ] at hDρ
    rcases hDρ with hG | ⟨ρ', hρ', hD'⟩
    · exact Or.inl hG
    · exact Or.inr ⟨ρ', Nat.le_trans hρ' hρ, hD'⟩

/-- The tip block of a history starting from `T`. -/
private def histTip (T : Block) : List (Block × Hash) → Block
  | [] => T
  | (b, _) :: rest => histTip b rest

private theorem history_available_aux (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {R : Nat} :
    ∀ (bs : List (Block × Hash)) (T : Block) (sT : Hash) (st stO : CertStateG U64) (ts : Hash),
      OccLink I crypto n y.G y.sG y.sigOfHash y.S T sT →
      st.tip_id = toHashG T.id →
      SigHist I crypto n sT bs ts →
      FoldCoreLoose n q st (bs.map Prod.fst) stO →
      histPreimages256 y.sigOfHash sT bs ⊆ y.S →
      stO.tip_id = toHashG (histTip T bs).id ∧
      OccLink I crypto n y.G y.sG y.sigOfHash y.S (histTip T bs) ts ∧
      (MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) (toModelBlock (histTip T bs)) R →
        MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) (toModelBlock T) R ∧
        ∀ e ∈ bs, MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) (toModelBlock e.1) R) := by
  intro bs
  induction bs with
  | nil =>
    intro T sT st stO ts hT hst hSig hFold _
    dsimp [SigHist] at hSig
    dsimp [FoldCoreLoose] at hFold
    refine ⟨?_, ?_, fun h => ⟨h, fun _ he => absurd he List.not_mem_nil⟩⟩
    · rw [hFold]; exact hst
    · rw [hSig]; exact hT
  | cons e0 rest ih =>
    obtain ⟨b, s⟩ := e0
    intro T sT st stO ts hT hst hSig hFold hSub
    dsimp [List.map, FoldCoreLoose] at hFold
    obtain ⟨hstep, t', hrest⟩ := hFold
    dsimp [SigHist] at hSig
    obtain ⟨hSigb, hid, hSigRest⟩ := hSig
    obtain ⟨_, msg, ρ, _, _, hDec⟩ := hT.decoded y.crypto_S
    have hprevB : b.prev = some T.id := cert_step_core_be_prev hst hstep
    have hb : OccLink I crypto n y.G y.sG y.sigOfHash y.S b s :=
      OccLink.step hT hDec (hSub (histPreimages256_head hDec)) hprevB hid hSigb
    obtain ⟨hTipId, hTipOcc, hBack⟩ := ih b s (stepState b t') stO ts hb rfl hSigRest
      hrest (fun x hx => hSub (histPreimages256_tail hx))
    refine ⟨hTipId, hTipOcc, fun hTipAvail => ?_⟩
    obtain ⟨hbAvail, hrestAvail⟩ := hBack hTipAvail
    have hPrevM : (toModelBlock b).prev = some (toModelBlock T).id := by
      simp [toModelBlock, hprevB]
    have hTAvail : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) (toModelBlock T) R :=
      y.parent_available_slot hbAvail (Or.inr ⟨T, sT, rfl, hT⟩) hPrevM
    refine ⟨hTAvail, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hbAvail
    · exact hrestAvail e he

/-- L13 (C3 behind a certificate, fields `hN0RecvPre` and `hN0RecvPost`). For an accepted pair
whose suffix signatures are held at tick `T`, every block behind the certificate is available at
the real slot of `T`. -/
theorem history_available (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain} {T : Nat}
    (hIn : InRecvList I crypto n q mode rosterGen y.G y.sG (.WCC cert wsfx))
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hAtt : AttestsMode I crypto n q mode y.G y.sG cert (y.hist cert))
    (hSubH : histPreimages256 y.sigOfHash y.sG (y.hist cert) ⊆ y.S)
    (hSubS : ∀ ts, I.cert_tip_sig crypto cert = ok ts →
      suffixPreimages256 y.sigOfHash ts sc ⊆ y.S)
    (hHeld : SymHeldRustSuffixAt y.sigOfHash n.val y.events y.gidSeed y.gRand (toModelBlock y.G) T
      sc) :
    ∀ B ∈ (y.G :: (y.hist cert).map Prod.fst).map toModelBlock,
      MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B (T / y.K) := by
  obtain ⟨stO, ts, hst, hts, hSig, hFold⟩ := hAtt.core
  obtain ⟨hTipId, hTipOcc, hBack⟩ := y.history_available_aux (y.hist cert) y.G y.sG
    (genesisState n.val y.G) stO ts OccLink.genesis rfl hSig hFold hSubH
  obtain ⟨cert', wsfx', sc', hEq, hNeNil, hBuild', hWF⟩ := hIn.1
  cases hEq
  have e1 : sc' = sc := Result.ok.inj (hBuild'.symm.trans hBuild)
  rw [e1] at hWF
  obtain ⟨bs, cert'', suffix'', stO', ts', outOpt, gOpt, hcc, _, hst', hts', _, hSuf⟩ := hWF
  cases hcc
  have e3 : stO' = stO := Result.ok.inj (hst'.symm.trans hst)
  rw [e3] at hSuf
  obtain ⟨tl, hStrip, _, _, hlink, _⟩ := hSuf
  have hSfxAvail := y.suffix_available_slot hIn hBuild hStrip hAtt hSubH hSubS hHeld
  have htl_ne : tl ≠ .Nil := by
    rcases hws : wsfx with _ | ⟨wb, sig, rest⟩
    · exact absurd hws hNeNil
    · have hBuild'' := hBuild
      rw [hws, build_deployed_suffix] at hBuild''
      obtain ⟨st1, _, hBuild1⟩ := molt_petit.bind_inv hBuild''
      obtain ⟨ts1, _, hBuild2⟩ := molt_petit.bind_inv hBuild1
      rw [build_signed_chain_from] at hBuild2
      obtain ⟨id1, _, hBuild3⟩ := molt_petit.bind_inv hBuild2
      obtain ⟨sc1, _, hBuild4⟩ := molt_petit.bind_inv hBuild3
      injection hBuild4 with hsc
      have hStrip'' := hStrip
      rw [← hsc, molt_petit.strip_sigs] at hStrip''
      obtain ⟨tl1, _, htl⟩ := molt_petit.bind_inv hStrip''
      injection htl with htl
      rw [← htl]
      intro h
      cases h
  rcases hlink with h | ⟨s1, tl', _, htl, _, _, _, hprev, _, _⟩
  · exact absurd h htl_ne
  · have hS1Avail : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) (toModelBlock s1)
        (T / y.K) := by
      apply hSfxAvail
      rw [htl, toModelChain_cons]
      exact List.mem_cons_self
    rw [hTipId, hashGToNat_toHashG] at hprev
    have hTipAvail : MoltPetit.Model.AvailableAt y.log (toModelBlock y.G)
        (toModelBlock (histTip y.G (y.hist cert))) (T / y.K) :=
      y.parent_available_slot hS1Avail
        (Or.inr ⟨histTip y.G (y.hist cert), ts, rfl, hTipOcc⟩) hprev
    have hAllAvail := (hBack hTipAvail).2
    intro B hB
    rw [List.map_cons] at hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact Or.inl rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hAllAvail e he

/-- L15 (custody, field `hN3`). A logged block whose slot is not exposed was sealed by its
producer's box at a tick of that real slot. That the sealed block is the logged one follows from
collision freedom. -/
theorem custody (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {ρ : Nat} {B : MoltPetit.Model.Block} (hSlot : B.slot ≤ H) (hBG : B ≠ toModelBlock y.G)
    (hB : B ∈ y.log ρ) (hAdm : ModeAdm I crypto n mode y.G B)
    (hF : (toModelMode n.val rosterGen mode).blockFilter B) (hExp : ¬ y.exposed B.slot ρ) :
    1 ≤ B.slot ∧ ∃ (p : y.Owner) (sb : SignedBlock) (τ : Nat),
      y.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (y.sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ y.sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧
        sc.tick = τ ∧ τ / y.K = ρ := by
  have hC := y.crypto_S
  obtain ⟨τ, hτ, hBτ⟩ := y.mem_log.mp hB
  obtain ⟨k, hSigns⟩ :=
    (MoltPetit.Model.mem_traceLog256_iff hC.h256Inj).mp (y.mem_tickLog.mp hBτ).1
  have hev : (y.events τ)[k] ∈ y.events τ := List.getElem_mem k.isLt
  generalize (y.events τ)[k] = ev at hSigns hev
  cases hh : ev.honest with
  | false =>
    have h := y.hForgedExposed τ ev B hev hh hSlot hBG hSigns hAdm hF
    rw [hτ] at h
    exact absurd h hExp
  | true =>
    obtain ⟨p, sc, sb, ps, t, hsc, htick, hent, hslot, hlook, hbox, hdec, hbid, hmsg⟩ :=
      y.hHonestSeal τ ev B hev hh hSlot hBG hSigns
    obtain ⟨_, pSig, hpS, hBid, hdig⟩ := hSigns
    have hid : sb.block.id = y.h256 (blockPreimage (toModelBlock sb.block) t) :=
      hC.hBlockId sb.block ps sb.block.id t hdec hbid
    have hidM : (toModelBlock sb.block).id =
        hashToNat (y.h256 (blockPreimage (toModelBlock sb.block) t)) := congrArg hashToNat hid
    rw [hmsg] at hdig
    have hdig' : hashToNat (y.h256 (blockPreimage (toModelBlock sb.block) t)) = B.id :=
      Option.some.inj hdig
    have hIn : blockPreimage (toModelBlock sb.block) t ∈ y.S := y.event_mem_S τ ev hev _ hmsg
    have hEq : toModelBlock sb.block = B :=
      MoltPetit.Model.sym256_hashed_id_inj hC.h256Inj (gidSeed := y.gidSeed)
        (Or.inr ⟨t, hIn, hidM⟩) (Or.inr ⟨pSig, hpS, hBid⟩) (hidM.trans hdig')
    have hSlotEq : sc.slot = B.slot :=
      hslot.symm.trans (congrArg MoltPetit.Model.Block.slot hEq)
    obtain ⟨h1, _, hown, _⟩ := (y.hRunSealMatch p).1 sc hsc
    rw [hSlotEq] at h1 hown hbox hlook
    exact ⟨h1, p, sb, τ, hown, hbox, hEq, sc, hsc, hSlotEq, hent, hlook, htick, hτ⟩

/-- L16. The hash inputs of the history behind a received certificate that verifies occur. -/
theorem hist_subset (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {p : y.Owner} {s : Nat} {cert : Hash} {wsfx : WireSignedChain} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hMem : .WCC cert wsfx ∈ wireCertListToList (y.recvPreWire p s) ∨
      .WCC cert wsfx ∈ wireCertListToList (y.recvPostWire p s))
    (hVer : I.CryptoInst.cert_verify crypto cert = ok true) :
    histPreimages256 y.sigOfHash y.sG (y.hist cert) ⊆ y.S :=
  fun _ ht => Or.inr (Or.inr ⟨p, s, _, hs1, hsH, hMem, cert, wsfx, rfl, Or.inl ⟨hVer, ht⟩⟩)

/-- L17. The hash inputs of a kept received suffix occur. -/
theorem suffix_subset (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {p : y.Owner} {s : Nat} {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hMem : .WCC cert wsfx ∈ wireCertListToList (y.recvPreWire p s) ∨
      .WCC cert wsfx ∈ wireCertListToList (y.recvPostWire p s))
    (hIn : InRecvList I crypto n q mode rosterGen y.G y.sG (.WCC cert wsfx))
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc)
    (ts : Hash) (hts : I.cert_tip_sig crypto cert = ok ts) :
    suffixPreimages256 y.sigOfHash ts sc ⊆ y.S :=
  fun _ ht => Or.inr (Or.inr
    ⟨p, s, _, hs1, hsH, hMem, cert, wsfx, rfl, Or.inr ⟨hIn, sc, ts, hBuild, hts, ht⟩⟩)

/-- L18. The certificate of a kept pair verifies. -/
theorem verify_of_inRecvList {G : Block} {sG cert : Hash} {wsfx : WireSignedChain}
    (hIn : InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx)) :
    I.CryptoInst.cert_verify crypto cert = ok true := by
  obtain ⟨⟨cert', wsfx', sc, hEq, _, _, bs, c, sfx, stO, ts, outOpt, gOpt, hcc, hv, _⟩, _⟩ := hIn
  injection hEq with h1 _
  injection hcc with h2 _
  rw [h1, h2]
  exact hv

/-! ## 5. The function to `CertifiedNodeRun` -/

/-- Every symbolic run gives a run of `CertifiedNodeRun`. The eight fields about signatures and
hashes are the derived log and the lemmas above; all other fields are copied. -/
noncomputable def toCertifiedNodeRun (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    CertifiedNodeRun I crypto n q delta mode rosterGen H where
  Owner := y.Owner
  ownerOf := y.ownerOf
  inNet := y.inNet
  honestNonempty := y.honestNonempty
  G := y.G
  sG := y.sG
  genCert := y.genCert
  roster := y.roster
  exposed := y.exposed
  log := y.log
  K := y.K
  σ_t := y.σ_t
  δ_t := y.δ_t
  d_net := y.d_net
  pre := y.pre
  post := y.post
  recvPreWire := y.recvPreWire
  recvPostWire := y.recvPostWire
  preStartPair := y.preStartPair
  prePair := y.prePair
  postStartPair := y.postStartPair
  postPair := y.postPair
  signedPre := y.signedPre
  runs := y.runs
  sealTrace := y.sealTrace
  hn := y.hn
  hnMax := y.hnMax
  hq := y.hq
  hHMax := y.hHMax
  hEra := y.hEra
  hRosterMono := y.hRosterMono
  hRosterLookup := y.hRosterLookup
  hT := y.hT
  hPreLo := y.hPreLo
  hPreHi := y.hPreHi
  hPostHi := y.hPostHi
  hIdInj := fun _ _ hA hA' _ _ hId => y.id_inj hA hA' hId
  hChainOrder := fun _ _ _ _ hB _ _ hD _ hPrev => y.chain_order hB hD hPrev
  hRecvCryptoTotal := y.hRecvCryptoTotal
  hRecvPreSuffixAvail := fun p s cand hs1 hsH hMem hIn cert wsfx sc tl hEq hBuild hStrip => by
    subst hEq
    have hVer := verify_of_inRecvList hIn
    exact y.suffix_available_slot hIn hBuild hStrip
      (y.hCertPre.attested p s cert wsfx hs1 hsH hMem hVer)
      (y.hist_subset hs1 hsH (Or.inl hMem) hVer)
      (y.suffix_subset hs1 hsH (Or.inl hMem) hIn hBuild)
      (y.hHeldPre p s cert wsfx sc hs1 hsH hMem hIn hBuild)
  hRecvPostSuffixAvail := fun p s cand hs1 hsH hMem hIn cert wsfx sc tl hEq hBuild hStrip => by
    subst hEq
    have hVer := verify_of_inRecvList hIn
    exact y.suffix_available_slot hIn hBuild hStrip
      (y.hCertPost.attested p s cert wsfx hs1 hsH hMem hVer)
      (y.hist_subset hs1 hsH (Or.inr hMem) hVer)
      (y.suffix_subset hs1 hsH (Or.inr hMem) hIn hBuild)
      (y.hHeldPost p s cert wsfx sc hs1 hsH hMem hIn hBuild)
  hN1Genesis := y.hN1Genesis
  hN1Start := y.hN1Start
  hN3 := fun _ _ _ hSlot hBG hB hAdm hF hExp => y.custody hSlot hBG hB hAdm hF hExp
  hN6PreUpdate := y.hN6PreUpdate
  hN6PreSelect := y.hN6PreSelect
  hN6PostUpdate := y.hN6PostUpdate
  hN6PostSelect := y.hN6PostSelect
  hN6StoredPre := y.hN6StoredPre
  hRunsSpec := y.hRunsSpec
  hRunSealMatch := y.hRunSealMatch
  hX0 := y.hX0
  hX1 := y.hX1
  hX2 := y.hX2
  hX3 := y.hX3
  hX4 := y.hX4
  hX5 := y.hX5
  hN0RecvPre := fun p s cert wsfx hs1 hsH hMem hVer =>
    have hAtt := y.hCertPre.attested p s cert wsfx hs1 hsH hMem hVer
    ⟨y.hist cert, hAtt, fun hIn => by
      obtain ⟨cert', wsfx', sc, hEq, _, hBuild, _⟩ := hIn.1
      cases hEq
      exact y.history_available hIn hBuild hAtt
        (y.hist_subset hs1 hsH (Or.inl hMem) hVer)
        (y.suffix_subset hs1 hsH (Or.inl hMem) hIn hBuild)
        (y.hHeldPre p s cert wsfx sc hs1 hsH hMem hIn hBuild)⟩
  hN0RecvPost := fun p s cert wsfx hs1 hsH hMem hVer =>
    have hAtt := y.hCertPost.attested p s cert wsfx hs1 hsH hMem hVer
    ⟨y.hist cert, hAtt, fun hIn => by
      obtain ⟨cert', wsfx', sc, hEq, _, hBuild, _⟩ := hIn.1
      cases hEq
      exact y.history_available hIn hBuild hAtt
        (y.hist_subset hs1 hsH (Or.inr hMem) hVer)
        (y.suffix_subset hs1 hsH (Or.inr hMem) hIn hBuild)
        (y.hHeldPost p s cert wsfx sc hs1 hsH hMem hIn hBuild)⟩

/-- The node chains of the symbolic run are those of the derived `CertifiedNodeRun`. -/
theorem nodeChain_iff (y : SymCertNodeRun I crypto n q delta mode rosterGen H) (v : y.Owner)
    (t : Nat) (c : MoltPetit.Model.Chain) :
    y.NodeChain v t c ↔ y.toCertifiedNodeRun.NodeChain v t c :=
  Iff.rfl

end SymCertNodeRun

/-! ## 6. Theorem 4 -/

/-- **Theorem 4, same node, symbolic form.** -/
theorem symbolic_certified_finality : thm_symbolic_certified_finality := by
  intro C I crypto n q delta mode rosterGen H y rentedAt Stolen σ ℓ_N7 p_N7 φ_N7 hN7 ℓ φ hφ hBudget
    hL v t t' ht ht' c c' hNC hNC' k hDeep
  exact certified_finality_of_N7 y.toCertifiedNodeRun hN7 hφ hBudget hL v ht ht' hNC hNC' hDeep

/-- **Theorem 4, two nodes, symbolic form.** -/
theorem symbolic_certified_finality_cross : thm_symbolic_certified_finality_cross := by
  intro C I crypto n q delta mode rosterGen H y rentedAt Stolen σ ℓ_N7 p_N7 φ_N7 hN7 ℓ φ hφ hBudget
    hL v v' t t' ht ht' c c' hNC hNC' k hDeep hDeep'
  exact certified_finality_cross_of_N7 y.toCertifiedNodeRun hN7 hφ hBudget hL v v' t t' ht ht'
    hNC hNC' hDeep hDeep'

/-- Every node has exactly one chain at every slot up to `H`. -/
theorem symbolic_node_chain_exists_unique : thm_symbolic_node_chain_exists_unique := by
  intro C I crypto n q delta mode rosterGen H y rentedAt Stolen σ ℓ_N7 p_N7 φ_N7 hN7 v t ht
  exact y.toCertifiedNodeRun.node_chain_exists_unique
    (y.toCertifiedNodeRun.mode3_prefix_duty_of_N7 hN7) v ht

/-! ## 7. Full chains: no assumption on certificates -/

/-- L19. If only the genesis certificate verifies, the certificate assumption holds with the empty
history. So for full chains nothing is assumed about the proof system. -/
theorem certHistoryKnown_of_only_genCert {C : Type} {I : CryptoD C} {crypto : C} {n q : U64}
    {mode : SelectMode} {G : Block} {sG genCert : Hash}
    (hAttG : AttestsMode I crypto n q mode G sG genCert [])
    (hOnly : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true → cert = genCert)
    (H : Nat) {Owner : Type} (recv : Owner → Nat → WireCertifiedChainList) :
    CertHistoryKnown I crypto n q mode G sG (fun _ => []) H recv where
  attested := by
    intro p s cert wsfx _ _ _ hVer
    rw [hOnly cert hVer]
    exact hAttG

/-- Attestation together with timing implies `CertHistoryKnown`. -/
theorem certHistoryKnown_of_attested_and_known_in_time {C : Type} {I : CryptoD C} {crypto : C}
    {n q : U64} {mode : SelectMode} {G : Block} {sG : Hash}
    {sigOfHash : Hash → Option SymTerm} {gidSeed gRand : Nat} {events : Nat → List SymEvent}
    {hist : Hash → List (Block × Hash)} {H : Nat} {Owner : Type} {clock : Owner → Nat → Nat}
    {recv : Owner → Nat → WireCertifiedChainList}
    (h :
      (∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
        1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recv p s) →
        I.CryptoInst.cert_verify crypto cert = ok true →
        AttestsMode I crypto n q mode G sG cert (hist cert)) ∧
      (∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
        1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recv p s) →
        I.CryptoInst.cert_verify crypto cert = ok true →
        SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) (clock p s)
          (hist cert) .SNil)) :
    CertHistoryKnown I crypto n q mode G sG hist H recv where
  attested := h.1

end Rust
