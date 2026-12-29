import Rust.RentNodeRun
import Rust.SymNodeRunDefs

/-!
# Liveness with rentals from signing events (symbolic form)

`SymTickRun` is a node run whose signatures are Dolev-Yao signing events, one list per clock tick.
The log, the exposure and the facts about signing times that `certified_rent_liveness_of_N7` asks
for follow from it (`SymTickRun.toRun`, `SymTickRun.toTickLog`):

* equal block ids mean equal blocks: from "no collision among the hash inputs that occur" (`hInj`);
* a parent is signed before its child: derived;
* a received suffix was signed before it was received: derived from the network rule `SuffixSym`;
* the history behind an accepted pair's certificate was signed before the pair was received:
  derived from the first suffix block by `SuffixSym`, knowledge soundness (`CertKnow`) and the
  signing order.

`symbolic_certified_rent_liveness_of_N7` is the conclusion of `certified_rent_liveness_of_N7` for
such a run.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open MoltPetit.Model (SymTerm SymEvent Derivable SymEventValid genesisPreimage blockPreimage symKeyOf
  publishedBy msgDigest256 Hash256InjOn Hash256PreimageKnowledgeH OccPreimages256H
  EventSignsBlock256 traceLog256 SymFormed256 AvailableAt TimedLog natToHash256)

/-! ## The run -/

/-- A timed run whose signatures are Dolev-Yao signing events, one list per clock tick. The log, the
exposure, the signing order and the signing time of the history behind accepted pairs are derived. -/
structure SymTickRun {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat)
    extends NodeRunFrame I crypto n q delta mode rosterGen H where
  /-- Seed of the genesis preimage. -/
  gidSeed : Nat
  /-- Randomness of the public genesis signature. -/
  gRand : Nat
  /-- The 256-bit hash on symbolic terms. -/
  h256 : SymTerm → Hash
  /-- The signature term behind a 256-bit string, if there is one. -/
  sigOfHash : Hash → Option SymTerm
  /-- Hash inputs that occurred without being an event message. The set is free. Together
  with the genesis preimage and the event messages (`tickOcc`) it must cover the inputs that
  `hNetPre`, `hNetPost`, `hCertPre` and `hCertPost` name. `hInj`, `hPre`, `hVerify` and `hCustody`
  also speak about the inputs in it. -/
  extra : Set SymTerm
  /-- The signing events of each tick, in order. -/
  events : Nat → List SymEvent
  /-- `canSign s τ`: someone other than the honest producer of `s` can sign for `s` at tick `τ`. -/
  canSign : Nat → Nat → Prop
  /-- The genesis id is the hash of the genesis fields. -/
  hG256 : G.prev = none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G))
  /-- The genesis signature is the public signature on the genesis id, with randomness `gRand`. -/
  hGenSig : sigOfHash sG = some (.sig (symKeyOf n.val (toModelBlock G)).1
    (symKeyOf n.val (toModelBlock G)).2 (.hash (genesisPreimage gidSeed (toModelBlock G))) gRand)
  /-- `block_id` hashes the block's fields and the parent signature. -/
  hBlockId : RustBlockId256 I crypto h256 sigOfHash
  /-- A signature that verifies on a hashed block is a signature term on its id. So one signature
  string is valid for at most one key and one message, also when the signer is dishonest.
  Unforgeability alone does not say this. -/
  hVerify : RustVerify256On I.CryptoInst crypto n h256 sigOfHash
    (tickOcc H K events gidSeed G extra)
  /-- No collision among the hash inputs that occur. -/
  hInj : Hash256InjOn h256 (tickOcc H K events gidSeed G extra)
  /-- Whoever signs raw bytes equal to the hash of an occurring input could compute that hash. -/
  hPre : Hash256PreimageKnowledgeH h256 (tickOcc H K events gidSeed G extra) events
    (tickHorizon H K) (symKeyOf n.val) gidSeed gRand (toModelBlock G)
  /-- Every signed message was derivable from what was published before. -/
  hValidEv : ∀ τ ≤ tickHorizon H K + 1, ∀ k : Fin (events τ).length,
    SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) τ k
  /-- Every signature in a suffix received before slot `s` that decodes to a signature term was
  derivable by tick `pre p s`, and the hash input of every suffix block whose parent signature
  decodes is one of the inputs that occur. Other bytes are free. -/
  hNetPre : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (recvPreWire p s) →
    SuffixSym I crypto sigOfHash (tickOcc H K events gidSeed G extra)
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) (pre p s)) cert wsfx
  /-- The same for suffixes received during slot `s`, with tick `post p s`. -/
  hNetPost : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (recvPostWire p s) →
    SuffixSym I crypto sigOfHash (tickOcc H K events gidSeed G extra)
      (publishedBy events (symKeyOf n.val) gidSeed gRand (toModelBlock G) (post p s)) cert wsfx
  /-- Certificate assumption (knowledge soundness) for certificates received before slot `s`: the
  prover knew an attested history whose hash inputs occur in the run. -/
  hCertPre : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (recvPreWire p s) →
    CertKnow I crypto n q mode G sG sigOfHash (tickOcc H K events gidSeed G extra) cert
  /-- Certificate assumption (knowledge soundness) for certificates received during slot `s`. -/
  hCertPost : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (recvPostWire p s) →
    CertKnow I crypto n q mode G sG sigOfHash (tickOcc H K events gidSeed G extra) cert
  /-- Custody per event: an event that is not honest needs a producer that is not honest or a key
  that others can use at that tick, and an honest event is the producer's box entry sealed at that
  tick. -/
  hCustody : ∀ (τ : Nat) (k : Fin (events τ).length) (B : MoltPetit.Model.Block),
    τ / K ≤ H + 1 → B.slot ≤ H → B ≠ toModelBlock G →
    EventSignsBlock256 h256 (tickOcc H K events gidSeed G extra) (symKeyOf n.val) (events τ)[k] B →
    SymFormed256 h256 (tickOcc H K events gidSeed G extra) (symKeyOf n.val) gidSeed
      (toModelBlock G) B →
    ModeAdm I crypto n mode G B → (toModelMode n.val rosterGen mode).blockFilter B →
    ((events τ)[k].honest = false →
      ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = none ∨ canSign B.slot τ) ∧
    ((events τ)[k].honest = true →
      1 ≤ B.slot ∧ ∃ (p : Owner) (sb : SignedBlock),
        ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
        boxEntryOfTrace (sealTrace p) B.slot = some sb ∧
        toModelBlock sb.block = B ∧
        ∃ sc ∈ sealTrace p,
          sc.slot = B.slot ∧ sc.res.entry = some sb ∧
          seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧ sc.tick = τ)

namespace SymTickRun

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The hash inputs that occur in the run. -/
def S (R : SymTickRun I crypto n q delta mode rosterGen H) : Set SymTerm :=
  tickOcc H R.K R.events R.gidSeed R.G R.extra

/-- The derived tick log: the formed blocks signed by the events of each tick. -/
noncomputable def tickLog (R : SymTickRun I crypto n q delta mode rosterGen H) : TimedLog :=
  formedTraceLog256 R.h256 R.S (symKeyOf n.val) R.gidSeed (toModelBlock R.G) R.events

/-- The derived exposure: the producer is not honest, or someone else can sign at a tick of the real
slot. -/
def exposed (R : SymTickRun I crypto n q delta mode rosterGen H) : MoltPetit.Model.Exposure :=
  fun s ρ => R.ownerOf (MoltPetit.Model.producerForSlot n.val s) = none ∨
    ∃ τ, τ / R.K = ρ ∧ R.canSign s τ

variable (R : SymTickRun I crypto n q delta mode rosterGen H)

/-! ## Facts about the run -/

private lemma K_pos : 0 < R.K := by
  have := R.hT
  omega

private lemma mem_S {t : SymTerm} : t ∈ R.S ↔ t = genesisPreimage R.gidSeed (toModelBlock R.G) ∨
    (∃ r ≤ tickHorizon H R.K + 1, ∃ ev ∈ R.events r, ev.msg = .hash t) ∨ t ∈ R.extra := Iff.rfl

private lemma hGS : genesisPreimage R.gidSeed (toModelBlock R.G) ∈ R.S :=
  R.mem_S.mpr (Or.inl rfl)

private lemma hOcc : ∀ r ≤ tickHorizon H R.K + 1, ∀ ev ∈ R.events r, ∀ t,
    ev.msg = .hash t → t ∈ R.S :=
  fun r hr ev hev _ ht => R.mem_S.mpr (Or.inr (Or.inl ⟨r, hr, ev, hev, ht⟩))

private lemma hGen : SymSigned256 n R.h256 R.sigOfHash R.S R.gidSeed R.G R.G R.sG :=
  genesis_symSigned R.hGS R.hG256 R.hGenSig

private lemma slot_of_tick {B : MoltPetit.Model.Block} {τ : Nat}
    (h : AvailableAt R.tickLog (toModelBlock R.G) B τ) :
    AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B (τ / R.K) := by
  rcases h with h | ⟨r, hr, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨r / R.K, Nat.div_le_div_right hr, (mem_slotLog R.K_pos).mpr ⟨r, rfl, hm⟩⟩

private lemma tick_of_slot {B : MoltPetit.Model.Block}
    (h : AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B (H + 1)) :
    AvailableAt R.tickLog (toModelBlock R.G) B (tickHorizon H R.K + 1) := by
  rcases h with h | ⟨ρ, hρ, hm⟩
  · exact Or.inl h
  · obtain ⟨τ, hτρ, hτ⟩ := (mem_slotLog R.K_pos).mp hm
    subst hτρ
    exact Or.inr ⟨τ, (tick_le_horizon R.K_pos).mp hρ, hτ⟩

private lemma tick_of_slot_any {B : MoltPetit.Model.Block} {ρ₀ : Nat}
    (h : AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B ρ₀) :
    ∃ R', AvailableAt R.tickLog (toModelBlock R.G) B R' := by
  rcases h with h | ⟨ρ, _, hm⟩
  · exact ⟨0, Or.inl h⟩
  · obtain ⟨τ, _, hτ⟩ := (mem_slotLog R.K_pos).mp hm
    exact ⟨τ, Or.inr ⟨τ, Nat.le_refl τ, hτ⟩⟩

/-- Blocks of the run with equal ids are equal. -/
theorem id_inj {B B' : MoltPetit.Model.Block}
    (hB : AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B (H + 1))
    (hB' : AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B' (H + 1))
    (hId : B.id = B'.id) : B = B' :=
  formedLog_id_inj (S := R.S) R.hInj R.hGS R.hG256 (R.tick_of_slot hB) (R.tick_of_slot hB') hId

/-- A parent in the log was signed no later than its child. -/
theorem order {τ : Nat} {B D : MoltPetit.Model.Block} (hτ : τ / R.K ≤ H + 1)
    (hB : B ∈ R.tickLog τ)
    (hD : AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) D (H + 1))
    (hPrev : B.prev = some D.id) : AvailableAt R.tickLog (toModelBlock R.G) D τ :=
  formedLog_order (S := R.S) (L := tickHorizon H R.K) R.hInj R.hOcc R.hGS R.hG256 R.hValidEv
    R.hPre ((tick_le_horizon R.K_pos).mp hτ) hB (R.tick_of_slot hD) hPrev

/-- A block signed at a tick at which only the honest producer can sign is the producer's box entry,
sealed at that tick. -/
theorem tick_custody {τ : Nat} {B : MoltPetit.Model.Block} (hτ : τ / R.K ≤ H + 1)
    (hBs : B.slot ≤ H) (hne : B ≠ toModelBlock R.G) (hB : B ∈ R.tickLog τ)
    (hAdm : ModeAdm I crypto n mode R.G B)
    (hFil : (toModelMode n.val rosterGen mode).blockFilter B)
    (hOwn : R.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) ≠ none)
    (hCan : ¬ R.canSign B.slot τ) :
    1 ≤ B.slot ∧ ∃ (p : R.Owner) (sb : SignedBlock),
      R.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (R.sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ R.sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧ sc.tick = τ := by
  have hB' : B ∈ formedTraceLog256 R.h256 R.S (symKeyOf n.val) R.gidSeed (toModelBlock R.G)
      R.events τ := hB
  obtain ⟨hT, hF⟩ := mem_formedTraceLog256.mp hB'
  have hInj : Hash256InjOn R.h256 R.S := R.hInj
  obtain ⟨k, hk⟩ := (MoltPetit.Model.mem_traceLog256_iff hInj).mp hT
  obtain ⟨c1, c2⟩ := R.hCustody τ k B hτ hBs hne hk hF hAdm hFil
  cases h : (R.events τ)[k].honest with
  | false =>
    rcases c1 h with h' | h'
    · exact absurd h' hOwn
    · exact absurd h' hCan
  | true => exact c2 h

private lemma slot_custody {ρ : Nat} {B : MoltPetit.Model.Block} (hρ : ρ ≤ H + 1)
    (hBs : B.slot ≤ H) (hne : B ≠ toModelBlock R.G) (hB : B ∈ slotLog R.K R.tickLog ρ)
    (hAdm : ModeAdm I crypto n mode R.G B)
    (hFil : (toModelMode n.val rosterGen mode).blockFilter B)
    (hNot : ¬ R.exposed B.slot ρ) :
    1 ≤ B.slot ∧ ∃ (p : R.Owner) (sb : SignedBlock) (τ : Nat),
      R.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (R.sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ R.sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧
        sc.tick = τ ∧ τ / R.K = ρ := by
  obtain ⟨τ, hτρ, hτ⟩ := (mem_slotLog R.K_pos).mp hB
  have hτ' : τ / R.K ≤ H + 1 := by rw [hτρ]; exact hρ
  obtain ⟨h1, p, sb, h2, h3, h4, sc, h5, h6, h7, h8, h9⟩ :=
    R.tick_custody hτ' hBs hne hτ hAdm hFil (fun h => hNot (Or.inl h))
      (fun h => hNot (Or.inr ⟨τ, hτρ, h⟩))
  exact ⟨h1, p, sb, τ, h2, h3, h4, sc, h5, h6, h7, h8, h9, hτρ⟩

private lemma pre_le_horizon {p : R.Owner} {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ H) :
    R.pre p s ≤ tickHorizon H R.K + 1 := by
  have hPre := R.hPreHi p s h1 h2
  have hT := R.hT
  have hsK : s * R.K ≤ H * R.K := Nat.mul_le_mul_right R.K h2
  have hH1 : (H + 1) * R.K = H * R.K + R.K := Nat.succ_mul H R.K
  have hH2 : (H + 2) * R.K = (H + 1) * R.K + R.K := Nat.succ_mul (H + 1) R.K
  unfold tickHorizon
  omega

private lemma post_le_horizon {p : R.Owner} {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ H) :
    R.post p s ≤ tickHorizon H R.K + 1 := by
  have hPost := R.hPostHi p s h1 h2
  have hT := R.hT
  have hsK : (s + 1) * R.K ≤ (H + 1) * R.K := Nat.mul_le_mul_right R.K (Nat.succ_le_succ h2)
  have hH1 : (H + 1) * R.K = H * R.K + R.K := Nat.succ_mul H R.K
  have hH2 : (H + 2) * R.K = (H + 1) * R.K + R.K := Nat.succ_mul (H + 1) R.K
  unfold tickHorizon
  omega

private lemma suffix_avail {T : Nat} {cand : WireCertifiedChain} {cert : Hash}
    {wsfx : WireSignedChain} {sc : SignedChain} {tl : Chain}
    (hT : T ≤ tickHorizon H R.K + 1)
    (hSfx : SuffixSym I crypto R.sigOfHash R.S
      (publishedBy R.events (symKeyOf n.val) R.gidSeed R.gRand (toModelBlock R.G) T) cert wsfx)
    (hCk : CertKnow I crypto n q mode R.G R.sG R.sigOfHash R.S cert)
    (hIn : InRecvList I crypto n q mode rosterGen R.G R.sG cand)
    (hcand : cand = .WCC cert wsfx)
    (hb : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hs : strip_sigs sc = ok tl) :
    ∀ B ∈ toModelChain tl,
      AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B (T / R.K) := by
  subst hcand
  obtain ⟨⟨cert', wsfx', sc', hc, hNeNil, hb', hWF⟩, _⟩ := hIn
  injection hc with hc1 hc2
  subst cert' wsfx'
  rw [hb] at hb'
  injection hb' with hsc
  subst hsc
  obtain ⟨bs, tl', hs', _, hAv⟩ := recv_good_chain (S := R.S) (L := tickHorizon H R.K)
    R.hn R.hq R.hEra R.hN1Genesis.1 R.hN1Genesis.2.2.1 R.hInj R.hOcc R.hGS R.hG256
    R.hValidEv R.hPre R.hBlockId R.hVerify R.hGen hT hNeNil hSfx hCk hb hWF
  rw [hs] at hs'
  injection hs' with htl
  subst htl
  intro B hB
  exact R.slot_of_tick (hAv B (by unfold fullChain; exact List.mem_append_right _ hB))

private lemma cert_avail {T : Nat} {cert : Hash} {wsfx : WireSignedChain}
    (hT : T ≤ tickHorizon H R.K + 1)
    (hSfx : SuffixSym I crypto R.sigOfHash R.S
      (publishedBy R.events (symKeyOf n.val) R.gidSeed R.gRand (toModelBlock R.G) T) cert wsfx)
    (hCk : CertKnow I crypto n q mode R.G R.sG R.sigOfHash R.S cert)
    (hver : I.CryptoInst.cert_verify crypto cert = ok true) :
    ∃ bs, AttestsMode I crypto n q mode R.G R.sG cert bs ∧
      (InRecvList I crypto n q mode rosterGen R.G R.sG (.WCC cert wsfx) →
        ∀ B ∈ (R.G :: bs.map Prod.fst).map toModelBlock,
          AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B (T / R.K)) := by
  obtain ⟨bs, hAtt, hAv⟩ := cert_prefix_available (S := R.S) (L := tickHorizon H R.K)
    R.hn R.hq R.hEra R.hN1Genesis.1 R.hN1Genesis.2.2.1 R.hInj R.hOcc R.hGS R.hG256
    R.hValidEv R.hPre R.hBlockId R.hVerify R.hGen hT hSfx hCk hver
  refine ⟨bs, hAtt, fun hIn B hB => ?_⟩
  obtain ⟨⟨cert', wsfx', sc, hc, hNeNil, hBuild, hWF⟩, _⟩ := hIn
  injection hc with hc1 hc2
  subst cert' wsfx'
  exact R.slot_of_tick (hAv hNeNil sc hBuild hWF B hB)

private lemma chain_avail {T ρ₀ : Nat} {cert : Hash} {wsfx : WireSignedChain} {sc : SignedChain}
    {c : MoltPetit.Model.Chain}
    (hT : T ≤ tickHorizon H R.K + 1)
    (hIn : InRecvList I crypto n q mode rosterGen R.G R.sG (.WCC cert wsfx))
    (hSfx : SuffixSym I crypto R.sigOfHash R.S
      (publishedBy R.events (symKeyOf n.val) R.gidSeed R.gRand (toModelBlock R.G) T) cert wsfx)
    (hCk : CertKnow I crypto n q mode R.G R.sG R.sigOfHash R.S cert)
    (hb : build_deployed_suffix I crypto cert wsfx = ok sc)
    (hSF : StandsFor I crypto n q mode R.G R.sG (.CC cert sc) c)
    (hAv : ∀ B ∈ c, AvailableAt (slotLog R.K R.tickLog) (toModelBlock R.G) B ρ₀) :
    ∀ B ∈ c, AvailableAt R.tickLog (toModelBlock R.G) B T := by
  obtain ⟨⟨cert', wsfx', _, hc, hNeNil, _⟩, _⟩ := hIn
  injection hc with hc1 hc2
  subst cert' wsfx'
  exact recv_chain_available (S := R.S) (L := tickHorizon H R.K)
    R.hn R.hq R.hEra R.hN1Genesis.1 R.hN1Genesis.2.2.1 R.hInj R.hOcc R.hGS R.hG256
    R.hValidEv R.hPre R.hBlockId R.hVerify R.hGen hT hNeNil hSfx hCk hb hSF
    fun B hB => R.tick_of_slot_any (hAv B hB)

/-! ## The certified run and its tick data -/

/-- The derived log per real slot and exposure, with the fields about them. -/
noncomputable def cryptoPart : NodeRunCrypto R.toNodeRunFrame where
  exposed := R.exposed
  log := slotLog R.K R.tickLog
  hIdInj := by
    intro B B' hB hB' _ _ hId
    exact R.id_inj hB hB' hId
  hChainOrder := by
    intro ρ B D hρ hB _ _ hD _ hPrev
    obtain ⟨τ, hτρ, hτ⟩ := (mem_slotLog R.K_pos).mp hB
    subst hτρ
    exact R.slot_of_tick (R.order hρ hτ hD hPrev)
  hRecvPreSuffixAvail := by
    intro p s cand h1 h2 hm hIn cert wsfx sc tl hcand hb hs
    have hm' : .WCC cert wsfx ∈ wireCertListToList (R.recvPreWire p s) := by
      rw [← hcand]; exact hm
    exact R.suffix_avail (R.pre_le_horizon h1 h2) (R.hNetPre p s cert wsfx h1 h2 hm')
      (R.hCertPre p s cert wsfx h1 h2 hm') hIn hcand hb hs
  hRecvPostSuffixAvail := by
    intro p s cand h1 h2 hm hIn cert wsfx sc tl hcand hb hs
    have hm' : .WCC cert wsfx ∈ wireCertListToList (R.recvPostWire p s) := by
      rw [← hcand]; exact hm
    exact R.suffix_avail (R.post_le_horizon h1 h2) (R.hNetPost p s cert wsfx h1 h2 hm')
      (R.hCertPost p s cert wsfx h1 h2 hm') hIn hcand hb hs
  hN3 := by
    intro ρ B hρ hBs hne hB hAdm hFil hNot
    exact R.slot_custody hρ hBs hne hB hAdm hFil hNot
  hN0RecvPre := by
    intro p s cert wsfx h1 h2 hm hver
    exact R.cert_avail (R.pre_le_horizon h1 h2) (R.hNetPre p s cert wsfx h1 h2 hm)
      (R.hCertPre p s cert wsfx h1 h2 hm) hver
  hN0RecvPost := by
    intro p s cert wsfx h1 h2 hm hver
    exact R.cert_avail (R.post_le_horizon h1 h2) (R.hNetPost p s cert wsfx h1 h2 hm)
      (R.hCertPost p s cert wsfx h1 h2 hm) hver

/-- The certified run of `Rust/NodeRunDefs.lean`, with the derived log and exposure. -/
noncomputable def toRun : CertifiedNodeRun I crypto n q delta mode rosterGen H :=
  R.toNodeRunFrame.run R.cryptoPart

/-- The tick data of `certified_rent_liveness_of_N7`, with every field derived. -/
noncomputable def toTickLog : R.toRun.TickLog where
  tickLog := R.tickLog
  canSign := R.canSign
  hLog := by
    intro ρ B _
    exact mem_slotLog (tickLog := R.tickLog) R.K_pos
  hExposed := by
    intro s ρ _ _
    exact Iff.rfl
  hCustody := by
    intro τ B hτ hBs hne hB hAdm hFil hOwn hCan
    exact R.tick_custody hτ hBs hne hB hAdm hFil hOwn hCan
  hOrder := by
    intro τ B D hτ hB _ _ hD _ hPrev
    exact R.order hτ hB hD hPrev
  hRecvPre := by
    intro p s cert wsfx sc c h1 h2 hm hIn hb hSF hAv
    exact R.chain_avail (R.pre_le_horizon h1 h2) hIn (R.hNetPre p s cert wsfx h1 h2 hm)
      (R.hCertPre p s cert wsfx h1 h2 hm) hb hSF hAv
  hRecvPost := by
    intro p s cert wsfx sc c h1 h2 hm hIn hb hSF hAv
    exact R.chain_avail (R.post_le_horizon h1 h2) hIn (R.hNetPost p s cert wsfx h1 h2 hm)
      (R.hCertPost p s cert wsfx h1 h2 hm) hb hSF hAv

end SymTickRun

/-! ## The theorem -/

/-- **Liveness with rentals, symbolic form**: `certified_rent_liveness_of_N7` for a run given by its
signing events per tick. The remaining premises are those of that theorem, read with the derived
log and exposure. -/
def thm_symbolic_certified_rent_liveness_of_N7 : Prop :=
  ∀ (C : Type) (I : CryptoD C) (crypto : C) (n q delta : U64)
    (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat)
    (R : SymTickRun I crypto n q delta mode rosterGen H) (ℓ φ : Nat)
    (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ₇ p₇ φ₇ : Nat),
    (mode = .Lock →
      Mode3N7 I crypto n delta R.toRun.G rosterGen R.toRun.exposed R.toRun.log R.toRun.K
        R.toRun.σ_t H rentedAt Stolen σ ℓ₇ p₇ φ₇) →
    R.toRun.N4RosterInput →
    4 ≤ n.val →
    (∀ s, 1 ≤ s → s ≤ H → ¬ R.toTickLog.badSlots s →
      ∃ p : R.toRun.Owner,
        R.toRun.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ R.toRun.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest R.toTickLog.badSlots (s - 1)
         1 ≤ g → R.toRun.inNet p g)) →
    (∀ (p : R.toRun.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * R.toRun.K ≤ R.toRun.post p s + R.toRun.σ_t + 1) →
    delta.val + 1 ≤ φ →
    MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo R.toRun.exposed H) →
    n.val + MoltPetit.Model.maxByzantine n.val +
        (R.toRun.σ_t + R.toRun.K - 1) / R.toRun.K + 1 ≤ MoltPetit.Model.quorum n.val + ℓ →
    MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo R.toTickLog.badSlots H) →
    ∀ t ≤ H,
      (1 ≤ t → ¬ R.toTickLog.badSlots t →
        ∃ (p : R.toRun.Owner) (sb : SignedBlock) (cc_ret : CertifiedChain)
          (c_ret : MoltPetit.Model.Chain),
          R.toRun.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧
          R.toRun.inNet p t ∧
          R.toRun.boxEntry p t = some sb ∧
          (∀ sc ∈ R.toRun.sealTrace p, sc.slot = t →
            ∀ sb', sc.res.entry = some sb' → sb' = sb) ∧
          SigOn I.CryptoInst crypto n sb.block sb.sig ∧
          (∀ ρ ∈ R.toRun.runs p t, ¬ ρ.isRejected) ∧
          (∃ cert suffix new_suffix,
            R.toRun.signedPre p t = .CC cert suffix ∧
            append_signed suffix sb.block sb.sig = ok new_suffix ∧
            new_suffix ≠ .SNil ∧
            cc_ret = .CC cert new_suffix) ∧
          (∃ ρ ∈ R.toRun.runs p t, ρ.returned = some cc_ret) ∧
          (∀ ρ ∈ R.toRun.runs p t, ∀ cc', ρ.returned = some cc' → cc' = cc_ret) ∧
          StandsFor I crypto n q mode R.toRun.G R.toRun.sG cc_ret c_ret ∧
          MoltPetit.Model.validChain n.val c_ret = true ∧
          (toModelMode n.val rosterGen mode).chainCheck c_ret = true ∧
          (∀ B ∈ c_ret, (toModelMode n.val rosterGen mode).blockFilter B)) ∧
      ∀ v : R.toRun.Owner, ∃ c : MoltPetit.Model.Chain,
        R.toRun.NodeChain v t c ∧
        MoltPetit.Model.validChain n.val c = true ∧
        (toModelMode n.val rosterGen mode).chainCheck c = true ∧
        (∀ B ∈ c, (toModelMode n.val rosterGen mode).blockFilter B) ∧
        ((1 ≤ MoltPetit.Model.lastHonest R.toTickLog.badSlots t →
            R.toRun.inNet v (MoltPetit.Model.lastHonest R.toTickLog.badSlots t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn R.toTickLog.badSlots 1 t)

theorem symbolic_certified_rent_liveness_of_N7 : thm_symbolic_certified_rent_liveness_of_N7 := by
  intro C I crypto n q delta mode rosterGen H R ℓ φ rentedAt Stolen σ ℓ₇ p₇ φ₇ hN7 hN4 hn4
    hHonestMapped hPostLo hφ hExp hL' hBudget
  exact certified_rent_liveness_of_N7 R.toRun R.toTickLog hN7 hN4 hn4 hHonestMapped hPostLo hφ
    hExp hL' hBudget

end Rust
