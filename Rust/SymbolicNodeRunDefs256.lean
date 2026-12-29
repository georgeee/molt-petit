import MoltPetit.Model.FinalityHorizon
import Rust.NodeRunDefs
import Spec.SymbolicNodeRun256

/-!
# Theorem 4 with symbolic signatures and hashes: the run and the statements

* `nodeRunPreimages`: the hash inputs that occur in a run (`S`). Only inputs that the events, or the
  receivers of verifying pairs, really hash are in it.
* `CertHistoryKnownInTime`: the one assumption about certificates, as its own named structure.
* `SymCertNodeRun`: a run of honest nodes with certified chains, without a log. It does not assume
  that ids are injective, that a parent is signed before its child, or that a held block was signed.
* `thm_…`: the statements. The proofs are in `Rust/SymbolicNodeRun256.lean`, the witness is in
  `Rust/SymbolicNodeRunExample256.lean`.

These definitions are in `Rust/` and not in `Spec/` because they use definitions of `Rust/`
(`AttestsMode`, `InRecvList`, `StandsFor`, `CertUpdate`, `ProducerRun`, `SealCall`, `Mode3N7`, …)
and `Spec/` may import only `Spec`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit
open MoltPetit.Model (SymTerm SymEvent SymEventValid genesisPreimage blockPreimage symKeyOf
  Hash256InjOn OccPreimages256 Hash256PreimageKnowledge EventSignsBlock256)

/-! ## Hash inputs that occur -/

/-- Hash inputs behind one received pair, computed by the producers of its blocks: along the
history behind a verifying certificate, and along the built suffix of a pair that passes every
check without a clock. -/
def recvPairPreimages {C : Type} (I : CryptoD C) (crypto : C) (n q : U64) (mode : SelectMode)
    (rosterGen : Nat → Nat) (G : Block) (sG : Hash) (sigOfHash : Hash → Option SymTerm)
    (hist : Hash → List (Block × Hash)) (cand : WireCertifiedChain) : Set SymTerm :=
  { t | ∃ (cert : Hash) (wsfx : WireSignedChain), cand = .WCC cert wsfx ∧
      ((I.CryptoInst.cert_verify crypto cert = ok true ∧
          t ∈ histPreimages256 sigOfHash sG (hist cert)) ∨
       (InRecvList I crypto n q mode rosterGen G sG cand ∧
          ∃ (sc : SignedChain) (ts : Hash), build_deployed_suffix I crypto cert wsfx = ok sc ∧
            I.cert_tip_sig crypto cert = ok ts ∧ t ∈ suffixPreimages256 sigOfHash ts sc)) }

/-- `S` of the run: the genesis input, every hash an event signs, and the inputs of
`recvPairPreimages` for all pairs received in slots `1, …, H`. It does not mention a log, so the log
derived from it is not circular. -/
def nodeRunPreimages {C : Type} (I : CryptoD C) (crypto : C) (n q : U64) (mode : SelectMode)
    (rosterGen : Nat → Nat) (H : Nat) (G : Block) (sG : Hash)
    (sigOfHash : Hash → Option SymTerm) (hist : Hash → List (Block × Hash))
    (gidSeed : Nat) (events : Nat → List SymEvent) {Owner : Type}
    (recvPreWire recvPostWire : Owner → Nat → WireCertifiedChainList) : Set SymTerm :=
  OccPreimages256 events gidSeed (toModelBlock G)
    { t | ∃ (p : Owner) (s : Nat) (cand : WireCertifiedChain), 1 ≤ s ∧ s ≤ H ∧
        (cand ∈ wireCertListToList (recvPreWire p s) ∨
          cand ∈ wireCertListToList (recvPostWire p s)) ∧
        t ∈ recvPairPreimages I crypto n q mode rosterGen G sG sigOfHash hist cand }

/-! ## The certificate assumption -/

/-- **Certificate assumption: the history behind a certificate exists and was known in time.**

For every pair that a node receives in slots `1, …, H` and whose certificate verifies:

* `attested`: there is a signed block history `hist cert` behind the certificate, that is, the
  certificate folds from the genesis over exactly this history (knowledge soundness of the proof
  system, over the whole recursion);
* `known_in_time`: **this assumption includes the signing time.** Every signature of that history
  could be derived, by the Dolev-Yao rules, from what had been published by the clock tick
  `clock p s` at which the node looks at the pair. So a verifying certificate never vouches for a
  signature that is published only later.

This is an assumption about the proof system and not about signatures or the hash. It cannot be
derived in this model, since the node sees only the certificate and not the history. It does not say
that the blocks are in a log: that they were signed by an event no later than that tick is derived
from it (`SymCertNodeRun.history_available`). If only the genesis certificate verifies (full
chains), it holds with nothing assumed (`certHistoryKnownInTime_of_only_genCert`). -/
structure CertHistoryKnownInTime {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (sigOfHash : Hash → Option SymTerm)
    (gidSeed gRand : Nat) (events : Nat → List SymEvent) (hist : Hash → List (Block × Hash))
    (H : Nat) {Owner : Type} (clock : Owner → Nat → Nat)
    (recv : Owner → Nat → WireCertifiedChainList) : Prop where
  /-- The certificate attests the signed history `hist cert`. -/
  attested : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recv p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    AttestsMode I crypto n q mode G sG cert (hist cert)
  /-- The signatures of `hist cert` could be derived at the tick of receipt. -/
  known_in_time : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recv p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) (clock p s)
      (hist cert) .SNil

/-! ## The symbolic node run -/

/-- A run of honest nodes with certified chains up to slot `H`, in which signatures and hashes are
symbolic. It has no log. It does not assume that ids are injective, that a parent is signed before
its child, or that a received block was signed before it was received. -/
structure SymCertNodeRun {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat) where
  -- Data that has nothing to do with signatures or hashes (as in `CertifiedNodeRunBase`, no `log`)
  Owner : Type
  ownerOf : Nat → Option Owner
  inNet : Owner → Nat → Prop
  honestNonempty : Nonempty Owner
  G : Block
  sG : Hash
  genCert : Hash
  roster : RosterList
  exposed : MoltPetit.Model.Exposure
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
  -- Premises copied word for word from `CertifiedNodeRunBase`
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
  -- Symbolic data
  gidSeed : Nat
  gRand : Nat
  h256 : SymTerm → Hash
  sigOfHash : Hash → Option SymTerm
  /-- Signing events per clock tick. -/
  events : Nat → List SymEvent
  /-- The signed history behind a certificate. Only its values at received certificates that verify
  matter. It is one history per certificate, the same for all receivers. -/
  hist : Hash → List (Block × Hash)
  -- Assumptions on signatures and the hash
  /-- Genesis, signature check, id function and collision freedom, on the inputs that occur. -/
  hCrypto : OccCrypto I crypto n G sG gidSeed gRand h256 sigOfHash
    (nodeRunPreimages I crypto n q mode rosterGen H G sG sigOfHash hist gidSeed events
      recvPreWire recvPostWire)
  /-- Whoever signs a message can compute it from what was published before. -/
  hValidEv : ∀ (τ : Nat) (k : Fin (events τ).length),
    SymEventValid events (symKeyOf n.val) gidSeed gRand (toModelBlock G) τ k
  /-- Whoever signs a bare number equal to an occurring hash can compute that hash term. -/
  h256Pre : Hash256PreimageKnowledge h256
    (nodeRunPreimages I crypto n q mode rosterGen H G sG sigOfHash hist gidSeed events
      recvPreWire recvPostWire)
    events (symKeyOf n.val) gidSeed gRand (toModelBlock G)
  -- What a node holds when it receives a pair
  /-- The signatures of a kept suffix received before slot `s` can be derived at that tick. -/
  hHeldPre : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain) (sc : SignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recvPreWire p s) →
    InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx) →
    build_deployed_suffix I crypto cert wsfx = ok sc →
    SymHeldRustSuffixAt sigOfHash n.val events gidSeed gRand (toModelBlock G) (pre p s) sc
  /-- The same for pairs received during slot `s`. -/
  hHeldPost : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain) (sc : SignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recvPostWire p s) →
    InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx) →
    build_deployed_suffix I crypto cert wsfx = ok sc →
    SymHeldRustSuffixAt sigOfHash n.val events gidSeed gRand (toModelBlock G) (post p s) sc
  -- Certificates: an extra assumption, on the proof system (rule `N0`)
  /-- Certificate assumption, INCLUDING THE SIGNING TIME, for pairs received before slot `s`. -/
  hCertPre : CertHistoryKnownInTime I crypto n q mode G sG sigOfHash gidSeed gRand events hist H
    pre recvPreWire
  /-- Certificate assumption, INCLUDING THE SIGNING TIME, for pairs received during slot `s`. -/
  hCertPost : CertHistoryKnownInTime I crypto n q mode G sG sigOfHash gidSeed gRand events hist H
    post recvPostWire
  -- Custody (assumed, as in `hN3`; it is not a fact about signatures)
  /-- A signing event that is not honest, for a block the mode admits, exposes the block's slot. -/
  hForgedExposed : ∀ (τ : Nat) (ev : SymEvent) (B : MoltPetit.Model.Block),
    ev ∈ events τ → ev.honest = false → B.slot ≤ H → B ≠ toModelBlock G →
    EventSignsBlock256 h256
      (nodeRunPreimages I crypto n q mode rosterGen H G sG sigOfHash hist gidSeed events
        recvPreWire recvPostWire) (symKeyOf n.val) ev B →
    ModeAdm I crypto n mode G B → (toModelMode n.val rosterGen mode).blockFilter B →
    exposed B.slot (τ / K)
  /-- An honest signing event for a block of a slot up to `H` is a first seal in a producer's box at
  that tick, and it signs the hash of the sealed block. The sealed block is not assumed to be the
  block `B`: that is derived from collision freedom. This covers every honest event, so it asks for a
  little more than the old `hN3`, which speaks of admitted blocks in unexposed slots only. -/
  hHonestSeal : ∀ (τ : Nat) (ev : SymEvent) (B : MoltPetit.Model.Block),
    ev ∈ events τ → ev.honest = true → B.slot ≤ H → B ≠ toModelBlock G →
    EventSignsBlock256 h256
      (nodeRunPreimages I crypto n q mode rosterGen H G sG sigOfHash hist gidSeed events
        recvPreWire recvPostWire) (symKeyOf n.val) ev B →
    ∃ (p : Owner) (sc : SealCall) (sb : SignedBlock) (ps : Hash) (t : SymTerm),
      sc ∈ sealTrace p ∧ sc.tick = τ ∧ sc.res.entry = some sb ∧
      sb.block.slot.val = sc.slot ∧
      seal_lookup sc.storeBefore (u64OfNat sc.slot) = ok none ∧
      boxEntryOfTrace (sealTrace p) sc.slot = some sb ∧
      sigOfHash ps = some t ∧
      I.block_id crypto sb.block.slot sb.block.height sb.block.prev (some ps)
        sb.block.contents_hash sb.block.key_index = ok sb.block.id ∧
      ev.msg = .hash (blockPreimage (toModelBlock sb.block) t)

namespace SymCertNodeRun

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The hash inputs that occur in the run. -/
def S (y : SymCertNodeRun I crypto n q delta mode rosterGen H) : Set SymTerm :=
  nodeRunPreimages I crypto n q mode rosterGen H y.G y.sG y.sigOfHash y.hist y.gidSeed y.events
    y.recvPreWire y.recvPostWire

/-- The derived tick log: the occurring blocks that an event signs at the tick. -/
noncomputable def tickLog (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    MoltPetit.Model.TimedLog :=
  symTickLog I crypto n y.G y.sG y.h256 y.sigOfHash y.S y.events

/-- The derived log per real slot. -/
noncomputable def log (y : SymCertNodeRun I crypto n q delta mode rosterGen H) :
    MoltPetit.Model.TimedLog :=
  slotLogOf y.K y.tickLog

/-- `c` is the chain of node `v` after slot `t`: its pair stands for `c`, and all blocks of `c` were
signed by real slot `H + 1` (as in `CertifiedNodeRun.NodeChain`, with the derived log). -/
def NodeChain (y : SymCertNodeRun I crypto n q delta mode rosterGen H) (v : y.Owner) (t : Nat)
    (c : MoltPetit.Model.Chain) : Prop :=
  StandsFor I crypto n q mode y.G y.sG (y.postPair v t) c ∧
  ∀ B ∈ c, MoltPetit.Model.AvailableAt y.log (toModelBlock y.G) B (H + 1)

end SymCertNodeRun

/-! ## Statements -/

/-- **Theorem 4, same node, symbolic form.** In a symbolic run, blocks deeper than `n` in a node's
chain at slot `t` are at the same place in its chain at every later slot `t' ≤ H`. -/
def thm_symbolic_certified_finality : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ_N7 p_N7 φ_N7 : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta y.G rosterGen y.exposed y.log y.K y.σ_t H
        rentedAt Stolen σ ℓ_N7 p_N7 φ_N7)
    {ℓ φ : Nat}
    (_ : delta.val + 1 ≤ φ)
    (_ : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo y.exposed H))
    (_ : n.val + MoltPetit.Model.maxByzantine n.val + (y.σ_t + y.K - 1) / y.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v : y.Owner) {t t' : Nat} (_ : t ≤ t') (_ : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (_ : y.NodeChain v t c) (_ : y.NodeChain v t' c')
    {k : Nat} (_ : k + n.val < c.length),
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k

/-- **Theorem 4, two nodes, symbolic form.** In a symbolic run, two nodes' chains have the same
block at every place that is deeper than `n` in both. -/
def thm_symbolic_certified_finality_cross : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ_N7 p_N7 φ_N7 : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta y.G rosterGen y.exposed y.log y.K y.σ_t H
        rentedAt Stolen σ ℓ_N7 p_N7 φ_N7)
    {ℓ φ : Nat}
    (_ : delta.val + 1 ≤ φ)
    (_ : MoltPetit.Model.ExposureBounded n.val ℓ φ
      (MoltPetit.Model.exposureUpTo y.exposed H))
    (_ : n.val + MoltPetit.Model.maxByzantine n.val + (y.σ_t + y.K - 1) / y.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (v v' : y.Owner) (t t' : Nat) (_ : t ≤ H) (_ : t' ≤ H)
    {c c' : MoltPetit.Model.Chain}
    (_ : y.NodeChain v t c) (_ : y.NodeChain v' t' c')
    {k : Nat} (_ : k + n.val < c.length) (_ : k + n.val < c'.length),
    MoltPetit.Model.blockAt? c k = MoltPetit.Model.blockAt? c' k

/-- Every node has exactly one chain at every slot up to `H`, so the two theorems are not statements
about chains that do not exist. -/
def thm_symbolic_node_chain_exists_unique : Prop :=
  ∀ {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64} {mode : SelectMode}
    {rosterGen : Nat → Nat} {H : Nat}
    (y : SymCertNodeRun I crypto n q delta mode rosterGen H)
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ_N7 p_N7 φ_N7 : Nat}
    (_ : mode = .Lock →
      Mode3N7 I crypto n delta y.G rosterGen y.exposed y.log y.K y.σ_t H
        rentedAt Stolen σ ℓ_N7 p_N7 φ_N7)
    (v : y.Owner) {t : Nat} (_ : t ≤ H),
    ∃! c : MoltPetit.Model.Chain, y.NodeChain v t c

/-- **Witness statement (extra, `n = 1`).** In every mode (with `era = 4` in mode 2) there is
a symbolic run that meets every premise of the three theorems above, in which two different nodes
have chains deeper than `n`, and in which a received certificate with a non-empty history verifies. Except in mode 3, a
key is also stolen in this run and the thief signs a block that competes with an honest one. The
theft is outside the slots that the budget counts. The main example for Theorem 4 is
`symbolic_tick_finality_joint_example`. -/
def thm_symbolic_node_run_joint_example : Prop :=
  ∀ (mode : SelectMode), (∀ era, mode = .Sched era → era = 4#u64) →
    ∃ (C : Type) (I : CryptoD C) (crypto : C)
      (y : SymCertNodeRun I crypto 1#u64 1#u64 1#u64 mode (fun _ => 0) 3)
      (rentedAt Stolen : Nat → Nat → Prop) (v v' : y.Owner) (c c' : MoltPetit.Model.Chain),
      (mode = .Lock → Mode3N7 I crypto 1#u64 1#u64 y.G (fun _ => 0) y.exposed y.log y.K y.σ_t 3
        rentedAt Stolen 0 1 2 2) ∧
      MoltPetit.Model.ExposureBounded 1 1 2 (MoltPetit.Model.exposureUpTo y.exposed 3) ∧
      1 + MoltPetit.Model.maxByzantine 1 + (y.σ_t + y.K - 1) / y.K + 1 ≤
        MoltPetit.Model.quorum 1 + 1 ∧
      v ≠ v' ∧
      y.NodeChain v 3 c ∧ y.NodeChain v' 3 c' ∧
      1 + 1 < c.length ∧ 1 + 1 < c'.length ∧
      (∃ (s : Nat) (cert : Hash) (wsfx : WireSignedChain), 1 ≤ s ∧ s ≤ 3 ∧
        .WCC cert wsfx ∈ wireCertListToList (y.recvPostWire v s) ∧
        I.CryptoInst.cert_verify crypto cert = ok true ∧ y.hist cert ≠ []) ∧
      (mode ≠ .Lock → ∃ (s τ : Nat) (ev : SymEvent) (B B' : MoltPetit.Model.Block),
        1 ≤ s ∧ s ≤ 3 ∧ τ / y.K ≤ 4 ∧ y.exposed s (τ / y.K) ∧
        ev ∈ y.events τ ∧ ev.honest = false ∧ B.slot = s ∧
        EventSignsBlock256 y.h256 y.S (symKeyOf 1) ev B ∧
        B' ∈ c ∧ B'.slot = s ∧ B' ≠ B)

end Rust
