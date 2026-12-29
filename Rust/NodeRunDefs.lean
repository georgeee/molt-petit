import Rust.CertRunSim
import Rust.BoxProducer

/-!
# Certified-Chain Node Run Definitions

Definitions, structures (`CertifiedNodeRunBase`, `CertifiedNodeRun`, `Mode3N7`,
`FullChainNodeRun`), slot classification (`n5_delivery`, `slot_classification`,
`rejected_not_bad_by_itself`), and premise predicates imported by `Rust.NodeRun` and
`Rust.NodeRunExample`.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

def u64OfNat (x : Nat) : U64 := ⟨BitVec.ofNat 64 x⟩

/-! ## Helpers for producer runs, certificate updates, and the signing box -/

/-- Validly signed (`DSigned`), and in mode 2 (`Sched era`) using a key version at least
    `B.slot / era.val`. -/
def ModeAdm {C : Type} (I : CryptoD C) (crypto : C) (n : U64) (mode : SelectMode)
    (G : Block) (B : MoltPetit.Model.Block) : Prop :=
  DSigned I crypto n G B ∧
    match mode with
    | .Sched era => B.slot / era.val ≤ B.keyIndex
    | _ => True

/-- Certificate update relation (`N6`): `cc₂` is well formed and stands for every
    chain that `cc₁` stands for (in particular, `cc₂ = cc₁` when `cc₁` is well formed). -/
def CertUpdate {C : Type} (I : CryptoD C) (crypto : C) (n q : U64)
    (mode : SelectMode) (G : Block) (sG : Hash) (cc₁ cc₂ : CertifiedChain) : Prop :=
  WellFormed I crypto n q mode G sG cc₂ ∧
  ∀ c, StandsFor I crypto n q mode G sG cc₁ c → StandsFor I crypto n q mode G sG cc₂ c

/-- Stage reached by a producer run in an honest node's own slot before stopping
    ("any number per slot, in parallel or after crashes; each may stop at any point"). -/
inductive ProducerRunStage where
  /-- Stopped before completing step 4 (`propose_block_deployed`). -/
  | beforePropose
  /-- Completed step 4 (`propose_block_deployed`) and stopped before step 5 (or was rejected). -/
  | afterPropose
  /-- Completed step 5 (`seal_block`) and stopped before step 6 (`attach_sealed_deployed`). -/
  | afterSeal
  /-- Completed step 6 (`attach_sealed_deployed`). -/
  | afterAttach
  deriving DecidableEq

/-- One producer run in an honest owner's slot `s` (`1 ≤ s ≤ H`), reading the single stored
    pair `signedPre p s`. -/
structure ProducerRun where
  /-- Node's own key version input (`own_ki`) passed to `propose_block_deployed`. -/
  ownKi : U64
  /-- Block contents hash (`contents_hash`) passed to `propose_block_deployed`. -/
  contentsHash : Hash
  /-- Furthest step reached by this run before stopping or finishing. -/
  stage : ProducerRunStage
  /-- Tick at which step 5 (`seal_block`) ran, if `stage` reached `afterSeal`. -/
  sealTick : Nat
  /-- Whether the signing window was open at the moment of the seal call. -/
  windowOpen : Bool
  /-- Signing key for `B.key_index` present in the box at the moment of the seal call, if any. -/
  sk : Option Hash
  /-- Unsigned block returned by `propose_block_deployed` in step 4 (`none` = rejected). -/
  proposed : Option Block
  /-- Signed entry returned by `seal_block` in step 5. -/
  sealedEntry : Option SignedBlock
  /-- Extended certified chain returned by `attach_sealed_deployed` in step 6. -/
  returned : Option CertifiedChain

/-- A single atomic `seal_block` call on an honest validator's signing box (`X1`). -/
structure SealCall where
  /-- Slot of the producer run (`1 ≤ slot ≤ H`). -/
  slot : Nat
  /-- Index of the producer run in `runs p slot`. -/
  runIdx : Nat
  /-- Tick `τ` at which the seal call happened. -/
  tick : Nat
  /-- Whether the signing window was open during this call (`X4`). -/
  windowOpen : Bool
  /-- Signing key present in the box for `block.key_index` during this call, if any. -/
  sk : Option Hash
  /-- Unsigned block passed to `seal_block`. -/
  block : Block
  /-- Box store immediately before this call. -/
  storeBefore : SealStore
  /-- Result returned by `seal_block` (updated store and optional entry). -/
  res : SealResult
  /-- True if a lost box was replaced by a fresh empty box immediately before this call (`X5`). -/
  isNewBox : Bool

/-- Whether a producer run `ρ` was rejected at step 4 (`propose_block_deployed` returned `none`). -/
def ProducerRun.isRejected (ρ : ProducerRun) : Prop :=
  ρ.stage ≠ .beforePropose ∧ ρ.proposed = none

/-- Entry stored in `p`'s signing box for slot `s` (first stored entry for slot `s` in
    `sealTrace p`, which by `X2` and `X5` never changes and is never lost). -/
def boxEntryOfTrace (trace : List SealCall) (s : Nat) : Option SignedBlock :=
  trace.findSome? fun sc => if sc.slot = s then sc.res.entry else none

/-- The `SealCall` whose seal wrote the entry for slot `s` in `trace`, together with that
    `SignedBlock`. -/
def writingSealCall (trace : List SealCall) (s : Nat) : Option (SealCall × SignedBlock) :=
  match trace.find? (fun sc => sc.slot == s && sc.res.entry.isSome) with
  | some sc => match sc.res.entry with
    | some sb => some (sc, sb)
    | none => none
  | none => none

/-! ## Certified-chain node run up to slot `H` -/

/-- Shared certified-chain node-run data and `STAY`, `N1`, `N2` (roster), `N3`, `N6`, producer-run,
    and `X0`–`X5` premises (everything except `N0` certificate soundness / full-chain
    `hOnlyGenCert`). -/
structure CertifiedNodeRunBase {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat) where
  -- Core identities and static parameters
  Owner : Type
  ownerOf : Nat → Option Owner
  inNet : Owner → Nat → Prop
  honestNonempty : Nonempty Owner
  G : Block
  sG : Hash
  genCert : Hash
  roster : RosterList
  -- Exposure, log, and clock data
  exposed : MoltPetit.Model.Exposure
  log : MoltPetit.Model.TimedLog
  K : Nat
  σ_t : Nat
  δ_t : Nat
  d_net : Nat
  pre : Owner → Nat → Nat
  post : Owner → Nat → Nat
  -- Certified-chain node states and received pairs
  recvPreWire : Owner → Nat → WireCertifiedChainList
  recvPostWire : Owner → Nat → WireCertifiedChainList
  preStartPair : Owner → Nat → CertifiedChain
  prePair : Owner → Nat → CertifiedChain
  postStartPair : Owner → Nat → CertifiedChain
  postPair : Owner → Nat → CertifiedChain
  /-- `N6`: one stored pair per own slot (`1 ≤ s ≤ H`), selected once before any run. -/
  signedPre : Owner → Nat → CertifiedChain
  -- Producer runs and signing box per honest validator
  runs : Owner → Nat → List ProducerRun
  sealTrace : Owner → List SealCall
  -- `STAY`: parameter, era, rosterGen, u64, clock, id-injectivity, order, and crypto totality
  /-- `STAY` (`n`): `1 ≤ n.val`. -/
  hn : 1 ≤ n.val
  /-- `STAY` (`n` u64 bound): `2 * n.val + 2 ≤ U64.max`. -/
  hnMax : 2 * n.val + 2 ≤ U64.max
  /-- `STAY` (`q`): `quorum n = ok q`. -/
  hq : quorum n = ok q
  /-- `STAY` (u64 horizon bound): `H + 1 + n.val ≤ U64.max`. -/
  hHMax : H + 1 + n.val ≤ U64.max
  /-- `STAY` (`0 < era`): for `Sched era`, `0 < era.val`. -/
  hEra : ∀ era, mode = .Sched era → 0 < era.val
  /-- `STAY` (mode 3 `rosterGen`): in `.Lock` mode, `rosterGen 0 = 0` and `rosterGen` is
      monotone. -/
  hRosterMono : mode = .Lock → rosterGen 0 = 0 ∧ ∀ i j, i ≤ j → rosterGen i ≤ rosterGen j
  /-- `N2` + `STAY` (`roster` matches `rosterGen` and fits in `U64` up to `H / n`). -/
  hRosterLookup : mode = .Lock → RosterMatches n (u64OfNat H) roster rosterGen
  /-- `STAY` (tick bound): `σ_t + δ_t + d_net + 1 ≤ K`. -/
  hT : σ_t + δ_t + d_net + 1 ≤ K
  /-- `STAY` (pre-selection lower clock bound): `s * K ≤ pre p s + σ_t` for `1 ≤ s ≤ H`. -/
  hPreLo : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → s * K ≤ pre p s + σ_t
  /-- `STAY` (pre-selection upper clock bound): `pre p s ≤ s * K + δ_t` for `1 ≤ s ≤ H`. -/
  hPreHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → pre p s ≤ s * K + δ_t
  /-- `STAY` (post-selection upper clock bound): `post p s + 1 ≤ (s + 1) * K + δ_t` for
      `1 ≤ s ≤ H`. -/
  hPostHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H → post p s + 1 ≤ (s + 1) * K + δ_t
  /-- `STAY` (id injectivity on `AvailableAt` blocks up to `H + 1` that are `G` or `DSigned`
      with `slot ≤ H`). -/
  hIdInj : ∀ ⦃B B' : MoltPetit.Model.Block⦄,
    MoltPetit.Model.AvailableAt log (toModelBlock G) B (H + 1) →
    MoltPetit.Model.AvailableAt log (toModelBlock G) B' (H + 1) →
    (B = toModelBlock G ∨ (DSigned I crypto n G B ∧ B.slot ≤ H)) →
    (B' = toModelBlock G ∨ (DSigned I crypto n G B' ∧ B'.slot ≤ H)) →
    B.id = B'.id → B = B'
  /-- `STAY` (order of blocks): an admissible block logged at `r ≤ H + 1` with `slot ≤ H` whose
      parent is available by `H + 1` has that parent available by `r`. -/
  hChainOrder : ∀ ⦃r : Nat⦄ ⦃B C : MoltPetit.Model.Block⦄, r ≤ H + 1 →
    B ∈ log r → DSigned I crypto n G B → B.slot ≤ H →
    MoltPetit.Model.AvailableAt log (toModelBlock G) C (H + 1) →
    (C = toModelBlock G ∨ (DSigned I crypto n G C ∧ C.slot ≤ H)) →
    B.prev = some C.id → MoltPetit.Model.AvailableAt log (toModelBlock G) C r
  /-- `STAY` (crypto totality on received pairs): crypto calls on candidates passing the
      mode-3 suffix filter in `recvPreWire` and `recvPostWire` (`1 ≤ s ≤ H`) return a value
      (they may answer `false`). -/
  hRecvCryptoTotal : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    (∀ cand ∈ filterRosterCands n (u64OfNat (s - 1)) mode rosterGen
      (wireCertListToList (recvPreWire p s)), CryptoTotalOn I crypto n mode cand) ∧
    (∀ cand ∈ filterRosterCands n (u64OfNat s) mode rosterGen
      (wireCertListToList (recvPostWire p s)), CryptoTotalOn I crypto n mode cand)
  /-- `STAY` (availability of kept pre-received suffixes): every block in the suffix of a
      received pair in `recvPreWire p s` passing `InRecvList` is available in `log` by
      `pre p s / K`. -/
  hRecvPreSuffixAvail : ∀ (p : Owner) (s : Nat) (cand : WireCertifiedChain),
    1 ≤ s → s ≤ H → cand ∈ wireCertListToList (recvPreWire p s) →
    InRecvList I crypto n q mode rosterGen G sG cand →
    ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt log (toModelBlock G) B (pre p s / K)
  /-- `STAY` (availability of kept post-received suffixes). -/
  hRecvPostSuffixAvail : ∀ (p : Owner) (s : Nat) (cand : WireCertifiedChain),
    1 ≤ s → s ≤ H → cand ∈ wireCertListToList (recvPostWire p s) →
    InRecvList I crypto n q mode rosterGen G sG cand →
    ∀ cert wsfx sc tl, cand = .WCC cert wsfx →
      build_deployed_suffix I crypto cert wsfx = ok sc →
      strip_sigs sc = ok tl →
      ∀ B ∈ toModelChain tl, MoltPetit.Model.AvailableAt log (toModelBlock G) B (post p s / K)
  -- `N1`, `N3`, `N6` (certified-run premises)
  /-- `N1` (Start): `G` is the genesis block (slot, height, and version 0, no parent, matching
      `genesisBlock`; Rust genesis check holds), its signature `sG` verifies, `genCert` verifies,
      and `AttestsMode` holds for `genCert` with empty history `[]`. -/
  hN1Genesis : cert_genesis_ok_be UB () (toBlockG G) = ok true ∧
    toModelBlock G = MoltPetit.Model.genesisBlock (hashToNat G.id) ∧
    SigOn I.CryptoInst crypto n G sG ∧
    I.CryptoInst.cert_verify crypto genCert = ok true ∧
    AttestsMode I crypto n q mode G sG genCert []
  /-- `N1` (Initial node state): every node starts with `(genCert, .SNil)` at slot 0. -/
  hN1Start : ∀ p : Owner, postPair p 0 = .CC genCert .SNil ∧ prePair p 0 = .CC genCert .SNil
  /-- `N3` (Custody): if `B ≠ G` is logged at real slot `r ≤ H + 1` with `B.slot ≤ H`, is
      admissible (`ModeAdm`), follows the mode's block rule, and `B.slot` is not exposed at `r`,
      then `B.slot ≥ 1` has an honest owner `p`, and `B` is the entry of `p`'s box for `B.slot`,
      sealed at a tick `τ` with `τ / K = r`. -/
  hN3 : ∀ ⦃r : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r ≤ H + 1 → B.slot ≤ H →
    B ≠ toModelBlock G → B ∈ log r → ModeAdm I crypto n mode G B →
    (toModelMode n.val rosterGen mode).blockFilter B → ¬ exposed B.slot r →
    1 ≤ B.slot ∧ ∃ (p : Owner) (sb : SignedBlock) (τ : Nat),
      ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧
        sc.tick = τ ∧ τ / K = r
  /-- `N6` (Pre-slot certificate update). -/
  hN6PreUpdate : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    CertUpdate I crypto n q mode G sG (postPair p (s - 1)) (preStartPair p s)
  /-- Pre-slot selection with `select_node_wire_list`. -/
  hN6PreSelect : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    select_node_wire_list I n delta (u64OfNat (s - 1)) mode roster crypto
      (preStartPair p s) (recvPreWire p s) = ok (prePair p s)
  /-- `N6` (Post-slot certificate update). -/
  hN6PostUpdate : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    CertUpdate I crypto n q mode G sG (prePair p s) (postStartPair p s)
  /-- Post-slot selection with `select_node_wire_list`. -/
  hN6PostSelect : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    select_node_wire_list I n delta (u64OfNat s) mode roster crypto
      (postStartPair p s) (recvPostWire p s) = ok (postPair p s)
  /-- `N6` (One stored pair per own slot, surviving restarts). -/
  hN6StoredPre : ∀ (p : Owner) (s : Nat), 1 ≤ s → s ≤ H →
    ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    signedPre p s = prePair p s
  -- Producer runs semantics and signing box rules (`X0`–`X5`)
  /-- Producer run execution semantics: each run of honest owner `p` at own slot `s` (`1 ≤ s ≤ H`)
      reads `signedPre p s` and executes steps 1–6 up to its `stage`. A run whose call to
      `propose_block_deployed` fails counts as stopped before the proposal (`beforePropose`);
      `propose_returns` shows that this does not happen under `N2HashOk`. -/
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
  /-- Correspondence between runs reaching step 5 (`afterSeal` / `afterAttach`) and calls in
      `sealTrace p`. -/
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
  /-- `X0` (Box rule: every entry starts empty): the initial box store (and any replacement
      box store) is `SealStore.Empty`. -/
  hX0 : ∀ (p : Owner) (k : Nat) (sc : SealCall),
    (sealTrace p)[k]? = some sc → (k = 0 ∨ sc.isNewBox = true) → sc.storeBefore = .Empty
  /-- `X1` (Box rule: seals happen one after another, completely or not at all): every call
      in `sealTrace p` executes `seal_block` atomically. -/
  hX1 : ∀ (p : Owner) (sc : SealCall), sc ∈ sealTrace p →
    seal_block I.CryptoInst n (u64OfNat (MoltPetit.Model.producerForSlot n.val sc.slot))
      sc.windowOpen sc.sk crypto sc.storeBefore sc.block = ok sc.res
  /-- `X2` (Box rule: a full entry never changes and is never lost): consecutive calls on the
      same box thread the store state unchanged (`storeBefore = prev.res.store`). -/
  hX2 : ∀ (p : Owner) (k : Nat) (sc_prev sc : SealCall),
    (sealTrace p)[k]? = some sc_prev → (sealTrace p)[k + 1]? = some sc →
    sc.isNewBox = false → sc.storeBefore = sc_prev.res.store
  /-- `X3` (Box rule: honest runs release signatures only as entries; a signature that was not
      stored never leaves the box, not even later). Note: this field follows from the other rules
      (`hRunsSpec`, `hRunSealMatch`, `hX0`, `hX1`, `hX2`, `hX5`); the content of `X3` about
      signatures outside the box is in `hN3`. -/
  hX3 : ∀ (p : Owner) (s : Nat) (ρ : ProducerRun) (cc_ret : CertifiedChain),
    1 ≤ s → s ≤ H → ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    ρ ∈ runs p s → ρ.returned = some cc_ret →
    ∃ sb, ρ.sealedEntry = some sb ∧ boxEntryOfTrace (sealTrace p) s = some sb
  /-- `X4` (Box rule: signing window of slot `s` is `[pre(v, s), pre(v, s) + d_net]` in ticks;
      opens when `v` selects its chain for slot `s`, and if not selected by `s * K + δ_t`, never
      opens). -/
  hX4 : ∀ (p : Owner) (sc : SealCall), sc ∈ sealTrace p →
    sc.windowOpen = true →
    pre p sc.slot ≤ sc.tick ∧ sc.tick ≤ pre p sc.slot + d_net ∧
    pre p sc.slot ≤ sc.slot * K + δ_t
  /-- `X5` (Box rule: `v` uses one box for all its runs and machines; if a box is lost, a new
      one may be used only for slots after every slot the old one may have signed). -/
  hX5 : ∀ (p : Owner) (k : Nat) (sc : SealCall),
    (sealTrace p)[k]? = some sc → sc.isNewBox = true →
    ∀ i < k, ∀ sc_i, (sealTrace p)[i]? = some sc_i →
      ∀ j ≥ k, ∀ sc_j, (sealTrace p)[j]? = some sc_j →
        sc_i.slot < sc_j.slot

/-- A timed run up to slot `H` of honest nodes holding certified chains, extending
    `CertifiedNodeRunBase` with certificate soundness `N0` (`hN0RecvPre`, `hN0RecvPost`).

    Every premise field carries its rule label (`STAY`, `X0`–`X5`, `N0`–`N6`).
    Premises needed only by liveness (`hN4`, `hPostLo`, `hHonestMapped`, `hExpDecomp`,
    `hBudget`, `4 ≤ n`, `Δ + 1 ≤ c_max n`), only by `propose_returns` (`N2HashOk`), only by
    finality (`ExposureBounded`, `hφ`, `hL'`), or only in mode 3 (`Mode3PrefixDuty` / `Mode3N7`)
    are kept out of `CertifiedNodeRun` and placed only on the theorems that use them. -/
structure CertifiedNodeRun {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat)
    extends CertifiedNodeRunBase I crypto n q delta mode rosterGen H where
  /-- `N0` (Certificate soundness for `recvPreWire`): for each certificate that an honest node
      receives in `recvPreWire p s` AND THAT VERIFIES, `AttestsMode` holds for the getter values,
      and when the pair passes `InRecvList`, all blocks behind it are signed by `pre p s / K`. -/
  hN0RecvPre : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recvPreWire p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
      (InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx) →
        ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt log (toModelBlock G) B (pre p s / K))
  /-- `N0` (Certificate soundness for `recvPostWire`). -/
  hN0RecvPost : ∀ (p : Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain),
    1 ≤ s → s ≤ H → .WCC cert wsfx ∈ wireCertListToList (recvPostWire p s) →
    I.CryptoInst.cert_verify crypto cert = ok true →
    ∃ bs, AttestsMode I crypto n q mode G sG cert bs ∧
      (InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx) →
        ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt log (toModelBlock G) B (post p s / K))

/-! ## Slot classification: `SEALED`, `REJECTED`, `OFFLINE`, `LATE` -/

section Classification

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- Box entry for honest owner `p` at slot `s`. -/
def CertifiedNodeRun.boxEntry (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Option SignedBlock :=
  boxEntryOfTrace (r.sealTrace p) s

/-- **SEALED**: the box entry for `(p, s)` is full. -/
def CertifiedNodeRun.isSealed (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Prop :=
  (r.boxEntry p s).isSome

/-- **REJECTED**: the box entry for `(p, s)` is empty and some run in `runs p s` was rejected.
    Not offline, and not bad by itself. -/
def CertifiedNodeRun.isRejected (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Prop :=
  r.boxEntry p s = none ∧ ∃ ρ ∈ r.runs p s, ρ.isRejected

/-- **OFFLINE**: the box entry for `(p, s)` is empty and no run in `runs p s` was rejected. -/
def CertifiedNodeRun.isOffline (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Prop :=
  r.boxEntry p s = none ∧ ∀ ρ ∈ r.runs p s, ¬ ρ.isRejected

/-- The node's chain: the chain its pair stands for, made of blocks that exist in the run. -/
def CertifiedNodeRun.NodeChain
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (v : r.Owner) (t : Nat) (c : MoltPetit.Model.Chain) : Prop :=
  StandsFor I crypto n q mode r.G r.sG (r.postPair v t) c ∧
  ∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)

/-- **`N5` (Delivery)**: for a sealed slot `(p, s)` (`1 ≤ s ≤ H`), some run returned its extended
    pair `cc_ret`, and for every connected node `v` and slot `s' ≤ H` with `inNet v s'` and
    `r.pre p s + r.d_net ≤ r.post v s'` (`hNet` quantifiers), a received pair in `recvPostWire v s'`
    with a non-empty suffix, in `InRecvList`, standing for the same full chain as `cc_ret` (with
    prefix blocks available by `H + 1`) reached `v` at `s'`. -/
def CertifiedNodeRun.deliveredInTime (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Prop :=
  ∃ (ρ : ProducerRun) (cc_ret : CertifiedChain) (c_ret : MoltPetit.Model.Chain),
    ρ ∈ r.runs p s ∧
    ρ.returned = some cc_ret ∧
    StandsFor I crypto n q mode r.G r.sG cc_ret c_ret ∧
    (∀ B ∈ c_ret, B.slot < s → MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) ∧
    ∀ (v : r.Owner) (s' : Nat), s' ≤ H → r.inNet v s' →
      r.pre p s + r.d_net ≤ r.post v s' →
      ∃ (cand : WireCertifiedChain) (cert : Hash) (wsfx : WireSignedChain)
        (sc : SignedChain) (bs : List (Block × Hash)) (tl : Chain),
        cand ∈ wireCertListToList (r.recvPostWire v s') ∧
        cand = .WCC cert wsfx ∧
        wsfx ≠ .WNil ∧
        InRecvList I crypto n q mode rosterGen r.G r.sG cand ∧
        build_deployed_suffix I crypto cert wsfx = ok sc ∧
        strip_sigs sc = ok tl ∧
        WellFormedWith I crypto n q mode r.G r.sG bs (.CC cert sc) ∧
        (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
          MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1)) ∧
        fullChain r.G bs tl = c_ret

/-- **LATE** (`outOfT`): slot `s` is SEALED and did NOT deliver in time (`¬ deliveredInTime`).
    Rejected and offline slots are NOT late. -/
def CertifiedNodeRun.isLate (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) : Prop :=
  r.isSealed p s ∧ ¬ r.deliveredInTime p s

/-- **`N5` (Delivery)**: if an honest-owner slot `s` (`1 ≤ s ≤ H`) is SEALED and not LATE,
    then `deliveredInTime` holds (by definition of `isLate`, a fact about the network). -/
theorem CertifiedNodeRun.n5_delivery
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {p : r.Owner} {s : Nat} (hSealed : r.isSealed p s) (hNotLate : ¬ r.isLate p s) :
    r.deliveredInTime p s := by
  by_contra hNotDeliv
  exact hNotLate ⟨hSealed, hNotDeliv⟩

/-- Exhaustive and mutually exclusive classification of EVERY slot `1 ≤ s ≤ H` of an honest
    owner (`isSealed`, `isRejected`, `isOffline`), with `isRejected` implying neither `isOffline`
    nor `isLate`. -/
theorem CertifiedNodeRun.slot_classification
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (p : r.Owner) (s : Nat) :
    (r.isSealed p s ∨ r.isRejected p s ∨ r.isOffline p s) ∧
    ¬ (r.isSealed p s ∧ r.isRejected p s) ∧
    ¬ (r.isSealed p s ∧ r.isOffline p s) ∧
    ¬ (r.isRejected p s ∧ r.isOffline p s) ∧
    (r.isRejected p s → ¬ r.isOffline p s ∧ ¬ r.isLate p s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hEntry : r.boxEntry p s with
    | some sb =>
      exact Or.inl (by simp [CertifiedNodeRun.isSealed, hEntry])
    | none =>
      by_cases hRej : ∃ ρ ∈ r.runs p s, ρ.isRejected
      · exact Or.inr (Or.inl ⟨hEntry, hRej⟩)
      · exact Or.inr (Or.inr ⟨hEntry, fun ρ hMem => fun hR => hRej ⟨ρ, hMem, hR⟩⟩)
  · rintro ⟨hS, hNone, _⟩
    simp [CertifiedNodeRun.isSealed, hNone] at hS
  · rintro ⟨hS, hNone, _⟩
    simp [CertifiedNodeRun.isSealed, hNone] at hS
  · rintro ⟨⟨_, ρ, hMem, hR⟩, ⟨_, hAll⟩⟩
    exact hAll ρ hMem hR
  · rintro ⟨hNone, ρ, hMem, hR⟩
    refine ⟨fun ⟨_, hAll⟩ => hAll ρ hMem hR, fun ⟨hS, _⟩ => ?_⟩
    simp [CertifiedNodeRun.isSealed, hNone] at hS

/-- Core `offline` predicate induced by a `CertifiedNodeRun`: an honest-owner slot `1 ≤ s ≤ H`
    is offline iff `isOffline`; slots `> H` are offline; slot `0` (genesis) and slots with no
    honest owner (`ownerOf = none`, which belong to `advBad`) are not offline. -/
def CertifiedNodeRun.offlineSlot (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (s : Nat) : Prop :=
  if 1 ≤ s ∧ s ≤ H then
    match r.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | some p => r.isOffline p s
    | none => False
  else H < s

/-- Core `outOfT` predicate induced by a `CertifiedNodeRun`: an honest-owner slot `1 ≤ s ≤ H`
    is `outOfT` iff `isLate`. (Hence a rejected slot is neither `offlineSlot` nor `outOfTSlot`.) -/
def CertifiedNodeRun.outOfTSlot (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (s : Nat) : Prop :=
  if 1 ≤ s ∧ s ≤ H then
    match r.ownerOf (MoltPetit.Model.producerForSlot n.val s) with
    | some p => r.isLate p s
    | none => False
  else False

/-- A rejected slot of an honest owner is neither `offlineSlot` nor `outOfTSlot`, and hence not
    bad by itself (unless `rented s` or `advBad s`). -/
theorem CertifiedNodeRun.rejected_not_bad_by_itself
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    {p : r.Owner} {s : Nat} (hs1 : 1 ≤ s) (hsH : s ≤ H)
    (hOwn : r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p)
    (hRej : r.isRejected p s) :
    ¬ r.offlineSlot s ∧ ¬ r.outOfTSlot s := by
  have hCls := (r.slot_classification p s).2.2.2.2 hRej
  simp [CertifiedNodeRun.offlineSlot, CertifiedNodeRun.outOfTSlot, hs1, hsH, hOwn, hCls.1, hCls.2]

/-- Combined `bad` slots for liveness given `rented` and `advBad`. -/
def CertifiedNodeRun.badSlots (r : CertifiedNodeRun I crypto n q delta mode rosterGen H)
    (rented advBad : MoltPetit.Model.ByzantineSlots) (s : Nat) : Prop :=
  rented s ∨ advBad s ∨ (r.offlineSlot s ∨ r.outOfTSlot s)

end Classification

/-! ## Separate mode-3 and liveness-only / finality-only premises -/

section Premises

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- Mode-3 duty on the certified prefix: every received mode-3 pair accepted by
    `validate_deployed_lock` (and passing `suffix_on_roster`) has `Mode3PrefixRosterOk`
    on its attested prefix `bs`. Discharged by `Mode3N7` in the general case, and without
    `N7` when only the genesis certificate verifies. -/
def CertifiedNodeRun.Mode3PrefixDuty
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) : Prop :=
  mode = .Lock →
    ∀ (p : r.Owner) (s : Nat) (isPost : Bool),
      1 ≤ s → s ≤ H →
      let now := if isPost then u64OfNat s else u64OfNat (s - 1)
      let r_slot := if isPost then r.post p s / r.K else r.pre p s / r.K
      let cands := if isPost then r.recvPostWire p s else r.recvPreWire p s
      ∀ cand ∈ filterRosterCands n now mode rosterGen (wireCertListToList cands),
        ∀ cert wsfx sc bs,
          cand = .WCC cert wsfx →
          build_deployed_suffix I crypto cert wsfx = ok sc →
          validate_deployed_lock I n now delta 0#u64 crypto cert sc = ok true →
          AttestsMode I crypto n q .Lock r.G r.sG cert bs →
          (∀ B ∈ (r.G :: bs.map Prod.fst).map toModelBlock,
            MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B r_slot) →
          Mode3PrefixRosterOk n r.G bs rosterGen

/-- **`N7`** (Mode 3 only): `rentedAt(v, r)` and `Stolen(v, j)` meeting the mode-3 budget
    (`LockstepTheftBudget`) with `σ = ⌈σ_t / K⌉`, `φ ≥ Δ + 1`, `ℓ ≥ 2n - 1 + σ`, and
    `φ' ≥ n - 1 + φ` (`p` in `LockstepTheftBudget` with `n + φ ≤ p + 1`); the honest-version
    rule (`ass:rotation-honest`); and the exposure link. Used only for `S1-mode 3`. -/
structure Mode3N7 {C : Type} (I : CryptoD C) (crypto : C) (n delta : U64)
    (G : Block) (rosterGen : Nat → Nat) (exposed : MoltPetit.Model.Exposure)
    (log : MoltPetit.Model.TimedLog) (K σ_t H : Nat)
    (rentedAt Stolen : Nat → Nat → Prop) (σ ℓ p φ : Nat) : Prop where
  hSigma : σ_t ≤ σ * K
  hPhi : delta.val + 1 ≤ φ
  hBudget : MoltPetit.Model.LockstepTheftBudget n.val rosterGen ℓ p rentedAt Stolen
  hLookback : 2 * n.val - 1 + σ ≤ ℓ
  hPushback : n.val + φ ≤ p + 1
  hRotHonest : ∀ ⦃r : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, r ≤ H + 1 → B.slot ≤ H →
    B ≠ toModelBlock G → B ∈ log r → DSigned I crypto n G B →
    ¬ rentedAt (MoltPetit.Model.producerForSlot n.val B.slot) r →
    ¬ Stolen (MoltPetit.Model.producerForSlot n.val B.slot) B.keyIndex →
    B.keyIndex = rosterGen (B.slot / n.val)
  hExpLink : ∀ ⦃s r : Nat⦄, 1 ≤ s → s ≤ H → r ≤ H + 1 →
    exposed s r →
    rentedAt (MoltPetit.Model.producerForSlot n.val s) r ∨
      Stolen (MoltPetit.Model.producerForSlot n.val s) (rosterGen (s / n.val))

/-- **`N2` (hashing new block, for `propose_returns`)**: `I.block_id` does not fail when
    proposing a new block on `signedPre p s` for any honest owner's slot `1 ≤ s ≤ H`. -/
def CertifiedNodeRun.N2HashOk
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) : Prop :=
  ∀ (p : r.Owner) (s : Nat) (cert : Hash) (suffix : SignedChain)
    (stO : CertStateG U64) (ts tipSig : Hash) (tipH tipH1 k : U64) (tipId ch : Hash),
    1 ≤ s → s ≤ H → r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    r.signedPre p s = .CC cert suffix →
    I.cert_state crypto cert = ok stO →
    I.cert_tip_sig crypto cert = ok ts →
    signed_tip_sig_from ts suffix = ok tipSig →
    signed_tip_height_from stO.tip_height suffix = ok tipH →
    signed_tip_id_from (tipHashOfState stO) suffix = ok tipId →
    tipH1.val = tipH.val + 1 →
    ∃ id : Hash, I.block_id crypto (u64OfNat s) tipH1 (some tipId) (some tipSig) ch k = ok id

/-- **`N4` (mode-3 run version input, liveness-only)**: in mode 3, the version input `ownKi`
    of every run at slot `s` is `rosterGen (s / n)`. -/
def CertifiedNodeRun.N4RosterInput
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) : Prop :=
  mode = .Lock → ∀ (p : r.Owner) (s : Nat) (ρ : ProducerRun),
    1 ≤ s → s ≤ H → r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p →
    ρ ∈ r.runs p s → ρ.ownKi.val = rosterGen (s / n.val)

end Premises

/-- Full-chain node run (all blocks in the suffix, only `genCert` verifies): extends
    `CertifiedNodeRunBase` with `hOnlyGenCert` instead of `hN0RecvPre` / `hN0RecvPost`. -/
structure FullChainNodeRun {C : Type} (I : CryptoD C) (crypto : C)
    (n q delta : U64) (mode : SelectMode) (rosterGen : Nat → Nat) (H : Nat)
    extends CertifiedNodeRunBase I crypto n q delta mode rosterGen H where
  /-- Full-chain assumption: only the genesis certificate verifies. -/
  hOnlyGenCert : ∀ cert : Hash, I.CryptoInst.cert_verify crypto cert = ok true → cert = genCert

end Rust
