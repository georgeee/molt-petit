import Mathlib
import Spec.TS

/-!
# The protocol model: blocks, chains, validity, signing executions,
exposure and key-rotation predicates.

Definitions only: no theorem, no proof. The development imports this file.
-/

/-! ### From `MoltPetit.Model.Definitions` -/

namespace MoltPetit.Model

/-- Quorum threshold `⌈2n/3⌉`. -/
def quorum (n : Nat) : Nat := (2 * n + 2) / 3

/-- Maximum tolerated Byzantine slots per `n`-slot window, `⌊(n-1)/3⌋`. -/
def maxByzantine (n : Nat) : Nat := (n - 1) / 3

/-- The designated producer index for a slot under round-robin rotation. -/
def producerForSlot (n slot : Nat) : Nat := slot % n
/--
A block.

`id` abstracts a collision-resistant hash of the block contents; the
implementation receives it from the caller's hashing layer rather than
computing a toy hash here.
-/
structure Block where
  slot : Nat
  height : Nat
  prev : Option Nat
  id : Nat
  /-- Commitment to the block payload: `contentsHash = H(payload)`. The
  payload itself travels out of band; the algorithm never inspects it. -/
  contentsHash : Nat
  /-- The **delegate-key index** the producer signed this block under. This
  is the per-producer signing-key version, carried *in band* so that the
  consensus order is the single agreed order in which key rotations take
  effect (see `MoltPetit/Model/KeyIndex.lean`). The verifier selects the public
  key as `keyFor (producerForSlot n slot) keyIndex`. -/
  keyIndex : Nat
deriving Repr, DecidableEq

/-- A chain is a linear history, lowest height first. -/
abbrev Chain := List Block

/-- Does block `b` occupy a slot in the half-open window `[u, u + len)`? -/
def blockInWindow (u len : Nat) (b : Block) : Bool :=
  decide (u ≤ b.slot ∧ b.slot < u + len)

/-- Number of chain blocks occupying slots in `[u, u + len)`. -/
def windowCount (c : Chain) (u len : Nat) : Nat :=
  (c.filter (blockInWindow u len)).length

/-- One window meets the quorum-density bound. -/
def windowDense (n : Nat) (c : Chain) (u : Nat) : Bool :=
  decide (quorum n ≤ windowCount c u n)

/--
All windows matured at tip slot `t` are dense.

A window `[u, u + n)` is matured once `u + n ≤ t + 1`, so the valid starts
are exactly `0, …, t + 1 - n`, i.e. `List.range (t + 2 - n)`.
-/
def maturedWindowsDense (n : Nat) (c : Chain) (t : Nat) : Bool :=
  (List.range (t + 2 - n)).all fun u => windowDense n c u

/-- Structural validity of a genesis block. -/
def genesisOk (b : Block) : Bool :=
  decide (b.height = 0 ∧ b.prev = none)

/-- Structural validity of `child` as the immediate successor of `parent`. -/
def childOk (parent child : Block) : Bool :=
  decide (child.height = parent.height + 1 ∧
          parent.slot < child.slot ∧
          child.prev = some parent.id)

/-- Every adjacent pair of the chain satisfies `childOk`. -/
def linksOk : Chain → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => childOk a b && linksOk (b :: rest)

/--
Full chain validation, replayed from genesis.

This is the rule every participant applies to every candidate chain before
adopting it as its best tip. It is the reference implementation; production
code may check matured windows incrementally per received block, which is
equivalent because earlier windows were checked when validating the parent.
-/
def validChain (n : Nat) (c : Chain) : Bool :=
  match c with
  | [] => true
  | g :: rest =>
    genesisOk g &&
    linksOk (g :: rest) &&
    (match (g :: rest).getLast? with
     | some tip => maturedWindowsDense n (g :: rest) tip.slot
     | none => true)

/--
Honest block production for slot `slot`.

Returns `some b` only if

* `slot` belongs to participant `me` under the rotation, and
* appending the new block to the current chain still passes full validation
  (in particular the cumulative density rule; otherwise the slot is skipped).

`newId` is the collision-resistant id of the new block, supplied by the
caller's hashing layer. The node's outer loop calls this at most once per
slot, which together with the conditions above realises the honest-slot
assumptions of the safety proof.
-/
def nextBlock (slot newId : Nat) (contentsHash keyIndex : Nat) (tip : Block) : Block :=
  { slot, height := tip.height + 1, prev := some tip.id, id := newId, contentsHash, keyIndex }

def produceBlock? (n me slot newId : Nat) (contentsHash keyIndex : Nat) (c : Chain) : Option Block :=
  if producerForSlot n slot = me then
    match c.getLast? with
    | none => none
    | some tip =>
      if validChain n (c ++ [nextBlock slot newId contentsHash keyIndex tip]) then
        some (nextBlock slot newId contentsHash keyIndex tip)
      else none
  else none

/--
Abstract signature operations over signature type `σ` and public-key type `pk`.

The message being signed is the block's content (slot, height, prev, id).
The signature itself is NOT part of the message — it is verified against it.
-/
structure SigOps (σ sk pk : Type) where
  /-- Sign a block with the given secret key. -/
  sign   : sk → Block → σ
  /-- Verify that `sig` is a valid signature of `block` under `key`. -/
  verify : pk → Block → σ → Bool

/--
The **versioned** public-key directory.

`registry i j` is the public key of participant `i`'s delegate key at index
`j`, written `dk(i, j)`. Participant `i` produces the slots `s`
with `s % n = i`; which of its delegate keys is in force is the per-block
`keyIndex`, carried in band. The verifier looks up
`registry (producerForSlot n slot) keyIndex`. The original *static* registry
is the special case where each participant pins a single index — recovered by
`indexed_reduces_to_static` (see `MoltPetit/Model/KeyIndex.lean`).
-/
abbrev KeyRegistry (pk : Type) := Nat → Nat → pk

/--
A block as it appears on the wire: content plus a detached signature.

The proof layer works with `Block` (no signature). The protocol layer works
with `SignedBlock σ`, verifying signatures before accepting blocks.
-/
structure SignedBlock (σ : Type) where
  block : Block
  sig   : σ
deriving Repr

/-- A signed chain. -/
abbrev SignedChain (σ : Type) := List (SignedBlock σ)

/-- Extract the unsigned blocks from a signed chain. -/
def stripSigs {σ : Type} (sc : SignedChain σ) : Chain :=
  sc.map SignedBlock.block

/-- Verify the signature of one signed block against the versioned directory,
selecting the key by the block's producer **and its in-band `keyIndex`**. -/
def sigOk {σ sk pk : Type} (n : Nat) (ops : SigOps σ sk pk) (registry : KeyRegistry pk)
    (sb : SignedBlock σ) : Bool :=
  ops.verify (registry (producerForSlot n sb.block.slot) sb.block.keyIndex) sb.block sb.sig

/-- True iff every block in the signed chain has a valid signature. -/
def sigsOk {σ sk pk : Type} (n : Nat) (ops : SigOps σ sk pk) (registry : KeyRegistry pk)
    (sc : SignedChain σ) : Bool :=
  sc.all (sigOk n ops registry)

/--
Correctness of the signature scheme: a signature produced with `sk_i`
verifies under the registry entry `registry[i]`, whenever `i` is the
designated producer of the block's slot.
-/
structure SigCorrect {σ sk pk : Type} (n : Nat)
    (ops : SigOps σ sk pk) (registry : KeyRegistry pk) (keyPair : Nat → Nat → sk) :
    Prop where
  verify_sign :
    ∀ (i j : Nat) (b : Block),
      producerForSlot n b.slot = i → b.keyIndex = j →
      ops.verify (registry i j) b (ops.sign (keyPair i j) b) = true

/--
Full validation of a signed chain: signature check + structural validity.

`sigsOk` is checked first so invalid-signature blocks are rejected before
the more expensive structural replay.
-/
def validSignedChain {σ sk pk : Type} (n : Nat) (ops : SigOps σ sk pk)
    (registry : KeyRegistry pk) (sc : SignedChain σ) : Bool :=
  sigsOk n ops registry sc && validChain n (stripSigs sc)

/--
Honest signed block production.

Signs the candidate block with `myKey`, then returns `some sb` only if:
- the slot belongs to `me` under the rotation,
- the signature verifies against the registry entry for this slot, and
- the extended chain is structurally valid.

The block is signed *before* the validity check so the signature is part of
what the chain validator sees (matching exactly what other participants
receive on the wire).
-/
def produceSignedBlock? {σ sk pk : Type} (n me slot newId : Nat) (contentsHash keyIndex : Nat)
    (ops : SigOps σ sk pk) (registry : KeyRegistry pk) (myKey : sk)
    (sc : SignedChain σ) : Option (SignedBlock σ) :=
  if producerForSlot n slot ≠ me then none
  else
    match (stripSigs sc).getLast? with
    | none => none
    | some tip =>
      let b  := nextBlock slot newId contentsHash keyIndex tip
      let sb : SignedBlock σ := { block := b, sig := ops.sign myKey b }
      if validSignedChain n ops registry (sc ++ [sb]) then some sb else none

/--
What a certificate claims about the prefix chain it attests to.

`tail` carries the last ≤ n-1 stripped prefix blocks (slot info only matters
for density; no signatures needed here since the cert already vouches for them).
-/
structure CertClaim where
  tipId     : Nat
  tipSlot   : Nat
  tipHeight : Nat
  tail      : List Block   -- boundary buffer: stripped prefix blocks near the tip
  deriving Repr, DecidableEq

/-- What a client can read off a claim without the tail blocks' other fields:
the tip, and the tail's slots. Every density window reads only slots. -/
def claimView (cl : CertClaim) : Nat × Nat × Nat × List Nat :=
  (cl.tipId, cl.tipSlot, cl.tipHeight, cl.tail.map (·.slot))

/-- Abstract certificate operations over certificate type `α`. -/
structure CertOps (α : Type) where
  /-- Extract the claim embedded in the certificate. -/
  claim    : α → CertClaim
  /-- Verify the certificate (e.g. verify a ZK proof; always cheap). -/
  verify   : α → Bool
  /-- Extend the certificate by one new validated (stripped) block. -/
  generate : α → Block → α

/-- A chain: a certificate for the prefix plus a signed suffix. -/
structure CertifiedChain (α σ : Type) where
  cert   : α
  suffix : SignedChain σ
  deriving Repr

/-- Effective tip height of a certified chain. -/
def certTipHeight {α σ : Type} (ops : CertOps α) (cc : CertifiedChain α σ) : Nat :=
  cc.suffix.getLast?.map (·.block.height) |>.getD (ops.claim cc.cert).tipHeight

/-- Effective tip slot of a certified chain. -/
def certTipSlot {α σ : Type} (ops : CertOps α) (cc : CertifiedChain α σ) : Nat :=
  cc.suffix.getLast?.map (·.block.slot) |>.getD (ops.claim cc.cert).tipSlot

/--
Validate a signed suffix as a continuation of a certified prefix.

Steps:
1. Verify every suffix block's signature against the registry.
2. Check the structural link from cert tip to first suffix block.
3. Check adjacent structural links within the suffix.
4. Check density of newly matured windows, counting from `tail ++ suffix`.
-/
def validateSuffix {α σ sk pk : Type} (n : Nat)
    (sigOps : SigOps σ sk pk) (registry : KeyRegistry pk)
    (certOps : CertOps α) (cert : α)
    (suffix : SignedChain σ) : Bool :=
  -- strip sigs once; structural checks work on Block
  let chain := stripSigs suffix
  sigsOk n sigOps registry suffix &&
  match chain with
  | [] => true
  | first :: rest =>
    let c := certOps.claim cert
    decide (first.height = c.tipHeight + 1 ∧
            c.tipSlot < first.slot ∧
            first.prev = some c.tipId) &&
    linksOk (first :: rest) &&
    (match (first :: rest).getLast? with
     | none   => true
     | some t =>
         let buf := c.tail ++ (first :: rest)
         let lo  := c.tipSlot + 2 - n
         let hi  := t.slot + 2 - n
         (List.range (hi - lo)).all fun d => windowDense n buf (lo + d))

/-- Full validation of a certified chain. -/
def validateCertifiedChain {α σ sk pk : Type} (n : Nat)
    (sigOps : SigOps σ sk pk) (registry : KeyRegistry pk)
    (certOps : CertOps α) (cc : CertifiedChain α σ) : Bool :=
  certOps.verify cc.cert &&
  validateSuffix n sigOps registry certOps cc.cert cc.suffix

/-- Certified chain selection. -/
def selectCertifiedChain {α σ sk pk : Type} (n now : Nat)
    (sigOps : SigOps σ sk pk) (registry : KeyRegistry pk)
    (certOps : CertOps α) (current candidate : CertifiedChain α σ) :
    CertifiedChain α σ :=
  if validateCertifiedChain n sigOps registry certOps candidate &&
     decide (certTipSlot certOps candidate ≤ now) &&
     (certTipHeight certOps candidate > certTipHeight certOps current ∨
      (certTipHeight certOps candidate = certTipHeight certOps current ∧
       certTipSlot certOps candidate > certTipSlot certOps current))
  then candidate
  else current

/--
Honest signed block production for a certified chain.

Returns `(signedBlock, updated chain)` iff the slot belongs to `me`, the
signature check passes, and the extended suffix is structurally valid.
-/
def produceBlockCert? {α σ sk pk : Type} (n me slot newId : Nat) (contentsHash keyIndex : Nat)
    (sigOps : SigOps σ sk pk) (registry : KeyRegistry pk) (myKey : sk)
    (certOps : CertOps α) (cc : CertifiedChain α σ) :
    Option (SignedBlock σ × CertifiedChain α σ) :=
  if producerForSlot n slot ≠ me then none
  else
    let c   := certOps.claim cc.cert
    let tip : Block :=
      cc.suffix.getLast?.map (·.block) |>.getD
        { slot := c.tipSlot, height := c.tipHeight, prev := none, id := c.tipId, contentsHash := 0, keyIndex := 0 }
    let b  : Block         := { slot, height := tip.height + 1, prev := some tip.id, id := newId, contentsHash, keyIndex }
    let sb : SignedBlock σ := { block := b, sig := sigOps.sign myKey b }
    let newSuffix := cc.suffix ++ [sb]
    if validateSuffix n sigOps registry certOps cc.cert newSuffix then
      some (sb, { cert := cc.cert, suffix := newSuffix })
    else none

/-- The set of blocks produced in each slot, over the whole execution. -/
abbrev SlotRecord := Nat → Finset Block

/-- A slot-based adversary schedule. `bad s` means the adversary owns slot `s`. -/
abbrev ByzantineSlots := Nat → Prop

/-- The block stored at a given height. -/
def blockAt? (c : Chain) (h : Nat) : Option Block := getElem? c h

/-- List index and stored height agree. -/
def SequentialHeights (c : Chain) : Prop :=
  ∀ ⦃h⦄ ⦃B : Block⦄, blockAt? c h = some B → B.height = h

/-- Slots strictly increase along the chain. -/
def StrictSlots (c : Chain) : Prop :=
  c.Pairwise fun a b => a.slot < b.slot

/-- Genesis has no parent; every later block points at its predecessor's id. -/
def ParentLinked (c : Chain) : Prop :=
  ∀ ⦃h⦄ ⦃B : Block⦄, blockAt? c h = some B →
    match h with
    | 0 => B.prev = none
    | k + 1 => ∃ P : Block, blockAt? c k = some P ∧ B.prev = some P.id

/--
Cumulative window density: every window matured at any chain block is
quorum-dense. Window `[u, u + n)` is matured at block `D` once
`u + n ≤ D.slot + 1`.
-/
def MaturedWindowsDense (n : Nat) (c : Chain) : Prop :=
  ∀ ⦃m⦄ ⦃D : Block⦄, blockAt? c m = some D →
    ∀ u, u + n ≤ D.slot + 1 →
      quorum n ≤ windowCount c u n

/-- Semantic validity of a chain. -/
def ValidChain (n : Nat) (c : Chain) : Prop :=
  SequentialHeights c ∧ StrictSlots c ∧ ParentLinked c ∧ MaturedWindowsDense n c

/-- Every chain block was actually produced (appears in the slot record). -/
def ChainInRecord (record : SlotRecord) (c : Chain) : Prop :=
  ∀ ⦃k⦄ ⦃B : Block⦄, blockAt? c k = some B → B ∈ record B.slot

/-- Block ids are globally injective across the record (hashes don't collide). -/
def IdInjective (record : SlotRecord) : Prop :=
  ∀ s t, ∀ ⦃B B' : Block⦄,
    B ∈ record s → B' ∈ record t → B.id = B'.id → B = B'

/-- No two different blocks on the two chains being compared share a block id. -/
def ChainsIdInjective (c c' : Chain) : Prop :=
  ∀ ⦃B B' : Block⦄, (B ∈ c ∨ B ∈ c') → (B' ∈ c ∨ B' ∈ c') → B.id = B'.id → B = B'

open Classical in
/-- The Byzantine slots inside the window `[u, u + n)`. -/
noncomputable def badSlotsIn (bad : ByzantineSlots) (u n : Nat) : Finset Nat :=
  (Finset.Ico u (u + n)).filter fun s => bad s

/-- At most `⌊(n-1)/3⌋` Byzantine slots in any `n` consecutive slots. -/
def ByzantineBounded (n : Nat) (bad : ByzantineSlots) : Prop :=
  ∀ u, (badSlotsIn bad u n).card ≤ maxByzantine n

/--
The signing log of honest participants: `signed i s = some B` iff honest
participant `i` signed exactly the block `B` for slot `s`, and `none` if it
signed nothing there.

That this is a partial *function* (at most one block per participant per
slot) is precisely the honest behaviour of the implementation: the node's
outer loop calls production at most once per slot.
-/
abbrev SigningLog := Nat → Nat → Option Block

open MoltPetit in
/-- Inject a model chain into the TS representation (block fields inline in
the cons cells; `Nat` fields cast to `Int`). -/
def toTSChain : Chain → MoltPetit.Chain
  | [] => .nil
  | b :: rest => .cons b.slot b.height (b.prev.map Int.ofNat) b.id b.contentsHash b.keyIndex (toTSChain rest)

open MoltPetit in
/-- Inject a model certificate claim into the TS representation. -/
def toTSClaim (cl : CertClaim) : MoltPetit.CertClaim :=
  { tipId := cl.tipId, tipSlot := cl.tipSlot, tipHeight := cl.tipHeight
  , tail := toTSChain cl.tail }

open MoltPetit in
/-- Slots of nonnegative present (`flag = 1 ∧ 0 ≤ s`) entries in a TS tail buffer,
oldest first, projected to `Nat`. Negative slots are ignored because
`suffixLo ≥ 0` causes `tailOfBuffer` to drop them automatically. -/
def tsTailSlots : MoltPetit.Tail → List Nat
  | .tnil => []
  | .tcons f s tl => if f = 1 ∧ 0 ≤ s then s.toNat :: tsTailSlots tl else tsTailSlots tl

open MoltPetit in
/-- Model-level view of a TS certificate's public state: `(tipId, tipSlot,
tipHeight, filtered tail slots)` retaining entries with `tipSlot.toNat + 2 - n ≤ s`,
mirroring Rust `stateView`. -/
def tsStateView (n : Nat) (st : MoltPetit.CertState) : Nat × Nat × Nat × List Nat :=
  (st.tipId.toNat, st.tipSlot.toNat, st.tipHeight.toNat,
    (tsTailSlots st.tail).filter fun s => decide (st.tipSlot.toNat + 2 - n ≤ s))

/-- Inject a model signed chain (signature handles are `Int`) into the TS
representation. -/
def toTSSigned : SignedChain MoltPetit.RawSignature → MoltPetit.SignedChain
  | [] => .nil
  | sb :: rest =>
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig (toTSSigned rest)

/--
Block `B` carries a signature that verifies — with the TS dictionary
`sigOps` — under the public key of its slot's designated producer.

This is the per-block residue of a passing `sigsOk` run, and (after the
signed-grounding change) of every fold of a grounded certificate: **every
block of a TS-validated certified chain is `TSSigned`**, adversarial slots
included — the adversary signs its own blocks with its own key, which is
exactly what `keyFor (producerForSlot n B.slot)` looks up.
-/
def TSSigned (n : Nat) (sigOps : MoltPetit.SigOps) (B : Block) : Prop :=
  ∃ sig : MoltPetit.RawSignature,
    sigOps.verify (sigOps.keyFor (producerForSlot n B.slot) B.keyIndex)
      B.slot B.height (B.prev.map Int.ofNat) B.id sig = true

/-- `sig` verifies for `B` under its slot producer's key at the version `B`
states, under the TS dictionary. -/
def TSSigOn (n : Nat) (sigOps : MoltPetit.SigOps) (B : Block)
    (sig : MoltPetit.RawSignature) : Prop :=
  sigOps.verify (sigOps.keyFor (producerForSlot n B.slot) B.keyIndex)
    B.slot B.height (B.prev.map Int.ofNat) B.id sig = true

/-- Block `B` is **formed from the genesis** `G` under the TS dictionary:
it is `G`, or its id is the id hash of its fields and a signature
that verifies for a parent formed from `G`, whose id it names. -/
inductive TSFormed (n : Nat) (sigOps : MoltPetit.SigOps) (G : Block) : Block → Prop
  | genesis : TSFormed n sigOps G G
  | step {P B : Block} {ps : MoltPetit.RawSignature} :
      TSFormed n sigOps G P → TSSigOn n sigOps P ps → B.prev = some P.id →
      sigOps.blockId B.slot B.height (B.prev.map Int.ofNat) ps B.contentsHash B.keyIndex = B.id →
      TSFormed n sigOps G B

/-- The certificate's tip signature `s` verifies for a block formed from the
genesis that is the claim's tip (part of the TS client's certificate
assumption: the fold exposes the tip's signature). -/
def TSTipSigned (n : Nat) (sigOps : MoltPetit.SigOps) (G : Block) (cl : CertClaim)
    (s : MoltPetit.RawSignature) : Prop :=
  ∃ T : Block, T.id = cl.tipId ∧ T.slot = cl.tipSlot ∧ T.height = cl.tipHeight ∧
    TSFormed n sigOps G T ∧ TSSigOn n sigOps T s

/--
A certificate claim is **grounded in genesis `G`** when it arose from the
genesis claim by folding in one **signed** block at a time, each fold
checking the protocol rules. This is the inductive model of the
certificate primitive: *certificate unforgeability* says a certificate
that verifies carries a grounded claim — the proof system cannot attest a
fold that never happened.

The fold checks are exactly computable from the claim and the block (no
chain needed):

* the new block links to the claimed tip (height, slot, parent id);
* the new block carries a signature verifying under the public key of its
  slot's designated producer (`TSSigned` — certificates are over *signed*
  chains; the certified prefix never escapes the signature discipline);
* every window the new block matures is quorum-dense, counted over
  `tail ++ [b]` — sound because the tail holds precisely the prefix blocks
  with slot ≥ tipSlot + 2 - n, and newly matured windows start no earlier;
* the tail is then re-filtered to the new bound.
-/
inductive GroundedCert (n : Nat) (Signed : Block → Prop) (G : Block) :
    CertClaim → Prop
  | genesis :
      genesisOk G = true →
      G.slot = 0 →
      GroundedCert n Signed G
        { tipId := G.id, tipSlot := G.slot, tipHeight := G.height
        , tail := [G].filter fun x => decide (G.slot + 2 - n ≤ x.slot) }
  | extend (cl : CertClaim) (b : Block) :
      GroundedCert n Signed G cl →
      b.height = cl.tipHeight + 1 →
      cl.tipSlot < b.slot →
      b.prev = some cl.tipId →
      Signed b →
      (∀ u : Nat, cl.tipSlot + 2 ≤ u + n → u + n ≤ b.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ [b]) u n) →
      GroundedCert n Signed G
        { tipId := b.id, tipSlot := b.slot, tipHeight := b.height
        , tail := (cl.tail ++ [b]).filter fun x => decide (b.slot + 2 - n ≤ x.slot) }

/--
**Hash collision resistance over the blocks that can occur.** Every block
of a TS-validated certified chain is the genesis or carries a verifying
producer signature (`TSSigned` — adversarial blocks included: the
adversary signs with its own key). So collision resistance is only ever
needed on this domain; quantifying over *all* of `Block` would be
vacuously false (the type contains colliding values that no execution
produces).
-/
def SignedHashInjective (Signed : Block → Prop) (G : Block) : Prop :=
  ∀ ⦃B B' : Block⦄,
    (B = G ∨ Signed B) → (B' = G ∨ Signed B') →
    B.id = B'.id → B = B'

/-- What was signed at each **real** slot: `log r` is the set of blocks whose
producer signature was created at real slot `r`. Who could sign under which
key at that time is the business of `Exposure`/`SigningExecution` below. -/
abbrev TimedLog := Nat → Finset Block

/-- `B` carries a signature that exists somewhere in the execution (or is
the genesis, which is publicly known). The domain of id injectivity. -/
def SignedEver (log : TimedLog) (G : Block) (B : Block) : Prop :=
  B = G ∨ ∃ r, B ∈ log r

/-- `B` exists by real slot `R`: it is the genesis or was signed at some
real slot `≤ R`. -/
def AvailableAt (log : TimedLog) (G : Block) (B : Block) (R : Nat) : Prop :=
  B = G ∨ ∃ r ≤ R, B ∈ log r

/-- Key exposure: `exposed s r` holds when, at real slot `r`, someone other
than its honest holder can sign under the key that verifies stamp `s` — the
stamp's seat is Byzantine, or that key has been stolen. Arbitrary in time: a
stolen key signs whenever its thief likes, any stamp it verifies. -/
abbrev Exposure := Nat → Nat → Prop

/-- Causal signing order for admissible blocks (and the genesis): an admissible
block naming an occurring admissible block (or `G`) as its parent was signed
only once that parent existed in the log. The signing hypothesis
`exposure_no_early_signing_on`, `exposure_no_early_signing_ever_on`, and
`rust_deployed_no_early_signing` actually use. -/
def ChainOrderOn (Adm : Block → Prop) (log : TimedLog) (G : Block) : Prop :=
  ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, B ∈ log r → Adm B →
    SignedEver log G C → (C = G ∨ Adm C) → B.prev = some C.id → AvailableAt log G C r

/-- Custody and collision resistance for admissible blocks (and the genesis),
without causal signing order (`chain_order`): the signing hypothesis the
cumulative-budget (`ExposureBoundedEver`) safety theorems actually use. -/
structure SigningCustodyIdOn (Adm : Block → Prop) (exposed : Exposure) (log : TimedLog)
    (G : Block) : Prop where
  honest_once : ∀ ⦃r r' : Nat⦄ ⦃B B' : Block⦄, B ∈ log r → B' ∈ log r' → Adm B → Adm B' →
    B.slot = B'.slot → ¬ exposed B.slot r → ¬ exposed B.slot r' → B = B'
  id_inj : ∀ ⦃B B' : Block⦄, SignedEver log G B → SignedEver log G B' →
    (B = G ∨ Adm B) → (B' = G ∨ Adm B') → B.id = B'.id → B = B'

/--
The signing execution restricted to the blocks a validator admits. `Adm B`
is the per-block acceptance check a verifier runs: the block's signature
verifies, its id is *formed* (the hash of its preimage taken over its
parent's actual signature, which the verifier's hashing layer recomputes),
and, for mode 2, its declared version meets the schedule. Every field is
claimed only for admissible blocks (and the genesis): a block no verifier
would accept --- an unformed id, a dangling or copied parent reference, a
retired key --- may be signed by anyone, at any time, under any key, without
falsifying the hypothesis.

* `honest_once`: per stamp, at most one admissible block is signed while the
  stamp is unexposed.
* `chain_order`: an admissible block that names an occurring admissible block
  (or the genesis) as its parent was signed only once that parent existed ---
  its signature covers its id, whose preimage contains the parent's signature.
* `id_inj`: collision resistance among admissible blocks and the genesis.

`SigningExecution` implies the case `Adm = fun _ => True`.
-/
structure SigningExecutionOn (Adm : Block → Prop) (exposed : Exposure) (log : TimedLog)
    (G : Block) : Prop where
  honest_once : ∀ ⦃r r' : Nat⦄ ⦃B B' : Block⦄, B ∈ log r → B' ∈ log r' → Adm B → Adm B' →
    B.slot = B'.slot → ¬ exposed B.slot r → ¬ exposed B.slot r' → B = B'
  chain_order : ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, B ∈ log r → Adm B →
    SignedEver log G C → (C = G ∨ Adm C) → B.prev = some C.id → AvailableAt log G C r
  id_inj : ∀ ⦃B B' : Block⦄, SignedEver log G B → SignedEver log G B' →
    (B = G ∨ Adm B) → (B' = G ∨ Adm B') → B.id = B'.id → B = B'

/-- Project the causal signing order hypothesis from `SigningExecutionOn`. -/
def SigningExecutionOn.toChainOrder {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog}
    {G : Block} (hexec : SigningExecutionOn Adm exposed log G) : ChainOrderOn Adm log G :=
  hexec.chain_order

/-- Project the custody-and-id-injectivity bundle from `SigningExecutionOn`. -/
def SigningExecutionOn.toCustodyId {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog}
    {G : Block} (hexec : SigningExecutionOn Adm exposed log G) :
    SigningCustodyIdOn Adm exposed log G :=
  ⟨hexec.honest_once, hexec.id_inj⟩

/-- Honest clocks, for admissible blocks only. -/
def HonestClockOn (Adm : Block → Prop) (σ : Nat) (exposed : Exposure) (log : TimedLog) : Prop :=
  ∀ ⦃r : Nat⦄ ⦃B : Block⦄, B ∈ log r → Adm B → ¬ exposed B.slot r → B.slot ≤ r + σ

/-- Honest signing lag bound, for admissible non-genesis blocks: every admissible non-genesis
block signed at real slot `r` while its slot is unexposed is signed at most `δ_s` real slots
after its block slot (`δ_s = 0` means honest signers never sign later than their own slot). -/
def HonestLagOn (Adm : Block → Prop) (δ_s : Nat) (exposed : Exposure)
    (log : TimedLog) (G : Block) : Prop :=
  ∀ ⦃r : Nat⦄ ⦃B : Block⦄, B ∈ log r → Adm B → B ≠ G → ¬ exposed B.slot r → r ≤ B.slot + δ_s

open Classical in
/-- The exposure budget with lookback `ℓ` and freshness `φ`: of any `n`
consecutive stamps `[v, v + n)`, at most `maxByzantine n` have a key exposed
at some real slot `r` with `v - ℓ ≤ r < v + n + φ` — from `ℓ` slots before
the window starts to `φ` slots after it ends. Exposure outside that stretch
is not charged to the window. -/
def ExposureBounded (n ℓ φ : Nat) (exposed : Exposure) : Prop :=
  ∀ v, ((Finset.Ico v (v + n)).filter fun s =>
      ∃ r, v ≤ r + ℓ ∧ r < v + n + φ ∧ exposed s r).card
    ≤ maxByzantine n

open Classical in
/-- The cumulative exposure budget with freshness `φ`: of any `n` consecutive
stamps `[v, v + n)`, at most `maxByzantine n` have a key exposed at any real
slot before `v + n + φ`, however long before the window. It implies
`ExposureBounded n ℓ φ` for every `ℓ`, and needs no clock hypothesis. -/
def ExposureBoundedEver (n φ : Nat) (exposed : Exposure) : Prop :=
  ∀ v, ((Finset.Ico v (v + n)).filter fun s => ∃ r, r < v + n + φ ∧ exposed s r).card
    ≤ maxByzantine n

/--
Honest-block delivery for chain `c` and window `[u, u + n)`: every honest
slot of the window has a produced block that is already part of `c`.

This packages two operational facts: honest producers were live in their
slots (they produced), and the network delivered their blocks in time for
the current producer to have built on them (synchrony). The Byzantine
budget then guarantees the window is quorum-dense
(`window_dense_of_honest_cover`).
-/
def HonestBlocksCover (bad : ByzantineSlots) (record : SlotRecord)
    (c : Chain) (u n : Nat) : Prop :=
  ∀ s, ¬ bad s → u ≤ s → s < u + n → ∃ B : Block, B ∈ record s ∧ B ∈ c
namespace ProverTiming

/-- Time to produce one certificate covering `k` block transitions:
a large shared baseline plus a linear per-transition cost. -/
def certTime (baseline perBlock k : ℚ) : ℚ := baseline + k * perBlock

/-- One prover cycle: folding a backlog of `u` blocks takes
`certTime u`; with at most one block arriving per slot of length `τ`,
at most `certTime u / τ` blocks are uncovered when the certificate
lands — the next backlog. -/
def nextBacklog (baseline perBlock τ u : ℚ) : ℚ :=
  certTime baseline perBlock u / τ

/-- The uncovered suffix peaks just before a certificate lands: the
backlog being folded plus everything that arrived during the fold. -/
def peakSuffix (baseline perBlock τ u : ℚ) : ℚ :=
  u + nextBacklog baseline perBlock τ u

/-- Backlog across successive prover runs, from an initial backlog. -/
def backlog (baseline perBlock τ u₀ : ℚ) : ℕ → ℚ
  | 0 => u₀
  | j + 1 => nextBacklog baseline perBlock τ (backlog baseline perBlock τ u₀ j)

/-- **The recommended slot duration**: `perBlock + 2 · baseline / n`.
Sufficient and necessary (over steady states) for a single-prover node
to keep its chain within certificate + `n` slots' worth of blocks. -/
def recommendedSlot (n baseline perBlock : ℚ) : ℚ :=
  perBlock + 2 * baseline / n
end ProverTiming

def tipSlotD (c : Chain) : Nat :=
  c.getLast?.map Block.slot |>.getD 0

def tipHeightD (c : Chain) : Nat :=
  c.getLast?.map Block.height |>.getD 0

/-- The genesis block for a fresh deployment: slot 0, height 0, no parent,
key index 0 (producer 0's initial delegate key). -/
def genesisBlock (id : Nat) : Block :=
  { slot := 0, height := 0, prev := none, id, contentsHash := 0, keyIndex := 0 }

/-- An honest slot contains at most one produced block. -/
def HonestSlotsUnique (bad : ByzantineSlots) (record : SlotRecord) : Prop :=
  ∀ s, ¬ bad s →
    ∀ ⦃B B' : Block⦄, B ∈ record s → B' ∈ record s → B = B'

def livenessBudget (n : Nat) : Nat := min (maxByzantine n) ((n + 3) / 6)

def ByzantineBoundedG (g n : Nat) (bad : ByzantineSlots) : Prop :=
  ∀ u, (badSlotsIn bad u n).card ≤ g

open Classical in
noncomputable def honestSlotsIn (bad : ByzantineSlots) (u len : Nat) : Nat :=
  ((Finset.Ico u (u + len)).filter fun s => ¬ bad s).card

noncomputable def minHonestHeight (Honest : Type) [Nonempty Honest]
    (postChain : Honest → Nat → Chain) (t : Nat) : Nat :=
  sInf { h : Nat | ∃ v : Honest, (postChain v t).length = h }

structure SyncExecution (n : Nat) (bad : ByzantineSlots) where
  Honest         : Type
  honestNonempty : Nonempty Honest
  /-- Maps `producerForSlot n s` to its honest node handle when `¬ bad s`. -/
  honestOf       : Nat → Option Honest
  honest_mapped  : ∀ s, 1 ≤ s → ¬ bad s → ∃ p : Honest, honestOf (producerForSlot n s) = some p
  genesisId      : Nat
  preChain       : Honest → Nat → Chain
  postChain      : Honest → Nat → Chain
  record         : SlotRecord
  /-- Slot 0 genesis pin: every honest node starts valid at slot 0 with length ≥ 1. -/
  init_post      : ∀ v : Honest,
    validChain n (postChain v 0) = true ∧ tipSlotD (postChain v 0) ≤ 0 ∧
    1 ≤ (postChain v 0).length ∧ ChainInRecord record (postChain v 0)
  genesis_rec    : genesisBlock genesisId ∈ record 0
  /-- Every honest chain is rooted at this execution's genesis block. -/
  head_genesis   : ∀ (v : Honest) (t : Nat),
    (postChain v t).head? = some (genesisBlock genesisId) ∧
    (preChain v (t + 1)).head? = some (genesisBlock genesisId)
  /-- Validity, timeliness, and record membership at end of every slot `t`. -/
  post_valid     : ∀ (v : Honest) (t : Nat),
    validChain n (postChain v t) = true ∧ tipSlotD (postChain v t) ≤ t ∧
    ChainInRecord record (postChain v t)
  /-- Transition `postChain v t → preChain v (t + 1)` preserves validity, `tipSlotD ≤ t + 1`,
      record membership, and lexicographic `(length, tipSlotD)` monotonicity. -/
  pre_step       : ∀ (v : Honest) (t : Nat),
    validChain n (preChain v (t + 1)) = true ∧ tipSlotD (preChain v (t + 1)) ≤ t + 1 ∧
    ChainInRecord record (preChain v (t + 1)) ∧
    ((postChain v t).length < (preChain v (t + 1)).length ∨
     ((preChain v (t + 1)).length = (postChain v t).length ∧
      tipSlotD (postChain v t) ≤ tipSlotD (preChain v (t + 1))))
  /-- Transition `preChain v s → postChain v s` (`1 ≤ s`) is `(length, tipSlotD)`-monotone. -/
  pre_to_post    : ∀ (v : Honest) (s : Nat), 1 ≤ s →
    (preChain v s).length < (postChain v s).length ∨
    ((postChain v s).length = (preChain v s).length ∧
     tipSlotD (preChain v s) ≤ tipSlotD (postChain v s))
  /-- Sub-slot honest delivery (`1 ≤ s`): if honest `p` produces `b` at slot `s`, every
      honest node ends slot `s` with
      `(length, tipSlotD) ≥_lex ((preChain p s ++ [b]).length, s)`. -/
  honest_delivery : ∀ (s : Nat) (p : Honest) (b : Block) (newId ch ki : Nat),
    1 ≤ s → ¬ bad s → honestOf (producerForSlot n s) = some p →
    produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some b →
    ∀ v : Honest,
      (postChain v s).length > (preChain p s ++ [b]).length ∨
      ((postChain v s).length = (preChain p s ++ [b]).length ∧
       s ≤ tipSlotD (postChain v s))
  /-- Honest-height invariant: every block recorded in an honest slot `s` has height + 1
      at most the minimum honest chain length at end of slot `s`. -/
  honest_height_invariant : ∀ s, ¬ bad s → ∀ B ∈ record s,
    B.height + 1 ≤ @minHonestHeight Honest honestNonempty postChain s
  honestSlotsUnique : HonestSlotsUnique bad record
  idInjective       : IdInjective record
  /-- Before an honest slot `t + 1`, no honest chain has a tip at `t + 1`. -/
  pre_honest_strict : ∀ (v : Honest) (t : Nat), ¬ bad (t + 1) →
    tipSlotD (preChain v (t + 1)) ≤ t
  /-- Every block recorded in an honest slot `s ≥ 1` is the honest
      producer's own extension of its pre-slot chain (no forged honest-slot blocks). -/
  honest_record_from_pre : ∀ (s : Nat) (p : Honest) (B : Block), 1 ≤ s → ¬ bad s →
    honestOf (producerForSlot n s) = some p → B ∈ record s →
    ∃ newId ch ki, produceBlock? n (producerForSlot n s) s newId ch ki (preChain p s) = some B

/-- Genesis as a def on `genesisId`. -/
def SyncExecution.genesis {n : Nat} {bad : ByzantineSlots} (exec : SyncExecution n bad) : Block :=
  genesisBlock exec.genesisId

attribute [instance] SyncExecution.honestNonempty

def ProdSucceeds {n : Nat} {bad : ByzantineSlots} (exec : SyncExecution n bad) (s : Nat) : Prop :=
  ∃ (p : exec.Honest) (b : Block) (newId ch ki : Nat),
    exec.honestOf (producerForSlot n s) = some p ∧
    produceBlock? n (producerForSlot n s) s newId ch ki (exec.preChain p s) = some b

end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyIndex` -/

namespace MoltPetit.Model

/-- The validator's **in-band key-rotation rule**: scanning the chain from
genesis (lowest height first), no earlier block of a producer may carry a
*higher* index than a later block of the same producer. Equivalently, each
producer's indices are non-decreasing in height — a rotation only ever moves
forward, and the move is ordered by consensus like any other block. -/
def keyMonoOk (n : Nat) : Chain → Bool
  | [] => true
  | b :: rest =>
      rest.all (fun b' =>
        decide (producerForSlot n b.slot = producerForSlot n b'.slot →
          b.keyIndex ≤ b'.keyIndex))
      && keyMonoOk n rest

/-- The semantic counterpart of `keyMonoOk`: for any two chain positions of
the **same producer**, the earlier one's index is ≤ the later one's. -/
def KeyIndexMonotone (n : Nat) (c : Chain) : Prop :=
  ∀ ⦃i j : Nat⦄ ⦃B B' : Block⦄, blockAt? c i = some B → blockAt? c j = some B' →
    i ≤ j → producerForSlot n B.slot = producerForSlot n B'.slot →
    B.keyIndex ≤ B'.keyIndex

/-- The full indexed validator: structural validity **and** the in-band
monotone-index rule. -/
def validChainK (n : Nat) (c : Chain) : Bool :=
  validChain n c && keyMonoOk n c

/-- The consensus-maintained **floor** for participant `i`: the highest
delegate index participant `i` has used anywhere in the chain. It is a pure
function of the (consensus-ordered) chain — the in-band counter. -/
def keyFloor (n : Nat) (c : Chain) (i : Nat) : Nat :=
  ((c.filter (fun b => decide (producerForSlot n b.slot = i))).map Block.keyIndex).foldl max 0

/-- Mode 1's **signed** validator: versioned-registry signatures plus
structural and monotone-index validity (`validChainK`). -/
def validSignedChainK {σ sk pk : Type} (n : Nat)
    (ops : SigOps σ sk pk) (registry : KeyRegistry pk) (sc : SignedChain σ) : Bool :=
  sigsOk n ops registry sc && validChainK n (stripSigs sc)
end MoltPetit.Model

/-! ### From `MoltPetit.Model.Liveness` -/

namespace MoltPetit.Model

/-- Extend `tip` by one honest block at each schedule slot, each built on
the previous block. -/
def buildFrom (tip : Block) : List Nat → Chain
  | [] => []
  | s :: ss => nextBlock s s 0 0 tip :: buildFrom (nextBlock s s 0 0 tip) ss

/-- A synchronous honest run from genesis `g` over honest schedule `ss`. -/
def buildChain (g : Block) (ss : List Nat) : Chain := g :: buildFrom g ss
end MoltPetit.Model

/-! ### From `MoltPetit.Model.Grounded` -/

namespace MoltPetit.Model

/-- What the grounding derivation reconstructs: a validator-accepted prefix
chain matching the claim exactly, every block of which is the genesis or
carries a verifying producer signature. -/
structure GroundedHistory (n : Nat) (Signed : Block → Prop) (G : Block)
    (cl : CertClaim) (c : Chain) : Prop where
  valid   : validChain n c = true
  head    : blockAt? c 0 = some G
  tip     : ∃ t : Block, c.getLast? = some t ∧
              t.id = cl.tipId ∧ t.slot = cl.tipSlot ∧ t.height = cl.tipHeight
  tail_eq : cl.tail = c.filter fun x => decide (cl.tipSlot + 2 - n ≤ x.slot)
  len_eq  : c.length = cl.tipHeight + 1
  signed  : ∀ B ∈ c, B = G ∨ Signed B
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingCert` -/

namespace MoltPetit.Model

/-- "Carries a verifying signature under its **declared** registry version" —
the per-block fact the certificate attests (`sigOk`'s content, blockwise).
Strictly stronger than `KeyStealingSigned` (which existentially quantifies the
version): `SignedDeclared → KeyStealingSigned`. -/
def SignedDeclared {Sig sk pk : Type} (n : Nat) (ops : SigOps Sig sk pk)
    (registry : KeyRegistry pk) (B : Block) : Prop :=
  ∃ sig : Sig,
    ops.verify (registry (producerForSlot n B.slot) B.keyIndex) B sig = true

/-- A block that verifies under the key version it states **and** whose id
was formed by the deployment's hashing layer (`Formed`, abstract here, as in
the timed theorems). Hash injectivity is only assumed over this domain: over
`SignedDeclared` alone it is false as soon as one key is stolen (sign two
blocks with different contents and the same copied id). -/
def SignedFormed {Sig sk pk : Type} (n : Nat) (ops : SigOps Sig sk pk)
    (registry : KeyRegistry pk) (Formed : Block → Prop) (B : Block) : Prop :=
  SignedDeclared n ops registry B ∧ Formed B

/-- A certificate claim is **grounded-K in genesis `G`** when it arose from the
genesis claim by folding in one signed block at a time, each fold checking the
protocol rules **including the monotone key-index rule** against a threaded
per-producer floor `fl` (constant-size state: only the `n` producers matter).
The fold checks are exactly computable from `(claim, floor, block)` — no chain
is consulted — so this models what a recursive circuit can attest per fold.

Beyond `GroundedCert`: the genesis is itself `Signed` (the signed pinned
validator's `sigsOk` has no genesis exemption), each fold gates
`fl (producer b) ≤ b.keyIndex` (the monotone rule), and the
floor is stepped to `max (fl i) b.keyIndex` at the block's producer. -/
inductive GroundedCertK (n : Nat) (Signed : Block → Prop) (G : Block) :
    CertClaim → (Nat → Nat) → Prop
  | genesis :
      genesisOk G = true →
      G.slot = 0 →
      Signed G →
      GroundedCertK n Signed G
        { tipId := G.id, tipSlot := G.slot, tipHeight := G.height
        , tail := [G].filter fun x => decide (G.slot + 2 - n ≤ x.slot) }
        (fun i => if producerForSlot n G.slot = i then max 0 G.keyIndex else 0)
  | extend (cl : CertClaim) (fl : Nat → Nat) (b : Block) :
      GroundedCertK n Signed G cl fl →
      b.height = cl.tipHeight + 1 →
      cl.tipSlot < b.slot →
      b.prev = some cl.tipId →
      Signed b →
      fl (producerForSlot n b.slot) ≤ b.keyIndex →
      (∀ u : Nat, cl.tipSlot + 2 ≤ u + n → u + n ≤ b.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ [b]) u n) →
      GroundedCertK n Signed G
        { tipId := b.id, tipSlot := b.slot, tipHeight := b.height
        , tail := (cl.tail ++ [b]).filter fun x => decide (b.slot + 2 - n ≤ x.slot) }
        (fun i => if producerForSlot n b.slot = i then max (fl i) b.keyIndex else fl i)
/-- What the grounded-K derivation reconstructs: a `validChainK`-accepted
prefix (structure + density + **monotone index**) matching the claim, the
floor snapshot, and with **every** block signed (genesis included). -/
structure GroundedHistoryK (n : Nat) (Signed : Block → Prop) (G : Block)
    (cl : CertClaim) (fl : Nat → Nat) (c : Chain) : Prop where
  valid   : validChainK n c = true
  head    : blockAt? c 0 = some G
  tip     : ∃ t : Block, c.getLast? = some t ∧
              t.id = cl.tipId ∧ t.slot = cl.tipSlot ∧ t.height = cl.tipHeight
  tail_eq : cl.tail = c.filter fun x => decide (cl.tipSlot + 2 - n ≤ x.slot)
  len_eq  : c.length = cl.tipHeight + 1
  signed  : ∀ B ∈ c, Signed B
  floors  : ∀ i, keyFloor n c i = fl i

end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingSchedule` -/

namespace MoltPetit.Model

/-- The **scheduled pin**: no block signs under a version below the one the
public rotation schedule fixes for its slot. Position-determined — a pure
function of `b.slot` — hence identical across all chains. -/
def schedPinned (schedule : Nat → Nat) (c : Chain) : Bool :=
  c.all (fun b => decide (schedule b.slot ≤ b.keyIndex))

/-- The scheduled index-pinned **signed** validator: versioned-registry
signatures + structural validity + the scheduled pin. No monotone key rule:
the schedule pin replaces it, as in the certificate and the
deployed client. -/
def validSignedChainSched {σ sk pk : Type} (n : Nat) (schedule : Nat → Nat)
    (ops : SigOps σ sk pk) (registry : KeyRegistry pk) (sc : SignedChain σ) : Bool :=
  sigsOk n ops registry sc && validChain n (stripSigs sc)
    && schedPinned schedule (stripSigs sc)

/-- **Registry-level EUF-CMA over the scheduled validator, scoped to `InScope`** —
the same transparent surface as `SchedUnforgeable`, restricted to blocks
satisfying `InScope` (e.g. blocks on the compared chains whose id is hashed
from their fields, so id-only signature checks such as `FoldVerifier` are
covered). -/
structure SchedUnforgeableOn (InScope : Block → Prop) (n : Nat) (schedule : Nat → Nat)
    {Sig sk pk : Type} (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots) (Stolen : Nat → Nat → Prop)
    (honestSigned : Nat → Nat → Option Block) (now Δ : Nat) : Prop where
  unforgeable :
    ∀ {sc : SignedChain Sig} {sb : SignedBlock Sig} {j : Nat},
      validSignedChainSched n schedule ops registry sc = true →
      sb ∈ sc →
      InScope sb.block →
      (∃ t, (stripSigs sc).getLast? = some t ∧ now ≤ t.slot + Δ) →
      ops.verify (registry (producerForSlot n sb.block.slot) j) sb.block sb.sig = true →
      ¬ rented sb.block.slot →
      ¬ Stolen (producerForSlot n sb.block.slot) j →
      honestSigned (producerForSlot n sb.block.slot) sb.block.slot = some sb.block

/-- **Registry-level EUF-CMA over the scheduled validator** — the unscoped form
(`InScope := fun _ => True`). -/
abbrev SchedUnforgeable (n : Nat) (schedule : Nat → Nat) {Sig sk pk : Type}
    (ops : SigOps Sig sk pk) (registry : KeyRegistry pk) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) : Prop :=
  SchedUnforgeableOn (fun _ => True) n schedule ops registry rented Stolen honestSigned now Δ

/-- The induced corruption under the schedule: a slot is bad if rented, or its
producer holds any stolen not-yet-rotated-out key — where "not yet rotated out"
is judged by the **public schedule** `schedule s`, not by any chain. **This is a
pure function of the slot: chain-independent, identical for the real chain and
any fork.** That is what discharges the anchor. -/
def badSched (n : Nat) (schedule : Nat → Nat) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (s : Nat) : Prop :=
  rented s ∨ ∃ j, schedule s ≤ j ∧ Stolen (producerForSlot n s) j
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingScheduleCert` -/

namespace MoltPetit.Model

/-- A certificate claim is **grounded-sched in genesis `G`** when it arose from
the genesis claim by folding in one signed block at a time, each fold checking
link + signature + density + **the scheduled pin** `schedule b.slot ≤
b.keyIndex`. Every check is a pure function of `(claim, block)` — the fold
threads **no floor**: the pin is computed from the block's own slot. The
certificate state is exactly the plain (`GroundedCert`) state; contrast
`GroundedCertK`, whose folds gate on (and step) a per-producer floor vector.

Deployment note (as in `GroundedCertK`): the genesis constructor requires
`Signed G` and the slot-0 pin `schedule G.slot ≤ G.keyIndex` — the deployment
genesis must carry a verifying registry signature at its declared version
(`sigsOk` has no genesis exemption). -/
inductive GroundedCertSched (n : Nat) (schedule : Nat → Nat) (Signed : Block → Prop)
    (G : Block) : CertClaim → Prop
  | genesis :
      genesisOk G = true →
      G.slot = 0 →
      Signed G →
      schedule G.slot ≤ G.keyIndex →
      GroundedCertSched n schedule Signed G
        { tipId := G.id, tipSlot := G.slot, tipHeight := G.height
        , tail := [G].filter fun x => decide (G.slot + 2 - n ≤ x.slot) }
  | extend (cl : CertClaim) (b : Block) :
      GroundedCertSched n schedule Signed G cl →
      b.height = cl.tipHeight + 1 →
      cl.tipSlot < b.slot →
      b.prev = some cl.tipId →
      Signed b →
      schedule b.slot ≤ b.keyIndex →
      (∀ u : Nat, cl.tipSlot + 2 ≤ u + n → u + n ≤ b.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ [b]) u n) →
      GroundedCertSched n schedule Signed G
        { tipId := b.id, tipSlot := b.slot, tipHeight := b.height
        , tail := (cl.tail ++ [b]).filter fun x => decide (b.slot + 2 - n ≤ x.slot) }

/-- What the grounded-sched derivation reconstructs: a `validChain`-accepted,
**schedule-pinned** prefix matching the claim, with every block signed. -/
structure GroundedHistorySched (n : Nat) (schedule : Nat → Nat) (Signed : Block → Prop)
    (G : Block) (cl : CertClaim) (c : Chain) : Prop where
  valid   : validChain n c = true
  pinned  : schedPinned schedule c = true
  head    : blockAt? c 0 = some G
  tip     : ∃ t : Block, c.getLast? = some t ∧
              t.id = cl.tipId ∧ t.slot = cl.tipSlot ∧ t.height = cl.tipHeight
  tail_eq : cl.tail = c.filter fun x => decide (cl.tipSlot + 2 - n ≤ x.slot)
  len_eq  : c.length = cl.tipHeight + 1
  signed  : ∀ B ∈ c, Signed B
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingScheduleHorizon` -/

namespace MoltPetit.Model

/-- The Byzantine budget **from a horizon `H` on**: at most `⌊(n−1)/3⌋` bad
slots per `n`-window, required only of windows starting at or after `H`.
Corruption below the horizon is unconstrained. -/
def ByzantineBoundedFrom (H n : Nat) (bad : ByzantineSlots) : Prop :=
  ∀ u, H ≤ u → (badSlotsIn bad u n).card ≤ maxByzantine n
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingScheduleBudget` -/

namespace MoltPetit.Model
open Classical

/-- The theft half of `badSched`: the slot's producer holds a stolen key of the
scheduled-current-or-later generation. A pure function of the slot. -/
def theftSched (n : Nat) (schedule : Nat → Nat) (Stolen : Nat → Nat → Prop)
    (s : Nat) : Prop :=
  ∃ j, schedule s ≤ j ∧ Stolen (producerForSlot n s) j

/-- The **exposed producers** of a window, scheduled form: producers holding a
stolen current-or-later-generation key at their (unique) slot in `[u, u+n)`.
Unlike the default `exposedProducers`, this reads no chain — the generation
floor is `schedule s`, a function of the slot. -/
noncomputable def exposedProducersSched (n : Nat) (schedule : Nat → Nat)
    (Stolen : Nat → Nat → Prop) (u : Nat) : Finset Nat :=
  (Finset.Ico u (u + n)).filter (fun s => theftSched n schedule Stolen s) |>.image
    (producerForSlot n)
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingLockstep` -/

namespace MoltPetit.Model

/-- The **no-mixing rule**: along the chain, the declared generation is
constant within each `n`-slot window and non-decreasing across windows —
equivalently, `keyIndex` is a monotone function of the window index
`slot / n`. Roster-wide: unlike `keyMonoOk` this compares *all* pairs, not
just same-producer pairs. -/
def lockstepOk (n : Nat) : Chain → Bool
  | [] => true
  | b :: rest =>
      rest.all (fun b' =>
        decide ((b.slot / n = b'.slot / n → b.keyIndex = b'.keyIndex) ∧
          b.keyIndex ≤ b'.keyIndex))
      && lockstepOk n rest

/-- The **lockstep signed validator**: versioned-registry signatures,
structural/monotone validity, and the no-mixing rule. No schedule parameter —
nothing here references `rosterGen`. -/
def validSignedChainLock {σ sk pk : Type} (n : Nat)
    (ops : SigOps σ sk pk) (registry : KeyRegistry pk) (sc : SignedChain σ) : Bool :=
  sigsOk n ops registry sc && validChainK n (stripSigs sc)
    && lockstepOk n (stripSigs sc)

/-- The lagged schedule induced by a roster-generation function: a block at
slot `s` is pinned at the *previous* window's generation. The lag is what
absorbs the one unmatured tip window. (`Nat` subtraction makes window 0 lag
to itself, which the genesis convention `genesis_gen` pins exactly.) -/
def lagSched (n : Nat) (rosterGen : Nat → Nat) (s : Nat) : Nat :=
  rosterGen (s / n - 1)

/-- **The free-cadence lockstep package** (mode 3). Fields:

* `declared` + `genesis_gen` — honesty of rotation declarations: an
  execution-level, per-window `rosterGen` that every honest
  signature (and genesis) declares. Discovered, not fixed: no verifier is
  given it and no validator checks against it.
* `unforgeable` — the registry EUF-CMA surface at the **weakest** (constant-0)
  scheduled validator, so its scope covers lockstep-accepted chains.
* `rentBound`, `exposedBound` (at the lagged schedule — the
  cumulative census, `PackageA`'s shape), `budget_le` — as in `PackageA`.

Honest accounting: assumption-wise this is `PackageA` at `lagSched` plus the
behavioural `rosterGen` fields; what is *bought* is that the validator the
deployment runs is schedule-free. -/
structure LockstepPackageOn (InScope : Block → Prop) (n : Nat) (rosterGen : Nat → Nat)
    {Sig sk pk : Type} (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) (G : Block) (R T : Nat) : Prop where
  unforgeable :
    SchedUnforgeableOn InScope n (fun _ => 0) ops registry rented Stolen honestSigned now Δ
  declared : ∀ ⦃i s : Nat⦄ ⦃B : Block⦄, honestSigned i s = some B →
    B.keyIndex = rosterGen (s / n)
  genesis_gen : G.keyIndex = rosterGen (G.slot / n)
  rentBound : ∀ u, (badSlotsIn rented u n).card ≤ R
  exposedBound : ∀ u, (exposedProducersSched n (lagSched n rosterGen) Stolen u).card ≤ T
  budget_le : R + T ≤ maxByzantine n

abbrev LockstepPackage (n : Nat) (rosterGen : Nat → Nat) {Sig sk pk : Type}
    (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) (G : Block) (R T : Nat) : Prop :=
  LockstepPackageOn (fun _ => True) n rosterGen ops registry rented Stolen honestSigned now Δ G R T
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingScheduleTimed` -/

namespace MoltPetit.Model
open Classical

/-- The timeless theft predicate the whole scheduled development consumes,
as the projection of a time-stamped theft relation `stolenAt i j r`
("producer `i`'s generation-`j` key is exfiltrated at real slot `r`"). -/
def stolenOf (stolenAt : Nat → Nat → Nat → Prop) (i j : Nat) : Prop :=
  ∃ r, stolenAt i j r
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingWindowCore` -/

namespace MoltPetit.Model

/-- Honest-slot uniqueness, required only on the slots of one window
`[u, u + len)`. `HonestSlotsUnique` is the everywhere form;
`honestSlotsUniqueOn_of_unique` recovers this at any `u`, `len`. What this
buys: a corruption predicate that is sound only on windows pinned to one
value (mode 3's per-generation `badLockAt`) can still be consumed by the
engine, since the engine never asks for uniqueness anywhere else. -/
def HonestSlotsUniqueOn (u len : Nat) (bad : ByzantineSlots) (record : SlotRecord) : Prop :=
  ∀ s, u ≤ s → s < u + len → ¬ bad s →
    ∀ ⦃B B' : Block⦄, B ∈ record s → B' ∈ record s → B = B'
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingLockstepGen` -/

namespace MoltPetit.Model
open Classical

/-- The per-generation corruption predicate: a slot is bad if rented, or its
producer's key of the generation the roster is at in that grid window is
stolen. Chain-independent, un-lagged, no `∃ j ≥ …` cumulative reading. -/
def badLockAt (n : Nat) (rosterGen : Nat → Nat) (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (s : Nat) : Prop :=
  rented s ∨ Stolen (producerForSlot n s) (rosterGen (s / n))

/-- **The per-generation lockstep package.** Honest blocks declare the
slot's roster generation (`declared`), paired with the constant-0 scheduled
EUF-CMA surface and decoupled per-grid-window union and per-generation theft
budgets (`windowBound` on recent aligned grid windows, `genBound` per
generation, each `≤ maxByzantine n` with no `R`/`T` split). NO
`exposedBound` (no cumulative census, no `lagSched`), and NO
`mono`/`genesis_gen`. `LockstepPackage.toGen` converts from
`LockstepPackage` to `LockstepPackageGen` when `rosterGen` is surjective
(skips no generation). -/
structure LockstepPackageGenOn (InScope : Block → Prop) (n : Nat) (rosterGen : Nat → Nat)
    {Sig sk pk : Type} (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) : Prop where
  unforgeable :
    SchedUnforgeableOn InScope n (fun _ => 0) ops registry rented Stolen honestSigned now Δ
  declared : ∀ ⦃i s : Nat⦄ ⦃B : Block⦄, honestSigned i s = some B →
    B.keyIndex = rosterGen (s / n)
  windowBound : ∀ W, now + 2 ≤ (W + 2) * n + Δ →
    (badSlotsIn (badLockAt n rosterGen rented Stolen) (W * n) n).card ≤ maxByzantine n
  genBound : ∀ j : Nat, ((Finset.range n).filter (fun i => Stolen i j)).card ≤ maxByzantine n

abbrev LockstepPackageGen (n : Nat) (rosterGen : Nat → Nat) {Sig sk pk : Type}
    (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (Stolen : Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) : Prop :=
  LockstepPackageGenOn (fun _ => True) n rosterGen ops registry rented Stolen honestSigned now Δ

/-- Unscoped alias for `LockstepPackageGenOn.windowBound` cited by the paper. -/
def LockstepPackageGen.windowBound {n : Nat} {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat}
    (h : LockstepPackageGen n rosterGen ops registry rented Stolen honestSigned now Δ) :
    ∀ W, now + 2 ≤ (W + 2) * n + Δ →
      (badSlotsIn (badLockAt n rosterGen rented Stolen) (W * n) n).card ≤ maxByzantine n :=
  LockstepPackageGenOn.windowBound h

/-- Unscoped alias for `LockstepPackageGenOn.genBound` cited by the paper. -/
def LockstepPackageGen.genBound {n : Nat} {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat}
    (h : LockstepPackageGen n rosterGen ops registry rented Stolen honestSigned now Δ) :
    ∀ j : Nat, ((Finset.range n).filter (fun i => Stolen i j)).card ≤ maxByzantine n :=
  LockstepPackageGenOn.genBound h
end MoltPetit.Model

/-! ### From `MoltPetit.Model.SchedExposure` -/

namespace MoltPetit.Model

/-- What the mode-2 validator admits, per block: a signature verifying under
the declared registry entry, and a declared version meeting the schedule. -/
def SchedAdmissible {Sig sk pk : Type} (n : Nat) (schedule : Nat → Nat)
    (ops : SigOps Sig sk pk) (registry : KeyRegistry pk) (B : Block) : Prop :=
  SignedDeclared n ops registry B ∧ schedule B.slot ≤ B.keyIndex

/-- Mode-2 exposure. `Controlled p r`: seat `p` is run by the adversary at real
slot `r`. `Stolen p j r`: version `j` of seat `p`'s key is held by someone
other than its honest holder at real slot `r`. Stamp `s` is exposed at `r` iff
its producer is controlled, or a version of its key that still meets `s`'s
schedule floor is stolen. -/
def schedExposed (n : Nat) (schedule : Nat → Nat) (Controlled : Nat → Nat → Prop)
    (Stolen : Nat → Nat → Nat → Prop) : Exposure :=
  fun s r => Controlled (producerForSlot n s) r ∨
    ∃ j, schedule s ≤ j ∧ Stolen (producerForSlot n s) j r
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingLockstepTimed` -/

namespace MoltPetit.Model
open Classical

/-- **Mode-3 no premature exposure (timed).** A generation-`j` key can
be stolen at real slot `r` only if the roster has already reached `j` in
`r`'s grid window — the mode-3 twin of `NoPrematureTheft R stolenAt` with the
roster's own switch times `rosterGen ∘ (·/n)` in place of `j * R`. Total even
when `rosterGen` never reaches `j` (no `Nat.find`). -/
def NoPrematureTheftLock (n : Nat) (rosterGen : Nat → Nat)
    (stolenAt : Nat → Nat → Nat → Prop) : Prop :=
  ∀ i j r, stolenAt i j r → j ≤ rosterGen (r / n)

/-- **Mode-3 erasure (timed).** At real slot `r`, nothing of a
generation the roster has already moved past can be stolen — retired
material was destroyed at the switch. The mode-3 twin of `ErasureTimed R
stolenAt`. THIS field is consumed below by `genBound_of_preRetirementBound`
— erasure is load-bearing here, the mirror image of mode 2. -/
def ErasureTimedLock (n : Nat) (rosterGen : Nat → Nat)
    (stolenAt : Nat → Nat → Nat → Prop) : Prop :=
  ∀ i j r, stolenAt i j r → rosterGen (r / n) ≤ j

/-- The per-generation census a mode-3 deployment asserts: seats whose
generation-`j` key is stolen at a real time at which `j` has not yet
retired. Mirror of `recentTheftProducers` with the generation floor replaced
by the retirement ceiling. Under `ErasureTimedLock` it coincides with the
timeless `(Finset.range n).filter (fun i => stolenOf stolenAt i j)`. -/
noncomputable def preRetirementTheftProducers (n : Nat) (rosterGen : Nat → Nat)
    (stolenAt : Nat → Nat → Nat → Prop) (j : Nat) : Finset Nat :=
  (Finset.range n).filter (fun i => ∃ r, stolenAt i j r ∧ rosterGen (r / n) ≤ j)

/-- **Mode 3 with its temporal content formalized** (the twin of
`PackageBTimed`): theft is time-stamped, erasure (`notAfter`, erasure at
retirement) is a field, and the budgets are the recent aligned-window
rented-or-while-live-stolen union (`windowBound`) and the while-live
per-generation census (`preRetirementTheftBound`), each `≤ maxByzantine n`
with no `R`/`T` split. `notAfter` is consumed (`toGen` via
`genBound_of_preRetirementBound`). No-premature-theft
(`NoPrematureTheftLock`) is not a field: no safety proof uses it (only
`theft_in_era_lock`, which takes it as its own argument). -/
structure LockstepPackageTimedOn (InScope : Block → Prop) (n : Nat) (rosterGen : Nat → Nat)
    {Sig sk pk : Type} (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (stolenAt : Nat → Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) : Prop where
  unforgeable :
    SchedUnforgeableOn InScope n (fun _ => 0) ops registry rented (stolenOf stolenAt)
      honestSigned now Δ
  declared : ∀ ⦃i s : Nat⦄ ⦃B : Block⦄, honestSigned i s = some B →
    B.keyIndex = rosterGen (s / n)
  notAfter : ErasureTimedLock n rosterGen stolenAt
  windowBound : ∀ W, now + 2 ≤ (W + 2) * n + Δ →
    (badSlotsIn (fun s => rented s ∨
      ∃ r, stolenAt (producerForSlot n s) (rosterGen W) r ∧
        rosterGen (r / n) ≤ rosterGen W) (W * n) n).card ≤ maxByzantine n
  preRetirementTheftBound : ∀ j, (preRetirementTheftProducers n rosterGen stolenAt j).card ≤ maxByzantine n

abbrev LockstepPackageTimed (n : Nat) (rosterGen : Nat → Nat) {Sig sk pk : Type}
    (ops : SigOps Sig sk pk) (registry : KeyRegistry pk)
    (rented : ByzantineSlots)
    (stolenAt : Nat → Nat → Nat → Prop) (honestSigned : Nat → Nat → Option Block)
    (now Δ : Nat) : Prop :=
  LockstepPackageTimedOn (fun _ => True) n rosterGen ops registry rented stolenAt honestSigned now Δ
end MoltPetit.Model

/-! ### From `MoltPetit.Model.KeyStealingLockstepCert` -/

namespace MoltPetit.Model

/-- The suffix-side no-mixing check a certificate-syncing verifier runs: fold
the boundary state (tip slot, tip generation) through the suffix. Each block
must not decrease the generation, and must equal it when the block lies in
the same grid window (`slot / n`) as the current state; the state then
becomes `(b.slot, b.keyIndex)`. Analogue of `keyMonoFrom` with a single `Nat`
instead of an `n`-vector, and of `schedPinned` run over a suffix in mode 2.
Pure function of `(tipSlot, g, suffix)`. -/
def lockstepFrom (n : Nat) : Nat → Nat → Chain → Bool
  | _, _, [] => true
  | ts, g, b :: rest =>
      decide (g ≤ b.keyIndex ∧ (ts / n = b.slot / n → g = b.keyIndex))
      && lockstepFrom n b.slot b.keyIndex rest

/-- The lockstep certificate derivation: `GroundedCertSched`'s shape (same
tail buffer, same Nat-form density premise, so `windowCount_append` /
`windowCount_filter_low` transfer verbatim) with the pin premise replaced by
the two-clause no-mixing check against the threaded tip generation `g`, and
the state stepped to `b.keyIndex`. Every check is a pure function of
`(claim, g, block)` — what a recursive certificate attests per fold. The
genesis state is `G.keyIndex`, matching `LockstepPackage.genesis_gen`. -/
inductive GroundedCertLock (n : Nat) (Signed : Block → Prop) (G : Block) :
    CertClaim → Nat → Prop
  | genesis :
      genesisOk G = true →
      G.slot = 0 →
      Signed G →
      GroundedCertLock n Signed G
        { tipId := G.id, tipSlot := G.slot, tipHeight := G.height
        , tail := [G].filter fun x => decide (G.slot + 2 - n ≤ x.slot) } G.keyIndex
  | extend (cl : CertClaim) (g : Nat) (b : Block) :
      GroundedCertLock n Signed G cl g →
      b.height = cl.tipHeight + 1 →
      cl.tipSlot < b.slot →
      b.prev = some cl.tipId →
      Signed b →
      g ≤ b.keyIndex →
      (cl.tipSlot / n = b.slot / n → g = b.keyIndex) →
      (∀ u : Nat, cl.tipSlot + 2 ≤ u + n → u + n ≤ b.slot + 1 →
        quorum n ≤ windowCount (cl.tail ++ [b]) u n) →
      GroundedCertLock n Signed G
        { tipId := b.id, tipSlot := b.slot, tipHeight := b.height
        , tail := (cl.tail ++ [b]).filter fun x => decide (b.slot + 2 - n ≤ x.slot) } b.keyIndex

/-- What a `GroundedCertLock` derivation reconstructs: a `validChain`-accepted,
`lockstepOk`-passing prefix matching the claim, tip additionally carrying
`keyIndex = g`, and two invariants (every prefix block's generation ≤ `g`;
every prefix block in the tip's grid window declares `g`) that make the
`extend` step purely arithmetic — no positional reasoning about the tip
inside `c` is ever needed. -/
structure GroundedHistoryLock (n : Nat) (Signed : Block → Prop) (G : Block)
    (cl : CertClaim) (g : Nat) (c : Chain) : Prop where
  valid     : validChain n c = true
  lock      : lockstepOk n c = true
  head      : blockAt? c 0 = some G
  tip       : ∃ t : Block, c.getLast? = some t ∧
                t.id = cl.tipId ∧ t.slot = cl.tipSlot ∧ t.height = cl.tipHeight ∧
                t.keyIndex = g
  tail_eq   : cl.tail = c.filter fun x => decide (cl.tipSlot + 2 - n ≤ x.slot)
  len_eq    : c.length = cl.tipHeight + 1
  signed    : ∀ B ∈ c, Signed B
  gen_max   : ∀ B ∈ c, B.keyIndex ≤ g
  win_const : ∀ B ∈ c, B.slot / n = cl.tipSlot / n → B.keyIndex = g

/-- The **suffix monotone check**: fold the certificate's per-producer floor
snapshot through the suffix, gating each block on `floor (producer) ≤ keyIndex`.
This is the form of the monotone rule a `cert + suffix` verifier can actually
run — it never consults the history behind the certificate. -/
def keyMonoFrom (n : Nat) : (Nat → Nat) → Chain → Bool
  | _, [] => true
  | fl, b :: rest =>
      decide (fl (producerForSlot n b.slot) ≤ b.keyIndex) &&
      keyMonoFrom n
        (fun i => if producerForSlot n b.slot = i then max (fl i) b.keyIndex else fl i)
        rest
end MoltPetit.Model

/-! ### From `MoltPetit.Model.RentedStamp`, `MoltPetit.Model.LivenessSyncRunCore`, and `MoltPetit.Model.LivenessSyncRun` -/

namespace MoltPetit.Model

/-- Recency ceiling `c_max(n)`:
`n - 1` for `n ≤ 8` (where `livenessBudget n = 1`) and
`quorum n - livenessBudget n` for `n ≥ 9`. -/
def cmax (n : Nat) : Nat :=
  if n ≤ 8 then n - 1 else quorum n - livenessBudget n

/-- Alias to `cmax`. -/
abbrev c_max := cmax

/-- Parametric mode specification covering plain, Mode 1 (`K`), Mode 2 (`Sched`),
    and Mode 3 (`Lock`). -/
structure ModeSpec (n : Nat) where
  chainCheck  : Chain → Bool
  blockFilter : Block → Prop
  chooseKi    : (Nat → Nat) → Nat → Chain → Nat

/-- Soundness obligations for a `ModeSpec`: genesis acceptance and valid-extension preservation. -/
structure ModeSpecOk {n : Nat} (spec : ModeSpec n) : Prop where
  genesis_ok  : ∀ gid, spec.chainCheck [genesisBlock gid] = true ∧ spec.blockFilter (genesisBlock gid)
  extend_ok   : ∀ (c : Chain) (tip : Block) (s newId ch : Nat) (kiOwn : Nat → Nat),
    validChain n c = true →
    spec.chainCheck c = true →
    (∀ B ∈ c, spec.blockFilter B) →
    c.getLast? = some tip →
    tip.slot < s →
    let b := nextBlock s newId ch (spec.chooseKi kiOwn s c) tip
    spec.chainCheck (c ++ [b]) = true ∧ spec.blockFilter b

/-- Plain (unindexed) mode specification. -/
def ModeSpec.plain (n : Nat) : ModeSpec n where
  chainCheck := fun _ => true
  blockFilter := fun _ => True
  chooseKi := fun kiOwn s _ => kiOwn s

/-- Mode 1 (`K`, in-band monotone key index) specification. -/
def ModeSpec.mode1 (n : Nat) : ModeSpec n where
  chainCheck := keyMonoOk n
  blockFilter := fun _ => True
  chooseKi := fun kiOwn s c => max (kiOwn s) (keyFloor n c (producerForSlot n s))

/-- Mode 2 (`Sched`, scheduled key rotation) specification. -/
def ModeSpec.mode2 (n : Nat) (schedule : Nat → Nat) : ModeSpec n where
  chainCheck := schedPinned schedule
  blockFilter := fun _ => True
  chooseKi := fun _ s _ => schedule s

/-- Mode 3 (`Lock`, lockstep roster-generation rotation) specification. -/
def ModeSpec.mode3 (n : Nat) (rosterGen : Nat → Nat) : ModeSpec n where
  chainCheck := fun c => keyMonoOk n c && lockstepOk n c
  blockFilter := fun B => B.keyIndex = rosterGen (B.slot / n)
  chooseKi := fun _ s _ => rosterGen (s / n)

open Classical in
/-- Most recent non-bad slot `≤ s` (`0` if none). -/
noncomputable def lastHonest (bad : ByzantineSlots) : Nat → Nat
  | 0 => 0
  | s + 1 => if ¬ bad (s + 1) then s + 1 else lastHonest bad s

/-- Underlying timed execution data and participation assumptions (`honestNonempty`, `honest_mapped`). -/
structure TimedRunCore (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  /-- Type of node/key owners. -/
  Owner          : Type
  /-- Maps each producer index `0..n-1` to its owning participant, if any. -/
  ownerOf        : Nat → Option Owner
  /-- Predicate picking out honest in-network participants at slot `s`. -/
  inNet          : Owner → Nat → Prop
  /-- Assumes at least one participant `Owner` exists. -/
  honestNonempty : Nonempty Owner
  /-- Genesis block identifier. -/
  gid            : Nat
  /-- Admissibility predicate on blocks. -/
  Adm            : Block → Prop
  /-- Key-exposure relation `exposed slot r_sig` (true if the slot's key is exposed at real slot `r_sig`). -/
  exposed        : Exposure
  /-- Rented-key fault slots. -/
  rented         : ByzantineSlots
  /-- Adversarial bad slots (equivocation/withholding). -/
  advBad         : ByzantineSlots
  /-- Offline honest producer slots. -/
  offline        : ByzantineSlots
  /-- Slots violating the timing delivery bound. -/
  outOfT         : ByzantineSlots
  /-- Assumes every non-bad slot `s ≥ 1` has an owner for `producerForSlot n s`
      connected at `s` and at the most recent non-bad slot `< s` (if any). -/
  honest_mapped  : ∀ s, 1 ≤ s → ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                     ∃ p : Owner, ownerOf (producerForSlot n s) = some p ∧ inNet p s ∧
                       (let g := lastHonest (fun u => rented u ∨ advBad u ∨ (offline u ∨ outOfT u)) (s - 1)
                        1 ≤ g → inNet p g)
  /-- Real-time signing log indexed by real slot `r_sig`. -/
  log            : TimedLog
  /-- Number of clock ticks per real slot. -/
  K              : Nat
  /-- Maximum forward clock skew in ticks (how far an honest clock may lead real time: `pre p s ≥ s * K - σ_t`). -/
  σ_t            : Nat
  /-- Maximum backward clock skew in ticks (how far an honest clock may lag real time: `pre p s ≤ s * K + δ_t`). -/
  δ_t            : Nat
  /-- Maximum network delivery delay in ticks. -/
  d_net          : Nat
  /-- Tick at which owner `p` begins production in local slot `s` (first tick of `p`'s local slot `s`). -/
  pre            : Owner → Nat → Nat
  /-- Tick at which owner `p` ends local slot `s` (last tick of `p`'s local slot `s`). -/
  post           : Owner → Nat → Nat
  /-- Fresh block identifier chosen by `p` at slot `s`. -/
  newId          : Owner → Nat → Nat
  /-- Contents hash chosen by `p` at slot `s`. -/
  ch             : Owner → Nat → Nat
  /-- Key-index sequence for `p` (slot → key index). -/
  kiOwn          : Owner → Nat → Nat
  /-- Chains received by `p` before producing in local slot `s`. -/
  recvPre        : Owner → Nat → List Chain
  /-- Chains received by `p` by the end of local slot `s`. -/
  recvPost       : Owner → Nat → List Chain

/-- Genesis block of the run. -/
def TimedRunCore.G {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : Block :=
  genesisBlock r.gid

/-- Honest nodes participating in the network at slot `s`. -/
abbrev TimedRunCore.HonestAt {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (s : Nat) : Type :=
  { p : r.Owner // r.inNet p s }

/-- Non-adversarial extra fault slots (`offline` or `outOfT`). -/
def TimedRunCore.extra {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) : ByzantineSlots :=
  fun s => r.offline s ∨ r.outOfT s

/-- Combined fault slots (`rented ∨ advBad ∨ extra`). -/
def TimedRunCore.bad {n Δ : Nat} {spec : ModeSpec n} (r : TimedRunCore n spec Δ) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ r.extra s

/-- Acceptance and lexicographic improvement condition for active chain selection `sel`. -/
def selCond (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain) : Prop :=
  validChain n cand = true ∧
  spec.chainCheck cand = true ∧
  cand.head? = some G ∧
  (∀ B ∈ cand, B = G ∨ (Adm B ∧ spec.blockFilter B)) ∧
  tipSlotD cand ≤ now ∧
  now ≤ tipSlotD cand + Δ ∧
  (3 ≤ Δ + 1 → n ≤ now → n - 1 ≤ tipSlotD cand) ∧
  (cand.length > cur.length ∨
    (cand.length = cur.length ∧ tipSlotD cand > tipSlotD cur))

open Classical in
/-- Active chain selection with recency bound `Δ` and guarded L1 clause. -/
noncomputable def sel (n Δ now : Nat) (spec : ModeSpec n) (G : Block) (Adm : Block → Prop)
    (cur cand : Chain) : Chain :=
  if selCond n Δ now spec G Adm cur cand then cand else cur

/-- Post-slot chain held by `p` at the end of slot `s`.
    In `s + 1`, `recvPre p (s + 1)` is filtered with observation slot `now = s` (prior to `s + 1` production). -/
noncomputable def TimedRunCore.postChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 =>
      let preC := (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (postChain r p s)
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec r.G r.Adm) preC

/-- Pre-slot chain held by `p` before producing in slot `s`.
    For `s + 1`, `recvPre p (s + 1)` is filtered with observation slot `now = s`. -/
noncomputable def TimedRunCore.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) : Nat → Chain
  | 0 => [r.G]
  | s + 1 => (r.recvPre p (s + 1)).foldl (sel n Δ s spec r.G r.Adm) (r.postChain p s)

open Classical in
/-- Block produced by `p` at slot `s`, if `p` is the online owner of `producerForSlot n s`. -/
noncomputable def TimedRunCore.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  if 1 ≤ s ∧ ¬ r.offline s ∧ r.ownerOf (producerForSlot n s) = some p then
    let c := r.preChain p s
    produceBlock? n (producerForSlot n s) s (r.newId p s) (r.ch p s)
      (spec.chooseKi (r.kiOwn p) s c) c
  else none

/-- Proposition that `B` was produced honestly at some tick `τ ∈ [pre p s, pre p s + d_net]`
    in real slot `r_sig = τ / K`. -/
def TimedRunCore.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedRunCore n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s τ : Nat),
    r.produced p s = some B ∧ r.pre p s ≤ τ ∧ τ ≤ r.pre p s + r.d_net ∧ τ / r.K = r_sig

/-- Timed synchronous run bundling `TimedRunCore` with mode soundness, signing, timing,
    unforgeability, exposure decomposition, and network delivery hypotheses. -/
structure TimedSyncRun (n : Nat) (spec : ModeSpec n) (Δ : Nat)
    extends TimedRunCore n spec Δ where
  /-- Mode specification soundness (`genesis_ok` and `extend_ok`). -/
  hMode          : ModeSpecOk spec
  /-- Assumes block IDs are injective across all ever-signed admissible-or-genesis blocks. -/
  hIdInj         : ∀ ⦃B B' : Block⦄, SignedEver log (genesisBlock gid) B →
                     SignedEver log (genesisBlock gid) B' →
                     (B = genesisBlock gid ∨ Adm B) → (B' = genesisBlock gid ∨ Adm B') →
                     B.id = B'.id → B = B'
  /-- Assumes logged admissible blocks respect causal parent-before-child ordering. -/
  hChainOrder    : ChainOrderOn Adm log (genesisBlock gid)
  /-- Timing assumption: clock skews plus network delay fit strictly within `K` ticks per slot. -/
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  /-- Lower tick bound on `pre p s`: no earlier than `s * K - σ_t` ticks. -/
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  /-- Upper tick bound on `pre p s`: no later than `s * K + δ_t` ticks. -/
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  /-- Lower tick bound on `post p s`: `post p s + 1` is at least `(s + 1) * K - σ_t` ticks. -/
  hPostLo        : ∀ (p : Owner) (s : Nat), 1 ≤ s → (s + 1) * K ≤ post p s + σ_t + 1
  /-- Upper tick bound on `post p s`: `post p s + 1` is at most `(s + 1) * K + δ_t` ticks. -/
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  /-- Assumes every block in `recvPre p s` is available in `log` by real slot `pre p s / K`. -/
  hRecvPreAvail  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (pre p s / K)
  /-- Assumes every block in `recvPost p s` is available in `log` by real slot `post p s / K`. -/
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (post p s / K)
  /-- Assumes every honestly produced block satisfies `Adm`. -/
  hHonAdm        : ∀ (p : Owner) (s : Nat) (b : Block),
                     toTimedRunCore.produced p s = some b → Adm b
  /-- (U) timed unforgeability together with honest protocol adherence: any logged, admissible,
      non-genesis block passing `spec.blockFilter` and signed under an unexposed key is an
      honest node's block, signed between its start (`pre p s`) and start + `d_net`
      (`pre p s + d_net`). -/
  hUnforge       : ∀ (r_sig : Nat) (B : Block),
                     B ∈ log r_sig → Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     ¬ exposed B.slot r_sig → toTimedRunCore.HonestPart r_sig B
  /-- Exposure decomposition: any non-genesis block `B` satisfying `Adm B`, `spec.blockFilter B`,
      and `exposed B.slot r_sig` yields either `(rented r_sig ∧ r_sig % n = B.slot % n)`
      or `advBad B.slot` (a rental is charged at the real slot `r_sig` in which the signature is made). -/
  hExpDecomp     : ∀ (r_sig : Nat) (B : Block),
                     Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     exposed B.slot r_sig →
                     (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  /-- Network delivery: for `1 ≤ s` and `¬ outOfT s`, if `p` produces `b` at slot `s`, then
      `toTimedRunCore.preChain p s ++ [b]` is delivered in `recvPost v s'` to every receiver
      connected at `s'` (`inNet v s'`) whenever `pre p s + d_net ≤ post v s'` (in ticks). -/
  hNet           : ∀ (p : Owner) (s : Nat) (b : Block),
                     1 ≤ s → ¬ outOfT s → toTimedRunCore.produced p s = some b →
                     ∀ (v : Owner) (s' : Nat), inNet v s' →
                       pre p s + d_net ≤ post v s' →
                       toTimedRunCore.preChain p s ++ [b] ∈ recvPost v s'

/-- Pre-slot chain helper over raw run components (no liveness/delivery assumptions). -/
noncomputable def safetyPreChain {Owner : Type} (n Δ : Nat) (spec : ModeSpec n)
    (G : Block) (Adm : Block → Prop)
    (recvPre : Owner → Nat → List Chain) (postChain : Owner → Nat → Chain)
    (p : Owner) : Nat → Chain
  | 0 => [G]
  | s + 1 => (recvPre p (s + 1)).foldl (sel n Δ s spec G Adm) (postChain p s)

open Classical in
/-- Block production helper over raw run components. -/
noncomputable def safetyProduced {Owner : Type} (n Δ : Nat) (spec : ModeSpec n)
    (G : Block) (Adm : Block → Prop) (offline : ByzantineSlots)
    (ownerOf : Nat → Option Owner) (newId ch kiOwn : Owner → Nat → Nat)
    (recvPre : Owner → Nat → List Chain) (postChain : Owner → Nat → Chain)
    (p : Owner) (s : Nat) : Option Block :=
  if 1 ≤ s ∧ ¬ offline s ∧ ownerOf (producerForSlot n s) = some p then
    let c := safetyPreChain n Δ spec G Adm recvPre postChain p s
    produceBlock? n (producerForSlot n s) s (newId p s) (ch p s)
      (spec.chooseKi (kiOwn p) s c) c
  else none

/-- Standalone safety-only timed run structure, syntactically free of liveness, delivery,
    coverage (`honest_mapped`), mode soundness (`hMode`), and exposure-decomposition
    (`hExpDecomp`) hypotheses. -/
structure TimedSafetyRun (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  Owner          : Type
  ownerOf        : Nat → Option Owner
  gid            : Nat
  Adm            : Block → Prop
  exposed        : Exposure
  offline        : ByzantineSlots
  log            : TimedLog
  K              : Nat
  σ_t            : Nat
  δ_t            : Nat
  d_net          : Nat
  pre            : Owner → Nat → Nat
  post           : Owner → Nat → Nat
  newId          : Owner → Nat → Nat
  ch             : Owner → Nat → Nat
  kiOwn          : Owner → Nat → Nat
  recvPre        : Owner → Nat → List Chain
  recvPost       : Owner → Nat → List Chain
  postChain      : Owner → Nat → Chain
  hPostZero      : ∀ p : Owner, postChain p 0 = [genesisBlock gid]
  hPostSucc      : ∀ (p : Owner) (s : Nat),
                     postChain p (s + 1) =
                       let preC := (recvPre p (s + 1)).foldl
                         (sel n Δ s spec (genesisBlock gid) Adm) (postChain p s)
                       (recvPost p (s + 1)).foldl
                         (sel n Δ (s + 1) spec (genesisBlock gid) Adm) preC
  hIdInj         : ∀ ⦃B B' : Block⦄, SignedEver log (genesisBlock gid) B →
                     SignedEver log (genesisBlock gid) B' →
                     (B = genesisBlock gid ∨ Adm B) → (B' = genesisBlock gid ∨ Adm B') →
                     B.id = B'.id → B = B'
  hChainOrder    : ChainOrderOn Adm log (genesisBlock gid)
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreAvail  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (pre p s / K)
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                     ∀ B ∈ c, AvailableAt log (genesisBlock gid) B (post p s / K)
  hUnforge       : ∀ (r_sig : Nat) (B : Block),
                     B ∈ log r_sig → Adm B → spec.blockFilter B → B ≠ genesisBlock gid →
                     ¬ exposed B.slot r_sig →
                     ∃ (p : Owner) (s τ : Nat),
                       safetyProduced n Δ spec (genesisBlock gid) Adm offline ownerOf
                         newId ch kiOwn recvPre postChain p s = some B ∧
                       pre p s ≤ τ ∧ τ ≤ pre p s + d_net ∧ τ / K = r_sig

/-- Genesis block of a `TimedSafetyRun`. -/
def TimedSafetyRun.G {n Δ : Nat} {spec : ModeSpec n} (r : TimedSafetyRun n spec Δ) : Block :=
  genesisBlock r.gid

/-- Pre-slot chain of a `TimedSafetyRun`. -/
noncomputable def TimedSafetyRun.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (p : r.Owner) : Nat → Chain :=
  safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p

/-- Honest block production of a `TimedSafetyRun`. -/
noncomputable def TimedSafetyRun.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  safetyProduced n Δ spec r.G r.Adm r.offline r.ownerOf
    r.newId r.ch r.kiOwn r.recvPre r.postChain p s

/-- Proposition that `B` was produced honestly at some tick `τ ∈ [pre p s, pre p s + d_net]`
    in real slot `r_sig = τ / K`. -/
def TimedSafetyRun.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSafetyRun n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s τ : Nat),
    r.produced p s = some B ∧ r.pre p s ≤ τ ∧ τ ≤ r.pre p s + r.d_net ∧ τ / r.K = r_sig

open Classical in
/-- Forgetful projection from `TimedSyncRun` to `TimedSafetyRun` (drops all liveness,
    delivery, coverage, mode-soundness, and exposure-decomposition fields);
    `r.toSafetyRun.postChain` is definitionally `r.postChain`. -/
noncomputable def TimedSyncRun.toSafetyRun {n Δ : Nat} {spec : ModeSpec n}
    (r : TimedSyncRun n spec Δ) : TimedSafetyRun n spec Δ where
  Owner := r.Owner
  ownerOf := r.ownerOf
  gid := r.gid
  Adm := r.Adm
  exposed := r.exposed
  offline := r.offline
  log := r.log
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := r.pre
  post := r.post
  newId := r.newId
  ch := r.ch
  kiOwn := r.kiOwn
  recvPre := r.recvPre
  recvPost := r.recvPost
  postChain := r.postChain
  hPostZero := fun _ => rfl
  hPostSucc := fun _ _ => rfl
  hIdInj := r.hIdInj
  hChainOrder := r.hChainOrder
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostHi := r.hPostHi
  hRecvPreAvail := r.hRecvPreAvail
  hRecvPostAvail := r.hRecvPostAvail
  hUnforge := fun r_sig B hLog hAdm hFilt hNeG hUnexp =>
    let ⟨p, s, τ, hProd, hPre, hTau, hDiv⟩ := r.hUnforge r_sig B hLog hAdm hFilt hNeG hUnexp
    ⟨p, s, τ,
      Nat.casesOn
        (motive := fun k =>
          r.toTimedRunCore.produced p k = some B →
          safetyProduced n Δ spec (genesisBlock r.gid) r.Adm r.offline r.ownerOf
            r.newId r.ch r.kiOwn r.recvPre r.postChain p k = some B)
        s
        (fun h =>
          have hNone : r.toTimedRunCore.produced p 0 = none :=
            if_neg (fun c : 1 ≤ 0 ∧ _ => Nat.not_succ_le_zero 0 c.1)
          nomatch (Eq.trans (Eq.symm hNone) h))
        (fun _ h => h)
        hProd,
      hPre, hTau, hDiv⟩

end MoltPetit.Model

/-! ### Mode 3 under key theft and timed rentals (`NOTE.md`) -/

namespace MoltPetit.Model
section
open Classical

/-- Block-and-time corruption predicate for mode 3 under key theft and timed rentals:
a block `B` signed at real time `r` is bad when its slot's designated producer
`v = producerForSlot n B.slot` is rented at real time `r` (`rentedAt v r`) or has its
declared key version `B.keyIndex` stolen (`Stolen v B.keyIndex`).
NOTE.md Section 1, lines 15–17 and 21 (negation of "(H) holds and neither (R) nor (T) does";
paper `ass:sig`, `ass:hash`, and `def:coldroot`). -/
def badLockTheft (n : Nat) (rentedAt Stolen : Nat → Nat → Prop) (B : Block) (r : Nat) : Prop :=
  rentedAt (producerForSlot n B.slot) r ∨ Stolen (producerForSlot n B.slot) B.keyIndex

/-- Signing, causality, collision resistance, and honest-behaviour execution bundle for
mode 3 under key theft and timed rentals, scoped to admissible blocks `Adm` (signed,
formed blocks) and genesis `G`. -/
structure LockstepTheftExecutionOn (Adm : Block → Prop) (n : Nat) (rosterGen : Nat → Nat)
    (rentedAt Stolen : Nat → Nat → Prop) (σ δ_s : Nat)
    (log : TimedLog) (G : Block) : Prop where
  /-- Honest uniqueness: any two admissible blocks of the same slot in the log at real times
  `r` and `r'` that are both not bad (`¬ badLockTheft n rentedAt Stolen B r` and
  `¬ badLockTheft n rentedAt Stolen B' r'`) are equal.
  Paper `def:honest` (honest validators sign at most one block per slot, ever), `ass:sig`,
  and `ass:hash` (NOTE.md Section 1, lines 15–21 and 25). -/
  honest_once :
    ∀ ⦃r r' : Nat⦄ ⦃B B' : Block⦄, B ∈ log r → B' ∈ log r' → Adm B → Adm B' →
      B.slot = B'.slot →
      ¬ badLockTheft n rentedAt Stolen B r → ¬ badLockTheft n rentedAt Stolen B' r' → B = B'
  /-- `(C2)` Causal signing order: an admissible block `B` in the log at real time `r` that
  names an occurring admissible block (or `G`) `C` as its parent was signed only when `C`
  was already available at `r`.
  NOTE.md Section 1, line 24 (`(C2) t(parent) <= t(child) along a chain`; paper `ass:hash`). -/
  chain_order :
    ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, B ∈ log r → Adm B →
      SignedEver log G C → (C = G ∨ Adm C) → B.prev = some C.id → AvailableAt log G C r
  /-- `(C1)` Hash collision resistance: any two occurring admissible blocks (or `G`) with
  the same block id are equal.
  NOTE.md Section 1, line 24 (`(C1) ids are injective on the two chains`; paper `ass:hash`). -/
  id_inj :
    ∀ ⦃B B' : Block⦄, SignedEver log G B → SignedEver log G B' →
      (B = G ∨ Adm B) → (B' = G ∨ Adm B') → B.id = B'.id → B = B'
  /-- Honest signer clock bound: an admissible block `B` in the log at real time `r` that
  is not bad satisfies `B.slot ≤ r + σ`.
  Paper `def:honest` and `ass:clock` (NOTE.md Section 1, line 25: `t(B) >= B.slot - sigma`). -/
  clock :
    ∀ ⦃r : Nat⦄ ⦃B : Block⦄, B ∈ log r → Adm B →
      ¬ badLockTheft n rentedAt Stolen B r → B.slot ≤ r + σ
  /-- Honest signing lag bound: an admissible non-genesis block `B` in the log at real time
  `r` that is not bad satisfies `r ≤ B.slot + δ_s`.
  Paper `def:honest` (NOTE.md Section 1, line 25: `t(B) < B.slot + phi`, with `δ_s < φ`). -/
  lag :
    ∀ ⦃r : Nat⦄ ⦃B : Block⦄, B ∈ log r → Adm B → B ≠ G →
      ¬ badLockTheft n rentedAt Stolen B r → r ≤ B.slot + δ_s
  /-- Honest version rule: an admissible non-genesis block `B` in the log at real time `r`
  that is not bad declares key version `rosterGen (B.slot / n)`.
  Paper `ass:rotation-honest` (b) (NOTE.md Section 1, line 26: "an honest block in grid
  window W has version rosterGen(W)"). -/
  declared :
    ∀ ⦃r : Nat⦄ ⦃B : Block⦄, B ∈ log r → Adm B → B ≠ G →
      ¬ badLockTheft n rentedAt Stolen B r → B.keyIndex = rosterGen (B.slot / n)

/-- Corruption budget for mode 3 under key theft and timed rentals, with lookback `ℓ` and
post-window pushback `p`. -/
structure LockstepTheftBudget (n : Nat) (rosterGen : Nat → Nat) (ℓ p : Nat)
    (rentedAt Stolen : Nat → Nat → Prop) : Prop where
  /-- Budget `(i)` (per grid window): for every grid window `W`, at most `maxByzantine n`
  validators `v < n` either are rented at some real time `r` in the stretch
  `W * n ≤ r + ℓ ∧ r < W * n + n + p` or have their version-`rosterGen W` key stolen.
  NOTE.md Section 2, lines 34–35. -/
  windowBound :
    ∀ W : Nat,
      ((Finset.range n).filter fun v =>
        (∃ r, W * n ≤ r + ℓ ∧ r < W * n + n + p ∧ rentedAt v r) ∨
          Stolen v (rosterGen W)).card ≤ maxByzantine n
  /-- Budget `(ii)` (per key version): for every key version `j`, at most `maxByzantine n`
  validators `v < n` have their version-`j` key stolen (`Stolen v j`).
  NOTE.md Section 2, line 36. -/
  genBound :
    ∀ j : Nat,
      ((Finset.range n).filter fun v => Stolen v j).card ≤ maxByzantine n

end
end MoltPetit.Model
