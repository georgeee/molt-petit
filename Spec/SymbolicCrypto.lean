import Mathlib
import Spec.Model

/-!
# Symbolic (Dolev-Yao) cryptographic model for MoltPetit

Definitions only: term algebra, injective `Nat` embedding, inductive
deducibility, causally ordered per-slot signing events, and symbolic execution/run
structures (`SymbolicExecution`, `SymbolicSafetyRun`, `SymbolicSyncRun`).
Crypto lemmas derive `ChainOrderOn`, `id_inj`, `AvailableAt` (from holding
`SymSignedAtNonGen`), and `hbridge`; custody/honest-timing (`honest_once`,
`hUnforge`) are projected from `hCustody` + `hHonOnce`/`hHonestProd`.
No proofs (`tools/paper-check.sh`).
-/

namespace MoltPetit.Model

/-- Dolev-Yao symbolic terms. `hash` and randomized `sig` (`seat, keyIndex, msg, rand`) are free constructors. -/
inductive SymTerm where
  | nat  : Nat → SymTerm
  | none : SymTerm
  | some : SymTerm → SymTerm
  | pair : SymTerm → SymTerm → SymTerm
  | hash : SymTerm → SymTerm
  | sig  : Nat → Nat → SymTerm → Nat → SymTerm
  deriving DecidableEq, Repr

/-- Encode `Option Nat` into `SymTerm`. -/
def optNatTerm : Option Nat → SymTerm
  | Option.none   => .none
  | Option.some v => .some (.nat v)

/-- Total injective encoding of `SymTerm` into `Nat` via Cantor pairing (`Nat.pair`).
Outer tags `0..5` ensure `nat` atoms and `hash` outputs are disjoint in `Nat`. -/
def termToNat : SymTerm → Nat
  | .nat n       => Nat.pair 0 n
  | .none        => Nat.pair 1 0
  | .some t      => Nat.pair 2 (termToNat t)
  | .pair a b    => Nat.pair 3 (Nat.pair (termToNat a) (termToNat b))
  | .hash t      => Nat.pair 4 (termToNat t)
  | .sig i j m ρ => Nat.pair 5 (Nat.pair i (Nat.pair j (Nat.pair (termToNat m) ρ)))

/-- Fuel-bounded computable partial inverse of `termToNat`. -/
def natToTermAux : Nat → Nat → Option SymTerm
  | 0, _ => Option.none
  | fuel + 1, v =>
    let p := v.unpair
    if p.1 = 0 then Option.some (.nat p.2)
    else if p.1 = 1 then if p.2 = 0 then Option.some .none else Option.none
    else if p.1 = 2 then (natToTermAux fuel p.2).map SymTerm.some
    else if p.1 = 3 then
      let q := p.2.unpair
      match natToTermAux fuel q.1, natToTermAux fuel q.2 with
      | Option.some a, Option.some b => Option.some (.pair a b)
      | _, _ => Option.none
    else if p.1 = 4 then (natToTermAux fuel p.2).map SymTerm.hash
    else if p.1 = 5 then
      let q := p.2.unpair
      let r := q.2.unpair
      let s := r.2.unpair
      (natToTermAux fuel s.1).map (fun m => .sig q.1 r.1 m s.2)
    else Option.none

/-- Partial inverse of `termToNat` (satisfies `natToTerm? (termToNat t) = some t`). -/
def natToTerm? (v : Nat) : Option SymTerm :=
  natToTermAux (v + 1) v

/-- Predicate recognizing `SymTerm.hash` constructors. -/
def IsHashTerm : SymTerm → Prop
  | .hash _ => True
  | _       => False

/-- Predicate recognizing atomic cryptographic terms (`hash` or `sig`). -/
def IsHashOrSig : SymTerm → Prop
  | .hash _      => True
  | .sig _ _ _ _ => True
  | _            => False

/-- Domain-separated (`0`) preimage for the genesis block `G`. Ignores `G.id` and `G.prev`. -/
def genesisPreimage (gidSeed : Nat) (G : Block) : SymTerm :=
  .pair (.nat 0)
    (.pair (.nat gidSeed)
      (.pair (.nat G.slot)
        (.pair (.nat G.height)
          (.pair (.nat G.contentsHash) (.nat G.keyIndex)))))

/-- Symbolic genesis `id` for `genesisBlock` (whose `slot, height, contentsHash, keyIndex` are `0`). -/
def mkGenesisId (gidSeed : Nat) : Nat :=
  termToNat (.hash (genesisPreimage gidSeed (genesisBlock 0)))

/-- Domain-separated (`1`) preimage for a non-genesis block `B` over `parentSig`. -/
def blockPreimage (B : Block) (parentSig : SymTerm) : SymTerm :=
  .pair (.nat 1)
    (.pair (.nat B.slot)
      (.pair (.nat B.height)
        (.pair (optNatTerm B.prev)
          (.pair parentSig
            (.pair (.nat B.contentsHash) (.nat B.keyIndex))))))

/-- Symbolic message signed for a block `B` with symbolic id term `idTerm`. -/
def blockMsg (B : Block) (idTerm : SymTerm) : SymTerm :=
  .pair (.nat B.slot)
    (.pair (.nat B.height)
      (.pair (optNatTerm B.prev)
        (.pair idTerm
          (.pair (.nat B.contentsHash) (.nat B.keyIndex)))))

/-- Default `n`-seat key identifier `(producerForSlot n B.slot, B.keyIndex)`. -/
def symKeyOf (n : Nat) (B : Block) : Nat × Nat :=
  (producerForSlot n B.slot, B.keyIndex)

/-- Dolev-Yao deducibility from a published term set `pub`.
No rule synthesizes `SymTerm.sig`; `SymTerm.hash t` requires `t` derivable or already in `pub`. -/
inductive Derivable (pub : Set SymTerm) : SymTerm → Prop
  | pub    {t}   : t ∈ pub → Derivable pub t
  | nat    (v)   : Derivable pub (.nat v)
  | none         : Derivable pub .none
  | some   {t}   : Derivable pub t → Derivable pub (.some t)
  | pair   {a b} : Derivable pub a → Derivable pub b → Derivable pub (.pair a b)
  | fst    {a b} : Derivable pub (.pair a b) → Derivable pub a
  | snd    {a b} : Derivable pub (.pair a b) → Derivable pub b
  | unsome {t}   : Derivable pub (.some t) → Derivable pub t
  | hash   {t}   : Derivable pub t → Derivable pub (.hash t)

/-- A single signing event at a real slot: key `(seat, keyIndex)` signs arbitrary message
`msg` (e.g. a hash `.hash t` or raw bytes `.nat v`) with randomness `rand`. -/
structure SymEvent where
  key    : Nat × Nat
  msg    : SymTerm
  rand   : Nat
  honest : Bool
  deriving DecidableEq, Repr

/-- Signature term produced by `ev`. -/
def SymEvent.sigTerm (ev : SymEvent) : SymTerm :=
  .sig ev.key.1 ev.key.2 ev.msg ev.rand

/-- Terms published by `ev`: its signature only (its message is already derivable from `pub`). -/
def eventPub (ev : SymEvent) : Set SymTerm :=
  { t | t = ev.sigTerm }

/-- Terms publicly known before slot 0 events: genesis hash id and genesis signature
(with genesis signature randomness `gRand`). -/
def initialPub (keyOf : Block → Nat × Nat) (gidSeed gRand : Nat) (G : Block) : Set SymTerm :=
  let gIdT := SymTerm.hash (genesisPreimage gidSeed G)
  let gSig := SymTerm.sig (keyOf G).1 (keyOf G).2 gIdT gRand
  { t | t = gIdT ∨ t = gSig }

/-- Terms published strictly before event index `k` of real slot `r`. -/
def publishedBefore (events : Nat → List SymEvent) (keyOf : Block → Nat × Nat)
    (gidSeed gRand : Nat) (G : Block) (r k : Nat) : Set SymTerm :=
  initialPub keyOf gidSeed gRand G ∪
    { t | (∃ r' < r, ∃ ev ∈ events r', t ∈ eventPub ev) ∨
          (∃ ev ∈ (events r).take k, t ∈ eventPub ev) }

/-- Terms published at or before real slot `R`. -/
def publishedBy (events : Nat → List SymEvent) (keyOf : Block → Nat × Nat)
    (gidSeed gRand : Nat) (G : Block) (R : Nat) : Set SymTerm :=
  initialPub keyOf gidSeed gRand G ∪
    { t | ∃ r ≤ R, ∃ ev ∈ events r, t ∈ eventPub ev }

/-- Concrete `Nat` digest represented by a signed symbolic message (unbounded model). -/
def msgDigest : SymTerm → Option Nat
  | .hash t => Option.some (termToNat (.hash t))
  | .nat v  => Option.some v
  | _       => Option.none

/-- Signing event `ev` signs block `B` (under `B`'s producer key `keyOf B` and `B`'s
domain-1 hashed id). Non-block messages and wrong-key signatures do not log blocks. -/
def EventSignsBlock (keyOf : Block → Nat × Nat) (ev : SymEvent) (B : Block) : Prop :=
  ev.key = keyOf B ∧
  ∃ pSig : SymTerm,
    B.id = termToNat (.hash (blockPreimage B pSig)) ∧
    msgDigest ev.msg = Option.some B.id

open Classical in
/-- Recover the unique domain-1 block signed by `ev`, if any. -/
noncomputable def eventBlock? (keyOf : Block → Nat × Nat) (ev : SymEvent) : Option Block :=
  if h : ∃ B, EventSignsBlock keyOf ev B then Option.some (Classical.choose h) else Option.none

open Classical in
/-- Project the per-slot event trace into the model's `TimedLog`. -/
noncomputable def traceLog (keyOf : Block → Nat × Nat) (events : Nat → List SymEvent) : TimedLog :=
  fun r => ((events r).filterMap (eventBlock? keyOf)).toFinset

/-- Inductive symbolic formation of block `B` rooted at `G`, allowing randomized parent signatures
(`.sig ... pMsg ρP` for any randomness `ρP` and any message `pMsg` representing `P.id`). -/
inductive SymFormedTerm (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G : Block) :
    Block → SymTerm → Prop
  | genesis :
      G.prev = Option.none →
      G.id = termToNat (SymTerm.hash (genesisPreimage gidSeed G)) →
      SymFormedTerm keyOf gidSeed G G (SymTerm.hash (genesisPreimage gidSeed G))
  | step {P B : Block} {pIdT pMsg : SymTerm} {ρP : Nat} :
      SymFormedTerm keyOf gidSeed G P pIdT →
      msgDigest pMsg = Option.some P.id →
      B.prev = Option.some P.id →
      B.id = termToNat (SymTerm.hash (blockPreimage B
        (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP))) →
      SymFormedTerm keyOf gidSeed G B
        (SymTerm.hash (blockPreimage B
          (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP)))

/-- Existential wrapper: `B` has a formed symbolic id chain rooted at `G`. -/
def SymFormed (keyOf : Block → Nat × Nat) (gidSeed : Nat) (G B : Block) : Prop :=
  ∃ idT, SymFormedTerm keyOf gidSeed G B idT

/-- Causal event validity (Dolev-Yao computability): any signer may sign any derivable message
(arbitrary raw bytes `.nat v`, privately computed hashes `.hash t`, pairs, etc.). -/
def SymEventValid (events : Nat → List SymEvent) (keyOf : Block → Nat × Nat)
    (gidSeed gRand : Nat) (G : Block) (r : Nat) (k : Fin (events r).length) : Prop :=
  Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (events r)[k].msg

/-- Standard hash assumption (Preimage Knowledge, unbounded model, occurring hashes):
if an event signs raw bytes `.nat v` matching an admissible formed block's hash id `termToNat (.hash t)`,
then `.hash t` is already derivable at signing time. -/
def HashPreimageKnowledge (Adm : Block → Prop) (events : Nat → List SymEvent)
    (keyOf : Block → Nat × Nat) (gidSeed gRand : Nat) (G : Block) : Prop :=
  ∀ (r : Nat) (k : Fin (events r).length) (v : Nat) (t : SymTerm),
    (events r)[k].msg = .nat v →
    (∃ B : Block, Adm B ∧ SymFormedTerm keyOf gidSeed G B (.hash t)) →
    v = termToNat (.hash t) →
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t)

/-- Symbolic `SigOps` over randomized `SymTerm` signatures (`(seat, keyIndex, msg, ρ)`) on `B.id`. -/
def symSigOps : SigOps SymTerm (Nat × Nat) (Nat × Nat) where
  sign k B :=
    match natToTerm? B.id with
    | Option.some idT => .sig k.1 k.2 idT 0
    | Option.none     => .none
  verify pk B s :=
    match s with
    | .sig i j m _ρ => decide (i = pk.1 ∧ j = pk.2 ∧ msgDigest m = Option.some B.id)
    | _             => false

/-- Verifier-at-`R` signature predicate: verifier at real slot `R` holds a verifying
signature term on `msg` representing `B.id` derivable from `publishedBy ... R` (for `B ≠ G`). -/
def SymSignedAtNonGen (keyOf : Block → Nat × Nat) (events : Nat → List SymEvent)
    (gidSeed gRand : Nat) (G : Block) (R : Nat) (B : Block) : Prop :=
  B ≠ G ∧
  ∃ (pSig msg : SymTerm) (ρ : Nat),
    B.id = termToNat (.hash (blockPreimage B pSig)) ∧
    msgDigest msg = Option.some B.id ∧
    Derivable (publishedBy events keyOf gidSeed gRand G R)
      (.sig (keyOf B).1 (keyOf B).2 msg ρ)

/-- Symbolic execution replacing `SigningExecutionOn` (neither `ChainOrderOn` nor `id_inj` assumed). -/
structure SymbolicExecution (Adm : Block → Prop) (exposed : Exposure) (G : Block) where
  gidSeed  : Nat
  gRand    : Nat
  keyOf    : Block → Nat × Nat
  events   : Nat → List SymEvent
  hGFormed : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G))
  hAdm     : ∀ ⦃B : Block⦄, Adm B → SymFormed keyOf gidSeed G B
  hValidEv : ∀ (r : Nat) (k : Fin (events r).length), SymEventValid events keyOf gidSeed gRand G r k
  hPreKnow : HashPreimageKnowledge Adm events keyOf gidSeed gRand G
  hCustody : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
    let ev := (events r)[k]
    EventSignsBlock keyOf ev B → Adm B →
    (ev.honest = true ∧ ¬ exposed B.slot r) ∨
    (ev.honest = false ∧ exposed B.slot r)
  hHonOnce : ∀ (r r' : Nat) (k : Fin (events r).length) (k' : Fin (events r').length) (B B' : Block),
    let e₁ := (events r)[k]
    let e₂ := (events r')[k']
    EventSignsBlock keyOf e₁ B → EventSignsBlock keyOf e₂ B' →
    Adm B → Adm B' →
    e₁.honest = true → e₂.honest = true →
    B.slot = B'.slot →
    B = B'

/-- Symbolic safety-only timed run.
    Omits `hIdInj`, `hChainOrder`, raw `log` / `hUnforge`, and raw `hRecvPreAvail` /
    `hRecvPostAvail`: `id_inj` and `ChainOrderOn` are derived from `hAdmFormed` +
    `hValidEv`, `AvailableAt` for received chains is derived via
    `sym_availableAt_of_signedAt` from `hRecvPreSigned` / `hRecvPostSigned` (node holds
    a verifying signature term derivable from terms published by `pre / K` or `post / K`),
    and `hUnforge` is projected from `hCustody` + `hHonestProd` (not crypto-derived). -/
structure SymbolicSafetyRun (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  Owner          : Type
  ownerOf        : Nat → Option Owner
  gidSeed        : Nat
  gRand          : Nat
  Adm            : Block → Prop
  exposed        : Exposure
  offline        : ByzantineSlots
  events         : Nat → List SymEvent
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
  hPostZero      : ∀ p : Owner, postChain p 0 = [genesisBlock (mkGenesisId gidSeed)]
  hPostSucc      : ∀ (p : Owner) (s : Nat),
                     postChain p (s + 1) =
                       let preC := (recvPre p (s + 1)).foldl
                         (sel n Δ s spec (genesisBlock (mkGenesisId gidSeed)) Adm) (postChain p s)
                       (recvPost p (s + 1)).foldl
                         (sel n Δ (s + 1) spec (genesisBlock (mkGenesisId gidSeed)) Adm) preC
  hAdmFormed     : ∀ ⦃B : Block⦄, Adm B →
                     SymFormed (symKeyOf n) gidSeed (genesisBlock (mkGenesisId gidSeed)) B
  hValidEv       : ∀ (r : Nat) (k : Fin (events r).length),
                     SymEventValid events (symKeyOf n) gidSeed gRand
                       (genesisBlock (mkGenesisId gidSeed)) r k
  hPreKnow       : HashPreimageKnowledge Adm events (symKeyOf n) gidSeed gRand
                     (genesisBlock (mkGenesisId gidSeed))
  hT             : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo         : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi         : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostHi        : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  hRecvPreSigned  : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId gidSeed) →
                        SymSignedAtNonGen (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId gidSeed)) (pre p s / K) B
  hRecvPostSigned : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
                      ∀ B ∈ c, B ≠ genesisBlock (mkGenesisId gidSeed) →
                        SymSignedAtNonGen (symKeyOf n) events gidSeed gRand
                          (genesisBlock (mkGenesisId gidSeed)) (post p s / K) B
  hCustody       : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
                     let ev := (events r)[k]
                     EventSignsBlock (symKeyOf n) ev B →
                     Adm B → spec.blockFilter B →
                     B ≠ genesisBlock (mkGenesisId gidSeed) →
                     (ev.honest = true ∧ ¬ exposed B.slot r) ∨
                     (ev.honest = false ∧ exposed B.slot r)
  hHonestProd    : ∀ (r : Nat) (k : Fin (events r).length) (B : Block),
                     let ev := (events r)[k]
                     EventSignsBlock (symKeyOf n) ev B →
                     Adm B → spec.blockFilter B →
                     B ≠ genesisBlock (mkGenesisId gidSeed) →
                     ev.honest = true →
                     ∃ (p : Owner) (s τ : Nat),
                       safetyProduced n Δ spec (genesisBlock (mkGenesisId gidSeed)) Adm offline ownerOf
                         newId ch kiOwn recvPre postChain p s = Option.some B ∧
                       pre p s ≤ τ ∧ τ ≤ pre p s + d_net ∧ τ / K = r

/-- Genesis block of a `SymbolicSafetyRun`. -/
def SymbolicSafetyRun.G {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) : Block :=
  genesisBlock (mkGenesisId r.gidSeed)

/-- Derived `TimedLog` of a `SymbolicSafetyRun`. -/
noncomputable def SymbolicSafetyRun.log {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) : TimedLog :=
  traceLog (symKeyOf n) r.events

/-- Symbolic synchronous run extending `SymbolicSafetyRun` (derives `hIdInj`,
    `hChainOrder`, and `hRecvPreAvail`/`hRecvPostAvail`; projects `hUnforge` from
    `hCustody` + `hHonestProd`; assumes `honest_mapped`, `hMode`, `hPostLo`, `hHonAdm`,
    `hExpDecomp`, and `hNet`). -/
structure SymbolicSyncRun (n : Nat) (spec : ModeSpec n) (Δ : Nat)
    extends SymbolicSafetyRun n spec Δ where
  inNet          : Owner → Nat → Prop
  honestNonempty : Nonempty Owner
  rented         : ByzantineSlots
  advBad         : ByzantineSlots
  outOfT         : ByzantineSlots
  honest_mapped  : ∀ s, 1 ≤ s → ¬ (rented s ∨ advBad s ∨ (offline s ∨ outOfT s)) →
                     ∃ p : Owner, ownerOf (producerForSlot n s) = Option.some p ∧ inNet p s ∧
                       (let g := lastHonest (fun u => rented u ∨ advBad u ∨ (offline u ∨ outOfT u)) (s - 1)
                        1 ≤ g → inNet p g)
  hMode          : ModeSpecOk spec
  hPostLo        : ∀ (p : Owner) (s : Nat), 1 ≤ s → (s + 1) * K ≤ post p s + σ_t + 1
  hHonAdm        : ∀ (p : Owner) (s : Nat) (b : Block),
                     safetyProduced n Δ spec (genesisBlock (mkGenesisId gidSeed)) Adm offline ownerOf
                       newId ch kiOwn recvPre postChain p s = Option.some b → Adm b
  hExpDecomp     : ∀ (r_sig : Nat) (B : Block),
                     Adm B → spec.blockFilter B → B ≠ genesisBlock (mkGenesisId gidSeed) →
                     exposed B.slot r_sig →
                     (rented r_sig ∧ r_sig % n = B.slot % n) ∨ advBad B.slot
  hNet           : ∀ (p : Owner) (s : Nat) (b : Block),
                     1 ≤ s → ¬ outOfT s →
                     safetyProduced n Δ spec (genesisBlock (mkGenesisId gidSeed)) Adm offline ownerOf
                       newId ch kiOwn recvPre postChain p s = Option.some b →
                     ∀ (v : Owner) (s' : Nat), inNet v s' →
                       pre p s + d_net ≤ post v s' →
                       safetyPreChain n Δ spec (genesisBlock (mkGenesisId gidSeed)) Adm
                         recvPre postChain p s ++ [b] ∈ recvPost v s'

/-- Combined fault slots of a `SymbolicSyncRun`. -/
def SymbolicSyncRun.bad {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun n spec Δ) : ByzantineSlots :=
  fun s => r.rented s ∨ r.advBad s ∨ (r.offline s ∨ r.outOfT s)

/-- Pre-slot chain of a `SymbolicSafetyRun`. -/
noncomputable def SymbolicSafetyRun.preChain {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) (p : r.Owner) : Nat → Chain :=
  safetyPreChain n Δ spec r.G r.Adm r.recvPre r.postChain p

/-- Honest block production of a `SymbolicSafetyRun`. -/
noncomputable def SymbolicSafetyRun.produced {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  safetyProduced n Δ spec r.G r.Adm r.offline r.ownerOf
    r.newId r.ch r.kiOwn r.recvPre r.postChain p s

end MoltPetit.Model
