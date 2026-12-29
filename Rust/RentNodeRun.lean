import Rust.NodeRun
import MoltPetit.Model.RentRun

/-!
# Certified-chain node run — liveness with rentals

`CertifiedNodeRun` groups signatures and exposure by real slot. The definition of a bad slot asks
who can sign at which moment, so `CertifiedNodeRun.TickLog` gives the same data per clock tick.

`TickLog.badSlots s`: the producer of `s` is not honest, offline or late, or someone else can sign
for `s` at any time during the real slots `s - n + 1, …, s` (both ends `δ_t` ticks later, since an
honest clock may be that late).

`certified_rent_liveness`: the conclusion of `certified_liveness` for these bad slots, with the
exposure budget of `certified_finality_cross` in place of the split of exposure into rented and
adversarial slots, and without an upper limit on the recency bound.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

open private u64OfNat_val_eq pre_div_K_le post_div_K_le toModelMode_ok seal_block_step_props
  sealTrace_run_props sealTrace_box_inv writingSealCall_of_boxEntry entry_eq_produced_of_boxKi
  toSafetyCore_postChain_nodeChain from Rust.NodeRun

section Rent

variable {C : Type} {I : CryptoD C} {crypto : C} {n q delta : U64}
  {mode : SelectMode} {rosterGen : Nat → Nat} {H : Nat}

/-- The run seen per clock tick: which blocks are signed at a tick, and who can sign at a tick.
`hLog` and `hExposed` say that the per-slot data of the run is this data grouped by real slot. The
other fields are `hN3`, `hChainOrder` and the availability of received blocks, for ticks. -/
structure CertifiedNodeRun.TickLog
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) where
  /-- Blocks signed at each tick. -/
  tickLog : MoltPetit.Model.TimedLog
  /-- `canSign s τ`: someone other than the honest producer of `s` can sign for `s` at tick `τ`. -/
  canSign : Nat → Nat → Prop
  /-- The log of a real slot holds the blocks signed at its ticks. -/
  hLog : ∀ ⦃ρ : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, ρ ≤ H + 1 →
    (B ∈ r.log ρ ↔ ∃ τ, τ / r.K = ρ ∧ B ∈ tickLog τ)
  /-- A slot is exposed in a real slot if its producer is not honest, or someone else can sign for
  it at some tick of that real slot. -/
  hExposed : ∀ ⦃s ρ : Nat⦄, s ≤ H → ρ ≤ H + 1 →
    (r.exposed s ρ ↔ r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = none ∨
      ∃ τ, τ / r.K = ρ ∧ canSign s τ)
  /-- Custody (`hN3` per tick): a block for a slot with an honest producer, signed at a tick at
  which nobody else can sign for that slot, was sealed by the producer's box at that tick. -/
  hCustody : ∀ ⦃τ : Nat⦄ ⦃B : MoltPetit.Model.Block⦄, τ / r.K ≤ H + 1 → B.slot ≤ H →
    B ≠ toModelBlock r.G → B ∈ tickLog τ → ModeAdm I crypto n mode r.G B →
    (toModelMode n.val rosterGen mode).blockFilter B →
    r.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) ≠ none → ¬ canSign B.slot τ →
    1 ≤ B.slot ∧ ∃ (p : r.Owner) (sb : SignedBlock),
      r.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) = some p ∧
      boxEntryOfTrace (r.sealTrace p) B.slot = some sb ∧
      toModelBlock sb.block = B ∧
      ∃ sc ∈ r.sealTrace p,
        sc.slot = B.slot ∧ sc.res.entry = some sb ∧
        seal_lookup sc.storeBefore (u64OfNat B.slot) = ok none ∧ sc.tick = τ
  /-- A parent is signed before its child (`hChainOrder` per tick). -/
  hOrder : ∀ ⦃τ : Nat⦄ ⦃B C : MoltPetit.Model.Block⦄, τ / r.K ≤ H + 1 →
    B ∈ tickLog τ → DSigned I crypto n r.G B → B.slot ≤ H →
    MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) C (H + 1) →
    (C = toModelBlock r.G ∨ (DSigned I crypto n r.G C ∧ C.slot ≤ H)) →
    B.prev = some C.id → MoltPetit.Model.AvailableAt tickLog (toModelBlock r.G) C τ
  /-- Nobody receives a block before it is signed: blocks of an accepted chain received before the
  start of slot `s`, known to be signed by that real slot, are signed by that tick. -/
  hRecvPre : ∀ (p : r.Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain) (sc : SignedChain)
    (c : MoltPetit.Model.Chain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (r.recvPreWire p s) →
    InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) →
    build_deployed_suffix I crypto cert wsfx = ok sc →
    StandsFor I crypto n q mode r.G r.sG (.CC cert sc) c →
    (∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (r.pre p s / r.K)) →
    ∀ B ∈ c, MoltPetit.Model.AvailableAt tickLog (toModelBlock r.G) B (r.pre p s)
  /-- The same for chains received during slot `s`. -/
  hRecvPost : ∀ (p : r.Owner) (s : Nat) (cert : Hash) (wsfx : WireSignedChain) (sc : SignedChain)
    (c : MoltPetit.Model.Chain), 1 ≤ s → s ≤ H →
    .WCC cert wsfx ∈ wireCertListToList (r.recvPostWire p s) →
    InRecvList I crypto n q mode rosterGen r.G r.sG (.WCC cert wsfx) →
    build_deployed_suffix I crypto cert wsfx = ok sc →
    StandsFor I crypto n q mode r.G r.sG (.CC cert sc) c →
    (∀ B ∈ c, MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (r.post p s / r.K)) →
    ∀ B ∈ c, MoltPetit.Model.AvailableAt tickLog (toModelBlock r.G) B (r.post p s)

namespace CertifiedNodeRun.TickLog

variable {r : CertifiedNodeRun I crypto n q delta mode rosterGen H}

/-- Someone else can sign for `s` at some tick of the real slots `s - n + 1, …, s`, both ends moved
`δ_t` ticks later: `(s + 1 - n) * K + δ_t ≤ τ < (s + 1) * K + δ_t`. For `s + 1 < n` every tick
before the upper end counts. -/
def signableByOthers (T : r.TickLog) (s : Nat) : Prop :=
  ∃ τ, T.canSign s τ ∧ (s + 1) * r.K + r.δ_t ≤ τ + n.val * r.K ∧ τ < (s + 1) * r.K + r.δ_t

/-- **Bad slot**: the producer is not honest, offline or late, or someone else can sign for `s` at
any time during the real slots `s - n + 1, …, s`. -/
def badSlots (T : r.TickLog) (s : Nat) : Prop :=
  r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = none ∨ r.offlineSlot s ∨ r.outOfTSlot s ∨
    T.signableByOthers s

/-! ## The model run -/

open Classical in
/-- Data of the model run: the tick data up to real slot `H + 1`, nobody connected outside
`1, …, H`, and exact clocks there. -/
noncomputable def toRentCore (T : r.TickLog) :
    MoltPetit.Model.RentRunCore n.val (toModelMode n.val rosterGen mode) delta.val where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := fun p s => 1 ≤ s ∧ s ≤ H ∧ r.inNet p s
  gid := hashToNat r.G.id
  Adm := fun B => ModeAdm I crypto n mode r.G B ∧ B.slot ≤ H
  tickLog := fun τ => if τ / r.K ≤ H + 1 then T.tickLog τ else ∅
  canSign := fun s τ => s ≤ H ∧ τ / r.K ≤ H + 1 ∧ T.canSign s τ
  notHonest := fun s => s ≤ H ∧ r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = none
  offline := r.offlineSlot
  outOfT := r.outOfTSlot
  K := r.K
  σ_t := r.σ_t
  δ_t := r.δ_t
  d_net := r.d_net
  pre := fun p s => if 1 ≤ s ∧ s ≤ H then r.pre p s else s * r.K
  post := fun p s => if 1 ≤ s ∧ s ≤ H then r.post p s else (s + 1) * r.K - 1
  newId := r.coreNewId
  ch := r.coreCh
  kiOwn := r.coreKiOwn
  recvPre := r.coreRecvPre
  recvPost := r.coreRecvPost

lemma K_pos (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) : 0 < r.K := by
  have := r.hT; omega

lemma postChain_eq (T : r.TickLog) (p : r.Owner) (t : Nat) :
    T.toRentCore.postChain p t = r.toSafetyCore.postChain p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MoltPetit.Model.RentRunCore.postChain, ih]
    rfl

lemma preChain_eq (T : r.TickLog) (p : r.Owner) (s : Nat) :
    T.toRentCore.preChain p s = r.toSafetyCore.preChain p s := by
  cases s with
  | zero => rfl
  | succ t =>
    unfold MoltPetit.Model.RentRunCore.preChain
    rw [MoltPetit.Model.safetyPreChain, T.postChain_eq p t]
    rfl

lemma produced_eq (T : r.TickLog) (p : r.Owner) (s : Nat) :
    T.toRentCore.produced p s = r.toSafetyCore.produced p s := by
  have h := T.preChain_eq p s
  unfold MoltPetit.Model.RentRunCore.preChain at h
  unfold MoltPetit.Model.RentRunCore.produced MoltPetit.Model.safetyProduced
  rw [MoltPetit.Model.TimedRunCoreH.produced, h]
  rfl

lemma offline_of_gt (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) {s : Nat}
    (hs : H < s) : r.offlineSlot s := by
  unfold CertifiedNodeRun.offlineSlot
  rw [if_neg (by omega)]
  exact hs

/-- The bad slots of the model run are the bad slots of the node run. -/
lemma bad_eq (T : r.TickLog) : T.toRentCore.bad = T.badSlots := by
  funext s
  apply propext
  by_cases hs : s ≤ H
  · refine or_congr ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩ (or_congr Iff.rfl (or_congr Iff.rfl ?_))
    constructor
    · rintro ⟨τ, h1, h2, h3⟩
      exact ⟨τ, h1.2.2, h2, h3⟩
    · rintro ⟨τ, h1, h2, h3⟩
      refine ⟨τ, ⟨hs, ?_, h1⟩, h2, h3⟩
      have hT := r.hT
      have : τ < (H + 2) * r.K := by
        have h4 : (s + 1) * r.K ≤ (H + 1) * r.K := Nat.mul_le_mul_right _ (by omega)
        have h5 : (H + 2) * r.K = (H + 1) * r.K + r.K := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (K_pos r)).mpr this)
  · have hoff := offline_of_gt r (show H < s by omega)
    exact ⟨fun _ => Or.inr (Or.inl hoff), fun _ => Or.inr (Or.inl hoff)⟩

lemma mem_tickLog (T : r.TickLog) {τ : Nat} {B : MoltPetit.Model.Block} :
    B ∈ T.toRentCore.tickLog τ ↔ τ / r.K ≤ H + 1 ∧ B ∈ T.tickLog τ := by
  dsimp only [toRentCore]
  split_ifs with h
  · exact ⟨fun hB => ⟨h, hB⟩, fun hB => hB.2⟩
  · exact ⟨fun hB => absurd hB (Finset.notMem_empty _), fun hB => absurd hB.1 h⟩

lemma genesis_eq (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) :
    MoltPetit.Model.genesisBlock (hashToNat r.G.id) = toModelBlock r.G := r.hN1Genesis.2.1.symm

lemma avail_slot (T : r.TickLog) {B : MoltPetit.Model.Block}
    (h : MoltPetit.Model.SignedEver T.toRentCore.tickLog
      (MoltPetit.Model.genesisBlock (hashToNat r.G.id)) B) :
    MoltPetit.Model.AvailableAt r.log (toModelBlock r.G) B (H + 1) := by
  rw [genesis_eq] at h
  rcases h with h | ⟨τ, hB⟩
  · exact Or.inl h
  · obtain ⟨h1, h2⟩ := T.mem_tickLog.mp hB
    exact Or.inr ⟨τ / r.K, h1, (T.hLog h1).mpr ⟨τ, rfl, h2⟩⟩

lemma avail_tick (T : r.TickLog) {B : MoltPetit.Model.Block} {τ : Nat} (hτ : τ / r.K ≤ H + 1)
    (h : MoltPetit.Model.AvailableAt T.tickLog (toModelBlock r.G) B τ) :
    MoltPetit.Model.AvailableAt T.toRentCore.tickLog
      (MoltPetit.Model.genesisBlock (hashToNat r.G.id)) B τ := by
  rw [genesis_eq]
  rcases h with h | ⟨τ', h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ', h1, T.mem_tickLog.mpr ⟨Nat.le_trans (Nat.div_le_div_right h1) hτ, h2⟩⟩

/-- A chain in the model receive list comes from a received pair that stands for it. -/
lemma recv_spec {G : Block} {sG : Hash} {log : MoltPetit.Model.TimedLog} {R : Nat}
    {cands : WireCertifiedChainList} {c : MoltPetit.Model.Chain}
    (hc : c ∈ wireListToModelRecv I crypto n q mode rosterGen G sG log H R true cands) :
    ∃ cert wsfx sc, .WCC cert wsfx ∈ wireCertListToList cands ∧
      InRecvList I crypto n q mode rosterGen G sG (.WCC cert wsfx) ∧
      build_deployed_suffix I crypto cert wsfx = ok sc ∧
      StandsFor I crypto n q mode G sG (.CC cert sc) c ∧
      ∀ B ∈ c, MoltPetit.Model.AvailableAt log (toModelBlock G) B R := by
  classical
  unfold wireListToModelRecv at hc
  obtain ⟨cand, hcand, hSome⟩ := List.mem_filterMap.mp hc
  split_ifs at hSome with h
  injection hSome with hEq
  subst hEq
  obtain ⟨hIn, cert, wsfx, sc, bs, tl, _, hW, _, _, hBuild, hStrip, hWF, hFull, _, hAvail⟩ :=
    Classical.choose_spec h
  rw [hW] at hcand hIn
  exact ⟨cert, wsfx, sc, hcand, hIn, hBuild, ⟨cert, sc, bs, tl, rfl, hStrip, hWF, hFull⟩, hAvail rfl⟩

/-- Coverage holds for free when every slot is marked rented. -/
lemma allRented {P : Nat → Prop} {Q : Nat → Prop} : ∀ s, 1 ≤ s → s ≤ H →
    ¬ ((fun _ => True) s ∨ (fun _ => False) s ∨ P s) → Q s :=
  fun _ _ _ h => absurd (Or.inl trivial) h

lemma slot_range (T : r.TickLog) {p : r.Owner} {s : Nat} {b : MoltPetit.Model.Block}
    (h : T.toRentCore.produced p s = some b) : 1 ≤ s ∧ s ≤ H := by
  rw [T.produced_eq, MoltPetit.Model.TimedRunCoreH.produced] at h
  split_ifs at h with hc
  refine ⟨hc.1, ?_⟩
  by_contra hs
  exact hc.2.1 (offline_of_gt r (by omega))

lemma lastHonest_eq {bad : MoltPetit.Model.ByzantineSlots} {g : Nat} :
    ∀ {t : Nat}, g ≤ t → ¬ bad g → (∀ z, g < z → z ≤ t → bad z) →
      MoltPetit.Model.lastHonest bad t = g
  | 0, h, _, _ => by
    obtain rfl : g = 0 := by omega
    rfl
  | t + 1, h, hg, hz => by
    rw [MoltPetit.Model.lastHonest]
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [if_pos hg]
    · rw [if_neg (not_not.mpr (hz (t + 1) hlt le_rfl))]
      exact lastHonest_eq (by omega) hg fun z h1 h2 => hz z h1 (by omega)

/-- `core_hUnforge` per tick. -/
lemma unforge (T : r.TickLog) (hPrefix : r.Mode3PrefixDuty) {τ : Nat}
    {B : MoltPetit.Model.Block} (hτ : τ / r.K ≤ H + 1) (hB : B.slot ≤ H)
    (hNeG : B ≠ toModelBlock r.G) (hLog : B ∈ T.tickLog τ) (hAdm : ModeAdm I crypto n mode r.G B)
    (hFilt : (toModelMode n.val rosterGen mode).blockFilter B)
    (hHon : r.ownerOf (MoltPetit.Model.producerForSlot n.val B.slot) ≠ none)
    (hSign : ¬ T.canSign B.slot τ) :
    ∃ p : r.Owner, 1 ≤ B.slot ∧ r.toSafetyCore.produced p B.slot = some B ∧
      r.pre p B.slot ≤ τ ∧ τ ≤ r.pre p B.slot + r.d_net := by
  obtain ⟨hs1, p, sb, hOwn, hBox, hBlkEq, sc, hScMem, hScSl, hScEnt, hScBef, hScTick⟩ :=
    T.hCustody hτ hB hNeG hLog hAdm hFilt hHon hSign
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
  exact ⟨p, hs1, hProdEq, hX4.1, hX4.2.1⟩

/-- The model run of a node run with a tick log. -/
noncomputable def toRentRun (T : r.TickLog) (hPrefix : r.Mode3PrefixDuty) (hN4 : r.N4RosterInput)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H → ¬ T.badSlots s →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest T.badSlots (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1) :
    MoltPetit.Model.RentRun n.val (toModelMode n.val rosterGen mode) delta.val :=
  { T.toRentCore with
    hMode := toModelMode_ok n.val rosterGen mode r.hRosterMono
    hIdInj := fun B B' hB hB' hA hA' hid => by
      have h1 := T.avail_slot hB
      have h2 := T.avail_slot hB'
      change B = MoltPetit.Model.genesisBlock (hashToNat r.G.id) ∨ _ at hA
      change B' = MoltPetit.Model.genesisBlock (hashToNat r.G.id) ∨ _ at hA'
      rw [genesis_eq] at hA hA'
      exact r.hIdInj h1 h2 (hA.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩))
        (hA'.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩)) hid
    hChainOrder := fun τ B C hB hAdm hC hCA hprev => by
      have h1 := T.avail_slot hC
      obtain ⟨hτ, hBτ⟩ := T.mem_tickLog.mp hB
      change C = MoltPetit.Model.genesisBlock (hashToNat r.G.id) ∨ _ at hCA
      rw [genesis_eq] at hCA
      exact T.avail_tick hτ (T.hOrder hτ hBτ hAdm.1.1 hAdm.2 h1
        (hCA.elim Or.inl (fun h => Or.inr ⟨h.1.1, h.2⟩)) hprev)
    hT := r.hT
    hPreLo := fun p s hs => by
      dsimp only [toRentCore]
      split_ifs with h
      · exact r.hPreLo p s h.1 h.2
      · omega
    hPreHi := fun p s hs => by
      dsimp only [toRentCore]
      split_ifs with h
      · exact r.hPreHi p s h.1 h.2
      · omega
    hPostLo := fun p s hs => by
      dsimp only [toRentCore]
      split_ifs with h
      · exact hPostLo p s h.1 h.2
      · omega
    hPostHi := fun p s hs => by
      dsimp only [toRentCore]
      split_ifs with h
      · exact r.hPostHi p s h.1 h.2
      · have : 0 < (s + 1) * r.K := Nat.mul_pos (Nat.succ_pos s) (K_pos r)
        omega
    hRecvPreAvail := fun p s c hs hc B hB => by
      by_cases hsH : s ≤ H
      · have hc' : c ∈ wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H
            (r.pre p s / r.K) true (r.recvPreWire p s) := by
          simpa [toRentCore, CertifiedNodeRun.coreRecvPre, hs, hsH] using hc
        obtain ⟨cert, wsfx, sc, h1, hIn, h2, h3, h4⟩ := recv_spec hc'
        have h5 := T.avail_tick (by have := pre_div_K_le r (p := p) hs hsH; omega)
          (T.hRecvPre p s cert wsfx sc c hs hsH h1 hIn h2 h3 h4 B hB)
        simpa [toRentCore, hs, hsH] using h5
      · simp [toRentCore, CertifiedNodeRun.coreRecvPre, hsH] at hc
    hRecvPostAvail := fun p s c hs hc B hB => by
      by_cases hsH : s ≤ H
      · have hc' : c ∈ wireListToModelRecv I crypto n q mode rosterGen r.G r.sG r.log H
            (r.post p s / r.K) true (r.recvPostWire p s) := by
          simpa [toRentCore, CertifiedNodeRun.coreRecvPost, hs, hsH] using hc
        obtain ⟨cert, wsfx, sc, h1, hIn, h2, h3, h4⟩ := recv_spec hc'
        have h5 := T.avail_tick (by have := post_div_K_le r (p := p) hs hsH; omega)
          (T.hRecvPost p s cert wsfx sc c hs hsH h1 hIn h2 h3 h4 B hB)
        simpa [toRentCore, hs, hsH] using h5
      · simp [toRentCore, CertifiedNodeRun.coreRecvPost, hsH, show s ≠ 0 by omega] at hc
    hHonAdm := fun p s b hb => by
      change T.toRentCore.produced p s = some b at hb
      have hr := T.slot_range hb
      rw [T.produced_eq,
        (r.toSafetyCore_chains_eq (fun _ => True) (fun _ => False) allRented).2.2 p s] at hb
      exact r.core_hHonAdm hPrefix hN4 _ _ allRented p s b hr.1 hr.2 hb
    hUnforge := fun τ B hB hAdm hF hG hH hS => by
      obtain ⟨hτ, hBτ⟩ := T.mem_tickLog.mp hB
      have hG' : B ≠ toModelBlock r.G := by rw [← genesis_eq]; exact hG
      obtain ⟨p, hs1, h1, h2, h3⟩ := T.unforge hPrefix hτ hAdm.2 hG' hBτ hAdm.1 hF
        (fun h => hH ⟨hAdm.2, h⟩) (fun h => hS ⟨hAdm.2, hτ, h⟩)
      refine ⟨p, B.slot, ?_, ?_, ?_⟩
      · change T.toRentCore.produced p B.slot = some B
        rw [T.produced_eq]
        exact h1
      · simpa [toRentCore, hs1, hAdm.2] using h2
      · simpa [toRentCore, hs1, hAdm.2] using h3
    hNet := fun p s b hs hL hb v s' hin htime => by
      change T.toRentCore.produced p s = some b at hb
      have hr := T.slot_range hb
      change T.toRentCore.preChain p s ++ [b] ∈ r.coreRecvPost v s'
      have htime' : r.pre p s + r.d_net ≤ r.post v s' := by
        simpa [toRentCore, hr.1, hr.2, hin.1, hin.2.1] using htime
      have hEqs := r.toSafetyCore_chains_eq (fun _ => True) (fun _ => False) allRented
      rw [T.produced_eq, hEqs.2.2 p s] at hb
      rw [T.preChain_eq, hEqs.2.1 p s]
      exact r.core_hNet hPrefix hN4 _ _ allRented p s b hr.1 hr.2 hL hb v s' hin.2.1 hin.2.2
        htime'
    honest_mapped := fun s hs hb => by
      change ¬ T.toRentCore.bad s at hb
      rw [T.bad_eq] at hb
      have hsH : s ≤ H := by
        by_contra h
        exact hb (Or.inr (Or.inl (offline_of_gt r (by omega))))
      obtain ⟨p, h1, h2, h3⟩ := hHonestMapped s hs hsH hb
      refine ⟨p, h1, ⟨hs, hsH, h2⟩, fun g hg hgs hbg hz => ⟨hg, by omega, ?_⟩⟩
      change ¬ T.toRentCore.bad g at hbg
      rw [T.bad_eq] at hbg
      have hz' : ∀ z, g < z → z ≤ s - 1 → T.badSlots z := fun z h4 h5 => by
        have h6 := hz z h4 (by omega)
        change T.toRentCore.bad z at h6
        rwa [T.bad_eq] at h6
      have hlast : MoltPetit.Model.lastHonest T.badSlots (s - 1) = g :=
        lastHonest_eq (by omega) hbg hz'
      have h7 := h3
      rw [hlast] at h7
      exact h7 hg }

/-- The model run keeps the exposure budget of the node run. -/
lemma exposure_budget (T : r.TickLog) {ℓ φ : Nat}
    (hE : MoltPetit.Model.ExposureBounded n.val ℓ φ (MoltPetit.Model.exposureUpTo r.exposed H)) :
    MoltPetit.Model.ExposureBounded n.val ℓ φ T.toRentCore.exposed := by
  classical
  intro v
  refine Nat.le_trans (Finset.card_le_card fun s hs => ?_) (hE v)
  rw [Finset.mem_filter] at hs ⊢
  obtain ⟨hsv, ρ, h1, h2, h3⟩ := hs
  have hsv' := Finset.mem_Ico.mp hsv
  refine ⟨hsv, ?_⟩
  rcases h3 with ⟨hsH, h3⟩ | ⟨τ, rfl, hsH, h4, h3⟩
  · exact ⟨s, by omega, by omega, hsH, by omega, (T.hExposed hsH (by omega)).mpr (Or.inl h3)⟩
  · exact ⟨τ / r.K, h1, h2, hsH, h4, (T.hExposed hsH h4).mpr (Or.inr ⟨τ, rfl, h3⟩)⟩

end CertifiedNodeRun.TickLog

/-- **Liveness with rentals** for the node run. The conclusion is that of `certified_liveness`, for
the bad slots `T.badSlots`. The premises `hφ`, `hExp`, `hL'` are those of
`certified_finality_cross`. -/
theorem certified_rent_liveness
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) (T : r.TickLog) {ℓ φ : Nat}
    (hPrefix : r.Mode3PrefixDuty)
    (hN4 : r.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H → ¬ T.badSlots s →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest T.badSlots (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1)
    (hφ : delta.val + 1 ≤ φ)
    (hExp : MoltPetit.Model.ExposureBounded n.val ℓ φ (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo T.badSlots H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ T.badSlots t →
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
        ((1 ≤ MoltPetit.Model.lastHonest (T.badSlots) t →
            r.inNet v (MoltPetit.Model.lastHonest (T.badSlots) t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn (T.badSlots) 1 t) := by
  let rr := T.toRentRun hPrefix hN4 hHonestMapped hPostLo
  have hModeOk := toModelMode_ok n.val rosterGen mode r.hRosterMono
  have hAll := rr.rent_liveness_upTo hn4 (H := H) hφ (T.exposure_budget hExp) hL'
    (by change MoltPetit.Model.ByzantineBoundedG _ _ (MoltPetit.Model.badUpTo T.toRentCore.bad H)
        rw [T.bad_eq]; exact hBudget)
  intro t ht
  have hLive := hAll t ht
  refine ⟨?_, ?_⟩
  · intro ht1 hNotBad
    obtain ⟨p, b, hOwn, hInNet', hProd, _⟩ := hLive.1 ht1 (by
      change ¬ T.toRentCore.bad t
      rw [T.bad_eq]; exact hNotBad)
    change r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p at hOwn
    have hInNet : r.inNet p t := hInNet'.2.2
    have hProdSafety : r.toSafetyCore.produced p t = some b := by
      rw [← T.produced_eq]
      exact hProd
    have hEnt := r.entry_eq_produced hPrefix hN4 ht1 ht hOwn
    rw [hProdSafety] at hEnt
    cases hBox : r.boxEntry p t with
    | none => rw [hBox] at hEnt; cases hEnt
    | some sb =>
      have hNoRej := r.no_rejection_of_produced hPrefix hN4 ht1 ht hOwn hProdSafety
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
      have hPreInv := r.toSafetyCore.preChain_chainInv
        (hModeOk.genesis_ok r.toSafetyCore.gid).1 p t
      have hPreFilt := r.toSafetyCore.preChain_blockFilter hModeOk p t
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
        refine Or.inr (Or.inr (Or.inl ?_))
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
    change MoltPetit.Model.validChain n.val (T.toRentCore.postChain v t) = true at hV
    change (toModelMode n.val rosterGen mode).chainCheck (T.toRentCore.postChain v t) = true at hChk
    change (1 ≤ MoltPetit.Model.lastHonest T.toRentCore.bad t →
        1 ≤ MoltPetit.Model.lastHonest T.toRentCore.bad t ∧
        MoltPetit.Model.lastHonest T.toRentCore.bad t ≤ H ∧
        r.inNet v (MoltPetit.Model.lastHonest T.toRentCore.bad t)) →
      (T.toRentCore.postChain v t).length ≥
        1 + MoltPetit.Model.honestSlotsIn T.toRentCore.bad 1 t at hLen
    rw [T.postChain_eq] at hV hChk hLen
    rw [T.bad_eq] at hLen
    have hPostInv := r.toSafetyCore.postChain_chainInv (hModeOk.genesis_ok r.toSafetyCore.gid).1 v t
    refine ⟨r.toSafetyCore.postChain v t, toSafetyCore_postChain_nodeChain r hPrefix v ht, hV, hChk,
      fun B hB => ?_, fun hin => hLen fun h => ⟨h, ?_, hin h⟩⟩
    · by_cases hEq : B = r.toSafetyCore.G
      · rw [hEq]
        exact (hModeOk.genesis_ok r.toSafetyCore.gid).2
      · exact (hPostInv.2.2.2.2.1 B hB hEq).2
    · exact Nat.le_trans (MoltPetit.Model.lastHonest_le _ t) ht

/-- **Liveness with rentals**, with `N7` discharging mode 3 (as in `certified_liveness_of_N7`). -/
theorem certified_rent_liveness_of_N7
    (r : CertifiedNodeRun I crypto n q delta mode rosterGen H) (T : r.TickLog) {ℓ φ : Nat}
    {rentedAt Stolen : Nat → Nat → Prop} {σ ℓ₇ p₇ φ₇ : Nat}
    (hN7 : mode = .Lock →
      Mode3N7 I crypto n delta r.G rosterGen r.exposed r.log r.K r.σ_t H
        rentedAt Stolen σ ℓ₇ p₇ φ₇)
    (hN4 : r.N4RosterInput)
    (hn4 : 4 ≤ n.val)
    (hHonestMapped : ∀ s, 1 ≤ s → s ≤ H → ¬ T.badSlots s →
      ∃ p : r.Owner, r.ownerOf (MoltPetit.Model.producerForSlot n.val s) = some p ∧ r.inNet p s ∧
        (let g := MoltPetit.Model.lastHonest T.badSlots (s - 1)
         1 ≤ g → r.inNet p g))
    (hPostLo : ∀ (p : r.Owner) (s : Nat), 1 ≤ s → s ≤ H →
      (s + 1) * r.K ≤ r.post p s + r.σ_t + 1)
    (hφ : delta.val + 1 ≤ φ)
    (hExp : MoltPetit.Model.ExposureBounded n.val ℓ φ (MoltPetit.Model.exposureUpTo r.exposed H))
    (hL' : n.val + MoltPetit.Model.maxByzantine n.val + (r.σ_t + r.K - 1) / r.K + 1 ≤
      MoltPetit.Model.quorum n.val + ℓ)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val
      (MoltPetit.Model.badUpTo T.badSlots H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ T.badSlots t →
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
        ((1 ≤ MoltPetit.Model.lastHonest (T.badSlots) t →
            r.inNet v (MoltPetit.Model.lastHonest (T.badSlots) t)) →
          c.length ≥ 1 + MoltPetit.Model.honestSlotsIn (T.badSlots) 1 t) :=
  certified_rent_liveness r T (r.mode3_prefix_duty_of_N7 hN7) hN4 hn4 hHonestMapped hPostLo
    hφ hExp hL' hBudget

end Rent

end Rust
