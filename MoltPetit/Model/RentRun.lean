import MoltPetit.Model.RentCore
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.Liveness
import Spec.SymbolicCrypto256H

/-!
# MoltPetit — liveness with rentals, for a timed run

Signing is logged per clock tick. `canSign s τ` says that someone other than the honest producer
of slot `s` can sign for `s` at tick `τ` (a rented or stolen key).

A slot is *bad* (`RentRunCore.bad`) if its producer is not honest, offline or late, or if someone
else can sign for `s` at any time during the real slots `s - n + 1, …, s`. An honest clock may be
`δ_t` ticks late, so in ticks both ends of that range are `δ_t` later.

`rent_liveness`: with at most `livenessBudget n` bad slots in every window of `n` slots, and
within the exposure budget of the safety theorem, every good slot gets a block.
-/

namespace MoltPetit.Model

open Classical

/-- Data of a timed run with a per-tick signing log. -/
structure RentRunCore (n : Nat) (spec : ModeSpec n) (Δ : Nat) where
  /-- Honest participants. -/
  Owner     : Type
  /-- The honest participant behind each producer index, if any. -/
  ownerOf   : Nat → Option Owner
  /-- `p` is connected in slot `s`. -/
  inNet     : Owner → Nat → Prop
  gid       : Nat
  /-- Admissible blocks (in the Rust instance: correctly signed and formed). -/
  Adm       : Block → Prop
  /-- Blocks signed at each clock tick. -/
  tickLog   : TimedLog
  /-- `canSign s τ`: someone other than the honest producer of `s` can sign for `s` at tick `τ`. -/
  canSign   : Nat → Nat → Prop
  /-- The producer of the slot is not honest. -/
  notHonest : ByzantineSlots
  /-- The producer of the slot is offline. -/
  offline   : ByzantineSlots
  /-- The block of the slot arrives late. -/
  outOfT    : ByzantineSlots
  /-- Ticks per slot. -/
  K         : Nat
  /-- An honest clock is at most `σ_t` ticks early. -/
  σ_t       : Nat
  /-- An honest clock is at most `δ_t` ticks late. -/
  δ_t       : Nat
  /-- Delivery takes at most `d_net` ticks. -/
  d_net     : Nat
  /-- Tick at which `p` starts slot `s`. -/
  pre       : Owner → Nat → Nat
  /-- Last tick of slot `s` for `p`. -/
  post      : Owner → Nat → Nat
  newId     : Owner → Nat → Nat
  ch        : Owner → Nat → Nat
  kiOwn     : Owner → Nat → Nat
  recvPre   : Owner → Nat → List Chain
  recvPost  : Owner → Nat → List Chain

namespace RentRunCore

variable {n Δ : Nat} {spec : ModeSpec n}

def G (r : RentRunCore n spec Δ) : Block := genesisBlock r.gid

/-- Chain held by `p` at the end of slot `s`. -/
noncomputable def postChain (r : RentRunCore n spec Δ) (p : r.Owner) : Nat → Chain
  | 0 => [genesisBlock r.gid]
  | s + 1 =>
      let preC := (r.recvPre p (s + 1)).foldl
        (sel n Δ s spec (genesisBlock r.gid) r.Adm) (postChain r p s)
      (r.recvPost p (s + 1)).foldl (sel n Δ (s + 1) spec (genesisBlock r.gid) r.Adm) preC

/-- Chain held by `p` when it starts slot `s`. -/
noncomputable def preChain (r : RentRunCore n spec Δ) (p : r.Owner) : Nat → Chain :=
  safetyPreChain n Δ spec (genesisBlock r.gid) r.Adm r.recvPre r.postChain p

/-- Block made by the honest producer `p` for slot `s`, if any. -/
noncomputable def produced (r : RentRunCore n spec Δ) (p : r.Owner) (s : Nat) : Option Block :=
  safetyProduced n Δ spec (genesisBlock r.gid) r.Adm r.offline r.ownerOf
    r.newId r.ch r.kiOwn r.recvPre r.postChain p s

/-- Someone else can sign for `s` at some tick of the real slots `s - n + 1, …, s`, both ends
moved `δ_t` ticks later: `(s + 1 - n) * K + δ_t ≤ τ < (s + 1) * K + δ_t`. For `s + 1 < n` the lower
end is below zero, so every tick before the upper end counts. -/
def signableByOthers (r : RentRunCore n spec Δ) (s : Nat) : Prop :=
  ∃ τ, r.canSign s τ ∧ (s + 1) * r.K + r.δ_t ≤ τ + n * r.K ∧ τ < (s + 1) * r.K + r.δ_t

/-- **Bad slot**: the producer is not honest, offline or late, or someone else can sign for `s` at
any time during the real slots `s - n + 1, …, s`. -/
def bad (r : RentRunCore n spec Δ) (s : Nat) : Prop :=
  r.notHonest s ∨ r.offline s ∨ r.outOfT s ∨ r.signableByOthers s

/-- Exposure as in the safety theorem, per real slot: the producer of `s` is not honest, or someone
else can sign for `s` at some tick of real slot `ρ`. -/
def exposed (r : RentRunCore n spec Δ) : Exposure :=
  fun s ρ => r.notHonest s ∨ ∃ τ, τ / r.K = ρ ∧ r.canSign s τ

/-- The signing log per real slot. -/
noncomputable def log (r : RentRunCore n spec Δ) : TimedLog :=
  fun ρ => (Finset.range r.K).biUnion fun j => r.tickLog (ρ * r.K + j)

end RentRunCore

/-- A timed run with rentals: the assumptions of the safety theorem, stated per tick, plus
delivery and participation. -/
structure RentRun (n : Nat) (spec : ModeSpec n) (Δ : Nat) extends RentRunCore n spec Δ where
  hMode : ModeSpecOk spec
  hIdInj : ∀ ⦃B B' : Block⦄, SignedEver tickLog (genesisBlock gid) B →
    SignedEver tickLog (genesisBlock gid) B' →
    (B = genesisBlock gid ∨ Adm B) → (B' = genesisBlock gid ∨ Adm B') → B.id = B'.id → B = B'
  /-- A parent is signed before its child. -/
  hChainOrder : ChainOrderOn Adm tickLog (genesisBlock gid)
  hT : σ_t + δ_t + d_net + 1 ≤ K
  hPreLo : ∀ (p : Owner) (s : Nat), 1 ≤ s → s * K ≤ pre p s + σ_t
  hPreHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → pre p s ≤ s * K + δ_t
  hPostLo : ∀ (p : Owner) (s : Nat), 1 ≤ s → (s + 1) * K ≤ post p s + σ_t + 1
  hPostHi : ∀ (p : Owner) (s : Nat), 1 ≤ s → post p s + 1 ≤ (s + 1) * K + δ_t
  /-- Nobody receives a block before it is signed. -/
  hRecvPreAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPre p s →
    ∀ B ∈ c, AvailableAt tickLog (genesisBlock gid) B (pre p s)
  hRecvPostAvail : ∀ (p : Owner) (s : Nat) (c : Chain), 1 ≤ s → c ∈ recvPost p s →
    ∀ B ∈ c, AvailableAt tickLog (genesisBlock gid) B (post p s)
  hHonAdm : ∀ (p : Owner) (s : Nat) (b : Block), toRentRunCore.produced p s = some b → Adm b
  /-- Signatures cannot be forged: a block for a slot with an honest producer, signed at a tick at
  which nobody else can sign for that slot, is the block its producer made, signed within `d_net`
  ticks from the producer's start of the slot. -/
  hUnforge : ∀ (τ : Nat) (B : Block), B ∈ tickLog τ → Adm B → spec.blockFilter B →
    B ≠ genesisBlock gid → ¬ notHonest B.slot → ¬ canSign B.slot τ →
    ∃ (p : Owner) (s : Nat), toRentRunCore.produced p s = some B ∧
      pre p s ≤ τ ∧ τ ≤ pre p s + d_net
  /-- A block that is not late reaches every connected node in time. -/
  hNet : ∀ (p : Owner) (s : Nat) (b : Block), 1 ≤ s → ¬ outOfT s →
    toRentRunCore.produced p s = some b →
    ∀ (v : Owner) (s' : Nat), inNet v s' → pre p s + d_net ≤ post v s' →
      toRentRunCore.preChain p s ++ [b] ∈ recvPost v s'
  /-- The producer of a good slot is an honest participant, connected in that slot and in the last
  good slot before it. -/
  honest_mapped : ∀ s, 1 ≤ s → ¬ toRentRunCore.bad s →
    ∃ p : Owner, ownerOf (producerForSlot n s) = some p ∧ inNet p s ∧
      ∀ g, 1 ≤ g → g < s → ¬ toRentRunCore.bad g →
        (∀ z, g < z → z < s → toRentRunCore.bad z) → inNet p g

namespace RentRun

variable {n Δ : Nat} {spec : ModeSpec n}

/-! ## From ticks to slots: the safety run -/

lemma K_pos (r : RentRun n spec Δ) : 0 < r.K := by have := r.hT; omega

lemma mem_log (r : RentRun n spec Δ) {ρ : Nat} {B : Block} :
    B ∈ r.log ρ ↔ ∃ τ, τ / r.K = ρ ∧ B ∈ r.tickLog τ := by
  have hK := r.K_pos
  unfold RentRunCore.log
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hB⟩
    refine ⟨ρ * r.K + j, ?_, hB⟩
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rintro ⟨τ, rfl, hB⟩
    refine ⟨τ % r.K, Nat.mod_lt _ hK, ?_⟩
    rwa [Nat.div_add_mod']

lemma avail_slot (r : RentRun n spec Δ) {B : Block} {T : Nat}
    (h : AvailableAt r.tickLog r.G B T) : AvailableAt r.log r.G B (T / r.K) := by
  rcases h with h | ⟨τ, hτ, hB⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ / r.K, Nat.div_le_div_right hτ, r.mem_log.mpr ⟨τ, rfl, hB⟩⟩

lemma signed_tick (r : RentRun n spec Δ) {B : Block}
    (h : SignedEver r.log r.G B) : SignedEver r.tickLog r.G B := by
  rcases h with h | ⟨ρ, hB⟩
  · exact Or.inl h
  · obtain ⟨τ, _, hB⟩ := r.mem_log.mp hB
    exact Or.inr ⟨τ, hB⟩

/-- Every run with rentals satisfies the assumptions of the safety theorem. -/
noncomputable def toSafetyRun (r : RentRun n spec Δ) : TimedSafetyRun n spec Δ where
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
  hIdInj := fun _ _ hB hB' hA hA' hid =>
    r.hIdInj (r.signed_tick hB) (r.signed_tick hB') hA hA' hid
  hChainOrder := by
    intro ρ B C hB hAdm hC hCA hprev
    obtain ⟨τ, rfl, hBτ⟩ := r.mem_log.mp hB
    exact r.avail_slot (r.hChainOrder hBτ hAdm (r.signed_tick hC) hCA hprev)
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostHi := r.hPostHi
  hRecvPreAvail := fun p s c hs hc B hB => r.avail_slot (r.hRecvPreAvail p s c hs hc B hB)
  hRecvPostAvail := fun p s c hs hc B hB => r.avail_slot (r.hRecvPostAvail p s c hs hc B hB)
  hUnforge := by
    intro ρ B hB hAdm hF hG hE
    obtain ⟨τ, hτ, hBτ⟩ := r.mem_log.mp hB
    obtain ⟨p, s, hP, h1, h2⟩ := r.hUnforge τ B hBτ hAdm hF hG
      (fun h => hE (Or.inl h)) (fun h => hE (Or.inr ⟨τ, hτ, h⟩))
    exact ⟨p, s, τ, hP, h1, h2, hτ⟩

/-! ## What every held chain satisfies -/

/-- A chain that passes all static checks, ends by slot `now`, and whose blocks were all signed by
tick `T`. -/
def Good (r : RentRun n spec Δ) (T now : Nat) (c : Chain) : Prop :=
  validChain n c = true ∧ spec.chainCheck c = true ∧ c.head? = some r.G ∧
  (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧ tipSlotD c ≤ now ∧
  ∀ B ∈ c, AvailableAt r.tickLog r.G B T

lemma Good.mono {r : RentRun n spec Δ} {T T' now now' : Nat} {c : Chain}
    (h : r.Good T now c) (hT : T ≤ T') (hn : now ≤ now') : r.Good T' now' c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, le_trans h.2.2.2.2.1 hn,
    fun B hB => availableAt_mono hT (h.2.2.2.2.2 B hB)⟩

lemma foldl_good (r : RentRun n spec Δ) (T now : Nat) (cs : List Chain) (cur : Chain)
    (h : r.Good T now cur) (hA : ∀ c ∈ cs, ∀ B ∈ c, AvailableAt r.tickLog r.G B T) :
    r.Good T now (cs.foldl (sel n Δ now spec (genesisBlock r.gid) r.Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact h
  | cons c rest ih =>
    refine ih _ ?_ fun d hd => hA d (List.mem_cons_of_mem _ hd)
    unfold sel
    split_ifs with hs
    · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hA c List.mem_cons_self⟩
    · exact h

lemma post_good (r : RentRun n spec Δ) (hn : 4 ≤ n) (p : r.Owner) :
    ∀ t, r.Good ((t + 1) * r.K + r.δ_t - 1) t (r.postChain p t)
  | 0 => by
    refine ⟨validChain_genesis (by omega), (r.hMode.genesis_ok r.gid).1, rfl, ?_, ?_, ?_⟩
    · intro B hB
      exact Or.inl (by simpa [RentRunCore.postChain, RentRunCore.G] using hB)
    · simp [RentRunCore.postChain, tipSlotD, genesisBlock]
    · intro B hB
      exact Or.inl (by simpa [RentRunCore.postChain, RentRunCore.G] using hB)
  | t + 1 => by
    have ih := post_good r hn p t
    have hK := r.K_pos
    have hmul : (t + 1 + 1) * r.K = (t + 1) * r.K + r.K := by ring
    have h1 := r.hPreHi p (t + 1) (by omega)
    have h2 := r.hPostHi p (t + 1) (by omega)
    refine foldl_good r _ (t + 1) (r.recvPost p (t + 1)) _ ?_ ?_
    · refine Good.mono (foldl_good r ((t + 1) * r.K + r.δ_t) t (r.recvPre p (t + 1)) _
        (ih.mono (by omega) le_rfl) ?_) (by omega) (by omega)
      intro c hc B hB
      exact availableAt_mono h1 (r.hRecvPreAvail p (t + 1) c (by omega) hc B hB)
    · intro c hc B hB
      exact availableAt_mono (by omega) (r.hRecvPostAvail p (t + 1) c (by omega) hc B hB)

lemma pre_good (r : RentRun n spec Δ) (hn : 4 ≤ n) (p : r.Owner) {x : Nat} (hx : 1 ≤ x) :
    r.Good (x * r.K + r.δ_t) (x - 1) (r.preChain p x) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  refine foldl_good r _ t (r.recvPre p (t + 1)) _
    ((post_good r hn p t).mono (by omega) le_rfl) ?_
  intro c hc B hB
  exact availableAt_mono (r.hPreHi p (t + 1) hx) (r.hRecvPreAvail p (t + 1) c hx hc B hB)

lemma sel_acc (r : RentRun n spec Δ) (now : Nat) (cs : List Chain) (cur : Chain)
    (h : cur = [r.G] ∨ ∃ now₀ ≤ now, r.toSafetyRun.Accepted now₀ cur)
    (hA : ∀ c ∈ cs, ∀ B ∈ c, AvailableAt r.log r.G B (now + 1)) :
    cs.foldl (sel n Δ now spec (genesisBlock r.gid) r.Adm) cur = [r.G] ∨
      ∃ now₀ ≤ now, r.toSafetyRun.Accepted now₀
        (cs.foldl (sel n Δ now spec (genesisBlock r.gid) r.Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact h
  | cons c rest ih =>
    refine ih _ ?_ fun d hd => hA d (List.mem_cons_of_mem _ hd)
    unfold sel
    split_ifs with hs
    · exact Or.inr ⟨now, le_rfl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hA c List.mem_cons_self⟩
    · exact h

lemma pre_acc (r : RentRun n spec Δ) (p : r.Owner) {x : Nat} (hx : 1 ≤ x) :
    r.preChain p x = [r.G] ∨ ∃ now, r.toSafetyRun.Accepted now (r.preChain p x) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  have h := sel_acc r t (r.recvPre p (t + 1)) (r.postChain p t)
    (safety_postChain_eq_genesis_or_accepted r.toSafetyRun p t)
    (fun c hc B hB => availableAt_mono (safety_pre_div_le r.toSafetyRun p (t + 1) hx)
      (r.avail_slot (r.hRecvPreAvail p (t + 1) c hx hc B hB)))
  rcases h with h | ⟨now, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨now, h⟩

/-! ## `Select` replaces a chain only by a strictly better one -/

/-- `b` is `a`, or strictly better than `a`. -/
def Adv (a b : Chain) : Prop :=
  b = a ∨ a.length < b.length ∨ (b.length = a.length ∧ tipSlotD a < tipSlotD b)

lemma Adv.trans {a b c : Chain} (h : Adv a b) (h' : Adv b c) : Adv a c := by
  unfold Adv at *
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact Or.inr h
    · right; omega

lemma foldl_adv (now : Nat) (G : Block) (Adm : Block → Prop) (cs : List Chain) (cur : Chain) :
    Adv cur (cs.foldl (sel n Δ now spec G Adm) cur) := by
  induction cs generalizing cur with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
    refine Adv.trans ?_ (ih _)
    unfold sel
    split_ifs with hs
    · rcases hs.2.2.2.2.2.2.2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl rfl

lemma post_adv_pre (r : RentRun n spec Δ) (p : r.Owner) {g x : Nat} (h : g < x) :
    Adv (r.postChain p g) (r.preChain p x) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = g + d + 1 := ⟨x - g - 1, by omega⟩
  clear h
  induction d with
  | zero => exact foldl_adv g _ _ (r.recvPre p (g + 1)) _
  | succ d ih =>
    exact (ih.trans (foldl_adv (g + d + 1) _ _ (r.recvPost p (g + d + 1)) _)).trans
      (foldl_adv (g + d + 1) _ _ (r.recvPre p (g + d + 1 + 1)) _)

/-! ## Slots of a chain -/

/-- Slots filled on a chain. -/
def slots (c : Chain) : Finset Nat := (c.map Block.slot).toFinset

lemma mem_slots {c : Chain} {s : Nat} : s ∈ slots c ↔ ∃ B ∈ c, B.slot = s := by
  simp [slots]

lemma slots_card {c : Chain} (hS : StrictSlots c) : (slots c).card = c.length := by
  unfold slots
  rw [List.toFinset_card_of_nodup, List.length_map]
  exact List.Pairwise.map Block.slot (fun a b hab => Nat.ne_of_lt hab) hS

lemma slots_window {c : Chain} (hS : StrictSlots c) (u len : Nat) :
    ((slots c).filter fun z => u ≤ z ∧ z < u + len).card = windowCount c u len := by
  rw [← chainSlotsIn_card hS]
  congr 1
  ext s
  simp only [Finset.mem_filter, mem_slots, mem_chainSlotsIn]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, h⟩; exact ⟨B, hB, h, rfl⟩
  · rintro ⟨B, hB, h, rfl⟩; exact ⟨⟨B, hB, rfl⟩, h⟩

lemma slots_append (c : Chain) (b : Block) : slots (c ++ [b]) = insert b.slot (slots c) := by
  ext s
  simp only [mem_slots, List.mem_append, List.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨B, hB | rfl, rfl⟩
    · exact Or.inr ⟨B, hB, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨B, hB, rfl⟩)
    · exact ⟨b, Or.inr rfl, rfl⟩
    · exact ⟨B, Or.inl hB, rfl⟩

lemma head_at {c : Chain} {G : Block} (h : c.head? = some G) : blockAt? c 0 = some G := by
  unfold blockAt?
  rw [← List.head?_eq_getElem?]
  exact h

lemma exists_tip {c : Chain} {G : Block} (h : c.head? = some G) :
    ∃ tip, c.getLast? = some tip ∧ tip ∈ c ∧ tipSlotD c = tip.slot := by
  cases hT : c.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp hT] at h; simp at h
  | some tip => exact ⟨tip, rfl, List.mem_of_getLast? hT, by simp [tipSlotD, hT]⟩

namespace Good

variable {r : RentRun n spec Δ} {T now : Nat} {c : Chain}

lemma valid (h : r.Good T now c) : ValidChain n c := validChain_sound h.1

lemma adm (h : r.Good T now c) : ∀ B ∈ c, B ≠ r.G → r.Adm B ∧ spec.blockFilter B :=
  fun B hB hG => (h.2.2.2.1 B hB).resolve_left hG

lemma le_tip (h : r.Good T now c) {B : Block} (hB : B ∈ c) : B.slot ≤ tipSlotD c := by
  obtain ⟨tip, hT, _, he⟩ := exists_tip h.2.2.1
  rw [he]
  exact slot_le_tip_of_mem h.valid.2.1 hT hB

lemma ne_G {B : Block} (h : 1 ≤ B.slot) : B ≠ r.G := by
  rintro rfl
  simp [RentRunCore.G, genesisBlock] at h

lemma G_mem (h : r.Good T now c) : r.G ∈ c := mem_of_blockAt (head_at h.2.2.1)

end Good

/-! ## The producer of a slot: the chain it holds and the block it makes -/

/-- Chain held by the producer of `x` when it starts slot `x`. -/
noncomputable def held (r : RentRun n spec Δ) (x : Nat) : Chain :=
  match r.ownerOf (producerForSlot n x) with
  | some p => r.preChain p x
  | none => []

/-- Block made by the producer of `x` for slot `x`. -/
noncomputable def made (r : RentRun n spec Δ) (x : Nat) : Option Block :=
  match r.ownerOf (producerForSlot n x) with
  | some p => r.produced p x
  | none => none

lemma held_eq (r : RentRun n spec Δ) {x : Nat} {p : r.Owner}
    (h : r.ownerOf (producerForSlot n x) = some p) : r.held x = r.preChain p x := by
  simp [held, h]

lemma made_eq (r : RentRun n spec Δ) {x : Nat} {p : r.Owner}
    (h : r.ownerOf (producerForSlot n x) = some p) : r.made x = r.produced p x := by
  simp [made, h]

lemma produced_facts (r : RentRun n spec Δ) {p : r.Owner} {s : Nat} {b : Block}
    (h : r.produced p s = some b) :
    b.slot = s ∧ 1 ≤ s ∧ b ≠ r.G ∧ r.ownerOf (producerForSlot n s) = some p :=
  safety_produced_slot_eq r.toSafetyRun h

lemma produced_unfold (r : RentRun n spec Δ) {p : r.Owner} {s : Nat} {b : Block}
    (h : r.produced p s = some b) :
    ∃ tip, (r.preChain p s).getLast? = some tip ∧
      b = nextBlock s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s (r.preChain p s)) tip ∧
      validChain n (r.preChain p s ++ [b]) = true := by
  change safetyProduced _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at h
  unfold safetyProduced at h
  split_ifs at h with hC
  change produceBlock? n _ s _ _ _ (r.preChain p s) = some b at h
  unfold produceBlock? at h
  rw [if_pos rfl] at h
  cases hTip : (r.preChain p s).getLast? with
  | none => simp [hTip] at h
  | some tip =>
    simp only [hTip] at h
    split_ifs at h with hV
    cases h
    exact ⟨tip, rfl, rfl, hV⟩

/-- The chain extended by the honest block passes every check of `Select`. -/
lemma cand_checks (r : RentRun n spec Δ) (hn : 4 ≤ n) {p : r.Owner} {s : Nat} {b : Block}
    (h : r.produced p s = some b) :
    let c := r.preChain p s ++ [b]
    validChain n c = true ∧ spec.chainCheck c = true ∧ c.head? = some r.G ∧
    (∀ B ∈ c, B = r.G ∨ (r.Adm B ∧ spec.blockFilter B)) ∧ tipSlotD c = s := by
  obtain ⟨hslot, hs, _, _⟩ := r.produced_facts h
  obtain ⟨tip, hTip, hb, hV⟩ := r.produced_unfold h
  have hg := r.pre_good hn p hs
  have hlt : tip.slot < s := by
    have := hg.2.2.2.2.1
    simp [tipSlotD, hTip] at this
    omega
  have hF : ∀ B ∈ r.preChain p s, spec.blockFilter B := by
    intro B hB
    rcases hg.2.2.2.1 B hB with rfl | h
    · exact (r.hMode.genesis_ok r.gid).2
    · exact h.2
  have hE := r.hMode.extend_ok (r.preChain p s) tip s (r.newId p s) (r.ch p s) (r.kiOwn p)
    hg.1 hg.2.1 hF hTip hlt
  rw [← hb] at hE
  refine ⟨hV, hE.1, ?_, ?_, ?_⟩
  · rw [List.head?_append, hg.2.2.1]; rfl
  · intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact hg.2.2.2.1 B hB
    · rw [List.mem_singleton.mp hB]
      exact Or.inr ⟨r.hHonAdm p s b h, hE.2⟩
  · simp [tipSlotD, hslot]

/-- An honest block of a good slot reaches every connected node before the end of the slot. -/
lemma delivered (r : RentRun n spec Δ) (hn : 4 ≤ n) {p v : r.Owner} {s : Nat} {b : Block}
    (hout : ¬ r.outOfT s) (h : r.produced p s = some b) (hv : r.inNet v s) :
    (r.preChain p s).length + 1 < (r.postChain v s).length ∨
      ((r.postChain v s).length = (r.preChain p s).length + 1 ∧
        s ≤ tipSlotD (r.postChain v s)) := by
  obtain ⟨_, hs, _, _⟩ := r.produced_facts h
  obtain ⟨hV, hC, hH, hA, hTip⟩ := r.cand_checks hn h
  have hmem : r.preChain p s ++ [b] ∈ r.recvPost v s := by
    refine r.hNet p s b hs hout h v s hv ?_
    have h1 := r.hPreHi p s hs
    have h2 := r.hPostLo v s hs
    have h3 := r.hT
    have hmul : (s + 1) * r.K = s * r.K + r.K := by ring
    omega
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hf := foldl_sel_ge_mem n Δ (t + 1) spec (genesisBlock r.gid) r.Adm
    (r.recvPost v (t + 1)) (r.preChain v (t + 1)) _ hmem hV hC hH hA
    (by omega) (by omega) (fun _ _ => by omega)
  change (r.postChain v (t + 1)).length > _ ∨ ((r.postChain v (t + 1)).length = _ ∧ _) at hf
  rw [hTip, List.length_append, List.length_singleton] at hf
  exact hf

/-! ## The counting facts -/

/-- Slots filled on the chain held by the producer of `x`. -/
noncomputable def S (r : RentRun n spec Δ) (x : Nat) : Finset Nat := slots (r.held x)

/-- Good slots of that chain that carry the block of their honest producer. -/
noncomputable def Hn (r : RentRun n spec Δ) (x : Nat) : Finset Nat :=
  (r.S x).filter fun z => 1 ≤ z ∧ ¬ r.bad z ∧ ∃ B ∈ r.held x, r.made z = some B

lemma held_good (r : RentRun n spec Δ) (hn : 4 ≤ n) {x : Nat} (hx : 1 ≤ x) (hb : ¬ r.bad x) :
    r.Good (x * r.K + r.δ_t) (x - 1) (r.held x) := by
  obtain ⟨p, hp, _⟩ := r.honest_mapped x hx hb
  rw [r.held_eq hp]
  exact r.pre_good hn p hx

lemma made_facts (r : RentRun n spec Δ) {z : Nat} {B : Block} (h : r.made z = some B) :
    ∃ p, r.ownerOf (producerForSlot n z) = some p ∧ r.produced p z = some B ∧
      B.slot = z ∧ 1 ≤ z := by
  cases ho : r.ownerOf (producerForSlot n z) with
  | none => simp [made, ho] at h
  | some p =>
    rw [r.made_eq ho] at h
    exact ⟨p, rfl, h, (r.produced_facts h).1, (r.produced_facts h).2.1⟩

/-- Below an honest block, a chain is the chain its producer held. -/
lemma prefix_iff (r : RentRun n spec Δ) (hn : 4 ≤ n) {x z : Nat} {B : Block}
    (hx : 1 ≤ x) (hbx : ¬ r.bad x) (hB : B ∈ r.held x) (hm : r.made z = some B) (A : Block) :
    (A ∈ r.held x ∧ A.slot < z) ↔ A ∈ r.held z := by
  obtain ⟨p, hp, hprod, hslot, hz⟩ := r.made_facts hm
  have hgx := r.held_good hn hx hbx
  have hgz : r.Good (z * r.K + r.δ_t) (z - 1) (r.held z) := by
    rw [r.held_eq hp]; exact r.pre_good hn p hz
  obtain ⟨hV, _, _, hA', _⟩ := r.cand_checks hn hprod
  rw [← r.held_eq hp] at hV hA'
  have hv' := validChain_sound hV
  have hax : ∀ D ∈ r.held x, AvailableAt r.log r.G D
      (max (x * r.K + r.δ_t) (z * r.K + r.δ_t) / r.K) := fun D hD =>
    r.avail_slot (availableAt_mono (le_max_left _ _) (hgx.2.2.2.2.2 D hD))
  have haz : ∀ D ∈ r.held z ++ [B], AvailableAt r.log r.G D
      (max (x * r.K + r.δ_t) (z * r.K + r.δ_t) / r.K) := by
    intro D hD
    rcases List.mem_append.mp hD with hD | hD
    · exact r.avail_slot (availableAt_mono (le_max_right _ _) (hgz.2.2.2.2.2 D hD))
    · rw [List.mem_singleton.mp hD]; exact hax B hB
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hB
  have hL : blockAt? (r.held z ++ [B]) (r.held z).length = some B := by
    simp [blockAt?]
  obtain ⟨hjL, hpre⟩ := common_prefix_of_mem_both
    (safetyRun_signingExecutionOn r.toSafetyRun).toCustodyId hgx.valid hv' hgx.adm
    (fun D hD hG => (hA' D hD).resolve_left hG) hax haz hj hL
  subst hjL
  constructor
  · rintro ⟨hA, hlt⟩
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hA
    have hkj : k < (r.held z).length := by
      by_contra hc
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with he | hlt'
      · rw [← he, hj] at hk; cases hk; omega
      · have := strictSlots_lt hgx.valid.2.1 hj hk hlt'; omega
    have hk' := (hpre k (Nat.le_of_lt hkj)).symm.trans hk
    unfold blockAt? at hk'
    rw [List.getElem?_append_left hkj] at hk'
    exact List.mem_of_getElem? hk'
  · intro hA
    obtain ⟨k, hk⟩ := exists_blockAt_of_mem hA
    have hkj : k < (r.held z).length := by
      unfold blockAt? at hk
      exact (List.getElem?_eq_some_iff.mp hk).1
    have hk' : blockAt? (r.held z ++ [B]) k = some A := by
      unfold blockAt? at hk ⊢
      rw [List.getElem?_append_left hkj]; exact hk
    have hkx := (hpre k (Nat.le_of_lt hkj)).trans hk'
    refine ⟨mem_of_blockAt hkx, ?_⟩
    have := strictSlots_lt hgx.valid.2.1 hkx hj hkj
    omega

/-- If extending the held chain keeps complete windows dense, the producer makes its block. -/
lemma made_of_ok (r : RentRun n spec Δ) (hn : 4 ≤ n) {g : Nat} (hg : 1 ≤ g) (hb : ¬ r.bad g)
    (hok : Rent.Ok n (quorum n) r.S g) :
    ∃ p b, r.ownerOf (producerForSlot n g) = some p ∧ r.inNet p g ∧ r.produced p g = some b := by
  obtain ⟨p, hp, hin, _⟩ := r.honest_mapped g hg hb
  have hgood := r.pre_good hn p hg
  obtain ⟨tip, hTip, htm, hts⟩ := exists_tip hgood.2.2.1
  have htlt : tip.slot < g := by have := hgood.2.2.2.2.1; omega
  set b := nextBlock g (r.newId p g) (r.ch p g)
    (spec.chooseKi (r.kiOwn p) g (r.preChain p g)) tip with hbdef
  have hbs : b.slot = g := rfl
  have hV : validChain n (r.preChain p g ++ [b]) = true := by
    refine validChain_append_one hgood.1 hTip ?_ ?_
    · rw [childOk_iff]; exact ⟨rfl, htlt, rfl⟩
    · intro u hu
      have hS' : StrictSlots (r.preChain p g ++ [b]) :=
        strictSlots_append_one hgood.valid.2.1 fun y hy => by
          have := slot_le_tip_of_mem hgood.valid.2.1 hTip hy
          omega
      unfold windowDense
      rw [decide_eq_true_iff, ← slots_window hS', slots_append, hbs]
      have := hok u (by omega)
      unfold S at this
      rw [r.held_eq hp] at this
      convert this
  refine ⟨p, b, hp, hin, ?_⟩
  change safetyProduced _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _
  unfold safetyProduced
  rw [if_pos ⟨hg, fun h => hb (Or.inr (Or.inl h)), hp⟩]
  change produceBlock? n _ g _ _ _ (r.preChain p g) = some b
  unfold produceBlock?
  rw [if_pos rfl]
  simp only [hTip]
  exact if_pos hV

/-- A block signed while nobody else can sign for its slot is the one its producer made. -/
lemma made_of_signed (r : RentRun n spec Δ) {T now : Nat} {c : Chain} (hc : r.Good T now c)
    {B : Block} (hB : B ∈ c) (hG : B ≠ r.G) {τ : Nat} (hτ : B ∈ r.tickLog τ)
    (h1 : ¬ r.notHonest B.slot) (h2 : ¬ r.canSign B.slot τ) :
    r.made B.slot = some B ∧ B.slot * r.K ≤ τ + r.σ_t := by
  obtain ⟨hA, hF⟩ := hc.adm B hB hG
  obtain ⟨p, s, hP, hlo, _⟩ := r.hUnforge τ B hτ hA hF hG h1 h2
  obtain ⟨hs, hs1, _, ho⟩ := r.produced_facts hP
  subst hs
  refine ⟨by rw [r.made_eq ho]; exact hP, ?_⟩
  have := r.hPreLo p B.slot hs1
  omega

/-- No early signing (from the safety proof), for a block signed at tick `τ`. -/
lemma early (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ : Nat}
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    {T now : Nat} {c : Chain} (hc : r.Good T now c) (hlong : n - 1 ≤ tipSlotD c)
    {B : Block} (hB : B ∈ c) (hG : B ≠ r.G) {τ : Nat} (hτ : B ∈ r.tickLog τ) :
    B.slot ≤ τ / r.K + ℓ := by
  obtain ⟨tip, hTip, _, hts⟩ := exists_tip hc.2.2.1
  exact exposure_no_early_signing_long_on (by omega)
    (safetyRun_signingExecutionOn r.toSafetyRun).toChainOrder
    (safetyRun_honestClockOn r.toSafetyRun) hE hL' hc.valid (head_at hc.2.2.1) hc.adm
    (fun D hD => r.avail_slot (hc.2.2.2.2.2 D hD)) hTip (by omega) hB hG
    (r.mem_log.mpr ⟨τ, rfl, hτ⟩)

/-- Nobody can sign the tip of a chain so early: if the tip `g` of a held chain was signed before
the range of its bad-slot condition, then almost the whole window below it was signed by others,
and that is more than the exposure budget allows. -/
lemma tip_not_early (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ : Nat}
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    {T now : Nat} {c : Chain} (hc : r.Good T now c)
    {B : Block} (hB : B ∈ c) {τ : Nat} (hτ : B ∈ r.tickLog τ)
    (hearly : τ + n * r.K < (B.slot + 1) * r.K + r.δ_t) : False := by
  have hK := r.K_pos
  have hT := r.hT
  have hng : n ≤ B.slot + 1 := by
    by_contra hlt
    have := Nat.mul_le_mul_right r.K (show B.slot + 2 ≤ n by omega)
    have h2 : (B.slot + 2) * r.K = (B.slot + 1) * r.K + r.K := by ring
    omega
  obtain ⟨u, hu⟩ : ∃ u, B.slot + 1 = u + n := ⟨B.slot + 1 - n, by omega⟩
  have hτu : τ < u * r.K + r.δ_t := by
    rw [hu, Nat.add_mul] at hearly; omega
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hdense := hc.valid.2.2.2 hm u (by omega)
  rw [← slots_window hc.valid.2.1] at hdense
  have hsub : ((slots c).filter fun z => u ≤ z ∧ z < u + n) ⊆
      insert u ((Finset.Ico u (u + n)).filter fun s =>
        ∃ ρ, u ≤ ρ + ℓ ∧ ρ < u + n + φ ∧ r.exposed s ρ) := by
    intro a ha
    obtain ⟨ha, hua, hau⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_insert]
    by_cases hau' : a = u
    · exact Or.inl hau'
    right
    obtain ⟨A, hA, rfl⟩ := mem_slots.mp ha
    have hAG : A ≠ r.G := Good.ne_G (r := r) (by omega)
    have hav := availableAt_of_slot_le (n := n) r.hChainOrder hc.valid (head_at hc.2.2.1)
      (fun D hD hG => (hc.adm D hD hG).1) hc.2.2.2.2.2 hm hτ hA (by omega)
    obtain ⟨τ', hle, hτ'⟩ := hav.resolve_left hAG
    have hexp : r.notHonest A.slot ∨ r.canSign A.slot τ' := by
      by_contra hne
      push Not at hne
      have h1 := (r.made_of_signed hc hA hAG hτ' hne.1 hne.2).2
      have h2 := Nat.mul_le_mul_right r.K (show u + 1 ≤ A.slot by omega)
      have h3 : (u + 1) * r.K = u * r.K + r.K := by ring
      omega
    have hdiv : τ' / r.K < u + 1 := by
      rw [Nat.div_lt_iff_lt_mul hK]
      have h3 : (u + 1) * r.K = u * r.K + r.K := by ring
      omega
    have he := r.early hn hE hL' hc (by have := hc.le_tip hB; omega) hA hAG hτ'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hua, hau⟩, τ' / r.K, by omega, by omega, ?_⟩
    exact hexp.imp id fun h => ⟨τ', rfl, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le u ((Finset.Ico u (u + n)).filter fun s =>
        ∃ ρ, u ≤ ρ + ℓ ∧ ρ < u + n + φ ∧ r.exposed s ρ)
  have h3 := hE u
  have h4 := quorum_ge_maxByzantine_add_two n (by omega)
  have h5 : ((Finset.Ico u (u + n)).filter fun s =>
        ∃ ρ, u ≤ ρ + ℓ ∧ ρ < u + n + φ ∧ r.exposed s ρ).card ≤ maxByzantine n := by
    convert h3
  omega

/-- What the producer of `x` holds, compared with the block made in the last good slot before. -/
lemma after_good (r : RentRun n spec Δ) (hn : 4 ≤ n) {x g : Nat} (hx : 1 ≤ x) (hb : ¬ r.bad x)
    (hg : 1 ≤ g) (hgx : g < x) (hbg : ¬ r.bad g) (hz : ∀ z, g < z → z < x → r.bad z)
    (hok : Rent.Ok n (quorum n) r.S g) :
    ∃ v : r.Owner, r.Good ((g + 1) * r.K + r.δ_t - 1) g (r.postChain v g) ∧
      Adv (r.postChain v g) (r.held x) ∧
      ((r.S g).card + 1 < (r.postChain v g).length ∨
        ((r.postChain v g).length = (r.S g).card + 1 ∧ g ≤ tipSlotD (r.postChain v g))) := by
  obtain ⟨v, hv, _, hvg⟩ := r.honest_mapped x hx hb
  obtain ⟨p, b, hp, _, hprod⟩ := r.made_of_ok hn hg hbg hok
  have hd := r.delivered hn (fun h => hbg (Or.inr (Or.inr (Or.inl h)))) hprod
    (hvg g hg hgx hbg hz)
  refine ⟨v, r.post_good hn v g, ?_, ?_⟩
  · rw [r.held_eq hv]; exact r.post_adv_pre v hgx
  · have : (r.S g).card = (r.preChain p g).length := by
      unfold S
      rw [r.held_eq hp]
      exact slots_card (r.pre_good hn p hg).valid.2.1
    rw [this]; exact hd

/-- A timed run with rentals satisfies the facts used by the counting argument. -/
theorem rentFacts (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ : Nat} (hφ : Δ + 1 ≤ φ)
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ) (H : Nat) :
    Rent.RentFacts n (quorum n) (maxByzantine n) H r.bad r.S r.Hn where
  zero_mem := fun x hx _ hb =>
    mem_slots.mpr ⟨r.G, (r.held_good hn hx hb).G_mem, rfl⟩
  lt_self := by
    intro x hx _ hb s hs
    obtain ⟨B, hB, rfl⟩ := mem_slots.mp hs
    have h := r.held_good hn hx hb
    have h1 := h.le_tip hB
    have h2 := h.2.2.2.2.1
    omega
  dense := by
    intro x hx _ hb s hs u hu
    obtain ⟨B, hB, rfl⟩ := mem_slots.mp hs
    have h := r.held_good hn hx hb
    obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
    have := h.valid.2.2.2 hm u hu
    rw [← slots_window h.valid.2.1] at this
    convert this
  hon_mem := by
    intro x _ _ _ z hz
    obtain ⟨h1, h2, h3, _⟩ := Finset.mem_filter.mp hz
    exact ⟨h1, h2, h3⟩
  hon_slots := by
    intro x hx _ hb z hz
    obtain ⟨_, _, _, B, hB, hm⟩ := Finset.mem_filter.mp hz
    ext a
    simp only [Finset.mem_filter, S, mem_slots]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hlt⟩
      exact ⟨A, (r.prefix_iff hn hx hb hB hm A).mp ⟨hA, hlt⟩, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨h1, h2⟩ := (r.prefix_iff hn hx hb hB hm A).mpr hA
      exact ⟨⟨A, h1, rfl⟩, h2⟩
  hon_hon := by
    intro x hx _ hb z hz
    obtain ⟨_, _, _, B, hB, hm⟩ := Finset.mem_filter.mp hz
    ext a
    simp only [Finset.mem_filter, Hn, S, mem_slots]
    constructor
    · rintro ⟨⟨_, h1, h2, A, hA, hmA⟩, hlt⟩
      obtain ⟨_, _, _, hs, _⟩ := r.made_facts hmA
      have hA' := (r.prefix_iff hn hx hb hB hm A).mp ⟨hA, by omega⟩
      exact ⟨⟨A, hA', hs⟩, h1, h2, A, hA', hmA⟩
    · rintro ⟨_, h1, h2, A, hA, hmA⟩
      obtain ⟨_, _, _, hs, _⟩ := r.made_facts hmA
      obtain ⟨h3, h4⟩ := (r.prefix_iff hn hx hb hB hm A).mpr hA
      exact ⟨⟨⟨A, h3, hs⟩, h1, h2, A, h3, hmA⟩, by omega⟩
  grow := by
    intro x hx _ hb g hg hgx hbg hz hok
    obtain ⟨v, _, hadv, hd⟩ := r.after_good hn hx hb hg hgx hbg hz hok
    have hh := r.held_good hn hx hb
    have hcard : (r.S x).card = (r.held x).length := slots_card hh.valid.2.1
    obtain ⟨tip, _, htm, hts⟩ := exists_tip hh.2.2.1
    rw [hcard]
    unfold Adv at hadv
    have key : (r.S g).card + 1 < (r.held x).length ∨
        ((r.held x).length = (r.S g).card + 1 ∧ g ≤ tipSlotD (r.held x)) := by
      rcases hadv with he | hadv
      · rw [he]; exact hd
      · omega
    rcases key with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, tip.slot, mem_slots.mpr ⟨tip, htm, rfl⟩, by omega⟩
  budget := by
    intro x hx _ hb s hs hmax hns
    obtain ⟨p, hp, _⟩ := r.honest_mapped x hx hb
    have hh := r.held_good hn hx hb
    obtain ⟨tip, htl, htm, hts⟩ := exists_tip hh.2.2.1
    have htips : tipSlotD (r.held x) = s := by
      obtain ⟨B, hB, rfl⟩ := mem_slots.mp hs
      have h1 := hh.le_tip hB
      have h2 := hmax tip.slot (mem_slots.mpr ⟨tip, htm, rfl⟩)
      omega
    have hacc := r.pre_acc p hx
    rw [← r.held_eq hp] at hacc
    rcases hacc with hG | ⟨now, hacc⟩
    · rw [hG] at htips
      simp [tipSlotD, RentRunCore.G, genesisBlock] at htips
      omega
    have hrec : now ≤ s + Δ := by have := hacc.2.2.2.2.2.1; omega
    refine ⟨(Finset.Ico (s + 1 - n) (s + 1 - n + n)).filter fun z =>
      ∃ ρ, s + 1 - n ≤ ρ + ℓ ∧ ρ < s + 1 - n + n + φ ∧ r.exposed z ρ, ?_, ?_⟩
    · have := hE (s + 1 - n)
      convert this
    · intro z hz hzn
      have hzs := hmax z hz
      obtain ⟨Z, hZ, rfl⟩ := mem_slots.mp hz
      have hZG : Z ≠ r.G := Good.ne_G (r := r) (by omega)
      obtain ⟨ρ, hρ, hZρ⟩ := (hacc.2.2.2.2.2.2.2 Z hZ).resolve_left hZG
      obtain ⟨τ, hτρ, hτ⟩ := r.mem_log.mp hZρ
      by_cases hexp : r.notHonest Z.slot ∨ r.canSign Z.slot τ
      · left
        have he := r.early hn hE hL' hh (by omega) hZ hZG hτ
        rw [hτρ] at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ρ, by omega,
          by omega, ?_⟩
        exact hexp.imp id fun h => ⟨τ, hτρ, h⟩
      · push Not at hexp
        right
        by_cases hbz : r.bad Z.slot
        · exact Or.inl hbz
        · exact Or.inr (Finset.mem_filter.mpr ⟨hz, by omega, hbz, Z, hZ,
            (r.made_of_signed hh hZ hZG hτ hexp.1 hexp.2).1⟩)
  tie := by
    intro x hx _ hb g hg hgx hbg hz hok hcard hgS hmax
    obtain ⟨v, hpost, hadv, hd⟩ := r.after_good hn hx hb hg hgx hbg hz hok
    have hh := r.held_good hn hx hb
    have hc : (r.S x).card = (r.held x).length := slots_card hh.valid.2.1
    obtain ⟨tip, _, htm, hts⟩ := exists_tip hh.2.2.1
    have h2 := hmax tip.slot (mem_slots.mpr ⟨tip, htm, rfl⟩)
    have heq : r.held x = r.postChain v g := by
      unfold Adv at hadv
      rcases hadv with he | hadv
      · exact he
      · omega
    obtain ⟨B, hB, hBg⟩ := mem_slots.mp hgS
    have hBG : B ≠ r.G := Good.ne_G (r := r) (by omega)
    have hB' : B ∈ r.postChain v g := heq ▸ hB
    obtain ⟨τ, hτT, hτ⟩ := (hpost.2.2.2.2.2 B hB').resolve_left hBG
    have hK := r.K_pos
    have hKg : r.K ≤ (g + 1) * r.K := Nat.le_mul_of_pos_left _ (by omega)
    have hcan : ¬ r.canSign g τ := by
      intro hcs
      by_cases hr : (g + 1) * r.K + r.δ_t ≤ τ + n * r.K
      · exact hbg (Or.inr (Or.inr (Or.inr ⟨τ, hcs, hr, by omega⟩)))
      · exact r.tip_not_early hn hE hL' hpost hB' hτ (by rw [hBg]; omega)
    have hhon : ¬ r.notHonest g := fun h => hbg (Or.inl h)
    have hm := (r.made_of_signed hpost hB' hBG hτ (by rw [hBg]; exact hhon)
      (by rw [hBg]; exact hcan)).1
    rw [hBg] at hm
    exact Finset.mem_filter.mpr ⟨hgS, hg, hbg, B, hB, hm⟩

/-! ## The theorem -/

lemma bad_after_lastHonest (bad : ByzantineSlots) :
    ∀ t z, lastHonest bad t < z → z ≤ t → bad z
  | 0, z, h1, h2 => by omega
  | t + 1, z, h1, h2 => by
    unfold lastHonest at h1
    by_cases hG : bad (t + 1)
    · rw [if_neg (not_not.mpr hG)] at h1
      rcases Nat.eq_or_lt_of_le h2 with rfl | h
      · exact hG
      · exact bad_after_lastHonest bad t z h1 (by omega)
    · rw [if_pos hG] at h1
      omega

lemma budget_arith {n : Nat} (hn : 4 ≤ n) :
    1 ≤ livenessBudget n ∧ quorum n + 2 * livenessBudget n ≤ n + 1 ∧
      maxByzantine n + livenessBudget n < quorum n := by
  unfold livenessBudget maxByzantine quorum
  omega

/-- The counting facts up to slot `H` only look at bad slots up to `H`. -/
lemma facts_congr {q f H : Nat} {bad bad' : ByzantineSlots} {S Hn : Nat → Finset Nat}
    (F : Rent.RentFacts n q f H bad S Hn) (h : ∀ z ≤ H, (bad z ↔ bad' z)) :
    Rent.RentFacts n q f H bad' S Hn where
  zero_mem := fun x h1 h2 hb => F.zero_mem x h1 h2 (mt (h x h2).mp hb)
  lt_self := fun x h1 h2 hb => F.lt_self x h1 h2 (mt (h x h2).mp hb)
  dense := fun x h1 h2 hb => F.dense x h1 h2 (mt (h x h2).mp hb)
  hon_mem := fun x h1 h2 hb z hz => by
    have hb' := mt (h x h2).mp hb
    obtain ⟨h3, h4, h5⟩ := F.hon_mem x h1 h2 hb' z hz
    have := F.lt_self x h1 h2 hb' z h3
    exact ⟨h3, h4, mt (h z (by omega)).mpr h5⟩
  hon_slots := fun x h1 h2 hb => F.hon_slots x h1 h2 (mt (h x h2).mp hb)
  hon_hon := fun x h1 h2 hb => F.hon_hon x h1 h2 (mt (h x h2).mp hb)
  grow := fun x h1 h2 hb g hg hgx hbg hz => F.grow x h1 h2 (mt (h x h2).mp hb) g hg hgx
    (mt (h g (by omega)).mp hbg) fun z h3 h4 => (h z (by omega)).mpr (hz z h3 h4)
  budget := fun x h1 h2 hb s hs hmax hns => by
    have hb' := mt (h x h2).mp hb
    obtain ⟨E, hE, hall⟩ := F.budget x h1 h2 hb' s hs hmax hns
    refine ⟨E, hE, fun z hz hzn => ?_⟩
    have := F.lt_self x h1 h2 hb' z hz
    exact (hall z hz hzn).imp id (Or.imp (h z (by omega)).mp id)
  tie := fun x h1 h2 hb g hg hgx hbg hz => F.tie x h1 h2 (mt (h x h2).mp hb) g hg hgx
    (mt (h g (by omega)).mp hbg) fun z h3 h4 => (h z (by omega)).mpr (hz z h3 h4)

/-- Extending the chain at a good slot always keeps complete windows dense. -/
theorem ok_of_good (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ H : Nat} (hφ : Δ + 1 ≤ φ)
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H)) {t : Nat} (ht : 1 ≤ t)
    (htH : t ≤ H) (hb : ¬ r.bad t) : Rent.Ok n (quorum n) r.S t := by
  obtain ⟨h1, h2, h3⟩ := budget_arith hn
  have F := facts_congr (bad' := badUpTo r.bad H) (r.rentFacts hn hφ hE hL' t)
    fun z hz => ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  refine Rent.rent_core F h1 h2 h3 (fun u _ => ?_) t ht le_rfl fun h => hb h.2
  have := hBudget u
  unfold badSlotsIn at this
  unfold Rent.bd
  convert this

/-- The producer of a good slot holds one block for genesis and at least one per good slot
before. -/
lemma growth (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ H : Nat} (hφ : Δ + 1 ≤ φ)
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H)) :
    ∀ x, 1 ≤ x → x ≤ H → ¬ r.bad x → 1 + Rent.gd r.bad 1 x ≤ (r.S x).card := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hxH hb
    have F := r.rentFacts hn hφ hE hL' x
    rcases Nat.eq_zero_or_pos (Rent.gd r.bad 1 x) with h0 | hpos
    · rw [h0]
      exact Finset.card_pos.mpr ⟨0, F.zero_mem x hx le_rfl hb⟩
    · obtain ⟨g, hg, hgx, hbg, hz⟩ := Rent.exists_last_good r.bad hpos
      have h1 := ih g hgx hg (by omega) hbg
      have h2 := Rent.gd_split r.bad hg (Nat.le_of_lt hgx)
      have h3 := Rent.gd_split r.bad (Nat.le_succ g) hgx
      have h4 := Rent.gd_one r.bad hbg
      have h5 : Rent.gd r.bad (g + 1) x = 0 := Rent.gd_zero r.bad fun z h h' => hz z h h'
      have h6 := F.grow x hx le_rfl hb g hg hgx hbg hz
        (r.ok_of_good hn hφ hE hL' hBudget hg (by omega) hbg)
      simp only [Nat.succ_eq_add_one] at h3
      rcases h6 with h6 | ⟨h6, _⟩ <;> omega

/-- `rent_liveness` for a run with a last slot `H`: only bad slots up to `H` count. -/
theorem rent_liveness_upTo (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ H : Nat} (hφ : Δ + 1 ≤ φ)
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (hBudget : ByzantineBoundedG (livenessBudget n) n (badUpTo r.bad H)) :
    ∀ t ≤ H,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧ r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        spec.chainCheck (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  intro t htH
  refine ⟨fun ht hb => ?_, fun v => ?_⟩
  · obtain ⟨p, b, h1, h2, h3⟩ :=
      r.made_of_ok hn ht hb (r.ok_of_good hn hφ hE hL' hBudget ht htH hb)
    have h4 := r.cand_checks hn h3
    exact ⟨p, b, h1, h2, h3, h4.1, h4.2.1⟩
  · have hpost := r.post_good hn v t
    refine ⟨hpost.1, hpost.2.1, fun hin => ?_⟩
    have hgd : honestSlotsIn r.bad 1 t = Rent.gd r.bad 1 (t + 1) := by
      unfold honestSlotsIn Rent.gd
      rw [Nat.add_comm 1 t]
    rw [hgd]
    have hle := lastHonest_le r.bad t
    have hafter := bad_after_lastHonest r.bad t
    have hnb := lastHonest_not_bad r.bad t
    generalize lastHonest r.bad t = g at hin hle hafter hnb
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rw [Rent.gd_zero r.bad fun z h1 h2 => hafter z (by omega) (by omega)]
      exact List.length_pos_of_mem hpost.G_mem
    · have hbg := hnb hg
      obtain ⟨p, b, hp, _, hprod⟩ :=
        r.made_of_ok hn hg hbg (r.ok_of_good hn hφ hE hL' hBudget hg (by omega) hbg)
      have hd := r.delivered hn (fun h => hbg (Or.inr (Or.inr (Or.inl h)))) hprod (hin hg)
      have hmono : (r.postChain v g).length ≤ (r.postChain v t).length :=
        safetyRun_postChain_length_mono r.toSafetyRun v hle
      have hgr := r.growth hn hφ hE hL' hBudget g hg (by omega) hbg
      have hS : (r.S g).card = (r.preChain p g).length := by
        unfold S
        rw [r.held_eq hp]
        exact slots_card (r.pre_good hn p hg).valid.2.1
      have h2 := Rent.gd_split r.bad (a := 1) hg (show g ≤ t + 1 by omega)
      have h3 := Rent.gd_split r.bad (Nat.le_succ g) (show g.succ ≤ t + 1 by omega)
      have h4 := Rent.gd_one r.bad hbg
      have h5 : Rent.gd r.bad (g + 1) (t + 1) = 0 :=
        Rent.gd_zero r.bad fun z h h' => hafter z h (by omega)
      simp only [Nat.succ_eq_add_one] at h3
      rcases hd with hd | ⟨hd, _⟩ <;> omega

/-- **Liveness with rentals.** Let `n ≥ 4`. Assume that every window of `n` slots has at most
`livenessBudget n` bad slots (`RentRunCore.bad`), and that the exposure budget of the safety theorem
holds (`hφ`, `hE`, `hL'` are the premises of `timed_safety_finality_cross`). Then:

* the producer of every good slot `t` makes a block, and the chain extended by it is valid;
* the chain of every node connected in the last good slot up to `t` has at least one block for
  every good slot up to `t`, besides genesis. -/
theorem rent_liveness (r : RentRun n spec Δ) (hn : 4 ≤ n) {ℓ φ : Nat} (hφ : Δ + 1 ≤ φ)
    (hE : ExposureBounded n ℓ φ r.exposed)
    (hL' : n + maxByzantine n + (r.σ_t + r.K - 1) / r.K + 1 ≤ quorum n + ℓ)
    (hBudget : ByzantineBoundedG (livenessBudget n) n r.bad) :
    ∀ t : Nat,
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : Block),
          r.ownerOf (producerForSlot n t) = some p ∧ r.inNet p t ∧ r.produced p t = some b ∧
          validChain n (r.preChain p t ++ [b]) = true ∧
          spec.chainCheck (r.preChain p t ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n (r.postChain v t) = true ∧
        spec.chainCheck (r.postChain v t) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (r.postChain v t).length ≥ 1 + honestSlotsIn r.bad 1 t) := fun t =>
  r.rent_liveness_upTo hn (H := t) hφ hE hL' (fun u => le_trans (Finset.card_le_card (by
    intro s hs
    unfold badSlotsIn at hs ⊢
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.2⟩)) (hBudget u)) t le_rfl

end RentRun

end MoltPetit.Model
