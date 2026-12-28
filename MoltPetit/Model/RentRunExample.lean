import MoltPetit.Model.RentRun

/-!
# MoltPetit — a concrete run with rentals

The premises of `RentRun.rent_liveness` can hold together. In this run (`n = 4`, 4 ticks per slot)
all four validators are honest, online and on time. In every round the key of validator 3 is rented
out during the real slot two slots before its own slot `s`, and the renter signs a rival block
`rBlk s` for `s`. So each slot `3, 7, 11, …` is bad, and only because of a rental that is over before
the slot starts. Every other slot gets a block.
-/

namespace MoltPetit.Model.RentExample

/-- The honest block of slot `s`. -/
def fBlk (s : Nat) : Block :=
  { slot := s
  , height := s
  , prev := if s = 0 then none else some (2 * (s - 1))
  , id := 2 * s
  , contentsHash := 0
  , keyIndex := s / 4 }

/-- The renter's block for slot `s`, a child of the honest block of slot `s - 2`. -/
def rBlk (s : Nat) : Block :=
  { slot := s
  , height := s - 1
  , prev := some (2 * (s - 2))
  , id := 2 * s + 1
  , contentsHash := 0
  , keyIndex := s / 4 }

/-- The honest chain at the end of slot `t`. -/
def fChain : Nat → Chain
  | 0 => [fBlk 0]
  | t + 1 => fChain t ++ [fBlk (t + 1)]

/-! ## The honest chain is valid in every mode -/

theorem fBlk_zero : fBlk 0 = genesisBlock 0 := rfl

theorem fChain_head (t : Nat) : (fChain t).head? = some (genesisBlock 0) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [fChain, List.head?_append, ih]

theorem fChain_getLast (t : Nat) : (fChain t).getLast? = some (fBlk t) := by
  cases t with
  | zero => rfl
  | succ t => simp [fChain]

theorem fChain_tipSlot (t : Nat) : tipSlotD (fChain t) = t := by
  simp [tipSlotD, fChain_getLast, fBlk]

theorem fChain_mem_iff {t : Nat} {B : Block} : B ∈ fChain t ↔ ∃ j ≤ t, B = fBlk j := by
  induction t with
  | zero => simp [fChain]
  | succ t ih =>
    simp only [fChain, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨t + 1, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j ≤ t
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr (by rw [show j = t + 1 by omega])

theorem fChain_length (t : Nat) : (fChain t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [fChain, ih]

private theorem linksOk_snoc {c : Chain} {tip b : Block}
    (hl : linksOk c = true) (hlast : c.getLast? = some tip) (hch : childOk tip b = true) :
    linksOk (c ++ [b]) = true := by
  induction c with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [linksOk, hch]
    | cons d tl =>
      simp only [linksOk, Bool.and_eq_true] at hl
      simp only [List.getLast?_cons_cons] at hlast
      simp only [List.cons_append, linksOk, Bool.and_eq_true]
      exact ⟨hl.1, ih hl.2 hlast⟩

theorem fChain_linksOk (t : Nat) : linksOk (fChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine linksOk_snoc ih (fChain_getLast t) ?_
    simp [childOk, fBlk]

private theorem fChain_windowCount_eq (t u : Nat) :
    windowCount (fChain t) u 4 =
      ((Finset.range (t + 1)).filter (fun j => u ≤ j ∧ j < u + 4)).card := by
  induction t with
  | zero =>
    by_cases hu : u = 0
    · subst hu
      simp [windowCount, fChain, blockInWindow, fBlk, Finset.filter_singleton]
    · have h0 : ¬ u ≤ 0 := by omega
      simp [windowCount, fChain, blockInWindow, fBlk, Finset.filter_singleton, h0]
  | succ t ih =>
    have hnot : t + 1 ∉ (Finset.range (t + 1)).filter (fun j => u ≤ j ∧ j < u + 4) := by simp
    rw [Finset.range_add_one, Finset.filter_insert]
    unfold windowCount at ih ⊢
    rw [fChain, List.filter_append, List.length_append, ih]
    by_cases hw : u ≤ t + 1 ∧ t + 1 < u + 4
    · have hb : blockInWindow u 4 (fBlk (t + 1)) = true := by simp [blockInWindow, fBlk, hw]
      rw [if_pos hw, Finset.card_insert_of_notMem hnot]
      simp [hb]
    · have hb : blockInWindow u 4 (fBlk (t + 1)) = false := by
        simp only [blockInWindow, fBlk, decide_eq_false_iff_not]
        exact hw
      rw [if_neg hw]
      simp [hb]

theorem fChain_valid (t : Nat) : validChain 4 (fChain t) = true := by
  have hhead := fChain_head t
  cases hc : fChain t with
  | nil => simp [hc] at hhead
  | cons g rest =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlinks : linksOk (genesisBlock 0 :: rest) = true := by simpa [hc] using fChain_linksOk t
    have hlast : (genesisBlock 0 :: rest).getLast? = some (fBlk t) := by
      simpa [hc] using fChain_getLast t
    have hgen : genesisOk (genesisBlock 0) = true := rfl
    have hdense : maturedWindowsDense 4 (genesisBlock 0 :: rest) (fBlk t).slot = true := by
      unfold maturedWindowsDense
      rw [List.all_eq_true]
      intro u hu
      rw [List.mem_range] at hu
      unfold windowDense
      rw [decide_eq_true_eq]
      have hwc : 3 ≤ windowCount (fChain t) u 4 := by
        rw [fChain_windowCount_eq]
        have hsub : Finset.Ico u (u + 4) ⊆
            (Finset.range (t + 1)).filter (fun j => u ≤ j ∧ j < u + 4) := by
          intro j hj
          simp only [fBlk] at hu
          simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
        have := Finset.card_le_card hsub
        rw [Nat.card_Ico] at this
        omega
      simpa [hc, quorum] using hwc
    simp only [validChain, hgen, hlinks, hlast, hdense, Bool.and_self]

private theorem keyMonoOk_snoc {n : Nat} {c : Chain} {b : Block} (hm : keyMonoOk n c = true)
    (hstep : ∀ a ∈ c, producerForSlot n a.slot = producerForSlot n b.slot →
      a.keyIndex ≤ b.keyIndex) : keyMonoOk n (c ++ [b]) = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    simp only [keyMonoOk, Bool.and_eq_true] at hm
    simp only [List.cons_append, keyMonoOk, Bool.and_eq_true, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨hm.1, ?_⟩, ih hm.2 (fun x hx => hstep x (List.mem_cons_of_mem a hx))⟩
    rw [decide_eq_true_eq]
    exact hstep a List.mem_cons_self

theorem fChain_keyMonoOk (t : Nat) : keyMonoOk 4 (fChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine keyMonoOk_snoc ih ?_
    intro a ha _
    obtain ⟨j, hj, rfl⟩ := fChain_mem_iff.mp ha
    simp only [fBlk]
    omega

theorem fChain_schedPinned (t : Nat) : schedPinned (fun s => s / 4) (fChain t) = true := by
  unfold schedPinned
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨j, _, rfl⟩ := fChain_mem_iff.mp hb
  simp [fBlk]

private theorem lockstepOk_snoc {n : Nat} {c : Chain} {b : Block} (hl : lockstepOk n c = true)
    (hstep : ∀ a ∈ c, (a.slot / n = b.slot / n → a.keyIndex = b.keyIndex) ∧
      a.keyIndex ≤ b.keyIndex) : lockstepOk n (c ++ [b]) = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    simp only [lockstepOk, Bool.and_eq_true] at hl
    simp only [List.cons_append, lockstepOk, Bool.and_eq_true, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    refine ⟨⟨hl.1, ?_⟩, ih hl.2 (fun x hx => hstep x (List.mem_cons_of_mem a hx))⟩
    rw [decide_eq_true_eq]
    exact hstep a List.mem_cons_self

theorem fChain_lockstepOk (t : Nat) : lockstepOk 4 (fChain t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine lockstepOk_snoc ih ?_
    intro a ha
    obtain ⟨j, hj, rfl⟩ := fChain_mem_iff.mp ha
    simp only [fBlk]
    exact ⟨fun h => h, by omega⟩

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, x ≤ bound) : l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    exact ih _ (max_le hinit (hl a List.mem_cons_self))
      fun x hx => hl x (List.mem_cons_of_mem a hx)

theorem fChain_keyFloor_le (t s : Nat) (h : t < s) :
    keyFloor 4 (fChain t) (s % 4) ≤ s / 4 := by
  unfold keyFloor
  apply foldl_max_le _ 0 (s / 4) (Nat.zero_le _)
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨B, hB, rfl⟩ := hx
  rw [List.mem_filter] at hB
  obtain ⟨j, hj, rfl⟩ := fChain_mem_iff.mp hB.1
  simp only [fBlk]
  omega

theorem fChain_produce (t : Nat) :
    produceBlock? 4 ((t + 1) % 4) (t + 1) (2 * (t + 1)) 0 ((t + 1) / 4) (fChain t) =
      some (fBlk (t + 1)) := by
  unfold produceBlock?
  have hprod : producerForSlot 4 (t + 1) = (t + 1) % 4 := rfl
  rw [if_pos hprod, fChain_getLast t]
  dsimp only
  have hnext : nextBlock (t + 1) (2 * (t + 1)) 0 ((t + 1) / 4) (fBlk t) = fBlk (t + 1) := by
    simp [nextBlock, fBlk]
  rw [hnext, show fChain t ++ [fBlk (t + 1)] = fChain (t + 1) from rfl, fChain_valid (t + 1)]
  rfl

/-! ## The run -/

/-- At the first tick of slot `s ≥ 1` its producer signs `fBlk s`. One tick after the start of each
slot `s - 2` with `s % 4 = 3`, the renter signs `rBlk s`. -/
def ticks : TimedLog := fun τ =>
  if τ % 4 = 0 ∧ 4 ≤ τ then {fBlk (τ / 4)}
  else if τ % 4 = 1 ∧ τ / 4 % 4 = 1 then {rBlk (τ / 4 + 2)}
  else ∅

theorem mem_ticks {τ : Nat} {B : Block} :
    B ∈ ticks τ ↔ (τ % 4 = 0 ∧ 4 ≤ τ ∧ B = fBlk (τ / 4)) ∨
      (τ % 4 = 1 ∧ τ / 4 % 4 = 1 ∧ B = rBlk (τ / 4 + 2)) := by
  unfold ticks
  split_ifs with h1 h2
  · simp only [Finset.mem_singleton]
    constructor
    · exact fun h => Or.inl ⟨h1.1, h1.2, h⟩
    · rintro (h | h)
      · exact h.2.2
      · omega
  · simp only [Finset.mem_singleton]
    constructor
    · exact fun h => Or.inr ⟨h2.1, h2.2, h⟩
    · rintro (h | h)
      · omega
      · exact h.2.2
  · simp only [Finset.notMem_empty, false_iff]
    rintro (h | h)
    · exact h1 ⟨h.1, h.2.1⟩
    · exact h2 ⟨h.1, h.2.1⟩

theorem fBlk_avail {k T : Nat} (h : 4 * k ≤ T) :
    AvailableAt ticks (genesisBlock 0) (fBlk k) T := by
  by_cases hk : k = 0
  · subst hk
    exact Or.inl fBlk_zero
  · refine Or.inr ⟨4 * k, h, mem_ticks.mpr (Or.inl ⟨by omega, by omega, ?_⟩)⟩
    rw [show 4 * k / 4 = k by omega]

theorem signed_cases {B : Block} (h : SignedEver ticks (genesisBlock 0) B) :
    (∃ k, B = fBlk k) ∨ ∃ s, B = rBlk s := by
  rcases h with rfl | ⟨τ, h⟩
  · exact Or.inl ⟨0, fBlk_zero.symm⟩
  · rcases mem_ticks.mp h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- Four honest validators, all online and on time. The key of validator 3 is rented out during the
whole real slot two slots before each of its own slots. -/
def core (spec : ModeSpec 4) (Adm : Block → Prop) : RentRunCore 4 spec 2 where
  Owner := Fin 4
  ownerOf := fun i => if h : i < 4 then some ⟨i, h⟩ else none
  inNet := fun _ _ => True
  gid := 0
  Adm := Adm
  tickLog := ticks
  canSign := fun s τ => s % 4 = 3 ∧ τ / 4 + 2 = s
  notHonest := fun _ => False
  offline := fun _ => False
  outOfT := fun _ => False
  K := 4
  σ_t := 1
  δ_t := 1
  d_net := 1
  pre := fun _ s => 4 * s
  post := fun _ s => 4 * s + 3
  newId := fun _ s => 2 * s
  ch := fun _ _ => 0
  kiOwn := fun _ s => s / 4
  recvPre := fun _ _ => []
  recvPost := fun _ s => (List.range (s + 1)).map fChain

/-- The bad slots are exactly those whose key was rented out. -/
theorem core_bad (spec : ModeSpec 4) (Adm : Block → Prop) (s : Nat) :
    (core spec Adm).bad s ↔ s % 4 = 3 := by
  simp only [RentRunCore.bad, RentRunCore.signableByOthers, core, false_or]
  constructor
  · rintro ⟨_, h, _⟩
    exact h.1
  · intro h
    exact ⟨4 * (s - 2), ⟨h, by omega⟩, by omega, by omega⟩

/-- What a mode must accept for the honest chain to be the chain of the run. -/
structure Fits (spec : ModeSpec 4) (Adm : Block → Prop) : Prop where
  mode : ModeSpecOk spec
  chain : ∀ t, spec.chainCheck (fChain t) = true
  filter : ∀ t, ∀ B ∈ fChain t, spec.blockFilter B
  adm : ∀ s, 1 ≤ s → Adm (fBlk s)
  key : ∀ t, spec.chooseKi (fun s => s / 4) (t + 1) (fChain t) = (t + 1) / 4

variable {spec : ModeSpec 4} {Adm : Block → Prop}

private theorem foldl_keep {t now : Nat} (ks : List Nat) (hLe : ∀ k ∈ ks, k ≤ t) :
    (ks.map fChain).foldl (sel 4 2 now spec (genesisBlock 0) Adm) (fChain t) = fChain t := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    have hk : k ≤ t := hLe k (by simp)
    have hStep : sel 4 2 now spec (genesisBlock 0) Adm (fChain t) (fChain k) = fChain t := by
      unfold sel selCond
      split_ifs with hC
      · exfalso
        have h := hC.2.2.2.2.2.2.2
        simp only [fChain_length, fChain_tipSlot] at h
        omega
      · rfl
    simp only [List.map_cons, List.foldl_cons]
    rw [hStep]
    exact ih fun x hx => hLe x (by simp [hx])

theorem core_postChain (h : Fits spec Adm) (p : Fin 4) :
    ∀ t : Nat, (core spec Adm).postChain p t = fChain t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [RentRunCore.postChain, core, List.foldl_nil] at ih ⊢
    rw [ih, List.range_succ, List.map_append, List.foldl_append,
      foldl_keep (List.range (t + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold sel selCond
    rw [if_pos]
    refine ⟨fChain_valid _, h.chain _, fChain_head _, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · intro B hB
      obtain ⟨j, _, rfl⟩ := fChain_mem_iff.mp hB
      by_cases hj : j = 0
      · subst hj
        exact Or.inl fBlk_zero
      · exact Or.inr ⟨h.adm j (by omega), h.filter _ _ hB⟩
    · rw [fChain_tipSlot]
    · rw [fChain_tipSlot]; omega
    · intro _ _
      rw [fChain_tipSlot]; omega
    · simp only [fChain_length]; omega

theorem core_preChain (h : Fits spec Adm) (p : Fin 4) (t : Nat) :
    (core spec Adm).preChain p (t + 1) = fChain t :=
  core_postChain h p t

theorem core_produced (h : Fits spec Adm) (p : Fin 4) (s : Nat) (b : Block) :
    (core spec Adm).produced p s = some b ↔ 1 ≤ s ∧ p.val = s % 4 ∧ b = fBlk s := by
  cases s with
  | zero => simp [RentRunCore.produced, safetyProduced]
  | succ t =>
    have hLt : (t + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
    have hPre : safetyPreChain 4 2 spec (genesisBlock 0) Adm (core spec Adm).recvPre
        (core spec Adm).postChain p (t + 1) = fChain t := core_preChain h p t
    have hOwn : (core spec Adm).ownerOf (producerForSlot 4 (t + 1)) = some p ↔
        p.val = (t + 1) % 4 := by
      simp only [core, producerForSlot, hLt, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun e => by rw [← e], fun e => Fin.ext e.symm⟩
    unfold RentRunCore.produced safetyProduced
    by_cases hp : p.val = (t + 1) % 4
    · rw [if_pos ⟨by omega, fun hf => hf, hOwn.mpr hp⟩]
      change produceBlock? 4 ((t + 1) % 4) (t + 1) (2 * (t + 1)) 0
        (spec.chooseKi (fun s => s / 4) (t + 1) (safetyPreChain 4 2 spec (genesisBlock 0) Adm
          (core spec Adm).recvPre (core spec Adm).postChain p (t + 1)))
        (safetyPreChain 4 2 spec (genesisBlock 0) Adm (core spec Adm).recvPre
          (core spec Adm).postChain p (t + 1)) = some b ↔ _
      rw [hPre, h.key t, fChain_produce t, Option.some.injEq]
      exact ⟨fun e => ⟨by omega, hp, e.symm⟩, fun e => e.2.2.symm⟩
    · rw [if_neg fun hc => hp (hOwn.mp hc.2.2)]
      simp [hp]

/-- The run with rentals, for any mode that accepts the honest chain. -/
def run (h : Fits spec Adm) : RentRun 4 spec 2 where
  toRentRunCore := core spec Adm
  hMode := h.mode
  hIdInj := by
    intro B B' hB hB' _ _ hid
    rcases signed_cases hB with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases signed_cases hB' with ⟨k', rfl⟩ | ⟨k', rfl⟩ <;>
      simp only [fBlk, rBlk] at hid
    · rw [show k = k' by omega]
    · omega
    · omega
    · rw [show k = k' by omega]
  hChainOrder := by
    intro τ B C hB _ hC _ hprev
    rcases signed_cases hC with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine fBlk_avail ?_
      rcases mem_ticks.mp hB with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · simp only [fBlk, show τ / 4 ≠ 0 by omega, ↓reduceIte, Option.some.injEq] at hprev
        omega
      · simp only [fBlk, rBlk, Option.some.injEq] at hprev
        omega
    · exfalso
      rcases mem_ticks.mp hB with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · simp only [fBlk, rBlk, show τ / 4 ≠ 0 by omega, ↓reduceIte, Option.some.injEq] at hprev
        omega
      · simp only [rBlk, Option.some.injEq] at hprev
        omega
  hT := by simp [core]
  hPreLo := fun _ s _ => by simp only [core]; omega
  hPreHi := fun _ s _ => by simp only [core]; omega
  hPostLo := fun _ s _ => by simp only [core]; omega
  hPostHi := fun _ s _ => by simp only [core]; omega
  hRecvPreAvail := fun _ _ _ _ hc => by simp [core] at hc
  hRecvPostAvail := by
    intro p s c _ hc B hB
    simp only [core, List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    obtain ⟨j, hj, rfl⟩ := fChain_mem_iff.mp hB
    exact fBlk_avail (by simp only [core]; omega)
  hHonAdm := by
    intro p s b hb
    obtain ⟨hs, _, rfl⟩ := (core_produced h p s b).mp hb
    exact h.adm s hs
  hUnforge := by
    intro τ B hB _ _ _ _ hSign
    rcases mem_ticks.mp hB with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · refine ⟨(⟨τ / 4 % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4), τ / 4,
        (core_produced h _ _ _).mpr ⟨by omega, rfl, rfl⟩, ?_, ?_⟩ <;>
        simp only [core] <;> omega
    · exact absurd ⟨by simp only [rBlk]; omega, rfl⟩ hSign
  hNet := by
    intro p s b hs _ hb v s' _ hTime
    obtain ⟨_, _, rfl⟩ := (core_produced h p s b).mp hb
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [core_preChain h p t]
    simp only [core] at hTime ⊢
    exact List.mem_map.mpr ⟨t + 1, List.mem_range.mpr (by omega), rfl⟩
  honest_mapped := by
    intro s _ _
    exact ⟨(⟨s % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4),
      by simp [core, producerForSlot, Nat.mod_lt], trivial, fun _ _ _ _ _ => trivial⟩

private theorem card_window {P : Nat → Prop} [DecidablePred P] (hP : ∀ s, P s → s % 4 = 3)
    (u : Nat) : ((Finset.Ico u (u + 4)).filter P).card ≤ 1 := by
  have hsub : (Finset.Ico u (u + 4)).filter P ⊆ {u + (3 - u % 4)} := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    have := hP s hs.2
    rw [Finset.mem_singleton]
    omega
  simpa using Finset.card_le_card hsub

theorem run_budget (h : Fits spec Adm) : ByzantineBoundedG (livenessBudget 4) 4 (run h).bad := by
  classical
  intro u
  have := card_window (P := (run h).bad) (fun s hs => (core_bad spec Adm s).mp hs) u
  unfold badSlotsIn
  convert this

theorem run_exposure (h : Fits spec Adm) : ExposureBounded 4 4 3 (run h).exposed := by
  classical
  intro v
  have := card_window (P := fun s => ∃ ρ, v ≤ ρ + 4 ∧ ρ < v + 4 + 3 ∧ (run h).exposed s ρ)
    (fun s hs => by
      obtain ⟨ρ, _, _, hf | ⟨τ, _, hτ⟩⟩ := hs
      · exact hf.elim
      · exact hτ.1) v
  change _ ≤ 1
  convert this

/-- What the example shows: the rented slots are the bad ones, the renter signs a rival block before
the rented slot starts, and `rent_liveness` applies: every other slot gets a block. -/
theorem run_live (h : Fits spec Adm) :
    (∀ s, (run h).bad s ↔ s % 4 = 3) ∧
    (∀ s, s % 4 = 3 → (run h).canSign s (4 * (s - 2) + 1) ∧
      rBlk s ∈ (run h).tickLog (4 * (s - 2) + 1) ∧ 4 * (s - 2) + 1 < 4 * s) ∧
    ∀ t, 1 ≤ t → t % 4 ≠ 3 → ∃ (p : (run h).Owner) (b : Block),
      (run h).ownerOf (producerForSlot 4 t) = some p ∧ (run h).produced p t = some b := by
  refine ⟨core_bad spec Adm, ?_, ?_⟩
  · intro s hs
    refine ⟨⟨hs, by omega⟩, mem_ticks.mpr (Or.inr ⟨by omega, by omega, ?_⟩), by omega⟩
    rw [show (4 * (s - 2) + 1) / 4 + 2 = s by omega]
  · intro t ht hGood
    obtain ⟨p, b, h1, _, h3, _⟩ := ((run h).rent_liveness le_rfl (ℓ := 4) (φ := 3) (by omega)
      (run_exposure h) (by simp [run, core, quorum, maxByzantine])
      (run_budget h) t).1 ht (fun hb => hGood ((core_bad spec Adm t).mp hb))
    exact ⟨p, b, h1, h3⟩

/-! ## All four modes accept this run -/

open RunWitness in
theorem fits_plain : Fits (ModeSpec.plain 4) (fun _ => True) where
  mode := ModeSpec.plain_ok 4
  chain := fun _ => rfl
  filter := fun _ _ _ => trivial
  adm := fun _ _ => trivial
  key := fun _ => rfl

open RunWitness in
theorem fits_mode1 : Fits (ModeSpec.mode1 4)
    (SignedFormed 4 unitSigOps unitRegistry (fun _ => True)) where
  mode := ModeSpec.mode1_ok 4
  chain := fChain_keyMonoOk
  filter := fun _ _ _ => trivial
  adm := fun s _ => ⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf)
    (i := producerForSlot 4 (fBlk s).slot) (j := (fBlk s).keyIndex) (fun _ _ => rfl) rfl rfl,
    trivial⟩
  key := fun t => by
    simp only [ModeSpec.mode1, producerForSlot]
    exact Nat.max_eq_left (fChain_keyFloor_le t (t + 1) (by omega))

open RunWitness in
theorem fits_mode2 : Fits (ModeSpec.mode2 4 (fun s => s / 4))
    (fun B => SchedAdmissible 4 (fun s => s / 4) unitSigOps unitRegistry B ∧ True) where
  mode := ModeSpec.mode2_ok 4 (fun s => s / 4) (by decide)
  chain := fChain_schedPinned
  filter := fun _ _ _ => trivial
  adm := fun s _ => ⟨⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf)
    (i := producerForSlot 4 (fBlk s).slot) (j := (fBlk s).keyIndex) (fun _ _ => rfl) rfl rfl,
    by simp [fBlk]⟩, trivial⟩
  key := fun _ => rfl

open RunWitness in
theorem fits_mode3 : Fits (ModeSpec.mode3 4 id)
    (SignedFormed 4 unitSigOps unitRegistry (fun _ => True)) where
  mode := ModeSpec.mode3_ok 4 id monotone_id rfl
  chain := fun t => by simp [ModeSpec.mode3, fChain_keyMonoOk t, fChain_lockstepOk t]
  filter := fun t B hB => by
    obtain ⟨j, _, rfl⟩ := fChain_mem_iff.mp hB
    rfl
  adm := fun s _ => ⟨signedDeclared_of_sigCorrectOn (skOf := unitSkOf)
    (i := producerForSlot 4 (fBlk s).slot) (j := (fBlk s).keyIndex) (fun _ _ => rfl) rfl rfl,
    trivial⟩
  key := fun _ => rfl

end MoltPetit.Model.RentExample

#print axioms MoltPetit.Model.RentExample.run_live
#print axioms MoltPetit.Model.RentExample.fits_plain
#print axioms MoltPetit.Model.RentExample.fits_mode1
#print axioms MoltPetit.Model.RentExample.fits_mode2
#print axioms MoltPetit.Model.RentExample.fits_mode3
