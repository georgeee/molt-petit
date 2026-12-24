import MoltPetit.Model.Model

/-!
# Light-client safety under arbitrary-time key exposure

The core of the timed model. Keys are exposed (Byzantine seats, stolen keys)
at arbitrary real times and sign whatever stamps they verify.

* `exposure_agreement` (`thm:lc` via `exposure_agreement_on`): if, of any `n` consecutive stamps, at
  most `maxByzantine n` have a key exposed from `ℓ` slots before the window
  to `φ` slots after it, honest clocks run at most `σ` ahead, and the
  lookback `ℓ` is long enough, then two quorum-dense chains that are fresh
  (their tips within `φ` slots of the real time `R` at which every one of
  their blocks exists) agree at every height at least `n` below both tips.
* `exposure_no_early_signing`: under the same hypotheses, no block of a
  valid chain is signed more than `ℓ` slots before its stamp.
* `exposure_agreement_ever` / `exposure_no_early_signing_ever`: the same
  under the cumulative budget `ExposureBoundedEver` (every exposure before
  the window's freshness deadline counts); agreement then needs no clock.

The statements of these four theorems are pinned in `Molt/AxiomsExposureSafety.lean`.
-/

namespace MoltPetit.Model

theorem signedEver_of_availableAt {log : TimedLog} {G B : Block} {R : Nat}
    (h : AvailableAt log G B R) : SignedEver log G B := by
  rcases h with rfl | ⟨r, _, hr⟩
  · left; rfl
  · right; exact ⟨r, hr⟩

theorem availableAt_mono {log : TimedLog} {G B : Block} {r r' : Nat}
    (hr : r ≤ r') (h : AvailableAt log G B r) : AvailableAt log G B r' := by
  rcases h with rfl | ⟨r0, hr0, hr0log⟩
  · left; rfl
  · right; exact ⟨r0, le_trans hr0 hr, hr0log⟩

theorem mem_of_blockAt {c : Chain} {k : Nat} {B : Block}
    (h : blockAt? c k = some B) : B ∈ c := by
  unfold blockAt? at h
  exact List.mem_of_getElem? h

theorem index_zero_of_eq_head {c : Chain} (hS : StrictSlots c)
    {G : Block} (hHead : blockAt? c 0 = some G)
    {m : Nat} (hm : blockAt? c m = some G) : m = 0 := by
  by_contra hne
  have hlt : 0 < m := Nat.pos_of_ne_zero hne
  have hslot := strictSlots_lt hS hHead hm hlt
  exact (lt_irrefl _) hslot

def SigningExecution.toOn {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G) (Adm : Block → Prop := fun _ => True) :
    SigningExecutionOn Adm exposed log G where
  honest_once := fun _ _ _ _ hr hr' _ _ hslot hexp hexp' =>
    hexec.honest_once hr hr' hslot hexp hexp'
  chain_order := fun r B C hr _hB hCsigned _hC hprev => by
    obtain ⟨P, hPid, hPavail⟩ := hexec.chain_order hr hprev
    have hPsigned : SignedEver log G P := signedEver_of_availableAt hPavail
    have hPeqC : P = C := hexec.id_inj hPsigned hCsigned hPid
    exact hPeqC ▸ hPavail
  id_inj := fun B B' hB hB' _ _ hid => hexec.id_inj hB hB' hid

def HonestClock.toOn {σ : Nat} {exposed : Exposure} {log : TimedLog}
    (hClock : HonestClock σ exposed log) (Adm : Block → Prop := fun _ => True) :
    HonestClockOn Adm σ exposed log :=
  fun _r _B hr _hAdm hexp => hClock hr hexp

theorem availableAt_parent_of_signed {n : Nat} {Adm : Block → Prop}
    {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {k : Nat} {P B : Block}
    (hP : blockAt? c k = some P) (hB : blockAt? c (k + 1) = some B)
    {r : Nat} (hr : B ∈ log r) :
    AvailableAt log G P r := by
  have hPL : ParentLinked c := hc.2.2.1
  have hsucc : ∃ P0 : Block, blockAt? c k = some P0 ∧ B.prev = some P0.id := by
    have hmatch := hPL hB
    exact hmatch
  obtain ⟨P0, hP0at, hprev⟩ := hsucc
  have hP0eq : P0 = P := Option.some.inj (hP0at.symm.trans hP)
  have hprevP : B.prev = some P.id := hP0eq ▸ hprev
  have hBmem : B ∈ c := mem_of_blockAt hB
  have hBneG : B ≠ G := by
    intro hBG
    have hm0 : k + 1 = 0 := index_zero_of_eq_head hc.2.1 hHead (by rw [← hBG]; exact hB)
    omega
  have hAdmB : Adm B := hAdm B hBmem hBneG
  have hPmem : P ∈ c := mem_of_blockAt hP
  have hPsigned : SignedEver log G P := signedEver_of_availableAt (hAvail P hPmem)
  have hAdmP : P = G ∨ Adm P := if h : P = G then Or.inl h else Or.inr (hAdm P hPmem h)
  exact hOrd hr hAdmB hPsigned hAdmP hprevP

theorem step_A_ancestor_available {n : Nat} {Adm : Block → Prop}
    {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    {c : Chain} (hc : ValidChain n c)
    (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R) :
    ∀ (d : Nat) {j k : Nat} (hdiff : j - k = d) (hk : k ≤ j)
      {B A : Block} {r : Nat} (hB : blockAt? c j = some B) (hr : B ∈ log r)
      (hA : blockAt? c k = some A),
      AvailableAt log G A r := by
  intro d
  induction d with
  | zero =>
    intro j k hdiff hk B A r hB hr hA
    have hjk : j = k := by omega
    subst hjk
    have heq : A = B := Option.some.inj (hA.symm.trans hB)
    subst heq
    exact Or.inr ⟨r, le_rfl, hr⟩
  | succ d ih =>
    intro j k hdiff hk B A r hB hr hA
    have hjpos : 0 < j := by omega
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hclen : m < c.length := by
      unfold blockAt? at hB
      have ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hB
      omega
    obtain ⟨P, hmAt⟩ : ∃ P, blockAt? c m = some P := by
      unfold blockAt?
      exact ⟨getElem c m hclen, List.getElem?_eq_getElem hclen⟩
    have hPavail := availableAt_parent_of_signed hOrd hc hHead hAdm hAvail hmAt hB hr
    rcases hPavail with hPG | ⟨rP, hrPle, hrPlog⟩
    · have hm0 : m = 0 := index_zero_of_eq_head hc.2.1 hHead (hPG ▸ hmAt)
      have hk0 : k = 0 := by omega
      subst hk0
      have hAG : A = G := Option.some.inj (hA.symm.trans hHead)
      subst hAG
      exact Or.inl rfl
    · have hkm : k ≤ m := by omega
      have hdiff' : m - k = d := by omega
      have hAavailP := ih hdiff' hkm hmAt hrPlog hA
      exact availableAt_mono hrPle hAavailP

/-- Step A: every ancestor of an available signed block is available at the signing time. -/
theorem ancestor_availableAt {n : Nat} {Adm : Block → Prop}
    {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    {c : Chain} (hc : ValidChain n c)
    (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {j k : Nat} (hk : k ≤ j)
    {B A : Block} {r : Nat} (hB : blockAt? c j = some B) (hr : B ∈ log r)
    (hA : blockAt? c k = some A) :
    AvailableAt log G A r :=
  step_A_ancestor_available hOrd hc hHead hAdm hAvail (j - k) rfl hk hB hr hA

theorem two_quorum_sub_n_ge (n : Nat) (hn : 1 ≤ n) :
    maxByzantine n + 1 ≤ 2 * quorum n - n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold maxByzantine quorum
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk; omega

theorem quorum_ge_maxByzantine_add_two (n : Nat) (hn : 2 ≤ n) :
    maxByzantine n + 2 ≤ quorum n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold maxByzantine quorum
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk; omega

theorem quorum_ge_maxByzantine_add_three (n : Nat) (hn : 5 ≤ n) :
    maxByzantine n + 3 ≤ quorum n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold maxByzantine quorum
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk; omega

theorem quorum_ge_maxByzantine_add_one (n : Nat) (hn : 1 ≤ n) :
    maxByzantine n + 1 ≤ quorum n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold maxByzantine quorum
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk; omega

theorem blockAt_index_le_of_slot_le {c : Chain} (hS : StrictSlots c)
    {k m : Nat} {A B : Block}
    (hA : blockAt? c k = some A) (hB : blockAt? c m = some B)
    (hslot : A.slot ≤ B.slot) : k ≤ m := by
  by_contra hlt
  have hlt' : m < k := Nat.lt_of_not_ge hlt
  have := strictSlots_lt hS hB hA hlt'
  omega

theorem availableAt_of_slot_le {n : Nat} {Adm : Block → Prop}
    {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {m : Nat} {B : Block} (hB : blockAt? c m = some B) {r : Nat} (hr : B ∈ log r)
    {A : Block} (hA : A ∈ c) (hslot : A.slot ≤ B.slot) :
    AvailableAt log G A r := by
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hA
  have hkm := blockAt_index_le_of_slot_le hc.2.1 hk hB hslot
  exact ancestor_availableAt hOrd hc hHead hAdm hAvail hkm hB hr hk

open Classical in
theorem chainSlotsIn_subset_classification_on {n σ φ : Nat}
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {m : Nat} {B : Block} (hB : blockAt? c m = some B)
    {r : Nat} (hr : B ∈ log r) (v : Nat) (hv : v + n ≤ B.slot + 1)
    (hr_lt : r < v + n + φ) :
    chainSlotsIn c v n ⊆
      insert G.slot
        (((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')) ∪
         ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ))) := by
  intro s hs
  obtain ⟨A, hA_in_c, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs
  by_cases hAG : A = G
  · subst hAG
    exact Finset.mem_insert_self _ _
  · have hslotle : A.slot ≤ B.slot := by omega
    have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hB hr hA_in_c hslotle
    rcases hAvailA with rfl | ⟨rA, hrA, hrAlog⟩
    · contradiction
    · apply Finset.mem_insert_of_mem
      have hIco : A.slot ∈ Finset.Ico v (v + n) := Finset.mem_Ico.mpr ⟨hwin_lo, hwin_hi⟩
      by_cases hexp : exposed A.slot rA
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨hIco, ⟨rA, by omega, hexp⟩⟩
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        have hA_le := hClock hrAlog (hAdm A hA_in_c hAG) hexp
        refine ⟨hIco, by omega⟩

open Classical in
theorem chainSlotsIn_subset_classification {n σ φ : Nat}
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hClock : HonestClock σ exposed log)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {m : Nat} {B : Block} (hB : blockAt? c m = some B)
    {r : Nat} (hr : B ∈ log r) (v : Nat) (hv : v + n ≤ B.slot + 1)
    (hr_lt : r < v + n + φ) :
    chainSlotsIn c v n ⊆
      insert G.slot
        (((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')) ∪
         ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ))) :=
  chainSlotsIn_subset_classification_on hexec.toOn.toChainOrder hClock.toOn hc hHead (fun _ _ _ => trivial)
    hAvail hB hr v hv hr_lt

theorem genesis_slot_not_mem_chainSlotsIn_of_ne {c : Chain} (hS : StrictSlots c)
    {G : Block} (hHead : blockAt? c 0 = some G)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G) :
    G.slot ∉ chainSlotsIn c B.slot 1 := by
  intro hmem
  obtain ⟨A, _, ⟨hlo, hhi⟩, hslot⟩ := mem_chainSlotsIn.mp hmem
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : B = G := Option.some.inj (hm.symm.trans hHead)
    exact hBG this
  have hpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hGltB := strictSlots_lt hS hHead hm hpos
  omega

theorem honest_filter_card_le (v n r σ : Nat) :
    (((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ)).card) ≤ r + σ + 1 - v := by
  have hsub : ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ)) ⊆ Finset.Ico v (r + σ + 1) := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hIco := Finset.mem_Ico.mp hs'.1
    exact Finset.mem_Ico.mpr ⟨hIco.1, by omega⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hle
  exact hle

open Classical in
theorem exposure_no_early_signing_ever_on {n σ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G) (hSlot : n - 1 ≤ B.slot)
    {r : Nat} (hr : B ∈ log r) :
    B.slot ≤ r + (n + maxByzantine n + σ + 1 - quorum n) := by
  by_contra hgt
  have hgt' : r + (n + maxByzantine n + σ + 1 - quorum n) < B.slot := Nat.lt_of_not_ge hgt
  let v := B.slot + 1 - n
  have hv : v + n ≤ B.slot + 1 := by omega
  have hr_lt : r < v + n + φ := by omega
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hDense := hc.2.2.2 hm v hv
  have hcard_eq := chainSlotsIn_card hc.2.1 v n
  have hq_le : quorum n ≤ (chainSlotsIn c v n).card := by omega
  have hE_card :
      ((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')).card ≤
        maxByzantine n :=
    hBudget v
  have hH_card : ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ)).card ≤ r + σ + 1 - v :=
    honest_filter_card_le v n r σ
  have hsub := chainSlotsIn_subset_classification_on hOrd hClock hc hHead hAdm hAvail hm hr v hv hr_lt
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hnotmem := genesis_slot_not_mem_chainSlotsIn_of_ne hc.2.1 hHead hB hBG
    have hsub' : chainSlotsIn c v 1 ⊆
        ((Finset.Ico v (v + 1)).filter (fun s => ∃ r', r' < v + 1 + φ ∧ exposed s r')) ∪
        ((Finset.Ico v (v + 1)).filter (fun s => s ≤ r + σ)) := by
      intro s hs
      have hmem := hsub hs
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · subst heq; contradiction
      · exact hmem'
    have hcard_le := calc
      (chainSlotsIn c v 1).card ≤
          (((Finset.Ico v (v + 1)).filter (fun s => ∃ r', r' < v + 1 + φ ∧ exposed s r')) ∪
            ((Finset.Ico v (v + 1)).filter (fun s => s ≤ r + σ))).card :=
        Finset.card_le_card hsub'
      _ ≤ ((Finset.Ico v (v + 1)).filter (fun s => ∃ r', r' < v + 1 + φ ∧ exposed s r')).card +
          ((Finset.Ico v (v + 1)).filter (fun s => s ≤ r + σ)).card := Finset.card_union_le _ _
    unfold maxByzantine quorum at *
    omega
  · have hcard_le := calc
      (chainSlotsIn c v n).card ≤
          (insert G.slot (((Finset.Ico v (v + n)).filter
            (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')) ∪
            ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ)))).card :=
        Finset.card_le_card hsub
      _ ≤ (((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')) ∪
            ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ))).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')).card +
          ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ)).card + 1 := by
        have := Finset.card_union_le
          ((Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r'))
          ((Finset.Ico v (v + n)).filter (fun s => s ≤ r + σ))
        omega
    have hq_add2 := quorum_ge_maxByzantine_add_two n hn2
    omega

open Classical in
theorem exposure_no_early_signing_ever {n σ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hClock : HonestClock σ exposed log)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G) (hSlot : n - 1 ≤ B.slot)
    {r : Nat} (hr : B ∈ log r) :
    B.slot ≤ r + (n + maxByzantine n + σ + 1 - quorum n) :=
  exposure_no_early_signing_ever_on hn hexec.toOn.toChainOrder hClock.toOn hBudget hc hHead (fun _ _ _ => trivial)
    hAvail hB hBG hSlot hr

theorem common_prefix_step {n : Nat} {Adm : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {k : Nat} {B : Block}
    (hB : blockAt? c (k + 1) = some B) (hB' : blockAt? c' (k + 1) = some B) :
    blockAt? c k = blockAt? c' k := by
  have hPL : ParentLinked c := hc.2.2.1
  have hPL' : ParentLinked c' := hc'.2.2.1
  obtain ⟨P, hP, hprev⟩ := hPL hB
  obtain ⟨P', hP', hprev'⟩ := hPL' hB'
  have hid : P.id = P'.id := by
    have : some P.id = some P'.id := hprev.symm.trans hprev'
    exact Option.some.inj this
  have hPmem : P ∈ c := mem_of_blockAt hP
  have hP'mem : P' ∈ c' := mem_of_blockAt hP'
  have hPsigned : SignedEver log G P := signedEver_of_availableAt (hAvail P hPmem)
  have hP'signed : SignedEver log G P' := signedEver_of_availableAt (hAvail' P' hP'mem)
  have hPAdm : P = G ∨ Adm P := if h : P = G then Or.inl h else Or.inr (hAdm P hPmem h)
  have hP'Adm : P' = G ∨ Adm P' := if h : P' = G then Or.inl h else Or.inr (hAdm' P' hP'mem h)
  have hEq : P = P' := hexec.id_inj hPsigned hP'signed hPAdm hP'Adm hid
  rw [hP, hP', hEq]

theorem common_prefix_of_common_block {n : Nat} {Adm : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {j : Nat} {X : Block}
    (hX : blockAt? c j = some X) (hX' : blockAt? c' j = some X) :
    ∀ k ≤ j, blockAt? c k = blockAt? c' k := by
  intro k hk
  have hdiff : ∃ d, k + d = j := ⟨j - k, by omega⟩
  obtain ⟨d, hd⟩ := hdiff
  clear hk
  induction d generalizing k with
  | zero =>
    have : k = j := by omega
    subst this
    rw [hX, hX']
  | succ d ih =>
    have hsucc_le : k + 1 ≤ j := by omega
    have hsucc_eq : (k + 1) + d = j := by omega
    have ih_applied := ih (k + 1) hsucc_eq
    obtain ⟨B, hB⟩ := exists_blockAt_of_le hsucc_le hX
    have hB' : blockAt? c' (k + 1) = some B := ih_applied ▸ hB
    exact common_prefix_step hexec hc hc' hAdm hAdm' hAvail hAvail' hB hB'

theorem common_prefix_of_mem_both {n : Nat} {Adm : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {j j' : Nat} {X : Block}
    (hX : blockAt? c j = some X) (hX' : blockAt? c' j' = some X) :
    j = j' ∧ ∀ k ≤ j, blockAt? c k = blockAt? c' k := by
  have hj : X.height = j := hc.1 hX
  have hj' : X.height = j' := hc'.1 hX'
  have heq : j = j' := hj.symm.trans hj'
  subst heq
  exact ⟨rfl, common_prefix_of_common_block hexec hc hc' hAdm hAdm' hAvail hAvail' hX hX'⟩

theorem blockAt_getLast {ch : Chain} {tip : Block}
    (hTip : ch.getLast? = some tip) :
    blockAt? ch (ch.length - 1) = some tip := by
  unfold blockAt?
  rw [← List.getLast?_eq_getElem?]
  exact hTip

theorem slot_ge_of_height_gap {c : Chain} (hS : StrictSlots c)
    {i : Nat} {Bi : Block} (hi : blockAt? c i = some Bi) :
    ∀ {j : Nat} {Bj : Block}, blockAt? c j = some Bj → i ≤ j →
      Bi.slot + (j - i) ≤ Bj.slot := by
  intro j
  induction j with
  | zero =>
    intro Bj hj hij
    have hiz : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hiz; rw [hi] at hj; simp [Option.some.inj hj]
  | succ j' ih =>
    intro Bj hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [hi] at hj; simp [Option.some.inj hj]
    · have hij' : i ≤ j' := Nat.lt_succ_iff.mp hlt
      obtain ⟨Bj', hBj'⟩ := exists_blockAt_of_le (Nat.le_succ j') hj
      have hIH := ih hBj' hij'
      have hStep : Bj'.slot < Bj.slot := strictSlots_lt hS hBj' hj (Nat.lt_succ_self j')
      omega

open Classical in
theorem exposure_agreement_of_filter {n : Nat} {Adm : Block → Prop} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length)
    {F : Finset Nat} (hF_card : F.card ≤ maxByzantine n)
    (hConflict : ∀ s ∈ chainSlotsIn c (min tip.slot tip'.slot + 1 - n) n ∩
                          chainSlotsIn c' (min tip.slot tip'.slot + 1 - n) n,
      (∀ X ∈ c, ∀ X' ∈ c', X.slot = s → X'.slot = s → X = X') ∨ s ∈ F) :
    blockAt? c h = blockAt? c' h := by
  let m := min tip.slot tip'.slot
  let v := m + 1 - n
  have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hTip
  have hTipAt' : blockAt? c' (c'.length - 1) = some tip' := blockAt_getLast hTip'
  have hclen : n ≤ c.length - 1 := by omega
  have hclen' : n ≤ c'.length - 1 := by omega
  have htip_ge : n ≤ tip.slot := by
    have hgap := slot_ge_of_height_gap hc.2.1 hHead hTipAt (by omega)
    omega
  have htip'_ge : n ≤ tip'.slot := by
    have hgap := slot_ge_of_height_gap hc'.2.1 hHead' hTipAt' (by omega)
    omega
  have hm_ge : n ≤ m := by omega
  have hvn : v + n = m + 1 := by omega
  have hv_le : v + n ≤ tip.slot + 1 := by omega
  have hv_le' : v + n ≤ tip'.slot + 1 := by omega
  have hDense := hc.2.2.2 hTipAt v hv_le
  have hDense' := hc'.2.2.2 hTipAt' v hv_le'
  have hcard_eq := chainSlotsIn_card hc.2.1 v n
  have hcard_eq' := chainSlotsIn_card hc'.2.1 v n
  have hS_card : quorum n ≤ (chainSlotsIn c v n).card := by omega
  have hS'_card : quorum n ≤ (chainSlotsIn c' v n).card := by omega
  set S := chainSlotsIn c v n
  set S' := chainSlotsIn c' v n
  have hUnionSub : S ∪ S' ⊆ Finset.Ico v (v + n) :=
    Finset.union_subset chainSlotsIn_subset_Ico chainSlotsIn_subset_Ico
  have hUnionCard : (S ∪ S').card ≤ n := by
    have := Finset.card_le_card hUnionSub
    rw [Nat.card_Ico] at this
    omega
  have hInterCard : maxByzantine n + 1 ≤ (S ∩ S').card := by
    have := Finset.card_inter_add_card_union S S'
    have h2q := two_quorum_sub_n_ge n hn
    omega
  have hCommon : ∃ s ∈ S ∩ S', ∀ X ∈ c, ∀ X' ∈ c', X.slot = s → X'.slot = s → X = X' := by
    by_contra hNone
    push Not at hNone
    have hSubF : S ∩ S' ⊆ F := by
      intro s hs
      rcases hConflict s hs with hAgree | hsF
      · obtain ⟨X, hXc, X', hX'c, hXslot, hX'slot, hNe⟩ := hNone s hs
        have := hAgree X hXc X' hX'c hXslot hX'slot
        contradiction
      · exact hsF
    have hle := Finset.card_le_card hSubF
    omega
  obtain ⟨s, hs, hAgree⟩ := hCommon
  have hsS : s ∈ S := (Finset.mem_inter.mp hs).1
  have hsS' : s ∈ S' := (Finset.mem_inter.mp hs).2
  obtain ⟨X, hXc, ⟨_, _⟩, rfl⟩ := mem_chainSlotsIn.mp hsS
  obtain ⟨X', hX'c, ⟨_, _⟩, hX's⟩ := mem_chainSlotsIn.mp hsS'
  have hXX' : X = X' := hAgree X hXc X' hX'c rfl hX's
  subst hXX'
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hXc
  obtain ⟨j', hj'⟩ := exists_blockAt_of_mem hX'c
  have ⟨hjj', hPrefix⟩ := common_prefix_of_mem_both hexec hc hc' hAdm hAdm' hAvail hAvail' hj hj'
  subst hjj'
  rcases le_total tip.slot tip'.slot with hmin | hmin
  · have hmeq : m = tip.slot := min_eq_left hmin
    have hj_le : j ≤ c.length - 1 := by
      unfold blockAt? at hj
      obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj
      omega
    have hgap := slot_ge_of_height_gap hc.2.1 hj hTipAt hj_le
    have hj_ge : c.length - n ≤ j := by omega
    have hle_j : h ≤ j := by omega
    exact hPrefix h hle_j
  · have hmeq : m = tip'.slot := min_eq_right hmin
    have hj'_le : j ≤ c'.length - 1 := by
      unfold blockAt? at hj'
      obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj'
      omega
    have hgap := slot_ge_of_height_gap hc'.2.1 hj' hTipAt' hj'_le
    have hj_ge : c'.length - n ≤ j := by omega
    have hle_j : h ≤ j := by omega
    exact hPrefix h hle_j

open Classical in
theorem exposure_agreement_ever_on {n φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length) :
    blockAt? c h = blockAt? c' h := by
  let m := min tip.slot tip'.slot
  let v := m + 1 - n
  let F := (Finset.Ico v (v + n)).filter (fun s => ∃ r', r' < v + n + φ ∧ exposed s r')
  have hF_card : F.card ≤ maxByzantine n := hBudget v
  apply exposure_agreement_of_filter hn hexec hc hc' hHead hHead' hAdm hAdm' hAvail hAvail'
    hTip hTip' hDeep hDeep' hF_card
  intro s hs
  by_cases hAgree : ∀ X ∈ c, ∀ X' ∈ c', X.slot = s → X'.slot = s → X = X'
  · exact Or.inl hAgree
  · right
    have hsS : s ∈ chainSlotsIn c v n := (Finset.mem_inter.mp hs).1
    have hIco : s ∈ Finset.Ico v (v + n) := chainSlotsIn_subset_Ico hsS
    push Not at hAgree
    obtain ⟨X, hXc, X', hX'c, hXslot, hX'slot, hNe⟩ := hAgree
    have hX_ne_G : X ≠ G := by
      intro hXG
      have hG_in_c' : G ∈ c' := mem_of_blockAt hHead'
      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX'c
      rcases k with rfl | k
      · have : X' = G := Option.some.inj (hk.symm.trans hHead')
        have : X = X' := by rw [hXG, this]
        exact hNe this
      · have hlt := strictSlots_lt hc'.2.1 hHead' hk (by omega)
        have : G.slot = X'.slot := by rw [← hXG, hXslot, hX'slot]
        omega
    have hX'_ne_G : X' ≠ G := by
      intro hX'G
      have hG_in_c : G ∈ c := mem_of_blockAt hHead
      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hXc
      rcases k with rfl | k
      · have : X = G := Option.some.inj (hk.symm.trans hHead)
        have : X = X' := by rw [this, hX'G]
        exact hNe this
      · have hlt := strictSlots_lt hc.2.1 hHead hk (by omega)
        have : G.slot = X.slot := by rw [← hX'G, hX'slot, hXslot]
        omega
    have hAvailX := hAvail X hXc
    have hAvailX' := hAvail' X' hX'c
    obtain ⟨r, hrle, hrlog⟩ : ∃ r ≤ R, X ∈ log r := by
      rcases hAvailX with rfl | ⟨r, hrle, hrlog⟩
      · contradiction
      · exact ⟨r, hrle, hrlog⟩
    obtain ⟨r', hr'le, hr'log⟩ : ∃ r' ≤ R, X' ∈ log r' := by
      rcases hAvailX' with rfl | ⟨r', hr'le, hr'log⟩
      · contradiction
      · exact ⟨r', hr'le, hr'log⟩
    have hExp : exposed s r ∨ exposed s r' := by
      by_contra hNotExp
      push Not at hNotExp
      have hslotEq : X.slot = X'.slot := by rw [hXslot, hX'slot]
      have hNot1 : ¬ exposed X.slot r := by rw [hXslot]; exact hNotExp.1
      have hNot2 : ¬ exposed X.slot r' := by rw [hXslot]; exact hNotExp.2
      have hEq := hexec.honest_once hrlog hr'log (hAdm X hXc hX_ne_G) (hAdm' X' hX'c hX'_ne_G)
        hslotEq hNot1 hNot2
      exact hNe hEq
    have hR_lt : R < v + n + φ := by
      have htip_ge : n ≤ tip.slot := by
        have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hTip
        have hgap := slot_ge_of_height_gap hc.2.1 hHead hTipAt (by omega)
        omega
      have htip'_ge : n ≤ tip'.slot := by
        have hTipAt' : blockAt? c' (c'.length - 1) = some tip' := blockAt_getLast hTip'
        have hgap := slot_ge_of_height_gap hc'.2.1 hHead' hTipAt' (by omega)
        omega
      omega
    apply Finset.mem_filter.mpr
    refine ⟨hIco, ?_⟩
    rcases hExp with hexp | hexp
    · exact ⟨r, by omega, hexp⟩
    · exact ⟨r', by omega, hexp⟩

open Classical in
theorem exposure_agreement_ever {n φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hBudget : ExposureBoundedEver n φ exposed)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length) :
    blockAt? c h = blockAt? c' h :=
  exposure_agreement_ever_on hn hexec.toOn.toCustodyId hBudget hc hc' hHead hHead' (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

theorem quorum_le_n_add_maxByzantine (n : Nat) (hn : 1 ≤ n) :
    quorum n ≤ n + maxByzantine n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold maxByzantine quorum
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk; omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk; omega

theorem head_slot_min {c : Chain} (hS : StrictSlots c) {G : Block}
    (hHead : blockAt? c 0 = some G) : ∀ B ∈ c, G.slot ≤ B.slot := by
  intro B hB
  obtain ⟨k, hk⟩ := exists_blockAt_of_mem hB
  cases k with
  | zero => rw [hHead] at hk; injection hk with hk; rw [hk]
  | succ k => exact Nat.le_of_lt (strictSlots_lt hS hHead hk (Nat.succ_pos k))

theorem genesis_slot_lt {n : Nat} (hn : 1 ≤ n)
    {c : Chain} (hc : ValidChain n c) {G : Block} (hHead : blockAt? c 0 = some G)
    {m : Nat} {B : Block} (hm : blockAt? c m = some B) (hslot : n - 1 ≤ B.slot) :
    G.slot < n := by
  have hv : 0 + n ≤ B.slot + 1 := by omega
  have hDense := hc.2.2.2 hm 0 hv
  have hcard_eq := chainSlotsIn_card hc.2.1 0 n
  have hpos : 0 < (chainSlotsIn c 0 n).card := by
    unfold quorum at hDense; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  obtain ⟨A, hAc, ⟨_, hlt⟩, rfl⟩ := mem_chainSlotsIn.mp hs
  have hmin := head_slot_min hc.2.1 hHead A hAc
  omega

open Classical in
private theorem exposure_no_early_signing_at_index_aux {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hShortOrTip : n ≤ ℓ + 1 ∨ ∃ tip, c.getLast? = some tip ∧ n - 1 ≤ tip.slot)
    (m : Nat) :
    ∀ {B : Block} (hm : blockAt? c m = some B) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + ℓ := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro B hm hBG r hr
    by_contra hgt
    have hgt' : r + ℓ < B.slot := Nat.lt_of_not_ge hgt
    have hql := quorum_le_n_add_maxByzantine n hn
    have hsigma_le : σ ≤ ℓ := by omega
    have hexp_B : exposed B.slot r := by
      by_contra hnot_exp
      have hclock := hClock hr (hAdm B (mem_of_blockAt hm) hBG) hnot_exp
      omega
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · -- n = 1
      have hl_ge : 1 ≤ ℓ := by
        unfold maxByzantine quorum at hL'
        omega
      have hs_ge : 2 ≤ B.slot := by omega
      let v' := B.slot - 1
      have hv' : v' + 1 ≤ B.slot + 1 := by omega
      have hDense := hc.2.2.2 hm v' hv'
      have hcard_eq := chainSlotsIn_card hc.2.1 v' 1
      have hpos : 0 < (chainSlotsIn c v' 1).card := by
        unfold quorum at hDense; omega
      obtain ⟨s_prev, hs_prev⟩ := Finset.card_pos.mp hpos
      obtain ⟨A, hAc, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp hs_prev
      have hAslot : A.slot = B.slot - 1 := by omega
      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hAc
      have hkm : k < m := by
        have hle := blockAt_index_le_of_slot_le hc.2.1 hk hm (by omega)
        have hne : k ≠ m := by
          rintro rfl
          rw [hk] at hm
          have : A.slot = B.slot := congrArg Block.slot (Option.some.inj hm)
          omega
        omega
      by_cases hAG : A = G
      · subst hAG
        have hG_lt := genesis_slot_lt (by omega) hc hHead hm (by omega)
        omega
      · have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hr hAc (by omega)
        rcases hAvailA with rfl | ⟨rA, hrAle, hrAlog⟩
        · contradiction
        · by_cases hexpA : exposed A.slot rA
          · have hAIH := ih k hkm hk hAG hrAlog
            let F' := (Finset.Ico v' (v' + 1)).filter
              (fun t => ∃ r', v' ≤ r' + ℓ ∧ r' < v' + 1 + φ ∧ exposed t r')
            have hBudget' : F'.card ≤ maxByzantine 1 := hBudget v'
            have hmemF' : A.slot ∈ F' := by
              apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨rA, by omega, by omega, hexpA⟩⟩
            have hposF' : 0 < F'.card := Finset.card_pos.mpr ⟨A.slot, hmemF'⟩
            unfold maxByzantine at hBudget'
            omega
          · have hClockA := hClock hrAlog (hAdm A hAc hAG) hexpA
            unfold maxByzantine quorum at hL'
            omega
    · -- n ≥ 2
      let s := B.slot
      by_cases hsn : n ≤ s
      · let v := s + 1 - n
        have hv : v + n ≤ s + 1 := by omega
        have hDense := hc.2.2.2 hm v hv
        have hcard_eq := chainSlotsIn_card hc.2.1 v n
        have hq_le : quorum n ≤ (chainSlotsIn c v n).card := by omega
        let F := (Finset.Ico v (v + n)).filter
          (fun t => ∃ r', v ≤ r' + ℓ ∧ r' < v + n + φ ∧ exposed t r')
        have hF_card : F.card ≤ maxByzantine n := hBudget v
        let H := (Finset.Ico v (v + n)).filter (fun t => t ≤ r + σ)
        have hH_card : H.card ≤ r + σ + 1 - v := honest_filter_card_le v n r σ
        by_cases hv_le : v ≤ r + ℓ
        · -- Case (i): v ≤ r + ℓ
          have hsub : chainSlotsIn c v n ⊆ insert G.slot (F ∪ H) := by
            intro t ht
            obtain ⟨A, hAc, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp ht
            by_cases hAG : A = G
            · subst hAG; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hr hAc (by omega)
              rcases hAvailA with rfl | ⟨rA, hrAle, hrAlog⟩
              · contradiction
              · by_cases hexpA : exposed A.slot rA
                · apply Finset.mem_union_left
                  apply Finset.mem_filter.mpr
                  refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, hwin_hi⟩, ?_⟩
                  by_cases hAB : A = B
                  · subst hAB
                    refine ⟨r, hv_le, by omega, hexp_B⟩
                  · obtain ⟨k, hk⟩ := exists_blockAt_of_mem hAc
                    have hkm : k < m := by
                      have hle := blockAt_index_le_of_slot_le hc.2.1 hk hm (by omega)
                      have hne : k ≠ m := by
                        rintro rfl
                        rw [hk] at hm
                        have : A = B := Option.some.inj hm
                        contradiction
                      omega
                    have hAIH := ih k hkm hk hAG hrAlog
                    refine ⟨rA, by omega, by omega, hexpA⟩
                · apply Finset.mem_union_right
                  apply Finset.mem_filter.mpr
                  have hClockA := hClock hrAlog (hAdm A hAc hAG) hexpA
                  refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, hwin_hi⟩, by omega⟩
          have hcard_le := calc
            (chainSlotsIn c v n).card ≤ (insert G.slot (F ∪ H)).card := Finset.card_le_card hsub
            _ ≤ (F ∪ H).card + 1 := Finset.card_insert_le _ _
            _ ≤ F.card + H.card + 1 := by
              have := Finset.card_union_le F H; omega
          have hq_add2 := quorum_ge_maxByzantine_add_two n hn2
          omega
        · -- Case (ii): r + ℓ < v
          push Not at hv_le
          by_cases hn4 : n ≤ 4
          · have hLn : n ≤ ℓ + 1 := by
              unfold maxByzantine quorum at hL'
              omega
            have hG_not_mem : G.slot ∉ chainSlotsIn c v n := by
              intro hmem
              obtain ⟨A, hAc, ⟨hwin_lo, _⟩, heq⟩ := mem_chainSlotsIn.mp hmem
              have hG_lt := genesis_slot_lt (by omega) hc hHead hm (by omega)
              omega
            have hsub : chainSlotsIn c v n ⊆ insert B.slot F := by
              intro t ht
              obtain ⟨A, hAc, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp ht
              by_cases hAB : A = B
              · subst hAB; exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                by_cases hAG : A = G
                · subst hAG
                  have := genesis_slot_lt (by omega) hc hHead hm (by omega)
                  omega
                · have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hr hAc (by omega)
                  rcases hAvailA with rfl | ⟨rA, hrAle, hrAlog⟩
                  · contradiction
                  · by_cases hexpA : exposed A.slot rA
                    · apply Finset.mem_filter.mpr
                      refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, hwin_hi⟩, ?_⟩
                      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hAc
                      have hkm : k < m := by
                        have hle := blockAt_index_le_of_slot_le hc.2.1 hk hm (by omega)
                        have hne : k ≠ m := by
                          rintro rfl
                          rw [hk] at hm
                          have : A = B := Option.some.inj hm
                          contradiction
                        omega
                      have hAIH := ih k hkm hk hAG hrAlog
                      refine ⟨rA, by omega, by omega, hexpA⟩
                    · have hClockA := hClock hrAlog (hAdm A hAc hAG) hexpA
                      omega
            have hcard_le := calc
              (chainSlotsIn c v n).card ≤ (insert B.slot F).card := Finset.card_le_card hsub
              _ ≤ F.card + 1 := Finset.card_insert_le _ _
            have hq_add2 := quorum_ge_maxByzantine_add_two n hn2
            omega
          · have hq_add3 : maxByzantine n + 3 ≤ quorum n :=
              quorum_ge_maxByzantine_add_three n (by omega)
            have hsub : chainSlotsIn c v n ⊆ insert G.slot (insert B.slot F) := by
              intro t ht
              obtain ⟨A, hAc, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp ht
              by_cases hAG : A = G
              · subst hAG; exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                by_cases hAB : A = B
                · subst hAB; exact Finset.mem_insert_self _ _
                · apply Finset.mem_insert_of_mem
                  have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hr hAc (by omega)
                  rcases hAvailA with rfl | ⟨rA, hrAle, hrAlog⟩
                  · contradiction
                  · by_cases hexpA : exposed A.slot rA
                    · apply Finset.mem_filter.mpr
                      refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, hwin_hi⟩, ?_⟩
                      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hAc
                      have hkm : k < m := by
                        have hle := blockAt_index_le_of_slot_le hc.2.1 hk hm (by omega)
                        have hne : k ≠ m := by
                          rintro rfl
                          rw [hk] at hm
                          have : A = B := Option.some.inj hm
                          contradiction
                        omega
                      have hAIH := ih k hkm hk hAG hrAlog
                      refine ⟨rA, by omega, by omega, hexpA⟩
                    · have hClockA := hClock hrAlog (hAdm A hAc hAG) hexpA
                      omega
            have hcard_le := calc
              (chainSlotsIn c v n).card ≤ (insert G.slot (insert B.slot F)).card :=
                Finset.card_le_card hsub
              _ ≤ (insert B.slot F).card + 1 := Finset.card_insert_le _ _
              _ ≤ F.card + 1 + 1 := by
                have := Finset.card_insert_le B.slot F; omega
            omega
      · -- B.slot < n
        rcases hShortOrTip with hShort | ⟨tip, hTip, hTipSlot⟩
        · omega
        · have hv0 : 0 + n ≤ tip.slot + 1 := by omega
          have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hTip
          have hDense0 := hc.2.2.2 hTipAt 0 hv0
          have hcard0 := chainSlotsIn_card hc.2.1 0 n
          have hq0 : quorum n ≤ (chainSlotsIn c 0 n).card := by omega
          let F0 := (Finset.Ico 0 (0 + n)).filter
            (fun t => ∃ r', 0 ≤ r' + ℓ ∧ r' < 0 + n + φ ∧ exposed t r')
          have hF0_card : F0.card ≤ maxByzantine n := hBudget 0
          let H0 := (Finset.Ico 0 (0 + n)).filter (fun t => t ≤ r + σ)
          have hH0_card : H0.card ≤ r + σ + 1 - 0 := honest_filter_card_le 0 n r σ
          let T0 := Finset.Ico (B.slot + 1) n
          have hT0_card : T0.card = n - (B.slot + 1) := by dsimp [T0]; rw [Nat.card_Ico]
          have hsub0 : chainSlotsIn c 0 n ⊆ insert G.slot (F0 ∪ H0 ∪ T0) := by
            intro t ht
            obtain ⟨A, hAc, ⟨hwin_lo, hwin_hi⟩, rfl⟩ := mem_chainSlotsIn.mp ht
            by_cases hAG : A = G
            · subst hAG; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              by_cases hAslot : B.slot < A.slot
              · apply Finset.mem_union_right
                exact Finset.mem_Ico.mpr ⟨hAslot, by omega⟩
              · apply Finset.mem_union_left
                have hAvailA := availableAt_of_slot_le hOrd hc hHead hAdm hAvail hm hr hAc (by omega)
                rcases hAvailA with rfl | ⟨rA, hrAle, hrAlog⟩
                · contradiction
                · by_cases hexpA : exposed A.slot rA
                  · apply Finset.mem_union_left
                    apply Finset.mem_filter.mpr
                    refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, by omega⟩, ⟨rA, by omega, by omega, hexpA⟩⟩
                  · apply Finset.mem_union_right
                    apply Finset.mem_filter.mpr
                    have hClockA := hClock hrAlog (hAdm A hAc hAG) hexpA
                    refine ⟨Finset.mem_Ico.mpr ⟨hwin_lo, by omega⟩, by omega⟩
          have hcard0_le := calc
            (chainSlotsIn c 0 n).card ≤ (insert G.slot (F0 ∪ H0 ∪ T0)).card :=
              Finset.card_le_card hsub0
            _ ≤ (F0 ∪ H0 ∪ T0).card + 1 := Finset.card_insert_le _ _
            _ ≤ (F0 ∪ H0).card + T0.card + 1 := by
              have := Finset.card_union_le (F0 ∪ H0) T0; omega
            _ ≤ F0.card + H0.card + T0.card + 1 := by
              have := Finset.card_union_le F0 H0; omega
          omega

open Classical in
theorem exposure_no_early_signing_at_index_on {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (m : Nat) :
    ∀ {B : Block} (hm : blockAt? c m = some B) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r),
    B.slot ≤ r + ℓ :=
  exposure_no_early_signing_at_index_aux hn hOrd hClock hBudget hL'
    hc hHead hAdm hAvail (Or.inl hL) m

open Classical in
theorem exposure_no_early_signing_long_on {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {tip : Block} (hTip : c.getLast? = some tip) (hTipSlot : n - 1 ≤ tip.slot)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r) :
    B.slot ≤ r + ℓ := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  exact exposure_no_early_signing_at_index_aux hn hOrd hClock hBudget hL'
    hc hHead hAdm hAvail (Or.inr ⟨tip, hTip, hTipSlot⟩) m hm hBG hr

open Classical in
theorem exposure_no_early_signing_on {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hOrd : ChainOrderOn Adm log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r) :
    B.slot ≤ r + ℓ := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  exact exposure_no_early_signing_at_index_on hn hOrd hClock hBudget hL hL'
    hc hHead hAdm hAvail m hm hBG hr

open Classical in
theorem exposure_no_early_signing {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hClock : HonestClock σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    {R : Nat} (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ log r) :
    B.slot ≤ r + ℓ :=
  exposure_no_early_signing_on hn hexec.toOn.toChainOrder hClock.toOn hBudget hL hL'
    hc hHead (fun _ _ _ => trivial) hAvail hB hBG hr

open Classical in
theorem exposure_agreement_on {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B) (hAdm' : ∀ B ∈ c', B ≠ G → Adm B)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length) :
    blockAt? c h = blockAt? c' h := by
  let m := min tip.slot tip'.slot
  let v := m + 1 - n
  let F := (Finset.Ico v (v + n)).filter (fun s => ∃ r', v ≤ r' + ℓ ∧ r' < v + n + φ ∧ exposed s r')
  have hF_card : F.card ≤ maxByzantine n := hBudget v
  apply exposure_agreement_of_filter hn hexec.toCustodyId hc hc' hHead hHead' hAdm hAdm' hAvail hAvail'
    hTip hTip' hDeep hDeep' hF_card
  intro s hs
  by_cases hAgree : ∀ X ∈ c, ∀ X' ∈ c', X.slot = s → X'.slot = s → X = X'
  · exact Or.inl hAgree
  · right
    have hsS : s ∈ chainSlotsIn c v n := (Finset.mem_inter.mp hs).1
    have hIco : s ∈ Finset.Ico v (v + n) := chainSlotsIn_subset_Ico hsS
    push Not at hAgree
    obtain ⟨X, hXc, X', hX'c, hXslot, hX'slot, hNe⟩ := hAgree
    have hX_ne_G : X ≠ G := by
      intro hXG
      have hG_in_c' : G ∈ c' := mem_of_blockAt hHead'
      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hX'c
      rcases k with rfl | k
      · have : X' = G := Option.some.inj (hk.symm.trans hHead')
        have : X = X' := by rw [hXG, this]
        exact hNe this
      · have hlt := strictSlots_lt hc'.2.1 hHead' hk (by omega)
        have : G.slot = X'.slot := by rw [← hXG, hXslot, hX'slot]
        omega
    have hX'_ne_G : X' ≠ G := by
      intro hX'G
      have hG_in_c : G ∈ c := mem_of_blockAt hHead
      obtain ⟨k, hk⟩ := exists_blockAt_of_mem hXc
      rcases k with rfl | k
      · have : X = G := Option.some.inj (hk.symm.trans hHead)
        have : X = X' := by rw [this, hX'G]
        exact hNe this
      · have hlt := strictSlots_lt hc.2.1 hHead hk (by omega)
        have : G.slot = X.slot := by rw [← hX'G, hX'slot, hXslot]
        omega
    have hAvailX := hAvail X hXc
    have hAvailX' := hAvail' X' hX'c
    obtain ⟨r, hrle, hrlog⟩ : ∃ r ≤ R, X ∈ log r := by
      rcases hAvailX with rfl | ⟨r, hrle, hrlog⟩
      · contradiction
      · exact ⟨r, hrle, hrlog⟩
    obtain ⟨r', hr'le, hr'log⟩ : ∃ r' ≤ R, X' ∈ log r' := by
      rcases hAvailX' with rfl | ⟨r', hr'le, hr'log⟩
      · contradiction
      · exact ⟨r', hr'le, hr'log⟩
    have hExp : exposed s r ∨ exposed s r' := by
      by_contra hNotExp
      push Not at hNotExp
      have hslotEq : X.slot = X'.slot := by rw [hXslot, hX'slot]
      have hNot1 : ¬ exposed X.slot r := by rw [hXslot]; exact hNotExp.1
      have hNot2 : ¬ exposed X.slot r' := by rw [hXslot]; exact hNotExp.2
      have hEq := hexec.honest_once hrlog hr'log (hAdm X hXc hX_ne_G) (hAdm' X' hX'c hX'_ne_G)
        hslotEq hNot1 hNot2
      exact hNe hEq
    have htip_ge : n ≤ tip.slot := by
      have hTipAt : blockAt? c (c.length - 1) = some tip := blockAt_getLast hTip
      have hgap := slot_ge_of_height_gap hc.2.1 hHead hTipAt (by omega)
      omega
    have htip'_ge : n ≤ tip'.slot := by
      have hTipAt' : blockAt? c' (c'.length - 1) = some tip' := blockAt_getLast hTip'
      have hgap := slot_ge_of_height_gap hc'.2.1 hHead' hTipAt' (by omega)
      omega
    have hR_lt : R < v + n + φ := by omega
    have hX_early := exposure_no_early_signing_long_on hn hexec.toChainOrder hClock hBudget hL'
      hc hHead hAdm hAvail hTip (by omega) hXc hX_ne_G hrlog
    have hX'_early := exposure_no_early_signing_long_on hn hexec.toChainOrder hClock hBudget hL'
      hc' hHead' hAdm' hAvail' hTip' (by omega) hX'c hX'_ne_G hr'log
    have ⟨hs_lo, _⟩ := Finset.mem_Ico.mp hIco
    apply Finset.mem_filter.mpr
    refine ⟨hIco, ?_⟩
    rcases hExp with hexp | hexp
    · refine ⟨r, by omega, by omega, hexp⟩
    · refine ⟨r', by omega, by omega, hexp⟩

open Classical in
theorem exposure_agreement {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecution exposed log G)
    (hClock : HonestClock σ exposed log)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c c' : Chain} (hc : ValidChain n c) (hc' : ValidChain n c')
    (hHead : blockAt? c 0 = some G) (hHead' : blockAt? c' 0 = some G)
    {R : Nat}
    (hAvail : ∀ B ∈ c, AvailableAt log G B R)
    (hAvail' : ∀ B ∈ c', AvailableAt log G B R)
    {tip tip' : Block}
    (hTip : c.getLast? = some tip) (hTip' : c'.getLast? = some tip')
    (hRecent : R ≤ tip.slot + φ) (hRecent' : R ≤ tip'.slot + φ)
    {h : Nat} (hDeep : h + n < c.length) (hDeep' : h + n < c'.length) :
    blockAt? c h = blockAt? c' h :=
  exposure_agreement_on hn hexec.toOn hClock.toOn hBudget hL'
    hc hc' hHead hHead' (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

section CrossTime

open Classical

private noncomputable def firstSigSlot (log : TimedLog) (G B : Block) : Nat :=
  if B = G then 0 else sInf { r : Nat | B ∈ log r }

private theorem firstSigSlot_mem {log : TimedLog} {G B : Block} {R : Nat}
    (hAvail : AvailableAt log G B R) (hNeG : B ≠ G) :
    B ∈ log (firstSigSlot log G B) := by
  rcases hAvail with rfl | ⟨r, _, hr⟩
  · exact absurd rfl hNeG
  · simp only [firstSigSlot, hNeG, ↓reduceIte]
    exact Nat.sInf_mem (⟨r, hr⟩ : { r : Nat | B ∈ log r }.Nonempty)

private theorem firstSigSlot_le_of_avail {log : TimedLog} {G B : Block} {R : Nat}
    (hAvail : AvailableAt log G B R) :
    firstSigSlot log G B ≤ R := by
  rcases hAvail with rfl | ⟨r, hr, hrlog⟩
  · simp [firstSigSlot]
  · by_cases hG : B = G
    · simp [firstSigSlot, hG]
    · simp only [firstSigSlot, hG, ↓reduceIte]
      exact le_trans (Nat.sInf_le hrlog) hr

private theorem slot_le_tip_of_mem {c : Chain} (hS : StrictSlots c)
    {tip B : Block} (hTip : c.getLast? = some tip) (hB : B ∈ c) :
    B.slot ≤ tip.slot := by
  obtain ⟨m, hm⟩ := exists_blockAt_of_mem hB
  have hTipAt := blockAt_getLast hTip
  have hm_le : m ≤ c.length - 1 := by
    unfold blockAt? at hm
    exact Nat.le_pred_of_lt (List.getElem?_eq_some_iff.mp hm).1
  have hgap := slot_ge_of_height_gap hS hm hTipAt hm_le
  omega

theorem exposure_agreement_cross_time_on_le {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hLag : HonestLagOn Adm δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c₁ c₂ : Chain} (hc₁ : ValidChain n c₁) (hc₂ : ValidChain n c₂)
    (hHead₁ : blockAt? c₁ 0 = some G) (hHead₂ : blockAt? c₂ 0 = some G)
    (hAdm₁ : ∀ B ∈ c₁, B ≠ G → Adm B) (hAdm₂ : ∀ B ∈ c₂, B ≠ G → Adm B)
    {R₁ R₂ : Nat}
    (hAvail₁ : ∀ B ∈ c₁, AvailableAt log G B R₁)
    (hAvail₂ : ∀ B ∈ c₂, AvailableAt log G B R₂)
    {tip₁ tip₂ : Block}
    (hTip₁ : c₁.getLast? = some tip₁) (hTip₂ : c₂.getLast? = some tip₂)
    (hRecent₁ : R₁ ≤ tip₁.slot + φ) (hRecent₂ : R₂ ≤ tip₂.slot + φ)
    (hTipLe : tip₁.slot ≤ tip₂.slot)
    {k : Nat} (hDeep₁ : k + n < c₁.length) :
    blockAt? c₁ k = blockAt? c₂ k := by
  let r₀ : Block → Nat := firstSigSlot log G
  have hTipAt₁ : blockAt? c₁ (c₁.length - 1) = some tip₁ := blockAt_getLast hTip₁
  have hTipAt₂ : blockAt? c₂ (c₂.length - 1) = some tip₂ := blockAt_getLast hTip₂
  have hTip₁_ge : G.slot + n ≤ tip₁.slot := by
    have hgap := slot_ge_of_height_gap hc₁.2.1 hHead₁ hTipAt₁ (by omega)
    omega
  have hTip₂_ge : G.slot + n ≤ tip₂.slot := by
    have hgap := slot_ge_of_height_gap hc₂.2.1 hHead₂ hTipAt₂ (by omega)
    omega
  let v₀ : Nat := tip₁.slot + 1 - n
  have hv₀_add : v₀ + n = tip₁.slot + 1 := by omega
  have hG_lt_v₀ : G.slot < v₀ := by omega
  let P : Set Nat :=
    { s : Nat | tip₁.slot < s ∧ ∃ H ∈ c₂, H.slot = s ∧ ¬ exposed s (r₀ H) }
  have hAnchor : ∃ w : Nat,
      v₀ ≤ w ∧
      w + n ≤ tip₂.slot + 1 ∧
      R₁ < w + n + φ ∧
      ∀ Y ∈ c₂, Y.slot ∈ Finset.Ico w (w + n) →
        Y ≠ G ∧ r₀ Y < w + n + φ ∧ (¬ exposed Y.slot (r₀ Y) → Y.slot ≤ tip₁.slot) := by
    by_cases hP : P.Nonempty
    · let sH := sInf P
      have hsH_mem : sH ∈ P := Nat.sInf_mem hP
      obtain ⟨hsH_gt, H, hHc₂, hHslot, hHunexp⟩ := hsH_mem
      have hH_le_tip₂ : H.slot ≤ tip₂.slot := slot_le_tip_of_mem hc₂.2.1 hTip₂ hHc₂
      refine ⟨sH - n, by omega, by omega, by omega, ?_⟩
      intro Y hYc₂ hYico
      have hYico' := Finset.mem_Ico.mp hYico
      have hYneG : Y ≠ G := by
        intro hYG
        rw [hYG] at hYico'
        omega
      have hHneG : H ≠ G := by
        intro hHG
        rw [hHG] at hHslot
        omega
      have hHlog : H ∈ log (r₀ H) := firstSigSlot_mem (hAvail₂ H hHc₂) hHneG
      have hrH_le : r₀ H ≤ H.slot + δ_s :=
        hLag hHlog (hAdm₂ H hHc₂ hHneG) hHneG (by rw [hHslot]; exact hHunexp)
      obtain ⟨mH, hmH⟩ := exists_blockAt_of_mem hHc₂
      have hYavail : AvailableAt log G Y (r₀ H) :=
        availableAt_of_slot_le hexec.toChainOrder hc₂ hHead₂ hAdm₂ hAvail₂ hmH hHlog hYc₂
          (by omega)
      have hrY_le : r₀ Y ≤ r₀ H := firstSigSlot_le_of_avail hYavail
      refine ⟨hYneG, by omega, ?_⟩
      intro hYunexp
      by_contra hGt
      have hY_in_P : Y.slot ∈ P := ⟨by omega, Y, hYc₂, rfl, hYunexp⟩
      have hsH_le : sH ≤ Y.slot := Nat.sInf_le hY_in_P
      omega
    · refine ⟨tip₂.slot + 1 - n, by omega, by omega, by omega, ?_⟩
      intro Y hYc₂ hYico
      have hYico' := Finset.mem_Ico.mp hYico
      have hYneG : Y ≠ G := by
        intro hYG
        rw [hYG] at hYico'
        omega
      have hrY_le : r₀ Y ≤ R₂ := firstSigSlot_le_of_avail (hAvail₂ Y hYc₂)
      refine ⟨hYneG, by omega, ?_⟩
      intro hYunexp
      by_contra hGt
      exact hP ⟨Y.slot, by omega, Y, hYc₂, rfl, hYunexp⟩
  obtain ⟨w, hw_ge, hw_le, hR₁_lt, hY_bound⟩ := hAnchor
  let S₁ : Finset Nat := chainSlotsIn c₁ v₀ n
  let S₂ : Finset Nat := chainSlotsIn c₂ w n
  have hS₁_card : quorum n ≤ S₁.card := by
    rw [chainSlotsIn_card hc₁.2.1 v₀ n]
    exact hc₁.2.2.2 hTipAt₁ v₀ (by omega)
  have hS₂_card : quorum n ≤ S₂.card := by
    rw [chainSlotsIn_card hc₂.2.1 w n]
    exact hc₂.2.2.2 hTipAt₂ w hw_le
  let unexpAt : Nat → Prop := fun s => ∀ Y ∈ c₂, Y.slot = s → ¬ exposed s (r₀ Y)
  let H₂ : Finset Nat := S₂.filter unexpAt
  let E₂ : Finset Nat := S₂.filter (fun s => ¬ unexpAt s)
  have hH₂_add_E₂ : H₂.card + E₂.card = S₂.card :=
    Finset.card_filter_add_card_filter_not unexpAt
  have hDisj : Disjoint H₂ E₂ := Finset.disjoint_filter_filter_not S₂ S₂ unexpAt
  have hH₂_sub : H₂ ⊆ Finset.Ico v₀ (v₀ + n) := by
    intro s hs
    have hsS₂ : s ∈ S₂ := (Finset.mem_filter.mp hs).1
    have hsUnexp : unexpAt s := (Finset.mem_filter.mp hs).2
    obtain ⟨Y, hYc₂, hYwin, rfl⟩ := mem_chainSlotsIn.mp hsS₂
    have hYico : Y.slot ∈ Finset.Ico w (w + n) := Finset.mem_Ico.mpr hYwin
    have ⟨_, _, hLeTip₁⟩ := hY_bound Y hYc₂ hYico
    have hYle := hLeTip₁ (hsUnexp Y hYc₂ rfl)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let F : Finset Nat :=
    (Finset.Ico w (w + n)).filter (fun s => ∃ r', w ≤ r' + ℓ ∧ r' < w + n + φ ∧ exposed s r')
  have hF_card : F.card ≤ maxByzantine n := hBudget w
  have hE₂_sub_F : E₂ ⊆ F := by
    intro s hs
    have hsS₂ : s ∈ S₂ := (Finset.mem_filter.mp hs).1
    have hsNotUnexp : ¬ unexpAt s := (Finset.mem_filter.mp hs).2
    have hsIco : s ∈ Finset.Ico w (w + n) := chainSlotsIn_subset_Ico hsS₂
    simp only [unexpAt] at hsNotUnexp
    push Not at hsNotUnexp
    obtain ⟨Y, hYc₂, hYslot, hYexp⟩ := hsNotUnexp
    have hYico : Y.slot ∈ Finset.Ico w (w + n) := by rw [hYslot]; exact hsIco
    have ⟨hYneG, hrY_lt, _⟩ := hY_bound Y hYc₂ hYico
    have hYlog : Y ∈ log (r₀ Y) := firstSigSlot_mem (hAvail₂ Y hYc₂) hYneG
    have hYearly : Y.slot ≤ r₀ Y + ℓ :=
      exposure_no_early_signing_long_on hn hexec.toChainOrder hClock hBudget hL'
        hc₂ hHead₂ hAdm₂ hAvail₂ hTip₂ (by omega) hYc₂ hYneG hYlog
    refine Finset.mem_filter.mpr ⟨hsIco, r₀ Y, ?_, hrY_lt, hYexp⟩
    have := (Finset.mem_Ico.mp hsIco).1
    omega
  have hUnionSub : S₁ ∪ H₂ ⊆ Finset.Ico v₀ (v₀ + n) :=
    Finset.union_subset chainSlotsIn_subset_Ico hH₂_sub
  have hUnionCard : (S₁ ∪ H₂).card ≤ n := by
    have := Finset.card_le_card hUnionSub
    rw [Nat.card_Ico] at this
    omega
  have hCardLower : maxByzantine n + 1 ≤ (S₁ ∩ H₂).card + E₂.card := by
    have := Finset.card_inter_add_card_union S₁ H₂
    have h2q := two_quorum_sub_n_ge n hn
    omega
  have hCommon : ∃ s ∈ S₁ ∩ H₂, ∀ X ∈ c₁, ∀ Y ∈ c₂, X.slot = s → Y.slot = s → X = Y := by
    by_contra hNone
    push Not at hNone
    have hInter_sub_F : S₁ ∩ H₂ ⊆ F := by
      intro s hs
      have hsS₁ : s ∈ S₁ := (Finset.mem_inter.mp hs).1
      have hsH₂ : s ∈ H₂ := (Finset.mem_inter.mp hs).2
      have hsS₂ : s ∈ S₂ := (Finset.mem_filter.mp hsH₂).1
      have hsUnexp : unexpAt s := (Finset.mem_filter.mp hsH₂).2
      have hsIco : s ∈ Finset.Ico w (w + n) := chainSlotsIn_subset_Ico hsS₂
      obtain ⟨X, hXc₁, Y, hYc₂, hXslot, hYslot, hNe⟩ := hNone s hs
      have hXneG : X ≠ G := by
        intro hXG
        have := (Finset.mem_Ico.mp (chainSlotsIn_subset_Ico hsS₁)).1
        rw [← hXslot, hXG] at this
        omega
      have hYneG : Y ≠ G := by
        intro hYG
        have := (Finset.mem_Ico.mp hsIco).1
        rw [← hYslot, hYG] at this
        omega
      have hXlog : X ∈ log (r₀ X) := firstSigSlot_mem (hAvail₁ X hXc₁) hXneG
      have hYlog : Y ∈ log (r₀ Y) := firstSigSlot_mem (hAvail₂ Y hYc₂) hYneG
      have hYunexp : ¬ exposed s (r₀ Y) := hsUnexp Y hYc₂ hYslot
      have hXexp : exposed s (r₀ X) := by
        by_contra hXunexp
        have hEq := hexec.honest_once hXlog hYlog (hAdm₁ X hXc₁ hXneG) (hAdm₂ Y hYc₂ hYneG)
          (by rw [hXslot, hYslot]) (by rw [hXslot]; exact hXunexp) (by rw [hXslot]; exact hYunexp)
        exact hNe hEq
      have hXearly : X.slot ≤ r₀ X + ℓ :=
        exposure_no_early_signing_long_on hn hexec.toChainOrder hClock hBudget hL'
          hc₁ hHead₁ hAdm₁ hAvail₁ hTip₁ (by omega) hXc₁ hXneG hXlog
      have hrX_le : r₀ X ≤ R₁ := firstSigSlot_le_of_avail (hAvail₁ X hXc₁)
      refine Finset.mem_filter.mpr ⟨hsIco, r₀ X, ?_, by omega, hXexp⟩
      have := (Finset.mem_Ico.mp hsIco).1
      omega
    have hDisjInter : Disjoint (S₁ ∩ H₂) E₂ :=
      Disjoint.mono_left Finset.inter_subset_right hDisj
    have hUnionCardEq : ((S₁ ∩ H₂) ∪ E₂).card = (S₁ ∩ H₂).card + E₂.card :=
      Finset.card_union_of_disjoint hDisjInter
    have hSubF : (S₁ ∩ H₂) ∪ E₂ ⊆ F := Finset.union_subset hInter_sub_F hE₂_sub_F
    have hLeF := Finset.card_le_card hSubF
    omega
  obtain ⟨s, hs, hAgree⟩ := hCommon
  have hsS₁ : s ∈ S₁ := (Finset.mem_inter.mp hs).1
  have hsS₂ : s ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).1
  obtain ⟨X, hXc₁, ⟨hXwin_lo, _⟩, rfl⟩ := mem_chainSlotsIn.mp hsS₁
  obtain ⟨Y, hYc₂, _, hYslot⟩ := mem_chainSlotsIn.mp hsS₂
  have hXY : X = Y := hAgree X hXc₁ Y hYc₂ rfl hYslot
  subst hXY
  obtain ⟨j, hj⟩ := exists_blockAt_of_mem hXc₁
  obtain ⟨j', hj'⟩ := exists_blockAt_of_mem hYc₂
  have hAvail₁' : ∀ B ∈ c₁, AvailableAt log G B (max R₁ R₂) :=
    fun B hB => availableAt_mono (le_max_left R₁ R₂) (hAvail₁ B hB)
  have hAvail₂' : ∀ B ∈ c₂, AvailableAt log G B (max R₁ R₂) :=
    fun B hB => availableAt_mono (le_max_right R₁ R₂) (hAvail₂ B hB)
  have ⟨hjj', hPrefix⟩ := common_prefix_of_mem_both hexec.toCustodyId hc₁ hc₂ hAdm₁ hAdm₂
    hAvail₁' hAvail₂' hj hj'
  have hj_le : j ≤ c₁.length - 1 := by
    unfold blockAt? at hj
    exact Nat.le_pred_of_lt (List.getElem?_eq_some_iff.mp hj).1
  have hgap := slot_ge_of_height_gap hc₁.2.1 hj hTipAt₁ hj_le
  have hk_le_j : k ≤ j := by omega
  exact hPrefix k hk_le_j

/-- Cross-time agreement under `ExposureBounded`: two fresh valid chains (possibly available at
    different real slots `R₁` and `R₂` and with different tip slots) agree at every height `k` at
    least `n` below both tips, provided unexposed honest blocks satisfy `HonestLagOn` with
    `δ_s < φ`. -/
theorem exposure_agreement_cross_time_on {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hLag : HonestLagOn Adm δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c₁ c₂ : Chain} (hc₁ : ValidChain n c₁) (hc₂ : ValidChain n c₂)
    (hHead₁ : blockAt? c₁ 0 = some G) (hHead₂ : blockAt? c₂ 0 = some G)
    (hAdm₁ : ∀ B ∈ c₁, B ≠ G → Adm B) (hAdm₂ : ∀ B ∈ c₂, B ≠ G → Adm B)
    {R₁ R₂ : Nat}
    (hAvail₁ : ∀ B ∈ c₁, AvailableAt log G B R₁)
    (hAvail₂ : ∀ B ∈ c₂, AvailableAt log G B R₂)
    {tip₁ tip₂ : Block}
    (hTip₁ : c₁.getLast? = some tip₁) (hTip₂ : c₂.getLast? = some tip₂)
    (hRecent₁ : R₁ ≤ tip₁.slot + φ) (hRecent₂ : R₂ ≤ tip₂.slot + φ)
    {k : Nat} (hDeep₁ : k + n < c₁.length) (hDeep₂ : k + n < c₂.length) :
    blockAt? c₁ k = blockAt? c₂ k := by
  rcases le_total tip₁.slot tip₂.slot with hle | hle
  · exact exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
      hc₁ hc₂ hHead₁ hHead₂ hAdm₁ hAdm₂ hAvail₁ hAvail₂ hTip₁ hTip₂ hRecent₁ hRecent₂
      hle hDeep₁
  · exact (exposure_agreement_cross_time_on_le hn hexec hClock hLag hLagLt hBudget hL'
      hc₂ hc₁ hHead₂ hHead₁ hAdm₂ hAdm₁ hAvail₂ hAvail₁ hTip₂ hTip₁ hRecent₂ hRecent₁
      hle hDeep₂).symm

/-- Cross-time finality by tip height under `ExposureBounded`: if chain `c₁` has tip height
    at most `c₂`'s (`tip₁.height ≤ tip₂.height`), then any block at height `k` with
    `k + n ≤ tip₁.height` on `c₁` agrees with `c₂` at height `k` across arbitrary time gaps
    `R₁, R₂`, provided unexposed honest blocks satisfy `HonestLagOn` with `δ_s < φ`. -/
theorem exposure_agreement_cross_time_height_on {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hClock : HonestClockOn Adm σ exposed log)
    (hLag : HonestLagOn Adm δ_s exposed log G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c₁ c₂ : Chain} (hc₁ : ValidChain n c₁) (hc₂ : ValidChain n c₂)
    (hHead₁ : blockAt? c₁ 0 = some G) (hHead₂ : blockAt? c₂ 0 = some G)
    (hAdm₁ : ∀ B ∈ c₁, B ≠ G → Adm B) (hAdm₂ : ∀ B ∈ c₂, B ≠ G → Adm B)
    {R₁ R₂ : Nat}
    (hAvail₁ : ∀ B ∈ c₁, AvailableAt log G B R₁)
    (hAvail₂ : ∀ B ∈ c₂, AvailableAt log G B R₂)
    {tip₁ tip₂ : Block}
    (hTip₁ : c₁.getLast? = some tip₁) (hTip₂ : c₂.getLast? = some tip₂)
    (hRecent₁ : R₁ ≤ tip₁.slot + φ) (hRecent₂ : R₂ ≤ tip₂.slot + φ)
    (hHeightLe : tip₁.height ≤ tip₂.height)
    {k : Nat} (hDeep : k + n ≤ tip₁.height) :
    blockAt? c₁ k = blockAt? c₂ k := by
  have hH₁ : tip₁.height = c₁.length - 1 := hc₁.1 (blockAt_getLast hTip₁)
  have hH₂ : tip₂.height = c₂.length - 1 := hc₂.1 (blockAt_getLast hTip₂)
  have hNe₁ : c₁ ≠ [] := fun h => by simp [h] at hTip₁
  have hNe₂ : c₂ ≠ [] := fun h => by simp [h] at hTip₂
  have hLen₁ : 0 < c₁.length := List.length_pos_of_ne_nil hNe₁
  have hLen₂ : 0 < c₂.length := List.length_pos_of_ne_nil hNe₂
  exact exposure_agreement_cross_time_on hn hexec hClock hLag hLagLt hBudget hL'
    hc₁ hc₂ hHead₁ hHead₂ hAdm₁ hAdm₂ hAvail₁ hAvail₂ hTip₁ hTip₂ hRecent₁ hRecent₂
    (by omega) (by omega)

theorem tipHeightD_eq_length_sub_one {n : Nat} {c : Chain} (hc : ValidChain n c)
    (hNe : c ≠ []) : tipHeightD c = c.length - 1 := by
  cases h : c.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hNe
  | some tip =>
    have hH : tip.height = c.length - 1 := hc.1 (blockAt_getLast h)
    simp [tipHeightD, h, hH]

end CrossTime

end MoltPetit.Model
