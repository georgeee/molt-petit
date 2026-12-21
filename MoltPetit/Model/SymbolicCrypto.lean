import Spec.SymbolicCrypto

/-!
# Symbolic (Dolev-Yao) crypto derivations for MoltPetit

Proves:
- `termToNat_injective` and `natToTerm?_termToNat`
- `derivable_inv`, `derivable_inv_sound`, `derivable_hash_cases` (ROM),
  `derivable_sig_mem` (EUF-CMA), and `derivable_pair_elim`
- `symFormedTerm_id_inj` and derived `(ii) sym_id_inj`
- derived `(i) sym_chainOrderOn`
- derived `(iii) sym_hbridge_nonGen` and `sym_availableAt_of_signedAt`
-/

namespace MoltPetit.Model

section Encoding

private lemma left_le_pair (a b : Nat) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have hb : b ≤ b * b := Nat.le_mul_self b
    omega
  · have ha : a ≤ a * a := Nat.le_mul_self a
    omega

private lemma right_le_pair (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have hb : b ≤ b * b := Nat.le_mul_self b
    omega
  · omega

private lemma right_lt_pair_of_pos {a : Nat} (ha : 1 ≤ a) (b : Nat) : b < Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have hb : b ≤ b * b := Nat.le_mul_self b
    omega
  · have ha2 : 1 ≤ a * a := Nat.mul_pos ha ha
    omega

private lemma optNatTerm_injective : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

theorem termToNat_injective : Function.Injective termToNat := by
  intro t₁
  induction t₁ with
  | nat n₁ =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · exact congrArg SymTerm.nat h.2
    · omega
    · omega
    · omega
    · omega
    · omega
  | none =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢ <;> omega
  | some a₁ iha =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · omega
    · omega
    · exact congrArg SymTerm.some (iha h.2)
    · omega
    · omega
    · omega
  | pair a₁ b₁ iha ihb =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · omega
    · omega
    · omega
    · exact congrArg₂ SymTerm.pair (iha h.2.1) (ihb h.2.2)
    · omega
    · omega
  | hash a₁ iha =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · omega
    · omega
    · omega
    · omega
    · exact congrArg SymTerm.hash (iha h.2)
    · omega
  | sig i₁ j₁ m₁ ihm =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, hi, hj, hm⟩
      rw [hi, hj, ihm hm]

private lemma natToTermAux_termToNat :
    ∀ (fuel : Nat) (t : SymTerm),
      termToNat t < fuel → natToTermAux fuel (termToNat t) = Option.some t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht
    omega
  | succ fuel ih =>
    intro t ht
    cases t with
    | nat n =>
      simp [termToNat, natToTermAux, Nat.unpair_pair]
    | none =>
      simp [termToNat, natToTermAux, Nat.unpair_pair]
    | some a =>
      have hlt : termToNat a < Nat.pair 2 (termToNat a) :=
        right_lt_pair_of_pos (by decide) (termToNat a)
      have ha : termToNat a < fuel := by
        simp [termToNat] at ht
        omega
      simp [termToNat, natToTermAux, Nat.unpair_pair, ih a ha]
    | pair a b =>
      have hlt₁ : termToNat a < Nat.pair 3 (Nat.pair (termToNat a) (termToNat b)) :=
        lt_of_le_of_lt (left_le_pair _ _) (right_lt_pair_of_pos (by decide) _)
      have hlt₂ : termToNat b < Nat.pair 3 (Nat.pair (termToNat a) (termToNat b)) :=
        lt_of_le_of_lt (right_le_pair _ _) (right_lt_pair_of_pos (by decide) _)
      have ha : termToNat a < fuel := by
        simp [termToNat] at ht
        omega
      have hb : termToNat b < fuel := by
        simp [termToNat] at ht
        omega
      simp [termToNat, natToTermAux, Nat.unpair_pair, ih a ha, ih b hb]
    | hash a =>
      have hlt : termToNat a < Nat.pair 4 (termToNat a) :=
        right_lt_pair_of_pos (by decide) (termToNat a)
      have ha : termToNat a < fuel := by
        simp [termToNat] at ht
        omega
      simp [termToNat, natToTermAux, Nat.unpair_pair, ih a ha]
    | sig i j m =>
      have hm_le : termToNat m ≤ Nat.pair i (Nat.pair j (termToNat m)) :=
        le_trans (right_le_pair j (termToNat m)) (right_le_pair i _)
      have hlt : termToNat m < Nat.pair 5 (Nat.pair i (Nat.pair j (termToNat m))) :=
        lt_of_le_of_lt hm_le (right_lt_pair_of_pos (by decide) _)
      have hm : termToNat m < fuel := by
        simp [termToNat] at ht
        omega
      simp [termToNat, natToTermAux, Nat.unpair_pair, ih m hm]

theorem natToTerm?_termToNat (t : SymTerm) : natToTerm? (termToNat t) = Option.some t :=
  natToTermAux_termToNat (termToNat t + 1) t (Nat.lt_succ_self _)

end Encoding

section Derivation

/-- Structural invariant for derivable terms when `pub` has only `hash`/`sig` atoms. -/
def DerivableInv (pub : Set SymTerm) : SymTerm → Prop
  | .nat _     => True
  | .none      => True
  | .some t    => DerivableInv pub t
  | .pair a b  => DerivableInv pub a ∧ DerivableInv pub b
  | .hash t    => .hash t ∈ pub ∨ DerivableInv pub t
  | .sig i j m => .sig i j m ∈ pub

theorem derivable_inv {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {t : SymTerm} (h : Derivable pub t) : DerivableInv pub t := by
  induction h with
  | @pub x hx =>
    have hAtom := hPub x hx
    cases x with
    | nat _ => simp [IsHashOrSig] at hAtom
    | none => simp [IsHashOrSig] at hAtom
    | some _ => simp [IsHashOrSig] at hAtom
    | pair _ _ => simp [IsHashOrSig] at hAtom
    | hash _ => exact Or.inl hx
    | sig _ _ _ => exact hx
  | nat _ => trivial
  | none => trivial
  | some _ ih => exact ih
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | unsome _ ih => exact ih
  | hash _ ih => exact Or.inr ih

theorem derivable_inv_sound {pub : Set SymTerm} {t : SymTerm}
    (h : DerivableInv pub t) : Derivable pub t := by
  induction t with
  | nat v => exact Derivable.nat v
  | none => exact Derivable.none
  | some _ ih => exact Derivable.some (ih h)
  | pair _ _ iha ihb => exact Derivable.pair (iha h.1) (ihb h.2)
  | hash _ ih =>
    rcases h with hmem | hinv
    · exact Derivable.pub hmem
    · exact Derivable.hash (ih hinv)
  | sig _ _ _ => exact Derivable.pub h

/-- ROM lemma: a hash output is derivable only if its preimage is derivable or in `pub`. -/
theorem derivable_hash_cases {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {t : SymTerm} (h : Derivable pub (.hash t)) :
    .hash t ∈ pub ∨ Derivable pub t := by
  rcases derivable_inv hPub h with hmem | hinv
  · exact Or.inl hmem
  · exact Or.inr (derivable_inv_sound hinv)

/-- EUF-CMA lemma: a signature term is derivable only if it is already in `pub`. -/
theorem derivable_sig_mem {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {i j : Nat} {m : SymTerm} (h : Derivable pub (.sig i j m)) :
    SymTerm.sig i j m ∈ pub :=
  derivable_inv hPub h

/-- Pair-projection lemmas (for decomposing `blockPreimage`). -/
theorem derivable_pair_elim {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {a b : SymTerm} (h : Derivable pub (.pair a b)) :
    Derivable pub a ∧ Derivable pub b :=
  let hinv := derivable_inv hPub h
  ⟨derivable_inv_sound hinv.1, derivable_inv_sound hinv.2⟩

theorem initialPub_atomic {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block} :
    ∀ t ∈ initialPub keyOf gidSeed G, IsHashOrSig t := by
  intro t ht
  rcases ht with rfl | rfl <;> simp [IsHashOrSig]

theorem eventPub_atomic {ev : SymEvent} :
    ∀ t ∈ eventPub ev, IsHashOrSig t := by
  intro t ht
  rcases ht with ⟨hHash, rfl⟩ | rfl
  · cases hId : ev.idTerm <;> simp_all [IsHashTerm, IsHashOrSig]
  · simp [SymEvent.sigTerm, IsHashOrSig]

theorem publishedBefore_atomic {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {r k : Nat} :
    ∀ t ∈ publishedBefore events keyOf gidSeed G r k, IsHashOrSig t := by
  intro t ht
  rcases ht with hInit | ⟨r', _, ev, _, hev⟩ | ⟨ev, _, hev⟩
  · exact initialPub_atomic t hInit
  · exact eventPub_atomic t hev
  · exact eventPub_atomic t hev

theorem publishedBy_atomic {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {R : Nat} :
    ∀ t ∈ publishedBy events keyOf gidSeed G R, IsHashOrSig t := by
  intro t ht
  rcases ht with hInit | ⟨r, _, ev, _, hev⟩
  · exact initialPub_atomic t hInit
  · exact eventPub_atomic t hev

end Derivation

section DerivedCrypto

private lemma blockPreimage_eq_fields {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective hPrev, hp, hCh, hKi⟩

private lemma blockMsg_eq_fields {B B' : Block} {idT idT' : SymTerm}
    (h : blockMsg B idT = blockMsg B' idT') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    idT = idT' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockMsg, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨hSlot, hHeight, hPrev, hIdT, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective hPrev, hIdT, hCh, hKi⟩

private lemma block_eq_of_fields {B B' : Block}
    (hSlot : B.slot = B'.slot) (hHeight : B.height = B'.height)
    (hPrev : B.prev = B'.prev) (hId : B.id = B'.id)
    (hCh : B.contentsHash = B'.contentsHash) (hKi : B.keyIndex = B'.keyIndex) :
    B = B' := by
  cases B; cases B'
  simp only at hSlot hHeight hPrev hId hCh hKi
  subst hSlot hHeight hPrev hId hCh hKi
  rfl

private lemma symFormedTerm_id_eq {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block}
    {idT : SymTerm} (hF : SymFormedTerm keyOf gidSeed G B idT) :
    B.id = termToNat idT := by
  cases hF with
  | genesis _ hId => exact hId
  | step _ _ hId => exact hId

/-- Injectivity of formed blocks over `id` (covering genesis vs non-genesis and both-formed). -/
theorem symFormedTerm_id_inj {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block}
    {B B' : Block} {idT idT' : SymTerm}
    (hF : SymFormedTerm keyOf gidSeed G B idT)
    (hF' : SymFormedTerm keyOf gidSeed G B' idT')
    (hId : B.id = B'.id) : B = B' ∧ idT = idT' := by
  have hIdT : idT = idT' := by
    apply termToNat_injective
    rw [← symFormedTerm_id_eq hF, ← symFormedTerm_id_eq hF', hId]
  cases hF with
  | genesis _ _ =>
    cases hF' with
    | genesis _ _ => exact ⟨rfl, hIdT⟩
    | step _ _ _ =>
      simp [genesisPreimage, blockPreimage] at hIdT
  | step _ _ _ =>
    cases hF' with
    | genesis _ _ =>
      simp [genesisPreimage, blockPreimage] at hIdT
    | step _ _ _ =>
      simp only [SymTerm.hash.injEq] at hIdT
      obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields hIdT
      exact ⟨block_eq_of_fields hSlot hHeight hPrev hId hCh hKi, by rw [hIdT]⟩

/-- (ii) Derived `id_inj`: no two distinct ever-signed admissible-or-genesis blocks share an id. -/
theorem sym_id_inj {Adm : Block → Prop} {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed keyOf gidSeed G B)
    (log : TimedLog) ⦃B B' : Block⦄
    (_hS : SignedEver log G B) (_hS' : SignedEver log G B')
    (hA : B = G ∨ Adm B) (hA' : B' = G ∨ Adm B') (hId : B.id = B'.id) : B = B' := by
  have hFB : SymFormed keyOf gidSeed G B := by
    rcases hA with rfl | hAB
    · exact ⟨_, SymFormedTerm.genesis hG.1 hG.2⟩
    · exact hAdm hAB
  have hFB' : SymFormed keyOf gidSeed G B' := by
    rcases hA' with rfl | hAB'
    · exact ⟨_, SymFormedTerm.genesis hG.1 hG.2⟩
    · exact hAdm hAB'
  obtain ⟨idT, hF⟩ := hFB
  obtain ⟨idT', hF'⟩ := hFB'
  exact (symFormedTerm_id_inj hF hF' hId).1

private lemma mem_traceLog_iff {events : Nat → List SymEvent} {r : Nat} {B : Block} :
    B ∈ traceLog events r ↔ ∃ k : Fin (events r).length, (events r)[k].block = B := by
  classical
  simp only [traceLog, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨ev, hev, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hk⟩

private lemma symFormedTerm_isHash {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block}
    {idT : SymTerm} (hF : SymFormedTerm keyOf gidSeed G B idT) :
    IsHashTerm idT := by
  cases hF <;> simp [IsHashTerm]

private lemma symEventValid_formed {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {r j : Nat} {hj : j < (events r).length}
    (hVal : SymEventValid events keyOf gidSeed G r ⟨j, hj⟩)
    (hFormed : (events r)[j].formed = true) :
    (events r)[j].block.id = termToNat (events r)[j].idTerm ∧
      Derivable (publishedBefore events keyOf gidSeed G r j) (events r)[j].idTerm := by
  dsimp only [SymEventValid] at hVal
  change (if (events r)[j].formed = true then _ else _) at hVal
  rw [if_pos hFormed] at hVal
  exact hVal

private lemma symEventValid_unformed {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {r j : Nat} {hj : j < (events r).length}
    (hVal : SymEventValid events keyOf gidSeed G r ⟨j, hj⟩)
    (hUnformed : (events r)[j].formed = false) :
    ∀ t, (events r)[j].block.id = termToNat (.hash t) →
      .hash t ∈ publishedBefore events keyOf gidSeed G r j := by
  dsimp only [SymEventValid] at hVal
  change (if (events r)[j].formed = true then _ else _) at hVal
  rw [if_neg (by simp [hUnformed])] at hVal
  exact hVal

open Classical in
/-- (i) Derived `ChainOrderOn Adm (traceLog events) G`. -/
theorem sym_chainOrderOn {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {events : Nat → List SymEvent}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed keyOf gidSeed G B)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed G r k) :
    ChainOrderOn Adm (traceLog events) G := by
  intro r B C hrB hAdmB _hSC hC hPrev
  by_cases hCG : C = G
  · subst hCG; exact Or.inl rfl
  have hAdmC : Adm C := hC.resolve_left hCG
  obtain ⟨idT_B, hFB⟩ := hAdm hAdmB
  obtain ⟨idT_C, hFC⟩ := hAdm hAdmC
  cases hFB with
  | genesis hGPrev _ =>
    rw [hPrev] at hGPrev
    cases hGPrev
  | @step P _ pIdT hFP hBPrev hBId =>
    have hPId : P.id = C.id := by
      rw [hPrev] at hBPrev
      exact Option.some.inj hBPrev.symm
    obtain ⟨rfl, rfl⟩ := symFormedTerm_id_inj hFP hFC hPId
    set parentSig := SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)
    set idT_B := SymTerm.hash (blockPreimage B parentSig)
    have hExR : ∃ r', ∃ k : Fin (events r').length, (events r')[k].block = B :=
      ⟨r, mem_traceLog_iff.mp hrB⟩
    let r₁ := Nat.find hExR
    have hr₁_le : r₁ ≤ r := Nat.find_min' hExR (mem_traceLog_iff.mp hrB)
    have hExK : ∃ k : Nat, ∃ hk : k < (events r₁).length, (events r₁)[k].block = B := by
      obtain ⟨⟨k, hk⟩, heq⟩ := Nat.find_spec hExR
      exact ⟨k, hk, heq⟩
    let k₁ := Nat.find hExK
    obtain ⟨hk₁, hk₁_block⟩ := Nat.find_spec hExK
    let pub₁ := publishedBefore events keyOf gidSeed G r₁ k₁
    have hidT_not_mem : idT_B ∉ pub₁ := by
      intro hMem
      rcases hMem with hInit | ⟨r', hr'lt, ev', hev', hPub'⟩ | ⟨ev', hev', hPub'⟩
      · rcases hInit with h1 | h2
        · simp [idT_B, genesisPreimage, blockPreimage] at h1
        · simp [idT_B] at h2
      · rcases hPub' with ⟨hHash', hEq'⟩ | hSig'
        · have hFormed' : ev'.formed = true := by
            cases hf : ev'.formed
            · simp [SymEvent.idTerm, hf, IsHashTerm] at hHash'
            · rfl
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hev'
          have hVal' := symEventValid_formed (hValidEv r' ⟨j, hj⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r')[j].block (events r')[j].parentSig := by
            simpa [idT_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', _, hCh, hKi⟩ := blockPreimage_eq_fields hIdTermEq
          have hIdEq : B.id = (events r')[j].block.id := by
            rw [hBId, hVal'.1, ← hEq']
          have hBlkEq : (events r')[j].block = B :=
            (block_eq_of_fields hSlot hHeight hPrev' hIdEq hCh hKi).symm
          exact Nat.find_min hExR hr'lt ⟨⟨j, hj⟩, hBlkEq⟩
        · simp [idT_B, SymEvent.sigTerm] at hSig'
      · rcases hPub' with ⟨hHash', hEq'⟩ | hSig'
        · have hFormed' : ev'.formed = true := by
            cases hf : ev'.formed
            · simp [SymEvent.idTerm, hf, IsHashTerm] at hHash'
            · rfl
          obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hev'
          rw [List.length_take] at hjTake
          have hjLtK : j < k₁ := lt_of_lt_of_le hjTake (Nat.min_le_left _ _)
          have hjLtLen : j < (events r₁).length := lt_trans hjLtK hk₁
          have hEvEq : (events r₁)[j] = ev' := by
            rw [← hjEq, List.getElem_take]
          subst hEvEq
          have hVal' := symEventValid_formed (hValidEv r₁ ⟨j, hjLtLen⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r₁)[j].block (events r₁)[j].parentSig := by
            simpa [idT_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', _, hCh, hKi⟩ := blockPreimage_eq_fields hIdTermEq
          have hIdEq : B.id = (events r₁)[j].block.id := by
            rw [hBId, hVal'.1, ← hEq']
          have hBlkEq : (events r₁)[j].block = B :=
            (block_eq_of_fields hSlot hHeight hPrev' hIdEq hCh hKi).symm
          exact Nat.find_min hExK hjLtK ⟨hjLtLen, hBlkEq⟩
        · simp [idT_B, SymEvent.sigTerm] at hSig'
    have hFormed₁ : (events r₁)[k₁].formed = true := by
      cases hf : (events r₁)[k₁].formed
      · exfalso
        have hVal₁ := symEventValid_unformed (hValidEv r₁ ⟨k₁, hk₁⟩) hf
        have hBId' : (events r₁)[k₁].block.id = termToNat (.hash (blockPreimage B parentSig)) := by
          rw [hk₁_block]; exact hBId
        exact hidT_not_mem (hVal₁ (blockPreimage B parentSig) hBId')
      · rfl
    have hVal₁ := symEventValid_formed (hValidEv r₁ ⟨k₁, hk₁⟩) hFormed₁
    have hDerId : Derivable pub₁ idT_B := by
      have hIdEq : (events r₁)[k₁].idTerm = idT_B := by
        apply termToNat_injective
        rw [← hVal₁.1, hk₁_block, hBId]
      rw [← hIdEq]
      exact hVal₁.2
    have hPubAtom := @publishedBefore_atomic events keyOf gidSeed G r₁ k₁
    have hDerPre : Derivable pub₁ (blockPreimage B parentSig) :=
      (derivable_hash_cases hPubAtom hDerId).resolve_left hidT_not_mem
    have hDerParentSig : Derivable pub₁ parentSig := by
      have h1 := (derivable_pair_elim hPubAtom hDerPre).2
      have h2 := (derivable_pair_elim hPubAtom h1).2
      have h3 := (derivable_pair_elim hPubAtom h2).2
      have h4 := (derivable_pair_elim hPubAtom h3).2
      exact (derivable_pair_elim hPubAtom h4).1
    have hParentSigMem : parentSig ∈ pub₁ :=
      derivable_sig_mem hPubAtom hDerParentSig
    have hParentSigNotInit : parentSig ∉ initialPub keyOf gidSeed G := by
      intro hInit
      rcases hInit with h1 | h2
      · simp [parentSig] at h1
      · simp only [parentSig, SymTerm.sig.injEq] at h2
        obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields h2.2.2
        have hIdEq : P.id = G.id := by
          rw [symFormedTerm_id_eq hFP, hIdTEq, ← hG.2]
        exact hCG (block_eq_of_fields hSlot hHeight hPrev' hIdEq hCh hKi)
    have hFindEv : ∃ r_P ≤ r₁, ∃ j_P : Nat, ∃ hj_P : j_P < (events r_P).length,
        parentSig ∈ eventPub (events r_P)[j_P] := by
      rcases hParentSigMem with hInit | ⟨r', hr'lt, ev', hev', hPub'⟩ | ⟨ev', hev', hPub'⟩
      · exact absurd hInit hParentSigNotInit
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hev'
        exact ⟨r', Nat.le_of_lt hr'lt, j, hj, hPub'⟩
      · obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hev'
        rw [List.length_take] at hjTake
        have hjLt : j < (events r₁).length := lt_of_lt_of_le hjTake (Nat.min_le_right _ _)
        rw [← hjEq, List.getElem_take] at hPub'
        exact ⟨r₁, le_rfl, j, hjLt, hPub'⟩
    obtain ⟨r_P, hr_P_le, j_P, hj_P, hPubP⟩ := hFindEv
    rcases hPubP with ⟨_, hEqHash⟩ | hEqSig
    · exfalso
      cases hf : (events r_P)[j_P].formed
      · simp only [parentSig, SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hEqHash
        cases hEqHash
      · simp only [parentSig, SymEvent.idTerm, hf, ↓reduceIte] at hEqHash
        cases hEqHash
    · simp only [parentSig, SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields hEqSig.2.2
      have hpIdTHash : IsHashTerm pIdT := symFormedTerm_isHash hFP
      have hFormedP : (events r_P)[j_P].formed = true := by
        cases hf : (events r_P)[j_P].formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          rw [hIdTEq] at hpIdTHash
          simp [IsHashTerm] at hpIdTHash
        · rfl
      have hValP := symEventValid_formed (hValidEv r_P ⟨j_P, hj_P⟩) hFormedP
      have hIdEq : (events r_P)[j_P].block.id = P.id := by
        rw [hValP.1, ← hIdTEq, ← symFormedTerm_id_eq hFP]
      have hBlkEq : (events r_P)[j_P].block = P :=
        block_eq_of_fields hSlot.symm hHeight.symm hPrev'.symm hIdEq hCh.symm hKi.symm
      exact Or.inr ⟨r_P, le_trans hr_P_le hr₁_le, mem_traceLog_iff.mpr ⟨⟨j_P, hj_P⟩, hBlkEq⟩⟩

/-- (iii) Derived `hbridge` (non-genesis):
a verifying signature derivable at `R` was logged by `R`. -/
theorem sym_hbridge_nonGen {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed : Nat} {G : Block} {R : Nat}
    (hG : G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed G r k)
    ⦃B : Block⦄ (hSym : SymSignedAtNonGen keyOf events gidSeed G R B) :
    ∃ r ≤ R, B ∈ traceLog events r := by
  rcases hSym with ⟨hBG, idT, s, hIsHash, hBId, hDer, hs⟩
  subst hs
  have hsMem : SymTerm.sig (keyOf B).1 (keyOf B).2 (blockMsg B idT) ∈
      publishedBy events keyOf gidSeed G R :=
    derivable_sig_mem (@publishedBy_atomic events keyOf gidSeed G R) hDer
  have hsNotInit : SymTerm.sig (keyOf B).1 (keyOf B).2 (blockMsg B idT) ∉
      initialPub keyOf gidSeed G := by
    intro hInit
    rcases hInit with h1 | h2
    · simp at h1
    · simp only [SymTerm.sig.injEq] at h2
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields h2.2.2
      have hIdEq : B.id = G.id := by
        rw [hBId, hIdTEq, ← hG]
      exact hBG (block_eq_of_fields hSlot hHeight hPrev hIdEq hCh hKi)
  rcases hsMem with hInit | ⟨r, hrR, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · rcases hPub with ⟨_, hEqHash⟩ | hEqSig
    · exfalso
      cases hf : ev.formed <;> simp [SymEvent.idTerm, hf] at hEqHash
    · simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields hEqSig.2.2
      have hFormed : ev.formed = true := by
        cases hf : ev.formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          rw [hIdTEq] at hIsHash
          simp [IsHashTerm] at hIsHash
        · rfl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
      have hVal := symEventValid_formed (hValidEv r ⟨k, hk⟩) hFormed
      have hIdEq : B.id = (events r)[k].block.id := by
        rw [hBId, hIdTEq, ← hVal.1]
      have hBlkEq : B = (events r)[k].block :=
        block_eq_of_fields hSlot hHeight hPrev hIdEq hCh hKi
      exact ⟨r, hrR, mem_traceLog_iff.mpr ⟨⟨k, hk⟩, hBlkEq.symm⟩⟩

/-- Derived `AvailableAt` from `SymSignedAtNonGen` (or `B = G`). -/
theorem sym_availableAt_of_signedAt {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed : Nat} {G : Block} {R : Nat}
    (hG : G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed G r k)
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen keyOf events gidSeed G R B) :
    AvailableAt (traceLog events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym_hbridge_nonGen hG hValidEv hSym)

end DerivedCrypto

end MoltPetit.Model
