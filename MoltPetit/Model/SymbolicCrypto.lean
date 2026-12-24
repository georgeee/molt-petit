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
  | sig i₁ j₁ m₁ ρ₁ ihm =>
    intro t₂ h
    cases t₂ <;> simp only [termToNat, Nat.pair_eq_pair] at h ⊢
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, hi, hj, hm, hrho⟩
      rw [hi, hj, ihm hm, hrho]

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
    | sig i j m ρ =>
      have hm_le : termToNat m ≤ Nat.pair (termToNat m) ρ := left_le_pair (termToNat m) ρ
      have hj_le : termToNat m ≤ Nat.pair j (Nat.pair (termToNat m) ρ) :=
        le_trans hm_le (right_le_pair j _)
      have hi_le : termToNat m ≤ Nat.pair i (Nat.pair j (Nat.pair (termToNat m) ρ)) :=
        le_trans hj_le (right_le_pair i _)
      have hlt : termToNat m < Nat.pair 5 (Nat.pair i (Nat.pair j (Nat.pair (termToNat m) ρ))) :=
        lt_of_le_of_lt hi_le (right_lt_pair_of_pos (by decide) _)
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
  | .nat _       => True
  | .none        => True
  | .some t      => DerivableInv pub t
  | .pair a b    => DerivableInv pub a ∧ DerivableInv pub b
  | .hash t      => .hash t ∈ pub ∨ DerivableInv pub t
  | .sig i j m ρ => .sig i j m ρ ∈ pub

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
    | sig _ _ _ _ => exact hx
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
  | sig _ _ _ _ => exact Derivable.pub h

/-- ROM lemma: a hash output is derivable only if its preimage is derivable or in `pub`. -/
theorem derivable_hash_cases {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {t : SymTerm} (h : Derivable pub (.hash t)) :
    .hash t ∈ pub ∨ Derivable pub t := by
  rcases derivable_inv hPub h with hmem | hinv
  · exact Or.inl hmem
  · exact Or.inr (derivable_inv_sound hinv)

/-- EUF-CMA lemma: a signature term is derivable only if it is already in `pub`. -/
theorem derivable_sig_mem {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {i j : Nat} {m : SymTerm} {ρ : Nat} (h : Derivable pub (.sig i j m ρ)) :
    SymTerm.sig i j m ρ ∈ pub :=
  derivable_inv hPub h

/-- Pair-projection lemmas (for decomposing `blockPreimage`). -/
theorem derivable_pair_elim {pub : Set SymTerm} (hPub : ∀ t ∈ pub, IsHashOrSig t)
    {a b : SymTerm} (h : Derivable pub (.pair a b)) :
    Derivable pub a ∧ Derivable pub b :=
  let hinv := derivable_inv hPub h
  ⟨derivable_inv_sound hinv.1, derivable_inv_sound hinv.2⟩

theorem initialPub_atomic {keyOf : Block → Nat × Nat} {gidSeed gRand : Nat} {G : Block} :
    ∀ t ∈ initialPub keyOf gidSeed gRand G, IsHashOrSig t := by
  intro t ht
  rcases ht with rfl | rfl <;> simp [IsHashOrSig]

theorem eventPub_atomic {ev : SymEvent} :
    ∀ t ∈ eventPub ev, IsHashOrSig t := by
  intro t ht
  rcases ht with rfl
  simp [SymEvent.sigTerm, IsHashOrSig]

theorem publishedBefore_atomic {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {r k : Nat} :
    ∀ t ∈ publishedBefore events keyOf gidSeed gRand G r k, IsHashOrSig t := by
  intro t ht
  rcases ht with hInit | ⟨r', _, ev, _, hev⟩ | ⟨ev, _, hev⟩
  · exact initialPub_atomic t hInit
  · exact eventPub_atomic t hev
  · exact eventPub_atomic t hev

theorem publishedBy_atomic {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {R : Nat} :
    ∀ t ∈ publishedBy events keyOf gidSeed gRand G R, IsHashOrSig t := by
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
  | step _ _ _ hId => exact hId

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
    | step _ _ _ _ =>
      simp [genesisPreimage, blockPreimage] at hIdT
  | step _ _ _ _ =>
    cases hF' with
    | genesis _ _ =>
      simp [genesisPreimage, blockPreimage] at hIdT
    | step _ _ _ _ =>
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

lemma eventSignsBlock_unique {keyOf : Block → Nat × Nat} {ev : SymEvent} {B₁ B₂ : Block}
    (h₁ : EventSignsBlock keyOf ev B₁) (h₂ : EventSignsBlock keyOf ev B₂) : B₁ = B₂ := by
  rcases h₁ with ⟨_, pSig₁, hId₁, hDig₁⟩
  rcases h₂ with ⟨_, pSig₂, hId₂, hDig₂⟩
  have hBId : B₁.id = B₂.id := Option.some.inj (hDig₁.symm.trans hDig₂)
  have hT := termToNat_injective (hId₁.symm.trans (hBId.trans hId₂))
  simp only [SymTerm.hash.injEq] at hT
  obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields hT
  exact block_eq_of_fields hSlot hHeight hPrev hBId hCh hKi

lemma eventBlock?_eq_some_iff {keyOf : Block → Nat × Nat} {ev : SymEvent} {B : Block} :
    eventBlock? keyOf ev = Option.some B ↔ EventSignsBlock keyOf ev B := by
  classical
  dsimp only [eventBlock?]
  split_ifs with hEx
  · constructor
    · intro hEq
      injection hEq with hEq
      rw [← hEq]
      exact Classical.choose_spec hEx
    · intro hB
      exact congrArg Option.some (eventSignsBlock_unique (Classical.choose_spec hEx) hB)
  · constructor
    · intro h
      cases h
    · intro hB
      exact absurd ⟨B, hB⟩ hEx

lemma mem_traceLog_iff {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {r : Nat} {B : Block} :
    B ∈ traceLog keyOf events r ↔
      ∃ k : Fin (events r).length, EventSignsBlock keyOf (events r)[k] B := by
  classical
  simp only [traceLog, List.mem_toFinset, List.mem_filterMap, eventBlock?_eq_some_iff]
  constructor
  · rintro ⟨ev, hev, hSigns⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, hSigns⟩
  · rintro ⟨k, hSigns⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hSigns⟩

private lemma sym_signed_digest_derivable
    {Adm : Block → Prop} {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block}
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (hPreKnow : HashPreimageKnowledge Adm events keyOf gidSeed gRand G)
    {r : Nat} {k : Fin (events r).length} {B : Block} {t : SymTerm}
    (hAdmB : Adm B) (hFB : SymFormedTerm keyOf gidSeed G B (.hash t))
    (hDig : msgDigest (events r)[k].msg = Option.some (termToNat (.hash t))) :
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t) := by
  cases hm : (events r)[k].msg with
  | nat v =>
    simp only [msgDigest, hm, Option.some.injEq] at hDig
    exact hPreKnow r k v t hm ⟨B, hAdmB, hFB⟩ hDig
  | hash t' =>
    simp only [msgDigest, hm, Option.some.injEq] at hDig
    have htEq : t' = t := SymTerm.hash.inj (termToNat_injective hDig)
    subst htEq
    have hVal := hValidEv r k
    dsimp only [SymEventValid] at hVal
    rw [hm] at hVal
    exact hVal
  | none => rw [hm] at hDig; cases hDig
  | some _ => rw [hm] at hDig; cases hDig
  | pair _ _ => rw [hm] at hDig; cases hDig
  | sig _ _ _ _ => rw [hm] at hDig; cases hDig

open Classical in
/-- (i) Derived `ChainOrderOn Adm (traceLog keyOf events) G`. -/
theorem sym_chainOrderOn {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {events : Nat → List SymEvent}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed keyOf gidSeed G B)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (hPreKnow : HashPreimageKnowledge Adm events keyOf gidSeed gRand G) :
    ChainOrderOn Adm (traceLog keyOf events) G := by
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
  | @step P _ pIdT pMsg ρP hFP hpMsgDig hBPrev hBId =>
    have hPId : P.id = C.id := by
      rw [hPrev] at hBPrev
      exact Option.some.inj hBPrev.symm
    obtain ⟨rfl, rfl⟩ := symFormedTerm_id_inj hFP hFC hPId
    set parentSig := SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP
    set pre_B := blockPreimage B parentSig
    set idT_B := SymTerm.hash pre_B
    obtain ⟨k₁, hk₁_signs⟩ := mem_traceLog_iff.mp hrB
    rcases hk₁_signs with ⟨_, pSig₁, hBId₁, hDig₁⟩
    let pub₁ := publishedBefore events keyOf gidSeed gRand G r k₁.val
    have hDigPre : msgDigest (events r)[k₁].msg = Option.some (termToNat (.hash pre_B)) := by
      rw [hDig₁, hBId]
    have hFB' : SymFormedTerm keyOf gidSeed G B (.hash pre_B) :=
      SymFormedTerm.step hFP hpMsgDig hBPrev hBId
    have hDerId : Derivable pub₁ idT_B :=
      sym_signed_digest_derivable hValidEv hPreKnow hAdmB hFB' hDigPre
    have hidT_not_mem : idT_B ∉ pub₁ := by
      intro hMem
      rcases hMem with hInit | ⟨r', _, ev', _, hPub'⟩ | ⟨ev', _, hPub'⟩
      · rcases hInit with h1 | h2
        · simp [idT_B, pre_B, genesisPreimage, blockPreimage] at h1
        · simp [idT_B] at h2
      · change idT_B = ev'.sigTerm at hPub'
        simp [idT_B, SymEvent.sigTerm] at hPub'
      · change idT_B = ev'.sigTerm at hPub'
        simp [idT_B, SymEvent.sigTerm] at hPub'
    have hPubAtom := @publishedBefore_atomic events keyOf gidSeed gRand G r k₁.val
    have hDerPre : Derivable pub₁ pre_B :=
      (derivable_hash_cases hPubAtom hDerId).resolve_left hidT_not_mem
    have hDerParentSig : Derivable pub₁ parentSig := by
      have h1 := (derivable_pair_elim hPubAtom hDerPre).2
      have h2 := (derivable_pair_elim hPubAtom h1).2
      have h3 := (derivable_pair_elim hPubAtom h2).2
      have h4 := (derivable_pair_elim hPubAtom h3).2
      exact (derivable_pair_elim hPubAtom h4).1
    have hParentSigMem : parentSig ∈ pub₁ :=
      derivable_sig_mem hPubAtom hDerParentSig
    have hParentSigNotInit : parentSig ∉ initialPub keyOf gidSeed gRand G := by
      intro hInit
      rcases hInit with h1 | h2
      · simp [parentSig] at h1
      · simp only [parentSig, SymTerm.sig.injEq] at h2
        have hpMsgEq : pMsg = SymTerm.hash (genesisPreimage gidSeed G) := h2.2.2.1
        have hPIdG : P.id = G.id := by
          have h1' := hpMsgDig
          rw [hpMsgEq, msgDigest, Option.some.injEq] at h1'
          rw [← h1', hG.2]
        have hFG : SymFormedTerm keyOf gidSeed G G (.hash (genesisPreimage gidSeed G)) :=
          SymFormedTerm.genesis hG.1 hG.2
        exact hCG (symFormedTerm_id_inj hFP hFG hPIdG).1
    have hFindEv : ∃ r_P ≤ r, ∃ j_P : Nat, ∃ hj_P : j_P < (events r_P).length,
        parentSig ∈ eventPub (events r_P)[j_P] := by
      rcases hParentSigMem with hInit | ⟨r', hr'lt, ev', hev', hPub'⟩ | ⟨ev', hev', hPub'⟩
      · exact absurd hInit hParentSigNotInit
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hev'
        exact ⟨r', Nat.le_of_lt hr'lt, j, hj, hPub'⟩
      · obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hev'
        rw [List.length_take] at hjTake
        have hjLt : j < (events r).length := lt_of_lt_of_le hjTake (Nat.min_le_right _ _)
        rw [← hjEq, List.getElem_take] at hPub'
        exact ⟨r, le_rfl, j, hjLt, hPub'⟩
    obtain ⟨r_P, hr_P_le, j_P, hj_P, hPubP⟩ := hFindEv
    change parentSig = (events r_P)[j_P].sigTerm at hPubP
    simp only [parentSig, SymEvent.sigTerm, SymTerm.sig.injEq] at hPubP
    obtain ⟨hKey1, hKey2, hpMsgEv, _⟩ := hPubP
    have hKeyEv : (events r_P)[j_P].key = keyOf P :=
      Prod.ext hKey1.symm hKey2.symm
    have hPSigPre : ∃ pSigP : SymTerm, P.id = termToNat (.hash (blockPreimage P pSigP)) := by
      cases hFP with
      | genesis _ _ => exact absurd rfl hCG
      | @step PP _ _ pMsgP ρPP _ _ _ hPPId =>
        exact ⟨SymTerm.sig (keyOf PP).1 (keyOf PP).2 pMsgP ρPP, hPPId⟩
    obtain ⟨pSigP, hpSigP⟩ := hPSigPre
    have hSignsP : EventSignsBlock keyOf (events r_P)[j_P] P :=
      ⟨hKeyEv, pSigP, hpSigP, by rw [← hpMsgEv]; exact hpMsgDig⟩
    exact Or.inr ⟨r_P, hr_P_le, mem_traceLog_iff.mpr ⟨⟨j_P, hj_P⟩, hSignsP⟩⟩

/-- (iii) Derived `hbridge` (non-genesis):
a verifying signature derivable at `R` was logged by `R`. -/
theorem sym_hbridge_nonGen {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R : Nat}
    (hG : G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    ⦃B : Block⦄ (hSym : SymSignedAtNonGen keyOf events gidSeed gRand G R B) :
    ∃ r ≤ R, B ∈ traceLog keyOf events r := by
  rcases hSym with ⟨_, pSig, msg, ρ, hBId, hDig, hDer⟩
  have hsMem : SymTerm.sig (keyOf B).1 (keyOf B).2 msg ρ ∈
      publishedBy events keyOf gidSeed gRand G R :=
    derivable_sig_mem (@publishedBy_atomic events keyOf gidSeed gRand G R) hDer
  have hsNotInit : SymTerm.sig (keyOf B).1 (keyOf B).2 msg ρ ∉
      initialPub keyOf gidSeed gRand G := by
    intro hInit
    rcases hInit with h1 | h2
    · simp at h1
    · simp only [SymTerm.sig.injEq] at h2
      have hMsgEq : msg = SymTerm.hash (genesisPreimage gidSeed G) := h2.2.2.1
      have hIdEq : B.id = G.id := by
        have h1' := hDig
        rw [hMsgEq, msgDigest, Option.some.injEq] at h1'
        rw [← h1', hG]
      have hPreEq := termToNat_injective (hBId.symm.trans (hIdEq.trans hG))
      simp [blockPreimage, genesisPreimage] at hPreEq
  rcases hsMem with hInit | ⟨r, hrR, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · change SymTerm.sig (keyOf B).1 (keyOf B).2 msg ρ = ev.sigTerm at hPub
    simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hPub
    obtain ⟨hKey1, hKey2, hMsgEv, _⟩ := hPub
    have hKeyEv : ev.key = keyOf B := Prod.ext hKey1.symm hKey2.symm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    have hSignsB : EventSignsBlock keyOf (events r)[k] B :=
      ⟨hKeyEv, pSig, hBId, by rw [← hMsgEv]; exact hDig⟩
    exact ⟨r, hrR, mem_traceLog_iff.mpr ⟨⟨k, hk⟩, hSignsB⟩⟩

/-- Derived `AvailableAt` from `SymSignedAtNonGen` (or `B = G`). -/
theorem sym_availableAt_of_signedAt {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R : Nat}
    (hG : G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen keyOf events gidSeed gRand G R B) :
    AvailableAt (traceLog keyOf events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym_hbridge_nonGen hG hSym)

end DerivedCrypto

end MoltPetit.Model
