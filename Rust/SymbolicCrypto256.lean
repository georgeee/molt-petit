import Spec.SymbolicCrypto256
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import Rust.Deployed
import Rust.SelectBase

/-!
# 256-bit Symbolic Crypto Proofs and Rust Deployment Bridges

Proves the 256-bit `(C1)` hash-injectivity projection (`sym256_id_inj` from
`ass:hash`), the Dolev-Yao derivations (`sym256_chainOrderOn`,
`sym256_hbridge_nonGen`, `sym256_availableAt_of_signedAt`), the Mode-3 unchained
hash injectivity lemma (`sym256_chainsIdInjective_of_hashed`, `lock_chainsIdInjective_of_256`),
and the Rust deployment / TS-state signature-holding bridges.

Here `(C1)` (`id_inj` / `ChainsIdInjective`) rests explicitly on `ass:hash`
(`Hash256InjOn h256 S`), while `(C2)` (`ChainOrderOn`) and `(C3)` (`hbridge` /
`AvailableAt`) are derived from `Derivable`, `SymEventValid256`, and check-time
signature holding.
-/

namespace MoltPetit.Model

section Helpers256

private lemma optNatTerm_injective256 : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_eq_fields256 {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective256 hPrev, hp, hCh, hKi⟩

private lemma genesisPreimage_eq_fields256 {gidSeed : Nat} {G G' : Block}
    (h : genesisPreimage gidSeed G = genesisPreimage gidSeed G') :
    G.slot = G'.slot ∧ G.height = G'.height ∧
    G.contentsHash = G'.contentsHash ∧ G.keyIndex = G'.keyIndex := by
  simp only [genesisPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, _, hSlot, hHeight, hCh, hKi⟩
  exact ⟨hSlot, hHeight, hCh, hKi⟩

private lemma blockMsg_eq_fields256 {B B' : Block} {idT idT' : SymTerm}
    (h : blockMsg B idT = blockMsg B' idT') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    idT = idT' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockMsg, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨hSlot, hHeight, hPrev, hIdT, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective256 hPrev, hIdT, hCh, hKi⟩

private lemma block_eq_of_fields256 {B B' : Block}
    (hSlot : B.slot = B'.slot) (hHeight : B.height = B'.height)
    (hPrev : B.prev = B'.prev) (hId : B.id = B'.id)
    (hCh : B.contentsHash = B'.contentsHash) (hKi : B.keyIndex = B'.keyIndex) :
    B = B' := by
  cases B; cases B'
  simp only at hSlot hHeight hPrev hId hCh hKi
  subst hSlot hHeight hPrev hId hCh hKi
  rfl

private theorem eventSignsBlock256_unique {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {keyOf : Block → Nat × Nat}
    {ev : SymEvent} {B B' : Block}
    (hB : EventSignsBlock256 h256 S keyOf ev B)
    (hB' : EventSignsBlock256 h256 S keyOf ev B') : B = B' := by
  rcases hB with ⟨_, pSig, hPreS, hBId, hDig⟩
  rcases hB' with ⟨_, pSig', hPreS', hBId', hDig'⟩
  have hIdEq : B.id = B'.id := by
    apply Option.some.inj
    rw [← hDig, hDig']
  have hHashEq : h256 (blockPreimage B pSig) = h256 (blockPreimage B' pSig') := by
    apply Rust.hashToNat_inj
    rw [← hBId, ← hBId', hIdEq]
  have hPreEq : blockPreimage B pSig = blockPreimage B' pSig' :=
    hInj hPreS hPreS' hHashEq
  obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields256 hPreEq
  exact block_eq_of_fields256 hSlot hHeight hPrev hIdEq hCh hKi

private lemma eventBlock256?_eq_some_iff {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {keyOf : Block → Nat × Nat} {ev : SymEvent} {B : Block} :
    eventBlock256? h256 S keyOf ev = Option.some B ↔ EventSignsBlock256 h256 S keyOf ev B := by
  classical
  dsimp only [eventBlock256?]
  split_ifs with h
  · constructor
    · intro hEq
      have hC : Classical.choose h = B := Option.some.inj hEq
      rw [← hC]
      exact Classical.choose_spec h
    · intro hSigns
      congr 1
      exact eventSignsBlock256_unique hInj (Classical.choose_spec h) hSigns
  · constructor
    · intro hEq; cases hEq
    · intro hSigns; exact absurd ⟨B, hSigns⟩ h

lemma mem_traceLog256_iff {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {keyOf : Block → Nat × Nat}
    {events : Nat → List SymEvent} {r : Nat} {B : Block} :
    B ∈ traceLog256 h256 S keyOf events r ↔
      ∃ k : Fin (events r).length, EventSignsBlock256 h256 S keyOf (events r)[k] B := by
  classical
  simp only [traceLog256, List.mem_toFinset, List.mem_filterMap, eventBlock256?_eq_some_iff hInj]
  constructor
  · rintro ⟨ev, hev, hSigns⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, hSigns⟩
  · rintro ⟨k, hSigns⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hSigns⟩

theorem derivable_mono {pub₁ pub₂ : Set SymTerm} (hSub : ∀ ⦃t⦄, t ∈ pub₁ → t ∈ pub₂)
    {t : SymTerm} (h : Derivable pub₁ t) : Derivable pub₂ t := by
  induction h with
  | pub hx => exact Derivable.pub (hSub hx)
  | nat v => exact Derivable.nat v
  | none => exact Derivable.none
  | some _ ih => exact Derivable.some ih
  | pair _ _ iha ihb => exact Derivable.pair iha ihb
  | fst _ ih => exact Derivable.fst ih
  | snd _ ih => exact Derivable.snd ih
  | unsome _ ih => exact Derivable.unsome ih
  | hash _ ih => exact Derivable.hash ih

theorem publishedBy_mono {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) :
    ∀ ⦃t : SymTerm⦄,
      publishedBy events keyOf gidSeed gRand G R₁ t →
      publishedBy events keyOf gidSeed gRand G R₂ t := by
  intro t ht
  rcases ht with hInit | ⟨r, hr, ev, hev, hpub⟩
  · exact Or.inl hInit
  · exact Or.inr ⟨r, le_trans hr hR, ev, hev, hpub⟩

end Helpers256

section DerivedCrypto256

private lemma symFormedTerm256_spec {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block} {idT : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) :
    ∃ pre ∈ S, idT = .hash pre ∧ B.id = Rust.hashToNat (h256 pre) := by
  cases hF with
  | genesis hS _ hId => exact ⟨genesisPreimage gidSeed G, hS, rfl, hId⟩
  | @step P B pIdT pMsg ρP _ _ hS _ hId =>
    exact ⟨blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP),
      hS, rfl, hId⟩

private lemma symFormedTerm256_isHash {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block} {idT : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) :
    IsHashTerm idT := by
  cases hF <;> simp [IsHashTerm]

/-- Injectivity of 256-bit formed blocks over `id`, resting on `Hash256InjOn h256 S` (`ass:hash`). -/
theorem symFormedTerm256_id_inj {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block}
    {B B' : Block} {idT idT' : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT)
    (hF' : SymFormedTerm256 h256 S keyOf gidSeed G B' idT')
    (hId : B.id = B'.id) : B = B' ∧ idT = idT' := by
  obtain ⟨pre, hPreS, hIdT, hBId⟩ := symFormedTerm256_spec hF
  obtain ⟨pre', hPreS', hIdT', hBId'⟩ := symFormedTerm256_spec hF'
  have hHashEq : h256 pre = h256 pre' := by
    apply Rust.hashToNat_inj
    rw [← hBId, ← hBId', hId]
  have hPreEq : pre = pre' := hInj hPreS hPreS' hHashEq
  have hIdTEq : idT = idT' := by rw [hIdT, hIdT', hPreEq]
  cases hF with
  | genesis _ _ _ =>
    cases hF' with
    | genesis _ _ _ => exact ⟨rfl, hIdTEq⟩
    | step _ _ _ _ _ => simp [genesisPreimage, blockPreimage] at hIdTEq
  | step _ _ _ _ _ =>
    cases hF' with
    | genesis _ _ _ => simp [genesisPreimage, blockPreimage] at hIdTEq
    | step _ _ _ _ _ =>
      simp only [SymTerm.hash.injEq] at hIdTEq
      obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields256 hIdTEq
      exact ⟨block_eq_of_fields256 hSlot hHeight hPrev hId hCh hKi, by rw [hIdTEq]⟩

/-- `(C1)` `id_inj` under 256-bit `h256`, resting on `Hash256InjOn h256 S` (`ass:hash`). -/
theorem sym256_id_inj {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (log : TimedLog) ⦃B B' : Block⦄
    (_hS : SignedEver log G B) (_hS' : SignedEver log G B')
    (hA : B = G ∨ Adm B) (hA' : B' = G ∨ Adm B') (hId : B.id = B'.id) : B = B' := by
  have hFB : SymFormed256 h256 S keyOf gidSeed G B := by
    rcases hA with rfl | hAB
    · exact ⟨_, SymFormedTerm256.genesis hGS hG.1 hG.2⟩
    · exact hAdm hAB
  have hFB' : SymFormed256 h256 S keyOf gidSeed G B' := by
    rcases hA' with rfl | hAB'
    · exact ⟨_, SymFormedTerm256.genesis hGS hG.1 hG.2⟩
    · exact hAdm hAB'
  obtain ⟨idT, hF⟩ := hFB
  obtain ⟨idT', hF'⟩ := hFB'
  exact (symFormedTerm256_id_inj hInj hF hF' hId).1

private lemma sym256_signed_digest_derivable
    {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block}
    (hOcc : ∀ r, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hInj : Hash256InjOn h256 S)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledge h256 S events keyOf gidSeed gRand G)
    {r : Nat} {k : Fin (events r).length} {t : SymTerm}
    (htS : t ∈ S)
    (hDig : msgDigest256 h256 (events r)[k].msg = Option.some (Rust.hashToNat (h256 t))) :
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t) := by
  cases hm : (events r)[k].msg with
  | nat v =>
    simp only [msgDigest256, hm, Option.some.injEq] at hDig
    exact h256Pre r k v t hm htS hDig
  | hash t' =>
    simp only [msgDigest256, hm, Option.some.injEq] at hDig
    have ht'S : t' ∈ S := hOcc r (events r)[k] (List.getElem_mem k.isLt) t' hm
    have htEq : t' = t := hInj ht'S htS (Rust.hashToNat_inj hDig)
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
/-- If formed block `B` is logged at `r` and points to formed parent `C` (or `G`),
then `C` is available in `traceLog256` by `r`. -/
theorem sym256_parent_signed {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledge h256 S events keyOf gidSeed gRand G)
    ⦃r : Nat⦄ ⦃B C : Block⦄
    (hrB : B ∈ traceLog256 h256 S keyOf events r)
    (hAdmB : Adm B)
    (hC : C = G ∨ Adm C)
    (hPrev : B.prev = some C.id) :
    AvailableAt (traceLog256 h256 S keyOf events) G C r := by
  by_cases hCG : C = G
  · subst hCG; exact Or.inl rfl
  have hAdmC : Adm C := hC.resolve_left hCG
  obtain ⟨idT_B, hFB⟩ := hAdm hAdmB
  obtain ⟨idT_C, hFC⟩ := hAdm hAdmC
  cases hFB with
  | genesis _ hGPrev _ =>
    rw [hPrev] at hGPrev
    cases hGPrev
  | @step P _ pIdT pMsg ρP hFP hpMsgDig hPreInS hBPrev hBId =>
    have hPId : P.id = C.id := by
      rw [hPrev] at hBPrev
      exact Option.some.inj hBPrev.symm
    obtain ⟨rfl, rfl⟩ := symFormedTerm256_id_inj hInj hFP hFC hPId
    set parentSig := SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP
    set pre_B := blockPreimage B parentSig
    set idT_B := SymTerm.hash pre_B
    obtain ⟨k₁, hk₁_signs⟩ := (mem_traceLog256_iff hInj).mp hrB
    rcases hk₁_signs with ⟨_, pSig₁, _, hBId₁, hDig₁⟩
    let pub₁ := publishedBefore events keyOf gidSeed gRand G r k₁.val
    have hDigPre : msgDigest256 h256 (events r)[k₁].msg = Option.some (Rust.hashToNat (h256 pre_B)) := by
      rw [hDig₁, hBId]
    have hDerId : Derivable pub₁ idT_B :=
      sym256_signed_digest_derivable hOcc hInj hValidEv h256Pre hPreInS hDigPre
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
          rw [hpMsgEq, msgDigest256, Option.some.injEq] at h1'
          rw [← h1', hG.2]
        have hFG : SymFormedTerm256 h256 S keyOf gidSeed G G _ :=
          SymFormedTerm256.genesis hGS hG.1 hG.2
        exact hCG (symFormedTerm256_id_inj hInj hFP hFG hPIdG).1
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
    have hPSigPre : ∃ pSigP : SymTerm,
        blockPreimage P pSigP ∈ S ∧ P.id = Rust.hashToNat (h256 (blockPreimage P pSigP)) := by
      cases hFP with
      | genesis _ _ _ => exact absurd rfl hCG
      | @step PP _ _ pMsgP ρPP _ _ hPPreS _ hPPId =>
        exact ⟨SymTerm.sig (keyOf PP).1 (keyOf PP).2 pMsgP ρPP, hPPreS, hPPId⟩
    obtain ⟨pSigP, hpSigS, hpSigP⟩ := hPSigPre
    have hSignsP : EventSignsBlock256 h256 S keyOf (events r_P)[j_P] P :=
      ⟨hKeyEv, pSigP, hpSigS, hpSigP, by rw [← hpMsgEv]; exact hpMsgDig⟩
    exact Or.inr ⟨r_P, hr_P_le, (mem_traceLog256_iff hInj).mpr ⟨⟨j_P, hj_P⟩, hSignsP⟩⟩

/-- `(C2)` Derived `ChainOrderOn Adm (traceLog256 h256 S keyOf events) G` under 256-bit `h256`. -/
theorem sym256_chainOrderOn {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledge h256 S events keyOf gidSeed gRand G) :
    ChainOrderOn Adm (traceLog256 h256 S keyOf events) G :=
  fun _ _ _ hrB hAdmB _ hC hPrev =>
    sym256_parent_signed hInj hOcc hGS hG hAdm hValidEv h256Pre hrB hAdmB hC hPrev

/-- `(C3)` Derived `hbridge` (non-genesis) under 256-bit `h256`:
a verifying signature derivable at `R` was logged by `R`. -/
theorem sym256_hbridge_nonGen {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R : Nat}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    ⦃B : Block⦄ (hSym : SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R B) :
    ∃ r ≤ R, B ∈ traceLog256 h256 S keyOf events r := by
  rcases hSym with ⟨_, pSig, msg, ρ, hPreS, hBId, hDig, hDer⟩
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
        rw [hMsgEq, msgDigest256, Option.some.injEq] at h1'
        rw [← h1', hG]
      have hPreEq := hInj hPreS hGS (Rust.hashToNat_inj (hBId.symm.trans (hIdEq.trans hG)))
      simp [blockPreimage, genesisPreimage] at hPreEq
  rcases hsMem with hInit | ⟨r, hrR, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · change SymTerm.sig (keyOf B).1 (keyOf B).2 msg ρ = ev.sigTerm at hPub
    simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hPub
    obtain ⟨hKey1, hKey2, hMsgEv, _⟩ := hPub
    have hKeyEv : ev.key = keyOf B := Prod.ext hKey1.symm hKey2.symm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    have hSignsB : EventSignsBlock256 h256 S keyOf (events r)[k] B :=
      ⟨hKeyEv, pSig, hPreS, hBId, by rw [← hMsgEv]; exact hDig⟩
    exact ⟨r, hrR, (mem_traceLog256_iff hInj).mpr ⟨⟨k, hk⟩, hSignsB⟩⟩

/-- `(C3)` Derived `AvailableAt` from `SymSignedAtNonGen256` (or `B = G`). -/
theorem sym256_availableAt_of_signedAt {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R : Nat}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R B) :
    AvailableAt (traceLog256 h256 S keyOf events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym256_hbridge_nonGen hInj hGS hG hSym)

private lemma symSignedAtNonGen256_of_mem_traceLog256
    {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R r : Nat}
    (hrR : r ≤ R) {X : Block} (hNeG : X ≠ G)
    (hrX : X ∈ traceLog256 h256 S keyOf events r) :
    SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R X := by
  obtain ⟨k, hKey, pSig, hPreS, hXId, hDig⟩ := (mem_traceLog256_iff hInj).mp hrX
  have hPub : SymEvent.sigTerm (events r)[k] ∈
      publishedBy events keyOf gidSeed gRand G R :=
    Or.inr ⟨r, hrR, (events r)[k], List.getElem_mem k.isLt, rfl⟩
  dsimp only [SymEvent.sigTerm] at hPub
  rw [hKey] at hPub
  exact ⟨hNeG, pSig, (events r)[k].msg, (events r)[k].rand, hPreS, hXId, hDig, Derivable.pub hPub⟩

open Classical in
private lemma sym256_availableAt_of_link_step
    {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledge h256 S events keyOf gidSeed gRand G)
    {c : Chain}
    (hAdj : ∀ ⦃k : Nat⦄ ⦃P B : Block⦄,
      blockAt? c k = some P → blockAt? c (k + 1) = some B → B.prev = some P.id)
    (hForm : ∀ X ∈ c, X ≠ G → SymFormed256 h256 S keyOf gidSeed G X)
    {R : Nat} :
    ∀ (d i : Nat) {B X : Block},
      blockAt? c i = some X →
      blockAt? c (i + d) = some B →
      AvailableAt (traceLog256 h256 S keyOf events) G B R →
      AvailableAt (traceLog256 h256 S keyOf events) G X R
  | 0, i, B, X, hX, hB, hAvail => by
    rw [Nat.add_zero] at hB
    rw [hX] at hB
    cases hB
    exact hAvail
  | d + 1, i, B, X, hX, hB, hAvail => by
    obtain ⟨Y, hY⟩ := exists_blockAt_of_le (show i + 1 ≤ i + (d + 1) by omega) hB
    have hB' : blockAt? c ((i + 1) + d) = some B := by
      rw [show i + (d + 1) = (i + 1) + d by omega] at hB
      exact hB
    have hAvailY := sym256_availableAt_of_link_step hInj hOcc hGS hG hValidEv h256Pre
      hAdj hForm d (i + 1) hY hB' hAvail
    have hPrev : Y.prev = some X.id := hAdj hX hY
    have hYNeG : Y ≠ G := by
      intro hEq
      rw [hEq, hG.1] at hPrev
      cases hPrev
    rcases hAvailY with rfl | ⟨r, hrR, hrY⟩
    · exact absurd rfl hYNeG
    · have hYMem : Y ∈ c := by
        have hY' := hY
        unfold blockAt? at hY'
        exact List.mem_of_getElem? hY'
      have hXMem : X ∈ c := by
        have hX' := hX
        unfold blockAt? at hX'
        exact List.mem_of_getElem? hX'
      have hAdmY : SymFormed256 h256 S keyOf gidSeed G Y :=
        hForm Y hYMem hYNeG
      have hAdmX : X = G ∨ SymFormed256 h256 S keyOf gidSeed G X :=
        if hXG : X = G then Or.inl hXG else Or.inr (hForm X hXMem hXG)
      have hAvailXr := sym256_parent_signed hInj hOcc hGS hG
        (fun _ h => h) hValidEv h256Pre hrY hAdmY hAdmX hPrev
      rcases hAvailXr with rfl | ⟨r', hr'r, hr'X⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', le_trans hr'r hrR, hr'X⟩

open Classical in
/-- Along a parent-linked chain of formed blocks, if block `B` at index `j` satisfies
`SymSignedAtNonGen256` at `R`, then every block `X` at index `i ≤ j` is `G` or
satisfies `SymSignedAtNonGen256` at `R`. -/
theorem sym256_chain_signedAt_before
    {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat}
    {gidSeed gRand : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledge h256 S events keyOf gidSeed gRand G)
    {c : Chain}
    (hPL : ParentLinked c)
    (hForm : ∀ X ∈ c, X ≠ G → SymFormed256 h256 S keyOf gidSeed G X)
    {R i j : Nat} {B X : Block}
    (hi : blockAt? c i = some X)
    (hj : blockAt? c j = some B)
    (hij : i ≤ j)
    (hSigB : SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R B) :
    X = G ∨ SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R X := by
  have hAdj : ∀ ⦃k : Nat⦄ ⦃P C : Block⦄,
      blockAt? c k = some P → blockAt? c (k + 1) = some C → C.prev = some P.id := by
    intro k P C hP hC
    obtain ⟨P', hP', hPrev⟩ := hPL hC
    rw [hP] at hP'
    cases hP'
    exact hPrev
  have hj' : blockAt? c (i + (j - i)) = some B := by
    rw [Nat.add_sub_cancel' hij]
    exact hj
  have hAvailB : AvailableAt (traceLog256 h256 S keyOf events) G B R :=
    Or.inr (sym256_hbridge_nonGen hInj hGS hG.2 hSigB)
  have hAvailX := sym256_availableAt_of_link_step hInj hOcc hGS hG hValidEv h256Pre
    hAdj hForm (j - i) i hi hj' hAvailB
  rcases hAvailX with rfl | ⟨r, hrR, hrX⟩
  · exact Or.inl rfl
  · by_cases hXG : X = G
    · exact Or.inl hXG
    · exact Or.inr (symSignedAtNonGen256_of_mem_traceLog256 hInj hrR hXG hrX)

/-- Derive `ChainOrderOn` from a `SymbolicExecution256`. -/
def SymbolicExecution256.toChainOrder {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G) :
    ChainOrderOn Adm (traceLog256 hexec.h256
      (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra) hexec.keyOf hexec.events) G :=
  sym256_chainOrderOn hexec.h256Inj
    (fun r ev hev t' ht' => Or.inr (Or.inl ⟨r, ev, hev, ht'⟩))
    (Or.inl rfl) hexec.hGFormed hexec.hAdm hexec.hValidEv hexec.h256Pre

/-- Bridge a `SymbolicExecution256` into `SigningExecutionOn`. -/
def SymbolicExecution256.toSigningExecutionOn {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G) :
    SigningExecutionOn Adm exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G where
  honest_once := by
    intro r r' B B' hB hB' hAdmB hAdmB' hSlot hUnexp hUnexp'
    obtain ⟨k, hkSigns⟩ := (mem_traceLog256_iff hexec.h256Inj).mp hB
    obtain ⟨k', hkSigns'⟩ := (mem_traceLog256_iff hexec.h256Inj).mp hB'
    have hCust := hexec.hCustody r k B hkSigns hAdmB
    have hCust' := hexec.hCustody r' k' B' hkSigns' hAdmB'
    have hHon : (hexec.events r)[k].honest = true := by
      rcases hCust with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · exact False.elim (hUnexp hExp)
    have hHon' : (hexec.events r')[k'].honest = true := by
      rcases hCust' with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · rw [hSlot] at hUnexp'
        exact False.elim (hUnexp' hExp)
    exact hexec.hHonOnce r r' k k' B B' hkSigns hkSigns' hAdmB hAdmB' hHon hHon' hSlot
  chain_order := hexec.toChainOrder
  id_inj := sym256_id_inj hexec.h256Inj (Or.inl rfl) hexec.hGFormed hexec.hAdm
    (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
      hexec.keyOf hexec.events)

private def SigningExecutionOn.weaken256 {Adm Signed : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningExecutionOn Adm exposed log G)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    SigningExecutionOn Signed exposed log G where
  honest_once _ _ _ _ hB hB' hSB hSB' hSlot hU hU' :=
    hexec.honest_once hB hB' (hSub hSB) (hSub hSB') hSlot hU hU'
  chain_order _ _ _ hB hSB hSC hC hPrev :=
    hexec.chain_order hB (hSub hSB) hSC (hC.elim Or.inl (fun h => Or.inr (hSub h))) hPrev
  id_inj _ _ hS hS' hB hB' hId :=
    hexec.id_inj hS hS' (hB.elim Or.inl (fun h => Or.inr (hSub h)))
      (hB'.elim Or.inl (fun h => Or.inr (hSub h))) hId

private def HonestClockOn.weaken256 {Adm Signed : Block → Prop} {σ : Nat} {exposed : Exposure}
    {log : TimedLog}
    (hClock : HonestClockOn Adm σ exposed log)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    HonestClockOn Signed σ exposed log :=
  fun _ _ hB hSig hU => hClock hB (hSub hSig) hU

/-- 256-bit symbolic certified agreement helper. -/
theorem sym256_exposure_certified_agreement_on
    {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧ s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
      quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
      G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
      G cl' c')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weaken256 (fun _ h => h.2))
    (hClock.weaken256 (fun _ h => h.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- 256-bit symbolic cross-time certified finality helper (by tip height). -/
theorem sym256_exposure_certified_finality_on
    {n σ δ_s ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events))
    (hLag : HonestLagOn Adm δ_s exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G)
    (hLagLt : δ_s < φ)
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {R R' : Nat}
    {cl cl' : CertClaim}
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧ s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip'.slot + 1 →
      quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hSigned : ∀ B ∈ s₁ :: srest,
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R' ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B ∧ Adm B)
      G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256
        (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R' B ∧ Adm B)
      G cl' c')
    (hHeightLe : sTip.height ≤ sTip'.height)
    {h : Nat}
    (hDeep : h + n ≤ sTip.height) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G B R' := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2 (hSigned' B hBs).1)
  exact exposure_certified_finality_on hn
    hexec.toSigningExecutionOn hClock hLag hLagLt hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    (fun B hB => (hSigned B hB).2) (fun B hB => (hSigned' B hB).2)
    hRecent hRecent'
    { valid := hc.valid, head := hc.head, tip := hc.tip,
      tail_eq := hc.tail_eq, len_eq := hc.len_eq,
      signed := fun B hB => (hc.signed B hB).imp id And.right }
    { valid := hc'.valid, head := hc'.head, tip := hc'.tip,
      tail_eq := hc'.tail_eq, len_eq := hc'.len_eq,
      signed := fun B hB => (hc'.signed B hB).imp id And.right }
    hAvail hAvail' hHeightLe hDeep

/-- 256-bit symbolic no-early-signing helper. -/
theorem sym256_exposure_no_early_signing_on
    {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G →
      SymSignedAtNonGen256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events hexec.gidSeed hexec.gRand G R B)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ traceLog256 hexec.h256
      (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra) hexec.keyOf hexec.events r) :
    B.slot ≤ r + ℓ := by
  have hAvail : ∀ X ∈ c, AvailableAt
      (traceLog256 hexec.h256 (OccPreimages256 hexec.events hexec.gidSeed G hexec.extra)
        hexec.keyOf hexec.events) G X R := fun X hX =>
    sym256_availableAt_of_signedAt hexec.h256Inj (Or.inl rfl) hexec.hGFormed.2
      (if hXG : X = G then Or.inl hXG else Or.inr (hSigned X hX hXG))
  exact exposure_no_early_signing_on hn hexec.toChainOrder hClock hBudget hL hL'
    hc hHead hAdm hAvail hB hBG hr

/-- Mode-3 unchained 256-bit hash injectivity lemma (assumption-equivalent to
`ChainsIdInjective` via `Hash256InjOn`). -/
theorem sym256_hashed_id_inj {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {gidSeed : Nat} {B B' : Block}
    (hB : SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B)
    (hB' : SymGenesisHashed256 h256 S gidSeed B' ∨ SymBlockHashed256 h256 S B')
    (hId : B.id = B'.id) : B = B' := by
  rcases hB with ⟨hSB, hPrevB, hIdB⟩ | ⟨pB, hSB, hIdB⟩ <;>
    rcases hB' with ⟨hSB', hPrevB', hIdB'⟩ | ⟨pB', hSB', hIdB'⟩
  · have hEq : genesisPreimage gidSeed B = genesisPreimage gidSeed B' :=
      hInj hSB hSB' (Rust.hashToNat_inj (by rw [← hIdB, ← hIdB', hId]))
    obtain ⟨hSlot, hHeight, hCh, hKi⟩ := genesisPreimage_eq_fields256 hEq
    exact block_eq_of_fields256 hSlot hHeight (by rw [hPrevB, hPrevB']) hId hCh hKi
  · have hEq : genesisPreimage gidSeed B = blockPreimage B' pB' :=
      hInj hSB hSB' (Rust.hashToNat_inj (by rw [← hIdB, ← hIdB', hId]))
    simp [genesisPreimage, blockPreimage] at hEq
  · have hEq : blockPreimage B pB = genesisPreimage gidSeed B' :=
      hInj hSB hSB' (Rust.hashToNat_inj (by rw [← hIdB, ← hIdB', hId]))
    simp [genesisPreimage, blockPreimage] at hEq
  · have hEq : blockPreimage B pB = blockPreimage B' pB' :=
      hInj hSB hSB' (Rust.hashToNat_inj (by rw [← hIdB, ← hIdB', hId]))
    obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields256 hEq
    exact block_eq_of_fields256 hSlot hHeight hPrev hId hCh hKi

theorem sym256_chainsIdInjective_of_hashed {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {gidSeed : Nat} {c c' : Chain}
    (hc : ∀ B ∈ c, SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B)
    (hc' : ∀ B ∈ c', SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B) :
    ChainsIdInjective c c' := by
  intro B B' hB hB' hId
  have h1 : SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B :=
    hB.elim (hc B) (hc' B)
  have h2 : SymGenesisHashed256 h256 S gidSeed B' ∨ SymBlockHashed256 h256 S B' :=
    hB'.elim (hc B') (hc' B')
  exact sym256_hashed_id_inj hInj h1 h2 hId

end DerivedCrypto256

end MoltPetit.Model

namespace Rust

open Aeneas Std Result MoltPetit.Model

/-- Project a `RustDeploySym256` configuration to a `SymbolicExecution256`. -/
def RustDeploySym256.toSymbolicExecution256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {G : molt_petit.Block} (cfg : RustDeploySym256 I crypto n G) :
    SymbolicExecution256 cfg.Adm cfg.exposed (toModelBlock G) where
  gidSeed := cfg.gidSeed
  gRand := cfg.gRand
  h256 := cfg.h256
  extra := cfg.extra
  keyOf := symKeyOf n.val
  events := cfg.events
  hGFormed := ⟨by change (toModelBlock G).prev = none; dsimp only [toModelBlock]; rw [cfg.hG256.1]; rfl,
    by change (toModelBlock G).id = _; dsimp only [toModelBlock]; exact congrArg hashToNat cfg.hG256.2⟩
  hAdm := cfg.hAdmFormed
  hValidEv := cfg.hValidEv
  h256Inj := cfg.h256InjOn
  h256Pre := cfg.h256PreKnow
  hCustody := cfg.hCustody
  hHonOnce := cfg.hHonOnce

lemma symSignedAtNonGen256_of_sigOn_held {C : Type} {I : molt_petit.Crypto C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I crypto n h256 sigOfHash)
    {b : molt_petit.Block} {s : molt_petit.Hash}
    (hFormed : SymFormed256 h256 S (symKeyOf n.val) gidSeed G (toModelBlock b))
    (hSig : SigOn I crypto n b s)
    (hNeG : toModelBlock b ≠ G)
    (hHeld : ∃ sT : SymTerm, sigOfHash s = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n.val) gidSeed gRand G R) sT) :
    SymSignedAtNonGen256 h256 S (symKeyOf n.val) events gidSeed gRand G R (toModelBlock b) := by
  obtain ⟨idT, hFT⟩ := hFormed
  have hPre : ∃ pSig : SymTerm,
      blockPreimage (toModelBlock b) pSig ∈ S ∧
      (toModelBlock b).id = hashToNat (h256 (blockPreimage (toModelBlock b) pSig)) := by
    cases hFT with
    | genesis _ _ _ => exact absurd rfl hNeG
    | @step P _ _ pMsgP ρP _ _ hPreS _ hId =>
      exact ⟨.sig (symKeyOf n.val P).1 (symKeyOf n.val P).2 pMsgP ρP, hPreS, hId⟩
  obtain ⟨pSig, hPreS, hBId⟩ := hPre
  have hbIdEq : b.id = h256 (blockPreimage (toModelBlock b) pSig) :=
    Rust.hashToNat_inj hBId
  obtain ⟨msg, ρ, hDig, hDec'⟩ := hVerify b s pSig hbIdEq hSig
  obtain ⟨sT, hDec, hDer⟩ := hHeld
  have hSTEq : sT = .sig (symKeyOf n.val (toModelBlock b)).1
      (symKeyOf n.val (toModelBlock b)).2 msg ρ := by
    rw [hDec] at hDec'
    exact Option.some.inj hDec'
  rw [hSTEq] at hDer
  exact ⟨hNeG, pSig, msg, ρ, hPreS, hBId, hDig, hDer⟩

lemma symSignedAtNonGen256_of_sigHist_held {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash) :
    ∀ (bs : List (molt_petit.Block × molt_petit.Hash)) (ps ts : molt_petit.Hash),
      SigHist I crypto n ps bs ts →
      (∀ B ∈ (bs.map Prod.fst).map toModelBlock, B ≠ G →
        SymFormed256 h256 S (symKeyOf n.val) gidSeed G B) →
      (∀ p ∈ bs, toModelBlock p.1 ≠ G →
        ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT ∧
          Derivable (publishedBy events (symKeyOf n.val) gidSeed gRand G R) sT) →
      ∀ B ∈ (bs.map Prod.fst).map toModelBlock, B ≠ G →
        SymSignedAtNonGen256 h256 S (symKeyOf n.val) events gidSeed gRand G R B
  | [], _, _, _, _, _, B, hB, _ => by simp at hB
  | (b, s) :: rest, ps, ts, hSigHist, hAdm, hHeld, B, hB, hNeG => by
    dsimp [SigHist] at hSigHist
    obtain ⟨hSig_b, _, hSig_rest⟩ := hSigHist
    simp only [List.map_cons, Prod.fst, List.mem_cons] at hB
    rcases hB with rfl | hB_rest
    · exact symSignedAtNonGen256_of_sigOn_held hVerify
        (hAdm (toModelBlock b) (by simp) hNeG) hSig_b hNeG (hHeld (b, s) (by simp) hNeG)
    · exact symSignedAtNonGen256_of_sigHist_held hVerify rest s ts hSig_rest
        (fun X hX hXNe => hAdm X (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hX) hXNe)
        (fun p hp => hHeld p (by simp [hp])) B hB_rest hNeG

lemma symSignedAtNonGen256_of_sigs_ok_held {C : Type} {I : molt_petit.Crypto C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I crypto n h256 sigOfHash) :
    ∀ (sc : molt_petit.SignedChain) {stripped : molt_petit.Chain},
      molt_petit.sigs_ok I n crypto sc = ok true →
      molt_petit.strip_sigs sc = ok stripped →
      (∀ B ∈ toModelChain stripped, B ≠ G →
        SymFormed256 h256 S (symKeyOf n.val) gidSeed G B) →
      SymHeldRustSuffixAt sigOfHash n.val events gidSeed gRand G R sc →
      ∀ B ∈ toModelChain stripped, B ≠ G →
        SymSignedAtNonGen256 h256 S (symKeyOf n.val) events gidSeed gRand G R B
  | .SNil, stripped, _, hstrip, _, _, B, hB, _ => by
    rw [molt_petit.strip_sigs] at hstrip
    injection hstrip with hstrip
    subst hstrip
    simp [toModelChain] at hB
  | .SCons b s tl, stripped, hsig, hstrip, hAdm, hHeld, B, hB, hNeG => by
    rw [molt_petit.sigs_ok] at hsig
    obtain ⟨i, hi, hsig⟩ := molt_petit.bind_inv hsig
    obtain ⟨key, hkey, hsig⟩ := molt_petit.bind_inv hsig
    obtain ⟨vb, hvb, hsig⟩ := molt_petit.bind_inv hsig
    split at hsig
    · rename_i hvbt
      rw [hvbt] at hvb
      rw [molt_petit.strip_sigs] at hstrip
      obtain ⟨st, hst, hstrip⟩ := molt_petit.bind_inv hstrip
      injection hstrip with hstrip
      subst hstrip
      rw [toModelChain_cons] at hB
      rcases List.mem_cons.mp hB with rfl | hBtl
      · exact symSignedAtNonGen256_of_sigOn_held hVerify
          (hAdm (toModelBlock b) (by simp [toModelChain_cons]) hNeG)
          ⟨i, key, hi, hkey, hvb⟩ hNeG (hHeld.1 hNeG)
      · exact symSignedAtNonGen256_of_sigs_ok_held hVerify tl hsig hst
          (fun X hX hXNe => hAdm X (by simp [toModelChain_cons, hX]) hXNe)
          hHeld.2 B hBtl hNeG
    · simp at hsig

lemma symHeldRustSuffixAt_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) :
    ∀ {sc : molt_petit.SignedChain},
      SymHeldRustSuffixAt sigOfHash n events gidSeed gRand G R₁ sc →
      SymHeldRustSuffixAt sigOfHash n events gidSeed gRand G R₂ sc
  | .SNil, _ => trivial
  | .SCons _ _ _, ⟨h1, h2⟩ =>
    ⟨fun hNeG => let ⟨sT, hDec, hDer⟩ := h1 hNeG;
        ⟨sT, hDec, derivable_mono (publishedBy_mono hR) hDer⟩,
      symHeldRustSuffixAt_mono hR h2⟩

lemma symHeldRustChainAt_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) {bs : List (molt_petit.Block × molt_petit.Hash)}
    {sc : molt_petit.SignedChain}
    (h : SymHeldRustChainAt sigOfHash n events gidSeed gRand G R₁ bs sc) :
    SymHeldRustChainAt sigOfHash n events gidSeed gRand G R₂ bs sc :=
  ⟨fun p hp hNeG =>
    let ⟨sT, hDec, hDer⟩ := h.1 p hp hNeG
    ⟨sT, hDec, derivable_mono (publishedBy_mono hR) hDer⟩,
   symHeldRustSuffixAt_mono hR h.2⟩

private lemma sigOfHash_natToHash256_of_tsSigOn {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {sigOfHash : molt_petit.Hash → Option SymTerm} {gidSeed gRand : Nat}
    {n : Nat} {events : Nat → List SymEvent} {G : MoltPetit.Model.Block} {R : Nat}
    {B : MoltPetit.Model.Block} {sig : MoltPetit.RawSignature}
    (hBNeG : B ≠ G)
    (hAdmB : SymFormed256 h256 S (symKeyOf n) gidSeed G B)
    (hSigOn : TSSigOn n (tsSymSigOps256 h256 sigOfHash) B sig)
    (hHeld : ∃ sT : SymTerm,
      0 ≤ sig ∧ sig.toNat < 2 ^ 256 ∧
      sigOfHash (natToHash256 sig.toNat) = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed gRand G R) sT) :
    SymSignedAtNonGen256 h256 S (symKeyOf n) events gidSeed gRand G R B := by
  obtain ⟨idT_B, hFB⟩ := hAdmB
  have hPre : ∃ pSig : SymTerm,
      blockPreimage B pSig ∈ S ∧ B.id = hashToNat (h256 (blockPreimage B pSig)) := by
    cases hFB with
    | genesis _ _ _ => exact absurd rfl hBNeG
    | @step P _ _ pMsgP ρP _ _ hPreS _ hId =>
      exact ⟨.sig (symKeyOf n P).1 (symKeyOf n P).2 pMsgP ρP, hPreS, hId⟩
  obtain ⟨pSig, hPreS, hBId⟩ := hPre
  obtain ⟨sT, hNonneg, hLt256, hDec, hDer⟩ := hHeld
  dsimp [TSSigOn, tsSymSigOps256] at hSigOn
  split_ifs at hSigOn with hCond
  rw [hDec] at hSigOn
  cases sT with
  | sig i j msg ρ =>
    simp only [Nat.unpair_pair, decide_eq_true_eq] at hSigOn
    rcases hSigOn with ⟨hi, hj, hDig⟩
    have hDigB : msgDigest256 h256 msg = Option.some B.id := by
      simpa using hDig
    rw [hi, hj] at hDer
    exact ⟨hBNeG, pSig, msg, ρ, hPreS, hBId, hDigB, hDer⟩
  | nat _ => cases hSigOn
  | none => cases hSigOn
  | some _ => cases hSigOn
  | pair _ _ => cases hSigOn
  | hash _ => cases hSigOn

lemma symSignedAtNonGen256_of_ts_sigsOk_held {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {sigOfHash : molt_petit.Hash → Option SymTerm} {gidSeed gRand : Nat}
    {n : Nat} {events : Nat → List SymEvent} {G : MoltPetit.Model.Block} {R : Nat} :
    ∀ {sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature},
      MoltPetit.sigsOk n (tsSymSigOps256 h256 sigOfHash)
        (MoltPetit.Model.toTSSigned sc) = true →
      SymHeldTSChainAt256 sigOfHash n events gidSeed gRand G R sc →
      (∀ B ∈ MoltPetit.Model.stripSigs sc, B ≠ G →
        SymFormed256 h256 S (symKeyOf n) gidSeed G B) →
      ∀ B ∈ MoltPetit.Model.stripSigs sc, B ≠ G →
        SymSignedAtNonGen256 h256 S (symKeyOf n) events gidSeed gRand G R B
  | [], _, _, _, B, hB, _ => by simp [MoltPetit.Model.stripSigs] at hB
  | sb :: rest, hsig, hHeld, hAdm, B, hB, hNeG => by
    rw [show MoltPetit.Model.toTSSigned (sb :: rest) =
      .cons sb.block.slot sb.block.height (sb.block.prev.map Int.ofNat)
        sb.block.id sb.block.contentsHash sb.block.keyIndex sb.sig
        (MoltPetit.Model.toTSSigned rest) from rfl,
      MoltPetit.sigsOk] at hsig
    try dsimp only at hsig
    rw [Bool.and_eq_true, MoltPetit.Model.ts_producerForSlot] at hsig
    rw [show MoltPetit.Model.stripSigs (sb :: rest) =
      sb.block :: MoltPetit.Model.stripSigs rest from rfl] at hB
    rcases List.mem_cons.mp hB with rfl | hB_rest
    · exact sigOfHash_natToHash256_of_tsSigOn hNeG
        (hAdm sb.block (by simp [MoltPetit.Model.stripSigs]) hNeG)
        hsig.1 (hHeld sb (by simp) hNeG)
    · exact symSignedAtNonGen256_of_ts_sigsOk_held hsig.2
        (fun x hx => hHeld x (by simp [hx]))
        (fun X hX hXNe => hAdm X (List.mem_cons_of_mem sb.block hX) hXNe)
        B hB_rest hNeG

lemma symHeldTSChainAt256_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed gRand : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂)
    {sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature}
    (h : SymHeldTSChainAt256 sigOfHash n events gidSeed gRand G R₁ sc) :
    SymHeldTSChainAt256 sigOfHash n events gidSeed gRand G R₂ sc := by
  intro sb hsb hNeG
  obtain ⟨sT, h0, h1, h2, hDer⟩ := h sb hsb hNeG
  exact ⟨sT, h0, h1, h2, derivable_mono (publishedBy_mono hR) hDer⟩

private lemma sigHist_ts_decoded {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {sigOfHash : molt_petit.Hash → Option SymTerm} :
    ∀ (bs : List (molt_petit.Block × molt_petit.Hash)) (ps ts : molt_petit.Hash),
      SigHist I crypto n ps bs ts →
      (∃ sT, sigOfHash ps = Option.some sT) →
      (∀ p ∈ bs, ∃ sT, sigOfHash p.2 = Option.some sT) →
      ∃ tsT, sigOfHash ts = Option.some tsT
  | [], ps, ts, hSig, hPs, _ => by
    dsimp [SigHist] at hSig
    subst hSig
    exact hPs
  | (b, s) :: rest, ps, ts, hSig, _, hBs => by
    dsimp [SigHist] at hSig
    exact sigHist_ts_decoded rest s ts hSig.2.2
      (hBs (b, s) (by simp)) (fun p hp => hBs p (by simp [hp]))

private lemma hist_symBlockHashed {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {sigOfHash : molt_petit.Hash → Option SymTerm}
    {S : Set SymTerm} (hBlockId : RustBlockId256 I crypto h256 sigOfHash) :
    ∀ (bs : List (molt_petit.Block × molt_petit.Hash)) (ps ts : molt_petit.Hash),
      SigHist I crypto n ps bs ts →
      (∃ sT, sigOfHash ps = Option.some sT) →
      (∀ p ∈ bs, ∃ sT, sigOfHash p.2 = Option.some sT) →
      (∀ t, t ∈ histPreimages256 sigOfHash ps bs → t ∈ S) →
      ∀ B ∈ (bs.map Prod.fst).map toModelBlock, SymBlockHashed256 h256 S B
  | [], _, _, _, _, _, _, B, hB => by simp at hB
  | (b, s) :: rest, ps, ts, hSig, hPs, hBs, hSub, B, hB => by
    dsimp [SigHist] at hSig
    obtain ⟨_, hBid, hSig_rest⟩ := hSig
    obtain ⟨pSig, hpSig⟩ := hPs
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB_rest
    · refine ⟨pSig, hSub _ (Or.inl ⟨pSig, hpSig, rfl⟩), ?_⟩
      have hEq := hBlockId b ps b.id pSig hpSig hBid
      change hashToNat b.id = _
      rw [hEq]
    · exact hist_symBlockHashed hBlockId rest s ts hSig_rest (hBs (b, s) (by simp))
        (fun p hp => hBs p (by simp [hp]))
        (fun t ht => hSub t (Or.inr ht)) B hB_rest

private lemma ids_ok_symBlockHashed {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {h256 : SymTerm → molt_petit.Hash} {sigOfHash : molt_petit.Hash → Option SymTerm}
    {S : Set SymTerm} (hBlockId : RustBlockId256 I crypto h256 sigOfHash) :
    ∀ (sc : molt_petit.SignedChain) (ps : molt_petit.Hash) (tl : molt_petit.Chain),
      molt_petit.ids_ok I crypto (Option.some ps) sc = ok true →
      molt_petit.strip_sigs sc = ok tl →
      (∃ sT, sigOfHash ps = Option.some sT) →
      SymSignedChainDecoded sigOfHash sc →
      (∀ t, t ∈ suffixPreimages256 sigOfHash ps sc → t ∈ S) →
      ∀ B ∈ toModelChain tl, SymBlockHashed256 h256 S B
  | .SNil, _, tl, _, hstrip, _, _, _, B, hB => by
    rw [molt_petit.strip_sigs] at hstrip
    injection hstrip with hstrip
    subst hstrip
    simp [toModelChain] at hB
  | .SCons b s rest, ps, tl, hids, hstrip, hPs, hDec, hSub, B, hB => by
    rw [molt_petit.ids_ok.eq_def] at hids
    obtain ⟨id, hid, h1⟩ := molt_petit.bind_inv hids
    obtain ⟨b1, hb1, h2⟩ := molt_petit.bind_inv h1
    split at h2
    · rename_i hb1t
      rw [hb1t] at hb1
      have heq := hash_eq_sound hb1
      rw [heq] at hid
      obtain ⟨pSig, hpSig⟩ := hPs
      rw [molt_petit.strip_sigs] at hstrip
      obtain ⟨tl_rest, hstrip_rest, hstrip_eq⟩ := molt_petit.bind_inv hstrip
      injection hstrip_eq with hstrip_eq
      subst hstrip_eq
      rw [toModelChain_cons] at hB
      rcases List.mem_cons.mp hB with rfl | hB_rest
      · refine ⟨pSig, hSub _ (Or.inl ⟨pSig, hpSig, rfl⟩), ?_⟩
        have hBidEq := hBlockId b ps b.id pSig hpSig hid
        change hashToNat b.id = _
        rw [hBidEq]
      · exact ids_ok_symBlockHashed hBlockId rest s tl_rest h2 hstrip_rest hDec.1 hDec.2
          (fun t ht => hSub t (Or.inr ht)) B hB_rest
    · simp at h2

theorem lock_chainsIdInjective_of_256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {G : molt_petit.Block} {sG : molt_petit.Hash}
    {bs bs' : List (molt_petit.Block × molt_petit.Hash)} {ts ts' : molt_petit.Hash}
    {suffix suffix' : molt_petit.SignedChain} {tl tl' : molt_petit.Chain}
    {gidSeed : Nat} {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    (hG256 : G.prev = Option.none ∧
             G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hBlockId256 : RustBlockId256 I crypto h256 sigOfHash)
    (hSig : SigHist I crypto n sG bs ts)
    (hSig' : SigHist I crypto n sG bs' ts')
    (hids : molt_petit.ids_ok I crypto (Option.some ts) suffix = ok true)
    (hids' : molt_petit.ids_ok I crypto (Option.some ts') suffix' = ok true)
    (hstr : molt_petit.strip_sigs suffix = ok tl)
    (hstr' : molt_petit.strip_sigs suffix' = ok tl')
    (hDec : SymLockSigsDecoded sigOfHash sG bs suffix)
    (hDec' : SymLockSigsDecoded sigOfHash sG bs' suffix')
    (h256Inj : Hash256InjOn h256
      (LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix')) :
    MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl') := by
  let S := LockOccPreimages256 sigOfHash gidSeed G sG bs ts suffix bs' ts' suffix'
  have hTS := sigHist_ts_decoded bs sG ts hSig hDec.1 hDec.2.1
  have hTS' := sigHist_ts_decoded bs' sG ts' hSig' hDec'.1 hDec'.2.1
  have hFull : ∀ B ∈ fullChain G bs tl,
      SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B := by
    intro B hB
    rw [fullChain, List.mem_append, List.map_cons, List.mem_cons] at hB
    rcases hB with (rfl | hBs) | hTl
    · left
      refine ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), ?_, ?_⟩
      · change G.prev.map hashToNat = none; rw [hG256.1]; rfl
      · change hashToNat G.id = _; rw [hG256.2]
    · right
      exact hist_symBlockHashed hBlockId256 bs sG ts hSig hDec.1 hDec.2.1
        (fun t ht => Or.inl (Or.inl (Or.inl (Or.inr ht)))) B hBs
    · right
      exact ids_ok_symBlockHashed hBlockId256 suffix ts tl hids hstr hTS hDec.2.2
        (fun t ht => Or.inl (Or.inl (Or.inr ht))) B hTl
  have hFull' : ∀ B ∈ fullChain G bs' tl',
      SymGenesisHashed256 h256 S gidSeed B ∨ SymBlockHashed256 h256 S B := by
    intro B hB
    rw [fullChain, List.mem_append, List.map_cons, List.mem_cons] at hB
    rcases hB with (rfl | hBs) | hTl
    · left
      refine ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), ?_, ?_⟩
      · change G.prev.map hashToNat = none; rw [hG256.1]; rfl
      · change hashToNat G.id = _; rw [hG256.2]
    · right
      exact hist_symBlockHashed hBlockId256 bs' sG ts' hSig' hDec'.1 hDec'.2.1
        (fun t ht => Or.inl (Or.inr ht)) B hBs
    · right
      exact ids_ok_symBlockHashed hBlockId256 suffix' ts' tl' hids' hstr' hTS' hDec'.2.2
        (fun t ht => Or.inr ht) B hTl
  exact sym256_chainsIdInjective_of_hashed h256Inj hFull hFull'

end Rust
