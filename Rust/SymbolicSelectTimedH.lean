import Spec.SymbolicCrypto256H
import MoltPetit.Model.LivenessSyncHorizon
import Rust.SelectTimed
import Rust.SymbolicCrypto256

/-!
# Finite-Horizon 256-bit Symbolic Live-Run Corollaries for Rust Chain Selection

Bridges `MoltPetit.Model.SymbolicSyncRun256H` into `MoltPetit.Model.TimedSyncRunH`
and lifts `MoltPetit.Model.liveness_global_timedH` and `MoltPetit.Model.liveness_finalityH`
to the Rust `select_chain_list` and `select_signed_chain` executions:
- `(C1)` (`hIdInj`) rests on `r.h256Inj : Hash256InjOn r.h256 (OccPreimages256H ...)` (`ass:hash`),
- `(C2)` (`hChainOrder`) and `(C3)` (`hRecvPreAvail`/`hRecvPostAvail`) are derived,
- `hUnforge` is projected from `hCustody` + `hHonestProd`.
-/

namespace MoltPetit.Model

section HorizonCryptoHelpers

private lemma optNatTerm_injective256H : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_eq_fields256H {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    p = p' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, hp, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective256H hPrev, hp, hCh, hKi⟩

private lemma blockMsg_eq_fields256H {B B' : Block} {idT idT' : SymTerm}
    (h : blockMsg B idT = blockMsg B' idT') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    idT = idT' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockMsg, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨hSlot, hHeight, hPrev, hIdT, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective256H hPrev, hIdT, hCh, hKi⟩

private lemma block_eq_of_fields256H {B B' : Block}
    (hSlot : B.slot = B'.slot) (hHeight : B.height = B'.height)
    (hPrev : B.prev = B'.prev) (hId : B.id = B'.id)
    (hCh : B.contentsHash = B'.contentsHash) (hKi : B.keyIndex = B'.keyIndex) :
    B = B' := by
  cases B; cases B'
  simp only at hSlot hHeight hPrev hId hCh hKi
  subst hSlot hHeight hPrev hId hCh hKi
  rfl

private theorem eventSignsBlock256_uniqueH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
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
  obtain ⟨hSlot, hHeight, hPrev, _, hCh, hKi⟩ := blockPreimage_eq_fields256H hPreEq
  exact block_eq_of_fields256H hSlot hHeight hPrev hIdEq hCh hKi

private lemma eventBlock256?_eq_some_iffH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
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
      exact eventSignsBlock256_uniqueH hInj (Classical.choose_spec h) hSigns
  · constructor
    · intro hEq; cases hEq
    · intro hSigns; exact absurd ⟨B, hSigns⟩ h

private lemma mem_traceLog256_iffH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S) {keyOf : Block → Nat × Nat}
    {events : Nat → List SymEvent} {r : Nat} {B : Block} :
    B ∈ traceLog256 h256 S keyOf events r ↔
      ∃ k : Fin (events r).length, EventSignsBlock256 h256 S keyOf (events r)[k] B := by
  classical
  simp only [traceLog256, List.mem_toFinset, List.mem_filterMap, eventBlock256?_eq_some_iffH hInj]
  constructor
  · rintro ⟨ev, hev, hSigns⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, hSigns⟩
  · rintro ⟨k, hSigns⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hSigns⟩

private lemma symFormedTerm256_specH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block} {idT : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) :
    ∃ pre ∈ S, idT = .hash pre ∧ B.id = Rust.hashToNat (h256 pre) := by
  cases hF with
  | genesis hS _ hId => exact ⟨genesisPreimage gidSeed G, hS, rfl, hId⟩
  | @step P B pIdT pMsg ρP _ _ hS _ hId =>
    exact ⟨blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 pMsg ρP),
      hS, rfl, hId⟩

private lemma sym256_signed_digest_derivableH
    {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {events : Nat → List SymEvent} {H : Nat}
    (hOcc : ∀ r ≤ H + 1, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {gidSeed gRand : Nat} {G : Block}
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledgeH h256 S events H keyOf gidSeed gRand G)
    {r : Nat} (hrH : r ≤ H + 1) {k : Fin (events r).length} {t : SymTerm}
    (htS : t ∈ S)
    (hDig : msgDigest256 h256 (events r)[k].msg = Option.some (Rust.hashToNat (h256 t))) :
    Derivable (publishedBefore events keyOf gidSeed gRand G r k.val) (.hash t) := by
  cases hm : (events r)[k].msg with
  | nat v =>
    simp only [msgDigest256, hm, Option.some.injEq] at hDig
    exact h256Pre r hrH k v t hm htS hDig
  | hash t' =>
    simp only [msgDigest256, hm, Option.some.injEq] at hDig
    have ht'S : t' ∈ S := hOcc r hrH (events r)[k] (List.getElem_mem k.isLt) t' hm
    have htEq : t' = t := hInj ht'S htS (Rust.hashToNat_inj hDig)
    subst htEq
    have hVal := hValidEv r hrH k
    dsimp only [SymEventValid] at hVal
    rw [hm] at hVal
    exact hVal
  | none => rw [hm] at hDig; cases hDig
  | some _ => rw [hm] at hDig; cases hDig
  | pair _ _ => rw [hm] at hDig; cases hDig
  | sig _ _ _ _ => rw [hm] at hDig; cases hDig

/-- `(C1)` Horizon-`H` `id_inj` under 256-bit `h256`, resting on `Hash256InjOn h256 S` (`ass:hash`). -/
theorem sym256_id_injH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G : Block}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (log : TimedLog) (H : Nat) ⦃B B' : Block⦄
    (_hS : AvailableAt log G B (H + 1)) (_hS' : AvailableAt log G B' (H + 1))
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

open Classical in
/-- `(C2)` Horizon-`H` derived parent signing (for `r ≤ H + 1`) under 256-bit `h256`. -/
theorem sym256_parent_signedH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed gRand H : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r ≤ H + 1, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledgeH h256 S events H keyOf gidSeed gRand G) :
    ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, r ≤ H + 1 →
      B ∈ traceLog256 h256 S keyOf events r → Adm B →
      (C = G ∨ Adm C) →
      B.prev = some C.id → AvailableAt (traceLog256 h256 S keyOf events) G C r := by
  intro r B C hrH hrB hAdmB hC hPrev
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
    obtain ⟨k₁, hk₁_signs⟩ := (mem_traceLog256_iffH hInj).mp hrB
    rcases hk₁_signs with ⟨_, pSig₁, _, hBId₁, hDig₁⟩
    let pub₁ := publishedBefore events keyOf gidSeed gRand G r k₁.val
    have hDigPre : msgDigest256 h256 (events r)[k₁].msg = Option.some (Rust.hashToNat (h256 pre_B)) := by
      rw [hDig₁, hBId]
    have hDerId : Derivable pub₁ idT_B :=
      sym256_signed_digest_derivableH hOcc hInj hValidEv h256Pre hrH hPreInS hDigPre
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
    exact Or.inr ⟨r_P, hr_P_le, (mem_traceLog256_iffH hInj).mpr ⟨⟨j_P, hj_P⟩, hSignsP⟩⟩

open Classical in
/-- `(C2)` Horizon-`H` derived `ChainOrderOn` (for `r ≤ H + 1`) under 256-bit `h256`. -/
theorem sym256_chainOrderOnH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed gRand H : Nat} {G : Block} {events : Nat → List SymEvent}
    (hOcc : ∀ r ≤ H + 1, ∀ ev ∈ events r, ∀ t', ev.msg = .hash t' → t' ∈ S)
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
      SymEventValid events keyOf gidSeed gRand G r k)
    (h256Pre : Hash256PreimageKnowledgeH h256 S events H keyOf gidSeed gRand G) :
    ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, r ≤ H + 1 →
      B ∈ traceLog256 h256 S keyOf events r → Adm B →
      AvailableAt (traceLog256 h256 S keyOf events) G C (H + 1) →
      (C = G ∨ Adm C) →
      B.prev = some C.id → AvailableAt (traceLog256 h256 S keyOf events) G C r := by
  intro r B C hrH hrB hAdmB _ hC hPrev
  exact sym256_parent_signedH hInj hOcc hGS hG hAdm hValidEv h256Pre hrH hrB hAdmB hC hPrev

/-- `(C3)` Horizon-`H` derived `hbridge` (non-genesis). -/
theorem sym256_hbridge_nonGenH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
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
    exact ⟨r, hrR, (mem_traceLog256_iffH hInj).mpr ⟨⟨k, hk⟩, hSignsB⟩⟩

/-- `(C3)` Horizon-`H` derived `AvailableAt` from `SymSignedAtNonGen256` (or `B = G`). -/
theorem sym256_availableAt_of_signedAtH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed gRand : Nat} {G : Block} {R : Nat}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen256 h256 S keyOf events gidSeed gRand G R B) :
    AvailableAt (traceLog256 h256 S keyOf events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym256_hbridge_nonGenH hInj hGS hG hSym)

private theorem mkGenesisBlock_formed256H (h256 : SymTerm → molt_petit.Hash) (gidSeed : Nat) :
    (genesisBlock (mkGenesisId256 h256 gidSeed)).prev = Option.none ∧
    (genesisBlock (mkGenesisId256 h256 gidSeed)).id =
      Rust.hashToNat (h256 (genesisPreimage gidSeed (genesisBlock (mkGenesisId256 h256 gidSeed)))) := by
  refine ⟨rfl, ?_⟩
  simp only [genesisPreimage, genesisBlock, mkGenesisId256]

/-- Underlying `TimedRunCoreH` of a `SymbolicSyncRun256H`. -/
noncomputable def SymbolicSyncRun256H.toCore {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) : TimedRunCoreH n spec Δ H where
  Owner := r.Owner
  ownerOf := r.ownerOf
  inNet := r.inNet
  honestNonempty := r.honestNonempty
  gid := mkGenesisId256 r.h256 r.gidSeed
  Adm := r.Adm
  exposed := r.exposed
  rented := r.rented
  advBad := r.advBad
  offline := r.offline
  outOfT := r.outOfT
  honest_mapped := r.honest_mapped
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

theorem SymbolicSyncRun256H.toCore_postChain_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) :
    ∀ p s, s ≤ H → r.toCore.postChain p s = r.postChain p s := by
  intro p s
  induction s with
  | zero =>
    intro _
    rw [TimedRunCoreH.postChain, r.hPostZero p]
    rfl
  | succ s ih =>
    intro hs
    rw [TimedRunCoreH.postChain, r.hPostSucc p s hs, ih (by omega)]
    rfl

theorem SymbolicSyncRun256H.toCore_preChain_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) :
    ∀ p s, s ≤ H → r.toCore.preChain p s = r.preChain p s := by
  intro p s hs
  cases s with
  | zero =>
    rw [TimedRunCoreH.preChain, SymbolicSyncRun256H.preChain, safetyPreChain]
    rfl
  | succ s =>
    rw [TimedRunCoreH.preChain, SymbolicSyncRun256H.preChain, safetyPreChain,
      r.toCore_postChain_eq p s (by omega)]
    rfl

open Classical in
theorem SymbolicSyncRun256H.toCore_produced_eq {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) :
    ∀ p s, s ≤ H → r.toCore.produced p s = r.produced p s := by
  intro p s hs
  simp only [TimedRunCoreH.produced, SymbolicSyncRun256H.produced, safetyProduced]
  change (if 1 ≤ s ∧ ¬ r.offline s ∧ r.ownerOf (producerForSlot n s) = some p then
      produceBlock? n (producerForSlot n s) s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s (r.toCore.preChain p s)) (r.toCore.preChain p s)
    else none) =
    (if 1 ≤ s ∧ ¬ r.offline s ∧ r.ownerOf (producerForSlot n s) = some p then
      produceBlock? n (producerForSlot n s) s (r.newId p s) (r.ch p s)
        (spec.chooseKi (r.kiOwn p) s (r.preChain p s)) (r.preChain p s)
    else none)
  rw [r.toCore_preChain_eq p s hs]

/-- Horizon-`H` unforgeability for `SymbolicSyncRun256H`, projected from `hCustody` and `hHonestProd`. -/
theorem SymbolicSyncRun256H.unforge {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) :
    ∀ (r_sig : Nat) (B : Block), r_sig ≤ H + 1 → B.slot ≤ H →
      B ∈ r.log r_sig → r.Adm B → spec.blockFilter B → B ≠ r.G →
      ¬ r.exposed B.slot r_sig → r.toCore.HonestPart r_sig B := by
  intro r_sig B hr_sig hSlotLe hLog hAdm hFilt hNeG hUnexp
  obtain ⟨k, hkSigns⟩ := (mem_traceLog256_iffH r.h256Inj).mp hLog
  rcases r.hCustody r_sig hr_sig k B hkSigns hSlotLe hAdm hFilt hNeG with ⟨hHon, _⟩ | ⟨_, hExp⟩
  · obtain ⟨p, s, τ, hs1, hsH, hProdEq, hPreLe, hτLe, hDiv⟩ :=
      r.hHonestProd r_sig hr_sig k B hkSigns hSlotLe hAdm hFilt hNeG hHon
    refine ⟨p, s, τ, hs1, hsH, ?_, hPreLe, hτLe, hDiv⟩
    rw [r.toCore_produced_eq p s hsH]
    exact hProdEq
  · exact False.elim (hUnexp hExp)

private lemma pre_div_le_H1 {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) (p : r.Owner) (s : Nat) (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    r.pre p s / r.K ≤ H + 1 := by
  have hK : 0 < r.K := by have := r.hT; omega
  have hLt : r.pre p s < r.K * (s + 1) := by
    have := r.hPreHi p s hs1 hsH
    have := r.hT
    have h1 : r.K * (s + 1) = r.K * s + r.K := Nat.mul_succ r.K s
    have h2 : r.K * s = s * r.K := Nat.mul_comm r.K s
    omega
  have hDivLt : r.pre p s / r.K < s + 1 := Nat.div_lt_of_lt_mul hLt
  omega

private lemma post_div_le_H1 {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) (p : r.Owner) (s : Nat) (hs1 : 1 ≤ s) (hsH : s ≤ H) :
    r.post p s / r.K ≤ H + 1 := by
  have hK : 0 < r.K := by have := r.hT; omega
  have hLt : r.post p s < r.K * (s + 2) := by
    have := r.hPostHi p s hs1 hsH
    have := r.hT
    have h1 : r.K * (s + 2) = r.K * (s + 1) + r.K := Nat.mul_succ r.K (s + 1)
    have h2 : r.K * (s + 1) = (s + 1) * r.K := Nat.mul_comm r.K (s + 1)
    omega
  have hDivLt : r.post p s / r.K < s + 2 := Nat.div_lt_of_lt_mul hLt
  omega

/-- Bridge a `SymbolicSyncRun256H` into `TimedSyncRunH`. -/
noncomputable def SymbolicSyncRun256H.toTimedSyncRunH {n Δ H : Nat} {spec : ModeSpec n}
    (r : SymbolicSyncRun256H n spec Δ H) : TimedSyncRunH n spec Δ H where
  toTimedRunCoreH := r.toCore
  hMode := r.hMode
  hIdInj := fun {_ _} hB hB' hAB hAB' hId =>
    sym256_id_injH r.h256Inj (Or.inl rfl)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed) r.hAdmFormed r.log H hB hB' hAB hAB' hId
  hChainOrder := fun {_ _ _} hrH =>
    sym256_chainOrderOnH r.h256Inj
      (fun r_ev hr_ev ev hev t' ht' => Or.inr (Or.inl ⟨r_ev, hr_ev, ev, hev, ht'⟩))
      (Or.inl rfl) (mkGenesisBlock_formed256H r.h256 r.gidSeed) r.hAdmFormed r.hValidEv r.h256Pre hrH
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostLo := r.hPostLo
  hPostHi := r.hPostHi
  hRecvPreAvail := fun p s c hs1 hsH hc B hB =>
    sym256_availableAt_of_signedAtH r.h256Inj (Or.inl rfl)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed).2
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPreSigned p s c hs1 hsH hc B hB hBG))
  hRecvPostAvail := fun p s c hs1 hsH hc B hB =>
    sym256_availableAt_of_signedAtH r.h256Inj (Or.inl rfl)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed).2
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPostSigned p s c hs1 hsH hc B hB hBG))
  hHonAdm := fun p s b hs1 hsH hProd => by
    rw [r.toCore_produced_eq p s hsH] at hProd
    exact r.hHonAdm p s b hs1 hsH hProd
  hUnforge := r.unforge
  hExpDecomp := r.hExpDecomp
  hNet := fun p s b hs1 hsH hOut hProd v s' hs'H hIn hArr => by
    rw [r.toCore_produced_eq p s hsH] at hProd
    rw [r.toCore_preChain_eq p s hsH]
    exact r.hNet p s b hs1 hsH hOut hProd v s' hs'H hIn hArr

end HorizonCryptoHelpers

end MoltPetit.Model

namespace Rust

open Aeneas Std Result MoltPetit.Model

private theorem toModelMode256_eq (n : Nat) (rosterGen : Nat → Nat) (mode : molt_petit.SelectMode) :
    toModelMode256 n rosterGen mode = toModelMode n rosterGen mode := by
  cases mode <;> rfl

private theorem toChainList256_eq (cs : molt_petit.ChainList) :
    toChainList256 cs = toChainList cs := by
  induction cs with
  | CNil => rfl
  | CCons _ _ ih => simp only [toChainList256, toChainList, ih]

private theorem toModelSignedChain256_eq (sc : molt_petit.SignedChain) :
    toModelSignedChain256 sc = toModelSignedChain sc := by
  induction sc with
  | SNil => rfl
  | SCons _ _ _ ih => simp only [toModelSignedChain256, toModelSignedChain, ih]

private theorem selectSignedChainFold256_eq {C : Type} (I : molt_petit.Crypto C)
    (n delta now : U64) (mode : molt_petit.SelectMode) (g : molt_petit.Block) (crypto : C) :
    ∀ (scs : List molt_petit.SignedChain) (cur : molt_petit.Chain),
      selectSignedChainFold256 I n delta now mode g crypto cur scs =
        selectSignedChainFold I n delta now mode g crypto cur scs
  | [], _ => rfl
  | cand :: rest, cur => by
    simp only [selectSignedChainFold256, selectSignedChainFold]
    cases molt_petit.select_signed_chain I n delta now mode g crypto cur cand with
    | ok next => exact selectSignedChainFold256_eq I n delta now mode g crypto rest next
    | fail _ => rfl
    | div => rfl

private theorem foldl_sel_adm_eq_of_cand
    {n delta now : Nat} {spec : MoltPetit.Model.ModeSpec n} {G : MoltPetit.Model.Block}
    {Adm₁ Adm₂ : MoltPetit.Model.Block → Prop} :
    ∀ (l : List MoltPetit.Model.Chain) (acc : MoltPetit.Model.Chain),
      (∀ c ∈ l, ∀ B ∈ c, B = G ∨ (Adm₁ B ∧ spec.blockFilter B)) →
      (∀ c ∈ l, ∀ B ∈ c, B = G ∨ (Adm₂ B ∧ spec.blockFilter B)) →
      l.foldl (MoltPetit.Model.sel n delta now spec G Adm₁) acc =
        l.foldl (MoltPetit.Model.sel n delta now spec G Adm₂) acc
  | [], acc, _, _ => rfl
  | c :: cs, acc, h1, h2 => by
    have hc1 : ∀ B ∈ c, B = G ∨ (Adm₁ B ∧ spec.blockFilter B) := h1 c (by simp)
    have hc2 : ∀ B ∈ c, B = G ∨ (Adm₂ B ∧ spec.blockFilter B) := h2 c (by simp)
    have hcond : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c ↔
        MoltPetit.Model.selCond n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.selCond]
      constructor
      · rintro ⟨a1, a2, a3, _, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, hc2, a5, a6, a7, a8⟩
      · rintro ⟨a1, a2, a3, _, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, hc1, a5, a6, a7, a8⟩
    have hstep : MoltPetit.Model.sel n delta now spec G Adm₁ acc c =
        MoltPetit.Model.sel n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.sel]
      by_cases hp : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c
      · rw [if_pos hp, if_pos (hcond.mp hp)]
      · rw [if_neg hp, if_neg (fun hq => hp (hcond.mpr hq))]
    simp only [List.foldl_cons, hstep]
    exact foldl_sel_adm_eq_of_cand cs _
      (fun c' hc' => h1 c' (by simp [hc']))
      (fun c' hc' => h2 c' (by simp [hc']))

/-- Chain-state equivalence for `SymbolicRustTimedExecution` up to horizon `H`. -/
theorem rust_timed_chains_eqH
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    {r : MoltPetit.Model.SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H}
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustTimedExecution r g) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.toTimedSyncRunH.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.toTimedSyncRunH.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hsuVal : su64.val = s := rfl
    have hsp1Val : sp1.val = s + 1 := rfl
    have hPreAdm' : ∀ c ∈ toChainList (exec.recvPreRust p (s + 1)), ∀ B ∈ toModelChain c,
        B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro c hc B hB
      rw [← toChainList256_eq] at hc
      rcases exec.hPreAdm p (s + 1) hs c hc B hB with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [← toModelMode256_eq]; exact h2⟩
    obtain ⟨resPre, hresPre, hresPreM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := su64) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPreRust p (s + 1)) (exec.rustPost p s)
      (Or.inr (by rw [hsuVal]; scalar_tac)) hPreAdm' hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have := exec.hStepPre p s su64 hs rfl
      rw [hresPre] at this
      exact ok.inj this
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.toTimedSyncRunH.preChain p (s + 1) := by
      have hrp := exec.hRecvPre p (s + 1) hs
      rw [toChainList256_eq] at hrp
      have hModeEq := toModelMode256_eq n.val rosterGen mode
      rw [hresPreM, hrp, hPostEq]
      simp only [MoltPetit.Model.TimedRunCoreH.preChain, SymbolicSyncRun256H.toTimedSyncRunH,
        SymbolicSyncRun256H.toCore, hModeEq, ← exec.hG]
      rfl
    have hPreLen : (toModelChain (exec.rustPre p (s + 1))).length ≤ U64.max := by
      rw [hresPreM]
      exact foldl_sel_len_le (by rw [hsuVal]; scalar_tac)
        ((toChainList (exec.recvPreRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPost p s)) hPostLen
    have hPostAdm' : ∀ c ∈ toChainList (exec.recvPostRust p (s + 1)), ∀ B ∈ toModelChain c,
        B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro c hc B hB
      rw [← toChainList256_eq] at hc
      rcases exec.hPostAdm p (s + 1) hs c hc B hB with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [← toModelMode256_eq]; exact h2⟩
    obtain ⟨resPost, hresPost, hresPostM⟩ := select_chain_list_equiv (n := n) (delta := delta)
      (now := sp1) hn hnMax hEra (g := g) (Adm := r.Adm)
      (exec.recvPostRust p (s + 1)) (exec.rustPre p (s + 1))
      (Or.inr (by rw [hsp1Val]; scalar_tac)) hPostAdm' hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have := exec.hStepPost p s sp1 hs rfl
      rw [hresPost] at this
      exact ok.inj this
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.toTimedSyncRunH.postChain p (s + 1) := by
      have hrp := exec.hRecvPost p (s + 1) hs
      rw [toChainList256_eq] at hrp
      have hModeEq := toModelMode256_eq n.val rosterGen mode
      rw [hresPostM, hrp, hPreEq]
      simp only [MoltPetit.Model.TimedRunCoreH.postChain]
      change List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _ =
        List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _
      simp only [SymbolicSyncRun256H.toTimedSyncRunH, SymbolicSyncRun256H.toCore, hModeEq, ← exec.hG]
      rfl
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_len_le (by rw [hsp1Val]; scalar_tac)
        ((toChainList (exec.recvPostRust p (s + 1))).map toModelChain)
        (toModelChain (exec.rustPre p (s + 1))) hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- Chain-state equivalence for `SymbolicRustSignedTimedExecution` up to horizon `H`,
bridging candidate-scoped admissibility (`hPreAdm`/`hPostAdm`) without global `hAdmEq`. -/
theorem rust_signed_timed_chains_eqH
    {C : Type} (I : molt_petit.Crypto C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps molt_petit.Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : molt_petit.Hash),
      0 < n.val →
      ∃ i key, molt_petit.producer_for_slot n b.slot = ok i ∧
        I.key_for crypto i b.key_index = ok key ∧
        I.verify crypto key b s =
          ok (sigOps.verify (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
                            (toModelBlock b) s))
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    {r : MoltPetit.Model.SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H}
    {g : molt_petit.Block} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustSignedTimedExecution I crypto sigOps registry r g) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.toTimedSyncRunH.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.toTimedSyncRunH.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hsuVal : su64.val = s := rfl
    have hsp1Val : sp1.val = s + 1 := rfl
    let preFilt := (exec.recvPreSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPreFiltSigs : ∀ cand ∈ preFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPreFiltAdmR : ∀ cand ∈ preFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro cand hcand B hB
      have hm := List.mem_filter.mp hcand
      rw [← toModelSignedChain256_eq] at hB
      rcases exec.hPreAdm p (s + 1) hs cand hm.1 (by rw [toModelSignedChain256_eq]; exact hm.2) B hB
        with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [← toModelMode256_eq]; exact h2⟩
    have hPreFiltBlock : ∀ cand ∈ preFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand B hB
      rcases hPreFiltAdmR cand hcand B hB with h | ⟨_, hf⟩
      · exact Or.inl h
      · exact Or.inr hf
    obtain ⟨resPre, hresPre, hresPreM⟩ := selectSignedChainFold_equiv I crypto sigOps registry hSig
      hn hnMax hEra preFilt (exec.rustPost p s)
      hPreFiltSigs hPreFiltBlock (Or.inr (by rw [hsuVal]; scalar_tac)) hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have hstep := exec.hStepPre p s su64 hs rfl
      rw [selectSignedChainFold256_eq] at hstep
      rw [selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig (by omega)] at hstep
      rw [hresPre] at hstep
      exact ok.inj hstep
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.toTimedSyncRunH.preChain p (s + 1) := by
      have hRecPre : (preFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) =
          r.recvPre p (s + 1) := by
        simpa only [preFilt, toModelSignedChain256_eq] using exec.hRecvPre p (s + 1) hs
      have hModeEq := toModelMode256_eq n.val rosterGen mode
      have hGen : genesisBlock (mkGenesisId256 r.h256 r.gidSeed) = toModelBlock g := exec.hG
      rw [hresPreM, hPostEq]
      simp only [MoltPetit.Model.TimedRunCoreH.preChain, SymbolicSyncRun256H.toTimedSyncRunH,
        SymbolicSyncRun256H.toCore, MoltPetit.Model.TimedRunCoreH.G, hModeEq, hGen]
      rw [← hRecPre]
      refine foldl_sel_adm_eq_of_cand
        (preFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)))
        (r.toCore.postChain p s) ?_ ?_
      · intro c hc B hB
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        rcases hPreFiltAdmR sc hsc B hB with h | ⟨_, hf⟩
        · exact Or.inl h
        · right
          refine ⟨?_, hf⟩
          obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq sc
          have hSigs := sigs_ok_iff I crypto sigOps registry hSig
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) sc
          rw [hPreFiltSigs sc hsc] at hSigs
          exact sigs_ok_signed sc hSigs hstrip B (by rw [hstripM]; exact hB)
      · intro c hc B hB
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        exact hPreFiltAdmR sc hsc B hB
    have hPreLen : (toModelChain (exec.rustPre p (s + 1))).length ≤ U64.max := by
      rw [hresPreM]
      exact foldl_sel_signed_len_le (by rw [hsuVal]; scalar_tac) preFilt
        (toModelChain (exec.rustPost p s)) hPostLen
    let postFilt := (exec.recvPostSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPostFiltSigs : ∀ cand ∈ postFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPostFiltAdmR : ∀ cand ∈ postFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro cand hcand B hB
      have hm := List.mem_filter.mp hcand
      rw [← toModelSignedChain256_eq] at hB
      rcases exec.hPostAdm p (s + 1) hs cand hm.1 (by rw [toModelSignedChain256_eq]; exact hm.2) B hB
        with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [← toModelMode256_eq]; exact h2⟩
    have hPostFiltBlock : ∀ cand ∈ postFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand B hB
      rcases hPostFiltAdmR cand hcand B hB with h | ⟨_, hf⟩
      · exact Or.inl h
      · exact Or.inr hf
    obtain ⟨resPost, hresPost, hresPostM⟩ := selectSignedChainFold_equiv I crypto sigOps registry hSig
      hn hnMax hEra postFilt (exec.rustPre p (s + 1))
      hPostFiltSigs hPostFiltBlock (Or.inr (by rw [hsp1Val]; scalar_tac)) hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have hstep := exec.hStepPost p s sp1 hs rfl
      rw [selectSignedChainFold256_eq] at hstep
      rw [selectSignedChainFold_filter_sigsOk I crypto sigOps registry hSig (by omega)] at hstep
      rw [hresPost] at hstep
      exact ok.inj hstep
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.toTimedSyncRunH.postChain p (s + 1) := by
      have hRecPost : (postFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) =
          r.recvPost p (s + 1) := by
        simpa only [postFilt, toModelSignedChain256_eq] using exec.hRecvPost p (s + 1) hs
      have hModeEq := toModelMode256_eq n.val rosterGen mode
      have hGen : genesisBlock (mkGenesisId256 r.h256 r.gidSeed) = toModelBlock g := exec.hG
      rw [hresPostM, hPreEq]
      simp only [MoltPetit.Model.TimedRunCoreH.postChain]
      change List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _ =
        List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _
      simp only [SymbolicSyncRun256H.toTimedSyncRunH, SymbolicSyncRun256H.toCore,
        MoltPetit.Model.TimedRunCoreH.G, hModeEq, hGen]
      rw [← hRecPost]
      refine foldl_sel_adm_eq_of_cand
        (postFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)))
        (r.toCore.preChain p (s + 1)) ?_ ?_
      · intro c hc B hB
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        rcases hPostFiltAdmR sc hsc B hB with h | ⟨_, hf⟩
        · exact Or.inl h
        · right
          refine ⟨?_, hf⟩
          obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq sc
          have hSigs := sigs_ok_iff I crypto sigOps registry hSig
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) sc
          rw [hPostFiltSigs sc hsc] at hSigs
          exact sigs_ok_signed sc hSigs hstrip B (by rw [hstripM]; exact hB)
      · intro c hc B hB
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        exact hPostFiltAdmR sc hsc B hB
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_signed_len_le (by rw [hsp1Val]; scalar_tac) postFilt
        (toModelChain (exec.rustPre p (s + 1))) hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- Paper: symbolic-crypto corollary of `rust_select_chain_timed_liveness` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
theorem symbolic_rust_select_chain_timed_liveness :
    MoltPaper.thm_symbolic_rust_select_chain_timed_liveness := by
  intro n delta hn hnMax mode rosterGen hEra H r g hH exec hΔ hBudget t ht
  have hLive := MoltPetit.Model.liveness_global_timedH r.toTimedSyncRunH hn hΔ hBudget t ht
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_timed_chains_eqH (by omega) hnMax hEra hH exec t ht p
    have hprod' : r.produced p t = some b := by
      rw [← r.toCore_produced_eq p t ht]; exact hprod
    refine ⟨p, b, hown, hin, hprod', ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_timed_chains_eqH (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

/-- Paper: symbolic-crypto corollary of `rust_select_chain_timed_finality` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
theorem symbolic_rust_select_chain_timed_finality :
    MoltPaper.thm_symbolic_rust_select_chain_timed_finality := by
  intro n delta hn hnMax mode rosterGen hEra H r g hH exec hΔ hBudget v t t' ht ht' k hDeep
  obtain ⟨_, hPostEq_t, _⟩ := rust_timed_chains_eqH (by omega) hnMax hEra hH exec t (Nat.le_trans ht ht') v
  obtain ⟨_, hPostEq_t', _⟩ := rust_timed_chains_eqH (by omega) hnMax hEra hH exec t' ht' v
  rw [hPostEq_t, hPostEq_t']
  exact MoltPetit.Model.liveness_finalityH r.toTimedSyncRunH hn hΔ hBudget v ht ht'
    (by rw [← hPostEq_t]; exact hDeep)

/-- Paper: symbolic-crypto corollary of `rust_select_signed_chain_timed_liveness` (`sec:impl`); (C1) assumed via `ass:hash` (`Hash256InjOn`, hash inputs that occur through real slot `H + 1`); (C2)/(C3) derived from `SymbolicSyncRun256H`. -/
theorem symbolic_rust_select_signed_chain_timed_liveness :
    MoltPaper.thm_symbolic_rust_select_signed_chain_timed_liveness := by
  intro C I crypto pk sk sigOps registry hSig n delta hn hnMax mode rosterGen hEra H r g hH
    exec hΔ hBudget t ht
  have hLive := MoltPetit.Model.liveness_global_timedH r.toTimedSyncRunH hn hΔ hBudget t ht
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_signed_timed_chains_eqH I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht p
    have hprod' : r.produced p t = some b := by
      rw [← r.toCore_produced_eq p t ht]; exact hprod
    refine ⟨p, b, hown, hin, hprod', ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_signed_timed_chains_eqH I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

end Rust
