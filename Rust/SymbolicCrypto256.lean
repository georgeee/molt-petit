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

private lemma mem_traceLog_iff256 {events : Nat → List SymEvent} {r : Nat} {B : Block} :
    B ∈ traceLog events r ↔ ∃ k : Fin (events r).length, (events r)[k].block = B := by
  classical
  simp only [traceLog, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨ev, hev, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hk⟩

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
    {gidSeed : Nat} {G : Block} {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) :
    ∀ ⦃t : SymTerm⦄,
      publishedBy events keyOf gidSeed G R₁ t →
      publishedBy events keyOf gidSeed G R₂ t := by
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
  | @step P B pIdT _ hS _ hId =>
    exact ⟨blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)),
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
    | step _ _ _ _ => simp [genesisPreimage, blockPreimage] at hIdTEq
  | step _ _ _ _ =>
    cases hF' with
    | genesis _ _ _ => simp [genesisPreimage, blockPreimage] at hIdTEq
    | step _ _ _ _ =>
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

private lemma symEventValid256_formed {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {r j : Nat} {hj : j < (events r).length}
    (hVal : SymEventValid256 h256 S events keyOf gidSeed G r ⟨j, hj⟩)
    (hFormed : (events r)[j].formed = true) :
    blockPreimage (events r)[j].block (events r)[j].parentSig ∈ S ∧
    (events r)[j].block.id = Rust.hashToNat (h256 (blockPreimage (events r)[j].block (events r)[j].parentSig)) ∧
    Derivable (publishedBefore events keyOf gidSeed G r j) (events r)[j].idTerm := by
  dsimp only [SymEventValid256] at hVal
  change (if (events r)[j].formed = true then _ else _) at hVal
  rw [if_pos hFormed] at hVal
  exact hVal

private lemma symEventValid256_unformed {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {r j : Nat} {hj : j < (events r).length}
    (hVal : SymEventValid256 h256 S events keyOf gidSeed G r ⟨j, hj⟩)
    (hUnformed : (events r)[j].formed = false) :
    ∀ t ∈ S, (events r)[j].block.id = Rust.hashToNat (h256 t) →
      .hash t ∈ publishedBefore events keyOf gidSeed G r j := by
  dsimp only [SymEventValid256] at hVal
  change (if (events r)[j].formed = true then _ else _) at hVal
  rw [if_neg (by simp [hUnformed])] at hVal
  exact hVal

open Classical in
/-- `(C2)` Derived `ChainOrderOn Adm (traceLog events) G` under 256-bit `h256`. -/
theorem sym256_chainOrderOn {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {events : Nat → List SymEvent}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid256 h256 S events keyOf gidSeed G r k) :
    ChainOrderOn Adm (traceLog events) G := by
  intro r B C hrB hAdmB _hSC hC hPrev
  by_cases hCG : C = G
  · subst hCG; exact Or.inl rfl
  have hAdmC : Adm C := hC.resolve_left hCG
  obtain ⟨idT_B, hFB⟩ := hAdm hAdmB
  obtain ⟨idT_C, hFC⟩ := hAdm hAdmC
  cases hFB with
  | genesis _ hGPrev _ =>
    rw [hPrev] at hGPrev
    cases hGPrev
  | @step P _ pIdT hFP hPreInS hBPrev hBId =>
    have hPId : P.id = C.id := by
      rw [hPrev] at hBPrev
      exact Option.some.inj hBPrev.symm
    obtain ⟨rfl, rfl⟩ := symFormedTerm256_id_inj hInj hFP hFC hPId
    set parentSig := SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)
    set pre_B := blockPreimage B parentSig
    set idT_B := SymTerm.hash pre_B
    have hExR : ∃ r', ∃ k : Fin (events r').length, (events r')[k].block = B :=
      ⟨r, mem_traceLog_iff256.mp hrB⟩
    let r₁ := Nat.find hExR
    have hr₁_le : r₁ ≤ r := Nat.find_min' hExR (mem_traceLog_iff256.mp hrB)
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
        · simp [idT_B, pre_B, genesisPreimage, blockPreimage] at h1
        · simp [idT_B] at h2
      · rcases hPub' with ⟨hHash', hEq'⟩ | hSig'
        · have hFormed' : ev'.formed = true := by
            cases hf : ev'.formed
            · simp [SymEvent.idTerm, hf, IsHashTerm] at hHash'
            · rfl
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hev'
          have hVal' := symEventValid256_formed (hValidEv r' ⟨j, hj⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r')[j].block (events r')[j].parentSig := by
            simpa [idT_B, pre_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', _, hCh, hKi⟩ := blockPreimage_eq_fields256 hIdTermEq
          have hIdEq : B.id = (events r')[j].block.id := by
            rw [hBId, hVal'.2.1, ← hIdTermEq]
          have hBlkEq : (events r')[j].block = B :=
            (block_eq_of_fields256 hSlot hHeight hPrev' hIdEq hCh hKi).symm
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
          have hVal' := symEventValid256_formed (hValidEv r₁ ⟨j, hjLtLen⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r₁)[j].block (events r₁)[j].parentSig := by
            simpa [idT_B, pre_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', hpSigEq, hCh, hKi⟩ := blockPreimage_eq_fields256 hIdTermEq
          have hIdEq : B.id = (events r₁)[j].block.id := by
            rw [hBId, hVal'.2.1, ← hIdTermEq]
          have hBlkEq : (events r₁)[j].block = B :=
            (block_eq_of_fields256 hSlot hHeight hPrev' hIdEq hCh hKi).symm
          exact Nat.find_min hExK hjLtK ⟨hjLtLen, hBlkEq⟩
        · simp [idT_B, SymEvent.sigTerm] at hSig'
    have hFormed₁ : (events r₁)[k₁].formed = true := by
      cases hf : (events r₁)[k₁].formed
      · exfalso
        have hVal₁ := symEventValid256_unformed (hValidEv r₁ ⟨k₁, hk₁⟩) hf
        have hBId' : (events r₁)[k₁].block.id = Rust.hashToNat (h256 pre_B) := by
          rw [hk₁_block]; exact hBId
        exact hidT_not_mem (hVal₁ pre_B hPreInS hBId')
      · rfl
    have hVal₁ := symEventValid256_formed (hValidEv r₁ ⟨k₁, hk₁⟩) hFormed₁
    have hDerId : Derivable pub₁ idT_B := by
      have hPreEq : blockPreimage (events r₁)[k₁].block (events r₁)[k₁].parentSig = pre_B := by
        apply hInj hVal₁.1 hPreInS
        apply Rust.hashToNat_inj
        rw [← hVal₁.2.1, hk₁_block, hBId]
      have hIdEq : (events r₁)[k₁].idTerm = idT_B := by
        simp only [SymEvent.idTerm, hFormed₁, ↓reduceIte, idT_B, hPreEq]
      rw [← hIdEq]
      exact hVal₁.2.2
    have hPubAtom := @publishedBefore_atomic events keyOf gidSeed G r₁ k₁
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
    have hParentSigNotInit : parentSig ∉ initialPub keyOf gidSeed G := by
      intro hInit
      rcases hInit with h1 | h2
      · simp [parentSig] at h1
      · simp only [parentSig, SymTerm.sig.injEq] at h2
        obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256 h2.2.2
        obtain ⟨pre_P, _, hpIdTEq, hPIdEq⟩ := symFormedTerm256_spec hFP
        have hPrePEq : pre_P = genesisPreimage gidSeed G := by
          have : SymTerm.hash pre_P = SymTerm.hash (genesisPreimage gidSeed G) := by
            rw [← hpIdTEq, hIdTEq]
          exact SymTerm.hash.inj this
        have hIdEq : P.id = G.id := by
          rw [hPIdEq, hPrePEq, ← hG.2]
        exact hCG (block_eq_of_fields256 hSlot hHeight hPrev' hIdEq hCh hKi)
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
      obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256 hEqSig.2.2
      have hpIdTHash : IsHashTerm pIdT := symFormedTerm256_isHash hFP
      have hFormedP : (events r_P)[j_P].formed = true := by
        cases hf : (events r_P)[j_P].formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          rw [hIdTEq] at hpIdTHash
          simp [IsHashTerm] at hpIdTHash
        · rfl
      have hValP := symEventValid256_formed (hValidEv r_P ⟨j_P, hj_P⟩) hFormedP
      obtain ⟨pre_P, _, hpIdTEq, hPIdEq⟩ := symFormedTerm256_spec hFP
      have hPreEq : blockPreimage (events r_P)[j_P].block (events r_P)[j_P].parentSig = pre_P := by
        have : SymTerm.hash (blockPreimage (events r_P)[j_P].block (events r_P)[j_P].parentSig) =
            SymTerm.hash pre_P := by
          simpa [SymEvent.idTerm, hFormedP, hpIdTEq] using hIdTEq.symm
        exact SymTerm.hash.inj this
      have hIdEq : (events r_P)[j_P].block.id = P.id := by
        rw [hValP.2.1, hPreEq, hPIdEq]
      have hBlkEq : (events r_P)[j_P].block = P :=
        block_eq_of_fields256 hSlot.symm hHeight.symm hPrev'.symm hIdEq hCh.symm hKi.symm
      exact Or.inr ⟨r_P, le_trans hr_P_le hr₁_le, mem_traceLog_iff256.mpr ⟨⟨j_P, hj_P⟩, hBlkEq⟩⟩

/-- `(C3)` Derived `hbridge` (non-genesis) under 256-bit `h256`:
a verifying signature derivable at `R` was logged by `R`. -/
theorem sym256_hbridge_nonGen {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed : Nat} {G : Block} {R : Nat}
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid256 h256 S events keyOf gidSeed G r k)
    ⦃B : Block⦄ (hSym : SymSignedAtNonGen256 h256 keyOf events gidSeed G R B) :
    ∃ r ≤ R, B ∈ traceLog events r := by
  rcases hSym with ⟨hBG, pre, s, hBId, hDer, hs⟩
  subst hs
  have hsMem : SymTerm.sig (keyOf B).1 (keyOf B).2 (blockMsg B (.hash pre)) ∈
      publishedBy events keyOf gidSeed G R :=
    derivable_sig_mem (@publishedBy_atomic events keyOf gidSeed G R) hDer
  have hsNotInit : SymTerm.sig (keyOf B).1 (keyOf B).2 (blockMsg B (.hash pre)) ∉
      initialPub keyOf gidSeed G := by
    intro hInit
    rcases hInit with h1 | h2
    · simp at h1
    · simp only [SymTerm.sig.injEq] at h2
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256 h2.2.2
      have hPreEq : pre = genesisPreimage gidSeed G := SymTerm.hash.inj hIdTEq
      have hIdEq : B.id = G.id := by
        rw [hBId, hPreEq, ← hG]
      exact hBG (block_eq_of_fields256 hSlot hHeight hPrev hIdEq hCh hKi)
  rcases hsMem with hInit | ⟨r, hrR, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · rcases hPub with ⟨_, hEqHash⟩ | hEqSig
    · exfalso
      cases hf : ev.formed <;> simp [SymEvent.idTerm, hf] at hEqHash
    · simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256 hEqSig.2.2
      have hFormed : ev.formed = true := by
        cases hf : ev.formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          cases hIdTEq
        · rfl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
      have hVal := symEventValid256_formed (hValidEv r ⟨k, hk⟩) hFormed
      have hPreEq : pre = blockPreimage (events r)[k].block (events r)[k].parentSig := by
        have : SymTerm.hash (blockPreimage (events r)[k].block (events r)[k].parentSig) =
            SymTerm.hash pre := by
          simpa [SymEvent.idTerm, hFormed] using hIdTEq.symm
        exact (SymTerm.hash.inj this).symm
      have hIdEq : B.id = (events r)[k].block.id := by
        rw [hBId, hPreEq, ← hVal.2.1]
      have hBlkEq : B = (events r)[k].block :=
        block_eq_of_fields256 hSlot hHeight hPrev hIdEq hCh hKi
      exact ⟨r, hrR, mem_traceLog_iff256.mpr ⟨⟨k, hk⟩, hBlkEq.symm⟩⟩

/-- `(C3)` Derived `AvailableAt` from `SymSignedAtNonGen256` (or `B = G`). -/
theorem sym256_availableAt_of_signedAt {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed : Nat} {G : Block} {R : Nat}
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid256 h256 S events keyOf gidSeed G r k)
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen256 h256 keyOf events gidSeed G R B) :
    AvailableAt (traceLog events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym256_hbridge_nonGen hG hValidEv hSym)

/-- Derive `ChainOrderOn` from a `SymbolicExecution256`. -/
def SymbolicExecution256.toChainOrder {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G) :
    ChainOrderOn Adm (traceLog hexec.events) G :=
  sym256_chainOrderOn hexec.h256Inj (Or.inl rfl) hexec.hGFormed hexec.hAdm hexec.hValidEv

/-- Bridge a `SymbolicExecution256` into `SigningExecutionOn`. -/
def SymbolicExecution256.toSigningExecutionOn {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G) :
    SigningExecutionOn Adm exposed (traceLog hexec.events) G where
  honest_once := by
    intro r r' B B' hB hB' hAdmB hAdmB' hSlot hUnexp hUnexp'
    have hMem : B ∈ (hexec.events r).map SymEvent.block := by
      simpa [traceLog] using hB
    have hMem' : B' ∈ (hexec.events r').map SymEvent.block := by
      simpa [traceLog] using hB'
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hMem
    obtain ⟨ev', hev', rfl⟩ := List.mem_map.mp hMem'
    obtain ⟨k, hk, hEvEq⟩ := List.mem_iff_getElem.mp hev
    obtain ⟨k', hk', hEvEq'⟩ := List.mem_iff_getElem.mp hev'
    have hCust := hexec.hCustody r ⟨k, hk⟩
    have hCust' := hexec.hCustody r' ⟨k', hk'⟩
    simp only [Fin.getElem_fin, hEvEq] at hCust
    simp only [Fin.getElem_fin, hEvEq'] at hCust'
    have hHon : ev.honest = true := by
      rcases hCust hAdmB with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · exact False.elim (hUnexp hExp)
    have hHon' : ev'.honest = true := by
      rcases hCust' hAdmB' with ⟨h, _⟩ | ⟨_, hExp⟩
      · exact h
      · rw [hSlot] at hUnexp'
        exact False.elim (hUnexp' hExp)
    have hOnce := hexec.hHonOnce r r' ⟨k, hk⟩ ⟨k', hk'⟩
    simp only [Fin.getElem_fin, hEvEq, hEvEq'] at hOnce
    exact hOnce hAdmB hAdmB' hHon hHon' hSlot
  chain_order := hexec.toChainOrder
  id_inj := sym256_id_inj hexec.h256Inj (Or.inl rfl) hexec.hGFormed hexec.hAdm (traceLog hexec.events)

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
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.events))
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
      SymSignedAtNonGen256 hexec.h256 hexec.keyOf hexec.events hexec.gidSeed G R B ∧ Adm B)
    (hSigned' : ∀ B ∈ s₁' :: srest',
      SymSignedAtNonGen256 hexec.h256 hexec.keyOf hexec.events hexec.gidSeed G R B ∧ Adm B)
    (hRecent : R ≤ sTip.slot + φ)
    (hRecent' : R ≤ sTip'.slot + φ)
    {c c' : Chain}
    (hc : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256 hexec.keyOf hexec.events hexec.gidSeed G R B ∧ Adm B)
      G cl c)
    (hc' : GroundedHistory n
      (fun B => SymSignedAtNonGen256 hexec.h256 hexec.keyOf hexec.events hexec.gidSeed G R B ∧ Adm B)
      G cl' c')
    {h : Nat}
    (hDeep : h + n < (c ++ s₁ :: srest).length)
    (hDeep' : h + n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) h = blockAt? (c' ++ s₁' :: srest') h := by
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym256_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv hSig.1)
    · exact Or.inr (sym256_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv (hSigned' B hBs).1)
  exact exposure_certified_agreement_on hn
    (hexec.toSigningExecutionOn.weaken256 (fun _ h => h.2))
    (hClock.weaken256 (fun _ h => h.2))
    hBudget hL'
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- 256-bit symbolic no-early-signing helper. -/
theorem sym256_exposure_no_early_signing_on
    {n σ ℓ φ : Nat} (hn : 1 ≤ n)
    {Adm : Block → Prop} {exposed : Exposure} {G : Block}
    (hexec : SymbolicExecution256 Adm exposed G)
    (hClock : HonestClockOn Adm σ exposed (traceLog hexec.events))
    (hBudget : ExposureBounded n ℓ φ exposed)
    (hL : n ≤ ℓ + 1) (hL' : n + maxByzantine n + σ + 1 ≤ quorum n + ℓ)
    {c : Chain} (hc : ValidChain n c) (hHead : blockAt? c 0 = some G)
    (hAdm : ∀ B ∈ c, B ≠ G → Adm B)
    {R : Nat}
    (hSigned : ∀ B ∈ c, B ≠ G →
      SymSignedAtNonGen256 hexec.h256 hexec.keyOf hexec.events hexec.gidSeed G R B)
    {B : Block} (hB : B ∈ c) (hBG : B ≠ G)
    {r : Nat} (hr : B ∈ traceLog hexec.events r) :
    B.slot ≤ r + ℓ := by
  have hAvail : ∀ X ∈ c, AvailableAt (traceLog hexec.events) G X R := fun X hX =>
    sym256_availableAt_of_signedAt hexec.hGFormed.2 hexec.hValidEv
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
  h256 := cfg.h256
  extra := cfg.extra
  keyOf := symKeyOf n.val
  events := cfg.events
  hGFormed := ⟨by change (toModelBlock G).prev = none; dsimp only [toModelBlock]; rw [cfg.hG256.1]; rfl,
    by change (toModelBlock G).id = _; dsimp only [toModelBlock]; exact congrArg hashToNat cfg.hG256.2⟩
  hAdm := cfg.hAdmFormed
  hValidEv := cfg.hValidEv
  h256Inj := cfg.h256InjOn
  hCustody := cfg.hCustody
  hHonOnce := cfg.hHonOnce

lemma symSignedAtNonGen256_of_sigOn_held {C : Type} {I : molt_petit.Crypto C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I crypto n h256 sigOfHash)
    {b : molt_petit.Block} {s : molt_petit.Hash}
    (hSig : SigOn I crypto n b s)
    (hNeG : toModelBlock b ≠ G)
    (hHeld : ∃ sT : SymTerm, sigOfHash s = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n.val) gidSeed G R) sT) :
    SymSignedAtNonGen256 h256 (symKeyOf n.val) events gidSeed G R (toModelBlock b) := by
  obtain ⟨pre, sT', hId, hDec', hEq'⟩ := hVerify b s hSig
  obtain ⟨sT, hDec, hDer⟩ := hHeld
  have hSTEq : sT = sT' := by
    rw [hDec] at hDec'
    exact Option.some.inj hDec'
  subst hSTEq
  exact ⟨hNeG, pre, sT, hId, hDer, hEq'⟩

lemma symSignedAtNonGen256_of_sigHist_held {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash) :
    ∀ (bs : List (molt_petit.Block × molt_petit.Hash)) (ps ts : molt_petit.Hash),
      SigHist I crypto n ps bs ts →
      (∀ p ∈ bs, toModelBlock p.1 ≠ G →
        ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT ∧
          Derivable (publishedBy events (symKeyOf n.val) gidSeed G R) sT) →
      ∀ B ∈ (bs.map Prod.fst).map toModelBlock, B ≠ G →
        SymSignedAtNonGen256 h256 (symKeyOf n.val) events gidSeed G R B
  | [], _, _, _, _, B, hB, _ => by simp at hB
  | (b, s) :: rest, ps, ts, hSigHist, hHeld, B, hB, hNeG => by
    dsimp [SigHist] at hSigHist
    obtain ⟨hSig_b, _, hSig_rest⟩ := hSigHist
    simp only [List.map_cons, Prod.fst, List.mem_cons] at hB
    rcases hB with rfl | hB_rest
    · exact symSignedAtNonGen256_of_sigOn_held hVerify hSig_b hNeG
        (hHeld (b, s) (by simp) hNeG)
    · exact symSignedAtNonGen256_of_sigHist_held hVerify rest s ts hSig_rest
        (fun p hp => hHeld p (by simp [hp])) B hB_rest hNeG

lemma symSignedAtNonGen256_of_sigs_ok_held {C : Type} {I : molt_petit.Crypto C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash} {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block} {R : Nat}
    (hVerify : RustVerify256 I crypto n h256 sigOfHash) :
    ∀ (sc : molt_petit.SignedChain) {stripped : molt_petit.Chain},
      molt_petit.sigs_ok I n crypto sc = ok true →
      molt_petit.strip_sigs sc = ok stripped →
      SymHeldRustSuffixAt sigOfHash n.val events gidSeed G R sc →
      ∀ B ∈ toModelChain stripped, B ≠ G →
        SymSignedAtNonGen256 h256 (symKeyOf n.val) events gidSeed G R B
  | .SNil, stripped, _, hstrip, _, B, hB, _ => by
    rw [molt_petit.strip_sigs] at hstrip
    injection hstrip with hstrip
    subst hstrip
    simp [toModelChain] at hB
  | .SCons b s tl, stripped, hsig, hstrip, hHeld, B, hB, hNeG => by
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
      · exact symSignedAtNonGen256_of_sigOn_held hVerify ⟨i, key, hi, hkey, hvb⟩ hNeG
          (hHeld.1 hNeG)
      · exact symSignedAtNonGen256_of_sigs_ok_held hVerify tl hsig hst hHeld.2 B hBtl hNeG
    · simp at hsig

lemma symHeldRustSuffixAt_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) :
    ∀ {sc : molt_petit.SignedChain},
      SymHeldRustSuffixAt sigOfHash n events gidSeed G R₁ sc →
      SymHeldRustSuffixAt sigOfHash n events gidSeed G R₂ sc
  | .SNil, _ => trivial
  | .SCons _ _ _, ⟨h1, h2⟩ =>
    ⟨fun hNeG => let ⟨sT, hDec, hDer⟩ := h1 hNeG;
        ⟨sT, hDec, derivable_mono (publishedBy_mono hR) hDer⟩,
      symHeldRustSuffixAt_mono hR h2⟩

lemma symHeldRustChainAt_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) {bs : List (molt_petit.Block × molt_petit.Hash)}
    {sc : molt_petit.SignedChain}
    (h : SymHeldRustChainAt sigOfHash n events gidSeed G R₁ bs sc) :
    SymHeldRustChainAt sigOfHash n events gidSeed G R₂ bs sc :=
  ⟨fun p hp hNeG =>
    let ⟨sT, hDec, hDer⟩ := h.1 p hp hNeG
    ⟨sT, hDec, derivable_mono (publishedBy_mono hR) hDer⟩,
   symHeldRustSuffixAt_mono hR h.2⟩

private lemma match_tsSymSig_true {sT : SymTerm}
    {P : Nat → Nat → Nat → Nat → SymTerm → SymTerm → Nat → Nat → Bool}
    (h : (match Option.some sT with
      | Option.some (.sig i j (.pair (.nat s) (.pair (.nat ht) (.pair p (.pair (.hash pre) (.pair (.nat ch) (.nat ki))))))) =>
          P i j s ht p pre ch ki
      | _ => false) = true) :
    ∃ i j s ht p pre ch ki,
      sT = .sig i j (.pair (.nat s) (.pair (.nat ht) (.pair p (.pair (.hash pre) (.pair (.nat ch) (.nat ki)))))) ∧
      P i j s ht p pre ch ki = true := by
  cases sT with
  | sig i j m =>
    cases m with
    | pair a1 a2 =>
      cases a1 with
      | nat s =>
        cases a2 with
        | pair b1 b2 =>
          cases b1 with
          | nat ht =>
            cases b2 with
            | pair p c1 =>
              cases c1 with
              | pair c1a c1b =>
                cases c1a with
                | hash pre =>
                  cases c1b with
                  | pair c2a c2b =>
                    cases c2a with
                    | nat ch =>
                      cases c2b with
                      | nat ki => exact ⟨i, j, s, ht, p, pre, ch, ki, rfl, h⟩
                      | _ => exact absurd h Bool.false_ne_true
                    | _ => exact absurd h Bool.false_ne_true
                  | _ => exact absurd h Bool.false_ne_true
                | _ => exact absurd h Bool.false_ne_true
              | _ => exact absurd h Bool.false_ne_true
            | _ => exact absurd h Bool.false_ne_true
          | _ => exact absurd h Bool.false_ne_true
        | _ => exact absurd h Bool.false_ne_true
      | _ => exact absurd h Bool.false_ne_true
    | _ => exact absurd h Bool.false_ne_true
  | _ => exact absurd h Bool.false_ne_true

private lemma sigOfHash_natToHash256_of_tsSigOn {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm} {gidSeed : Nat}
    {n : Nat} {events : Nat → List SymEvent} {G : MoltPetit.Model.Block} {R : Nat}
    (hG : G.id = hashToNat (h256 (genesisPreimage gidSeed G)))
    {S : Set SymTerm}
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid256 h256 S events (symKeyOf n) gidSeed G r k)
    (hInj : Hash256InjOn h256 S)
    (hGPre : genesisPreimage gidSeed G ∈ S)
    {B : MoltPetit.Model.Block} {sig : MoltPetit.RawSignature}
    (hBNeG : B ≠ G)
    (hAdmB : SymFormed256 h256 S (symKeyOf n) gidSeed G B)
    (hSigOn : TSSigOn n (tsSymSigOps256 h256 sigOfHash) B sig)
    (hHeld : ∃ sT : SymTerm,
      0 ≤ sig ∧ sig.toNat < 2 ^ 256 ∧
      sigOfHash (natToHash256 sig.toNat) = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n) gidSeed G R) sT) :
    SymSignedAtNonGen256 h256 (symKeyOf n) events gidSeed G R B := by
  obtain ⟨sT, hNonneg, hLt256, hDec, hDer⟩ := hHeld
  dsimp [TSSigOn, tsSymSigOps256] at hSigOn
  split_ifs at hSigOn with hCond
  rw [hDec] at hSigOn
  obtain ⟨i, j, s, ht, p, pre, ch, ki, hsT, hDecEq⟩ := match_tsSymSig_true hSigOn
  simp only [Nat.unpair_pair, decide_eq_true_eq] at hDecEq
  rcases hDecEq with ⟨hi, hj, hjki, hs, hht, hp, hBid⟩
  have hp' : p = optNatTerm B.prev := by
    have hmap : Option.map Int.toNat (Option.map Int.ofNat B.prev) = B.prev := by
      cases B.prev <;> rfl
    rw [hmap] at hp
    exact hp
  have hBid' : B.id = hashToNat (h256 pre) := by
    have : (B.id : Int) = Int.ofNat (hashToNat (h256 pre)) := hBid
    exact Int.ofNat.inj this
  have hsT_eq : sT = .sig i j (blockMsg
      (MoltPetit.Model.Block.mk s ht B.prev 0 ch ki) (.hash pre)) := by
    rw [hsT, hp']
    rfl
  have hDerSig : Derivable (publishedBy events (symKeyOf n) gidSeed G R)
      (.sig i j (blockMsg (MoltPetit.Model.Block.mk s ht B.prev 0 ch ki) (.hash pre))) := by
    rw [← hsT_eq]; exact hDer
  have hsMem : SymTerm.sig i j (blockMsg
      (MoltPetit.Model.Block.mk s ht B.prev 0 ch ki) (.hash pre)) ∈
      publishedBy events (symKeyOf n) gidSeed G R :=
    derivable_sig_mem (@publishedBy_atomic events (symKeyOf n) gidSeed G R) hDerSig
  have hsNotInit : SymTerm.sig i j (blockMsg
      (MoltPetit.Model.Block.mk s ht B.prev 0 ch ki) (.hash pre)) ∉
      initialPub (symKeyOf n) gidSeed G := by
    intro hInit
    rcases hInit with h1 | h2
    · cases h1
    · simp only [SymTerm.sig.injEq] at h2
      obtain ⟨_, _, _, hIdTEq, _, _⟩ := blockMsg_eq_fields256 h2.2.2
      have hPreEq : pre = genesisPreimage gidSeed G := SymTerm.hash.inj hIdTEq
      obtain ⟨idT_B, hFB⟩ := hAdmB
      cases hFB with
      | genesis _ _ _ => exact absurd rfl hBNeG
      | @step P _ pIdT _ hPreBInS _ hBIdB =>
        have hEqPre : blockPreimage B (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) =
            genesisPreimage gidSeed G := by
          apply hInj hPreBInS hGPre
          apply hashToNat_inj
          rw [← hBIdB, hBid', hPreEq]
        simp [blockPreimage, genesisPreimage] at hEqPre
  rcases hsMem with hInit | ⟨r, _, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · rcases hPub with ⟨_, hEqHash⟩ | hEqSig
    · exfalso
      cases hf : ev.formed <;>
        simp [SymEvent.idTerm, hf] at hEqHash
    · simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ :=
        blockMsg_eq_fields256 hEqSig.2.2
      have hFormed : ev.formed = true := by
        cases hf : ev.formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          cases hIdTEq
        · rfl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
      have hVal := symEventValid256_formed (hValidEv r ⟨k, hk⟩) hFormed
      have hPreEq : pre = blockPreimage (events r)[k].block (events r)[k].parentSig := by
        have : SymTerm.hash (blockPreimage (events r)[k].block (events r)[k].parentSig) =
            SymTerm.hash pre := by
          simpa [SymEvent.idTerm, hFormed] using hIdTEq.symm
        exact (SymTerm.hash.inj this).symm
      have hPreInS : pre ∈ S := by rw [hPreEq]; exact hVal.1
      obtain ⟨idT_B, hFB⟩ := hAdmB
      cases hFB with
      | genesis _ _ _ => exact absurd rfl hBNeG
      | @step P _ pIdT _ hPreBInS _ hBIdB =>
        have hPreBEq : blockPreimage B (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) = pre := by
          apply hInj hPreBInS hPreInS
          apply hashToNat_inj
          rw [← hBIdB, hBid']
        rw [hPreEq] at hPreBEq
        obtain ⟨hS1, hH1, hP1, _, hC1, hK1⟩ := blockPreimage_eq_fields256 hPreBEq
        refine ⟨hBNeG, pre, sT, hBid', hDer, ?_⟩
        rw [hsT_eq]
        congr 1
        simp only [blockMsg, hs, hht]
        dsimp only at hCh
        rw [hCh, ← hC1, ← hjki, hj]

lemma symSignedAtNonGen256_of_ts_sigsOk_held {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm} {gidSeed : Nat}
    {n : Nat} {events : Nat → List SymEvent} {G : MoltPetit.Model.Block} {R : Nat}
    (hG : G.id = hashToNat (h256 (genesisPreimage gidSeed G)))
    {S : Set SymTerm}
    (hValidEv : ∀ (r : Nat) (k : Fin (events r).length),
      SymEventValid256 h256 S events (symKeyOf n) gidSeed G r k)
    (hInj : Hash256InjOn h256 S)
    (hGPre : genesisPreimage gidSeed G ∈ S) :
    ∀ {sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature},
      MoltPetit.sigsOk n (tsSymSigOps256 h256 sigOfHash)
        (MoltPetit.Model.toTSSigned sc) = true →
      SymHeldTSChainAt256 sigOfHash n events gidSeed G R sc →
      (∀ B ∈ MoltPetit.Model.stripSigs sc, B ≠ G →
        SymFormed256 h256 S (symKeyOf n) gidSeed G B) →
      ∀ B ∈ MoltPetit.Model.stripSigs sc, B ≠ G →
        SymSignedAtNonGen256 h256 (symKeyOf n) events gidSeed G R B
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
    · exact sigOfHash_natToHash256_of_tsSigOn hG hValidEv hInj hGPre hNeG
        (hAdm sb.block (by simp [MoltPetit.Model.stripSigs]) hNeG)
        hsig.1 (hHeld sb (by simp) hNeG)
    · exact symSignedAtNonGen256_of_ts_sigsOk_held hG hValidEv hInj hGPre hsig.2
        (fun x hx => hHeld x (by simp [hx]))
        (fun X hX hXNe => hAdm X (List.mem_cons_of_mem sb.block hX) hXNe)
        B hB_rest hNeG

lemma symHeldTSChainAt256_mono {sigOfHash : molt_petit.Hash → Option SymTerm}
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : MoltPetit.Model.Block}
    {R₁ R₂ : Nat} (hR : R₁ ≤ R₂)
    {sc : MoltPetit.Model.SignedChain MoltPetit.RawSignature}
    (h : SymHeldTSChainAt256 sigOfHash n events gidSeed G R₁ sc) :
    SymHeldTSChainAt256 sigOfHash n events gidSeed G R₂ sc := by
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
