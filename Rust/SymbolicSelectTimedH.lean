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

private lemma mem_traceLog_iff256H {events : Nat → List SymEvent} {r : Nat} {B : Block} :
    B ∈ traceLog events r ↔ ∃ k : Fin (events r).length, (events r)[k].block = B := by
  classical
  simp only [traceLog, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨ev, hev, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨(events r)[k], List.getElem_mem k.isLt, hk⟩

private lemma symFormedTerm256_specH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block} {idT : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) :
    ∃ pre ∈ S, idT = .hash pre ∧ B.id = Rust.hashToNat (h256 pre) := by
  cases hF with
  | genesis hS _ hId => exact ⟨genesisPreimage gidSeed G, hS, rfl, hId⟩
  | @step P B pIdT _ hS _ hId =>
    exact ⟨blockPreimage B (SymTerm.sig (keyOf P).1 (keyOf P).2 (blockMsg P pIdT)),
      hS, rfl, hId⟩

private lemma symFormedTerm256_isHashH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {gidSeed : Nat} {G B : Block} {idT : SymTerm}
    (hF : SymFormedTerm256 h256 S keyOf gidSeed G B idT) :
    IsHashTerm idT := by
  cases hF <;> simp [IsHashTerm]

private lemma symEventValid256_formedH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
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

private lemma symEventValid256_unformedH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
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
/-- `(C2)` Horizon-`H` derived `ChainOrderOn` (for `r ≤ H + 1`) under 256-bit `h256`. -/
theorem sym256_chainOrderOnH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    (hInj : Hash256InjOn h256 S)
    {Adm : Block → Prop} {keyOf : Block → Nat × Nat}
    {gidSeed H : Nat} {G : Block} {events : Nat → List SymEvent}
    (hGS : genesisPreimage gidSeed G ∈ S)
    (hG : G.prev = Option.none ∧ G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hAdm : ∀ ⦃B : Block⦄, Adm B → SymFormed256 h256 S keyOf gidSeed G B)
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
      SymEventValid256 h256 S events keyOf gidSeed G r k) :
    ∀ ⦃r : Nat⦄ ⦃B C : Block⦄, r ≤ H + 1 →
      B ∈ traceLog events r → Adm B →
      AvailableAt (traceLog events) G C (H + 1) →
      (C = G ∨ Adm C) →
      B.prev = some C.id → AvailableAt (traceLog events) G C r := by
  intro r B C hrH hrB hAdmB _hSC hC hPrev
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
      ⟨r, mem_traceLog_iff256H.mp hrB⟩
    let r₁ := Nat.find hExR
    have hr₁_le : r₁ ≤ r := Nat.find_min' hExR (mem_traceLog_iff256H.mp hrB)
    have hr₁H : r₁ ≤ H + 1 := le_trans hr₁_le hrH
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
          have hr'H : r' ≤ H + 1 := le_trans (Nat.le_of_lt hr'lt) hr₁H
          have hVal' := symEventValid256_formedH (hValidEv r' hr'H ⟨j, hj⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r')[j].block (events r')[j].parentSig := by
            simpa [idT_B, pre_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', _, hCh, hKi⟩ := blockPreimage_eq_fields256H hIdTermEq
          have hIdEq : B.id = (events r')[j].block.id := by
            rw [hBId, hVal'.2.1, ← hIdTermEq]
          have hBlkEq : (events r')[j].block = B :=
            (block_eq_of_fields256H hSlot hHeight hPrev' hIdEq hCh hKi).symm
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
          have hVal' := symEventValid256_formedH (hValidEv r₁ hr₁H ⟨j, hjLtLen⟩) hFormed'
          have hIdTermEq : blockPreimage B parentSig =
              blockPreimage (events r₁)[j].block (events r₁)[j].parentSig := by
            simpa [idT_B, pre_B, SymEvent.idTerm, hFormed'] using hEq'
          obtain ⟨hSlot, hHeight, hPrev', _, hCh, hKi⟩ := blockPreimage_eq_fields256H hIdTermEq
          have hIdEq : B.id = (events r₁)[j].block.id := by
            rw [hBId, hVal'.2.1, ← hIdTermEq]
          have hBlkEq : (events r₁)[j].block = B :=
            (block_eq_of_fields256H hSlot hHeight hPrev' hIdEq hCh hKi).symm
          exact Nat.find_min hExK hjLtK ⟨hjLtLen, hBlkEq⟩
        · simp [idT_B, SymEvent.sigTerm] at hSig'
    have hFormed₁ : (events r₁)[k₁].formed = true := by
      cases hf : (events r₁)[k₁].formed
      · exfalso
        have hVal₁ := symEventValid256_unformedH (hValidEv r₁ hr₁H ⟨k₁, hk₁⟩) hf
        have hBId' : (events r₁)[k₁].block.id = Rust.hashToNat (h256 pre_B) := by
          rw [hk₁_block]; exact hBId
        exact hidT_not_mem (hVal₁ pre_B hPreInS hBId')
      · rfl
    have hVal₁ := symEventValid256_formedH (hValidEv r₁ hr₁H ⟨k₁, hk₁⟩) hFormed₁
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
        obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256H h2.2.2
        obtain ⟨pre_P, _, hpIdTEq, hPIdEq⟩ := symFormedTerm256_specH hFP
        have hPrePEq : pre_P = genesisPreimage gidSeed G := by
          have : SymTerm.hash pre_P = SymTerm.hash (genesisPreimage gidSeed G) := by
            rw [← hpIdTEq, hIdTEq]
          exact SymTerm.hash.inj this
        have hIdEq : P.id = G.id := by
          rw [hPIdEq, hPrePEq, ← hG.2]
        exact hCG (block_eq_of_fields256H hSlot hHeight hPrev' hIdEq hCh hKi)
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
      cases hf : (events r_P)[j_P].formed <;>
        simp [parentSig, SymEvent.idTerm, hf] at hEqHash
    · simp only [parentSig, SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev', hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256H hEqSig.2.2
      have hpIdTHash : IsHashTerm pIdT := symFormedTerm256_isHashH hFP
      have hFormedP : (events r_P)[j_P].formed = true := by
        cases hf : (events r_P)[j_P].formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          rw [hIdTEq] at hpIdTHash
          simp [IsHashTerm] at hpIdTHash
        · rfl
      have hrPH : r_P ≤ H + 1 := le_trans hr_P_le hr₁H
      have hValP := symEventValid256_formedH (hValidEv r_P hrPH ⟨j_P, hj_P⟩) hFormedP
      obtain ⟨pre_P, _, hpIdTEq, hPIdEq⟩ := symFormedTerm256_specH hFP
      have hPreEq : blockPreimage (events r_P)[j_P].block (events r_P)[j_P].parentSig = pre_P := by
        have : SymTerm.hash (blockPreimage (events r_P)[j_P].block (events r_P)[j_P].parentSig) =
            SymTerm.hash pre_P := by
          simpa [SymEvent.idTerm, hFormedP, hpIdTEq] using hIdTEq.symm
        exact SymTerm.hash.inj this
      have hIdEq : (events r_P)[j_P].block.id = P.id := by
        rw [hValP.2.1, hPreEq, hPIdEq]
      have hBlkEq : (events r_P)[j_P].block = P :=
        block_eq_of_fields256H hSlot.symm hHeight.symm hPrev'.symm hIdEq hCh.symm hKi.symm
      exact Or.inr ⟨r_P, le_trans hr_P_le hr₁_le, mem_traceLog_iff256H.mpr ⟨⟨j_P, hj_P⟩, hBlkEq⟩⟩

/-- `(C3)` Horizon-`H` derived `hbridge` (non-genesis) for `R ≤ H + 1`. -/
theorem sym256_hbridge_nonGenH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed H : Nat} {G : Block} {R : Nat} (hR : R ≤ H + 1)
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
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
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256H h2.2.2
      have hPreEq : pre = genesisPreimage gidSeed G := SymTerm.hash.inj hIdTEq
      have hIdEq : B.id = G.id := by
        rw [hBId, hPreEq, ← hG]
      exact hBG (block_eq_of_fields256H hSlot hHeight hPrev hIdEq hCh hKi)
  rcases hsMem with hInit | ⟨r, hrR, ev, hev, hPub⟩
  · exact absurd hInit hsNotInit
  · rcases hPub with ⟨_, hEqHash⟩ | hEqSig
    · exfalso
      cases hf : ev.formed <;> simp [SymEvent.idTerm, hf] at hEqHash
    · simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
      obtain ⟨hSlot, hHeight, hPrev, hIdTEq, hCh, hKi⟩ := blockMsg_eq_fields256H hEqSig.2.2
      have hFormed : ev.formed = true := by
        cases hf : ev.formed
        · simp only [SymEvent.idTerm, hf, Bool.false_eq_true, ↓reduceIte] at hIdTEq
          cases hIdTEq
        · rfl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hev
      have hVal := symEventValid256_formedH (hValidEv r (le_trans hrR hR) ⟨k, hk⟩) hFormed
      have hPreEq : pre = blockPreimage (events r)[k].block (events r)[k].parentSig := by
        have : SymTerm.hash (blockPreimage (events r)[k].block (events r)[k].parentSig) =
            SymTerm.hash pre := by
          simpa [SymEvent.idTerm, hFormed] using hIdTEq.symm
        exact (SymTerm.hash.inj this).symm
      have hIdEq : B.id = (events r)[k].block.id := by
        rw [hBId, hPreEq, ← hVal.2.1]
      have hBlkEq : B = (events r)[k].block :=
        block_eq_of_fields256H hSlot hHeight hPrev hIdEq hCh hKi
      exact ⟨r, hrR, mem_traceLog_iff256H.mpr ⟨⟨k, hk⟩, hBlkEq.symm⟩⟩

/-- `(C3)` Horizon-`H` derived `AvailableAt` from `SymSignedAtNonGen256` (or `B = G`). -/
theorem sym256_availableAt_of_signedAtH {h256 : SymTerm → molt_petit.Hash} {S : Set SymTerm}
    {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed H : Nat} {G : Block} {R : Nat} (hR : R ≤ H + 1)
    (hG : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hValidEv : ∀ r ≤ H + 1, ∀ (k : Fin (events r).length),
      SymEventValid256 h256 S events keyOf gidSeed G r k)
    ⦃B : Block⦄ (h : B = G ∨ SymSignedAtNonGen256 h256 keyOf events gidSeed G R B) :
    AvailableAt (traceLog events) G B R := by
  rcases h with rfl | hSym
  · exact Or.inl rfl
  · exact Or.inr (sym256_hbridge_nonGenH hR hG hValidEv hSym)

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
  have hMem : B ∈ (r.events r_sig).map SymEvent.block := by
    simpa [SymbolicSyncRun256H.log, traceLog] using hLog
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨k, hk, hEvEq⟩ := List.mem_iff_getElem.mp hev
  have hCust := r.hCustody r_sig hr_sig ⟨k, hk⟩
  simp only [Fin.getElem_fin, hEvEq] at hCust
  rcases hCust hSlotLe hAdm hFilt hNeG with ⟨hHon, _⟩ | ⟨_, hExp⟩
  · have hProd := r.hHonestProd r_sig hr_sig ⟨k, hk⟩
    simp only [Fin.getElem_fin, hEvEq] at hProd
    obtain ⟨p, s, τ, hs1, hsH, hProdEq, hPreLe, hτLe, hDiv⟩ := hProd hSlotLe hAdm hFilt hNeG hHon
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
    sym256_chainOrderOnH r.h256Inj (Or.inl rfl)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed) r.hAdmFormed r.hValidEv hrH
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostLo := r.hPostLo
  hPostHi := r.hPostHi
  hRecvPreAvail := fun p s c hs1 hsH hc B hB =>
    sym256_availableAt_of_signedAtH (pre_div_le_H1 r p s hs1 hsH)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed).2 r.hValidEv
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPreSigned p s c hs1 hsH hc B hB hBG))
  hRecvPostAvail := fun p s c hs1 hsH hc B hB =>
    sym256_availableAt_of_signedAtH (post_div_le_H1 r p s hs1 hsH)
      (mkGenesisBlock_formed256H r.h256 r.gidSeed).2 r.hValidEv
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
    have hPreOv' : ∀ c ∈ toChainList (exec.recvPreRust p (s + 1)),
        ChainNoOverflow n (toModelChain c) := by
      intro c hc; rw [← toChainList256_eq] at hc; exact exec.hPreOv p (s + 1) hs c hc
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
      hPreOv' hPreAdm' hPostLen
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
      exact foldl_sel_len_le (toChainList (exec.recvPreRust p (s + 1)))
        (toModelChain (exec.rustPost p s)) hPreOv' hPostLen
    have hPostOv' : ∀ c ∈ toChainList (exec.recvPostRust p (s + 1)),
        ChainNoOverflow n (toModelChain c) := by
      intro c hc; rw [← toChainList256_eq] at hc; exact exec.hPostOv p (s + 1) hs c hc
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
      hPostOv' hPostAdm' hPreLen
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
      exact foldl_sel_len_le (toChainList (exec.recvPostRust p (s + 1)))
        (toModelChain (exec.rustPre p (s + 1))) hPostOv' hPreLen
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
    let preFilt := (exec.recvPreSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPreFiltSigs : ∀ cand ∈ preFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPreFiltOv : ∀ cand ∈ preFilt,
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      rw [← toModelSignedChain256_eq]
      exact exec.hPreOv p (s + 1) hs cand hm.1 (by rw [toModelSignedChain256_eq]; exact hm.2)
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
      hPreFiltSigs hPreFiltBlock hPreFiltOv hPostLen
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
      exact foldl_sel_signed_len_le preFilt (toModelChain (exec.rustPost p s)) hPreFiltOv hPostLen
    let postFilt := (exec.recvPostSigned p (s + 1)).filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPostFiltSigs : ∀ cand ∈ postFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPostFiltOv : ∀ cand ∈ postFilt,
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      rw [← toModelSignedChain256_eq]
      exact exec.hPostOv p (s + 1) hs cand hm.1 (by rw [toModelSignedChain256_eq]; exact hm.2)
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
      hPostFiltSigs hPostFiltBlock hPostFiltOv hPreLen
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
      exact foldl_sel_signed_len_le postFilt (toModelChain (exec.rustPre p (s + 1))) hPostFiltOv hPreLen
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
