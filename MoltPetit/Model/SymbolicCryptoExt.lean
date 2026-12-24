import Spec.SymbolicCryptoExt
import Spec.Statements
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.SymbolicBridge
import MoltPetit.Model.LivenessSyncRun
import MoltPetit.Model.ExposureSafety
import MoltPetit.Model.ExposureCert
import MoltPetit.Model.Pass28
import MoltPetit.TS.Bridge

/-!
# Extended Symbolic Crypto Bridge and I6 Corollaries

Provides:
- `natToTerm?_sound`: soundness of the partial inverse `natToTerm?`.
- `symSignedAtNonGen_of_sigsOk`: lifts `sigsOk` + `SymSignedChainAt` to
  `SymSignedAtNonGen` for key-rotation theorems (I3).
- `symHashed_id_inj`, `sym_chainsIdInjective_of_symHashed`,
  `sym_chainsIdInjective_of_hashed`, `sym_signedHashInjective_of_hashed`,
  `idInjective_of_symHashed`: derives `ChainsIdInjective` / `SignedHashInjective`
  from domain-separated unchained symbolic hashing (I4/I5a).
- `symFormed_of_tsFormed`, `symSignedAtNonGen_of_tsSigsOk`: bridges TypeScript
  `tsSymSigOps` + `SymSignedTSChainAt` into `SymFormed` / `SymSignedAtNonGen` (I2a).
- `SigningCustodyIdOn.weaken` and all 11 I6 symbolic corollaries (cross-node finality,
  per-mode timed liveness, and `ever` / no-lookback safety).
-/

namespace MoltPetit.Model

/-! ## Partial Inverse Soundness and Monotonicity Helpers -/

private lemma natToTermAux_sound :
    ∀ (fuel v : Nat) {t : SymTerm},
      natToTermAux fuel v = Option.some t → v = termToNat t := by
  intro fuel
  induction fuel with
  | zero =>
    intro v t h
    simp [natToTermAux] at h
  | succ fuel ih =>
    intro v t h
    dsimp only [natToTermAux] at h
    split_ifs at h with h0 h1 h1b h2 h3 h4 h5
    · cases h
      simp [termToNat, ← h0, Nat.pair_unpair]
    · cases h
      have hpu : Nat.pair v.unpair.1 v.unpair.2 = v := Nat.pair_unpair v
      simp only [termToNat, ← h1, ← h1b, hpu]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      have hpu : Nat.pair v.unpair.1 v.unpair.2 = v := Nat.pair_unpair v
      simp only [termToNat, ← h2, ← ih _ ha, hpu]
    · cases hq1 : natToTermAux fuel v.unpair.2.unpair.1 with
      | none => simp [hq1] at h
      | some a =>
        cases hq2 : natToTermAux fuel v.unpair.2.unpair.2 with
        | none => simp [hq1, hq2] at h
        | some b =>
          simp only [hq1, hq2] at h
          cases h
          have ha := ih _ hq1
          have hb := ih _ hq2
          have hq : Nat.pair v.unpair.2.unpair.1 v.unpair.2.unpair.2 = v.unpair.2 :=
            Nat.pair_unpair v.unpair.2
          have hp : Nat.pair v.unpair.1 v.unpair.2 = v := Nat.pair_unpair v
          simp only [termToNat, ← h3, ← ha, ← hb, hq, hp]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      have hpu : Nat.pair v.unpair.1 v.unpair.2 = v := Nat.pair_unpair v
      simp only [termToNat, ← h4, ← ih _ ha, hpu]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have hr : Nat.pair v.unpair.2.unpair.2.unpair.1 v.unpair.2.unpair.2.unpair.2 =
          v.unpair.2.unpair.2 := Nat.pair_unpair _
      have hq : Nat.pair v.unpair.2.unpair.1 v.unpair.2.unpair.2 = v.unpair.2 :=
        Nat.pair_unpair _
      have hp : Nat.pair v.unpair.1 v.unpair.2 = v := Nat.pair_unpair v
      simp only [termToNat, ← h5, ← ih _ hm, hr, hq, hp]

/-- Soundness of `natToTerm?`: decoding `v` to `some t` implies `v = termToNat t`. -/
theorem natToTerm?_sound {v : Nat} {t : SymTerm}
    (h : natToTerm? v = Option.some t) : v = termToNat t :=
  natToTermAux_sound (v + 1) v h

/-- Monotonicity of `publishedBy` in the real-slot bound `R`. -/
theorem symExt_publishedBy_mono {events : Nat → List SymEvent} {keyOf : Block → Nat × Nat}
    {gidSeed : Nat} {G : Block} {R R' : Nat} (hRR' : R ≤ R') :
    publishedBy events keyOf gidSeed G R ⊆ publishedBy events keyOf gidSeed G R' := by
  intro t ht
  rcases ht with hInit | ⟨r, hr, ev, hev, hpub⟩
  · exact Or.inl hInit
  · exact Or.inr ⟨r, le_trans hr hRR', ev, hev, hpub⟩

/-- Monotonicity of `Derivable` under set inclusion. -/
theorem symExt_derivable_mono {pub pub' : Set SymTerm} (hSub : pub ⊆ pub')
    {t : SymTerm} (h : Derivable pub t) : Derivable pub' t := by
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

/-- Monotonicity of `SymSignedAtNonGen` in `R`. -/
theorem symSignedAtNonGen_mono {keyOf : Block → Nat × Nat} {events : Nat → List SymEvent}
    {gidSeed : Nat} {G : Block} {R R' : Nat} (hRR' : R ≤ R')
    {B : Block} (h : SymSignedAtNonGen keyOf events gidSeed G R B) :
    SymSignedAtNonGen keyOf events gidSeed G R' B := by
  rcases h with ⟨hBG, idT, s, hHash, hId, hDer, hs⟩
  exact ⟨hBG, idT, s, hHash, hId, symExt_derivable_mono (symExt_publishedBy_mono hRR') hDer, hs⟩

/-- Monotonicity of `GroundedCert` in the signing predicate. -/
theorem sym_groundedCert_mono {n : Nat} {S₁ S₂ : Block → Prop} {G : Block}
    (hSub : ∀ ⦃B : Block⦄, S₁ B → S₂ B) {cl : CertClaim}
    (hcl : GroundedCert n S₁ G cl) : GroundedCert n S₂ G cl := by
  induction hcl with
  | genesis hOk hSlot => exact GroundedCert.genesis hOk hSlot
  | extend cl b _ hH hS hP hSig hD ih =>
    exact GroundedCert.extend cl b ih hH hS hP (hSub hSig) hD

/-- Monotonicity of `GroundedHistory` in the signing predicate. -/
theorem sym_groundedHistory_mono {n : Nat} {S₁ S₂ : Block → Prop} {G : Block}
    (hSub : ∀ ⦃B : Block⦄, S₁ B → S₂ B) {cl : CertClaim} {c : Chain}
    (hc : GroundedHistory n S₁ G cl c) : GroundedHistory n S₂ G cl c :=
  { valid := hc.valid
    head := hc.head
    tip := hc.tip
    tail_eq := hc.tail_eq
    len_eq := hc.len_eq
    signed := fun B hB => (hc.signed B hB).elim Or.inl (fun hs => Or.inr (hSub hs)) }

/-! ## I3 Bridge: `sigsOk` + `SymSignedChainAt` → `SymSignedAtNonGen` -/

/-- Lift `sigsOk` over `symSigOps`/`symRegistry` and check-time signature holding
    `SymSignedChainAt` to `SymSignedAtNonGen` on every non-genesis block of `sc`. -/
theorem symSignedAtNonGen_of_sigsOk
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : Block} {R : Nat}
    {sc : SignedChain SymTerm}
    (hSigs : sigsOk n symSigOps symRegistry sc = true)
    (hSc : SymSignedChainAt n events gidSeed G R sc) :
    ∀ B ∈ stripSigs sc, B ≠ G → SymSignedAtNonGen (symKeyOf n) events gidSeed G R B := by
  intro B hB hBG
  have hMem : ∃ sb ∈ sc, sb.block = B := by
    simpa [stripSigs] using hB
  obtain ⟨sb, hsb, rfl⟩ := hMem
  have hSigOk : sigOk n symSigOps symRegistry sb = true :=
    (List.all_eq_true.mp hSigs) sb hsb
  dsimp only [sigOk, symSigOps, symRegistry] at hSigOk
  cases hNat : natToTerm? sb.block.id with
  | none => simp [hNat] at hSigOk
  | some idT =>
    cases idT with
    | hash t =>
      simp only [hNat, decide_eq_true_eq] at hSigOk
      have hIdEq : sb.block.id = termToNat (.hash t) := natToTerm?_sound hNat
      have hDer : Derivable (publishedBy events (symKeyOf n) gidSeed G R) sb.sig :=
        hSc sb hsb hBG
      exact ⟨hBG, .hash t, sb.sig, trivial, hIdEq, hDer, hSigOk⟩
    | nat _ => simp [hNat] at hSigOk
    | none => simp [hNat] at hSigOk
    | some _ => simp [hNat] at hSigOk
    | pair _ _ => simp [hNat] at hSigOk
    | sig _ _ _ => simp [hNat] at hSigOk

/-! ## I4/I5a Bridge: Unchained Hashing → `ChainsIdInjective` / `SignedHashInjective` -/

private lemma optNatTerm_inj {a b : Option Nat} (h : optNatTerm a = optNatTerm b) : a = b := by
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockPreimage_fields_eq {B B' : Block} {p p' : SymTerm}
    (h : blockPreimage B p = blockPreimage B' p') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, hSlot, hHeight, hPrev, _, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_inj hPrev, hCh, hKi⟩

private lemma genesisPreimage_fields_eq {gidSeed : Nat} {B B' : Block}
    (h : genesisPreimage gidSeed B = genesisPreimage gidSeed B') :
    B.slot = B'.slot ∧ B.height = B'.height ∧
    B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [genesisPreimage, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨_, _, hSlot, hHeight, hCh, hKi⟩
  exact ⟨hSlot, hHeight, hCh, hKi⟩

private lemma block_eq_fields {B B' : Block}
    (hSlot : B.slot = B'.slot) (hHeight : B.height = B'.height)
    (hPrev : B.prev = B'.prev) (hId : B.id = B'.id)
    (hCh : B.contentsHash = B'.contentsHash) (hKi : B.keyIndex = B'.keyIndex) :
    B = B' := by
  cases B; cases B'
  simp only at hSlot hHeight hPrev hId hCh hKi
  subst hSlot hHeight hPrev hId hCh hKi
  rfl

/-- Collision resistance across `SymHashed` blocks (covering both `SymGenesisHashed`
    and `SymBlockHashed` via domain tags `0` and `1`, even with made-up parents). -/
theorem symHashed_id_inj {gidSeed : Nat} {B B' : Block}
    (hB : SymHashed gidSeed B) (hB' : SymHashed gidSeed B')
    (hId : B.id = B'.id) : B = B' := by
  rcases hB with ⟨hPrev, hIdB⟩ | ⟨p, hIdB⟩ <;> rcases hB' with ⟨hPrev', hIdB'⟩ | ⟨p', hIdB'⟩
  · have hT := termToNat_injective (hIdB.symm.trans (hId.trans hIdB'))
    simp only [SymTerm.hash.injEq] at hT
    obtain ⟨hSlot, hHeight, hCh, hKi⟩ := genesisPreimage_fields_eq hT
    exact block_eq_fields hSlot hHeight (by rw [hPrev, hPrev']) hId hCh hKi
  · have hT := termToNat_injective (hIdB.symm.trans (hId.trans hIdB'))
    simp [genesisPreimage, blockPreimage] at hT
  · have hT := termToNat_injective (hIdB.symm.trans (hId.trans hIdB'))
    simp [genesisPreimage, blockPreimage] at hT
  · have hT := termToNat_injective (hIdB.symm.trans (hId.trans hIdB'))
    simp only [SymTerm.hash.injEq] at hT
    obtain ⟨hSlot, hHeight, hPrev, hCh, hKi⟩ := blockPreimage_fields_eq hT
    exact block_eq_fields hSlot hHeight hPrev hId hCh hKi

private theorem symHashed_of_symChainHashed {gidSeed : Nat} {c : Chain}
    (hc : SymChainHashed gidSeed c) {B : Block} (hB : B ∈ c) : SymHashed gidSeed B := by
  rcases Nat.eq_zero_or_pos B.height with h0 | hpos
  · exact Or.inl ((hc B hB).1 h0)
  · exact Or.inr ((hc B hB).2 hpos)

/-- Derive `ChainsIdInjective c c'` when every block on `c` and `c'` is `SymHashed`. -/
theorem sym_chainsIdInjective_of_symHashed {gidSeed : Nat} {c c' : Chain}
    (hc : ∀ B ∈ c, SymHashed gidSeed B) (hc' : ∀ B ∈ c', SymHashed gidSeed B) :
    ChainsIdInjective c c' := by
  intro B B' hB hB' hId
  have hHB : SymHashed gidSeed B := by
    rcases hB with hBc | hBc'
    · exact hc B hBc
    · exact hc' B hBc'
  have hHB' : SymHashed gidSeed B' := by
    rcases hB' with hB'c | hB'c'
    · exact hc B' hB'c
    · exact hc' B' hB'c'
  exact symHashed_id_inj hHB hHB' hId

/-- Derive `ChainsIdInjective c c'` from `SymChainHashed gidSeed` on `c` and `c'`. -/
theorem sym_chainsIdInjective_of_hashed {gidSeed : Nat} {c c' : Chain}
    (hc : SymChainHashed gidSeed c) (hc' : SymChainHashed gidSeed c') :
    ChainsIdInjective c c' :=
  sym_chainsIdInjective_of_symHashed
    (fun _ hB => symHashed_of_symChainHashed hc hB)
    (fun _ hB => symHashed_of_symChainHashed hc' hB)

/-- Derive `SignedHashInjective` for Mode-3 certified suffixes over `SymHashed gidSeed`. -/
theorem sym_signedHashInjective_of_hashed {n gidSeed : Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {Occurred : Block → Prop} {G : Block}
    (hG : SymGenesisHashed gidSeed G) :
    SignedHashInjective
      (fun B => Occurred B ∧ SignedFormed n ops registry (SymHashed gidSeed) B) G := by
  intro B B' hB hB' hId
  have hHB : SymHashed gidSeed B := by
    rcases hB with rfl | ⟨_, _, hF⟩
    · exact Or.inl hG
    · exact hF
  have hHB' : SymHashed gidSeed B' := by
    rcases hB' with rfl | ⟨_, _, hF'⟩
    · exact Or.inl hG
    · exact hF'
  exact symHashed_id_inj hHB hHB' hId

/-- Derive abstract `IdInjective record` whenever every logged block is `SymHashed`. -/
theorem idInjective_of_symHashed {gidSeed : Nat} {record : SlotRecord}
    (hRec : ∀ s, ∀ B ∈ record s, SymHashed gidSeed B) : IdInjective record := by
  intro r r' B B' hB hB' hId
  exact symHashed_id_inj (hRec r B hB) (hRec r' B' hB') hId

/-! ## I2a Bridge: TypeScript `tsSymSigOps` → `SymFormed` and `SymSignedAtNonGen` -/

private lemma tsSymSigOps_verify_of_symId {n gidSeed : Nat} {G B : Block} {idT : SymTerm}
    {ps : MoltPetit.RawSignature}
    (hId : SymFormedTerm (symKeyOf n) gidSeed G B idT)
    (hSig : TSSigOn n (tsSymSigOps gidSeed) B ps) :
    ps = Int.ofNat (termToNat (.sig (symKeyOf n B).1 (symKeyOf n B).2 (blockMsg B idT))) := by
  dsimp only [TSSigOn, tsSymSigOps] at hSig
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, true_and, and_self, ↓reduceIte,
    Int.toNat_natCast] at hSig
  change ps = Int.ofNat (termToNat (.sig (producerForSlot n B.slot) B.keyIndex (blockMsg B idT)))
  by_cases h0_ps : (0 : Int) ≤ ps
  · rw [if_pos h0_ps] at hSig
    have hUnpair : (Nat.pair (producerForSlot n B.slot) B.keyIndex).unpair =
        (producerForSlot n B.slot, B.keyIndex) := by
      simp [Nat.unpair_pair]
    rw [hUnpair] at hSig
    cases hId with
    | genesis hPrevG hIdG =>
      have hNat : natToTerm? G.id =
          Option.some (.hash (genesisPreimage gidSeed G)) := by
        rw [hIdG]
        exact natToTerm?_termToNat _
      rw [hNat] at hSig
      simp only [genesisPreimage, decide_eq_true_eq] at hSig
      have hBEq : Block.mk G.slot G.height
          Option.none G.id G.contentsHash G.keyIndex = G := by
        cases G
        simp only [Block.mk.injEq]
        exact ⟨trivial, trivial, hPrevG.symm, trivial, trivial, trivial⟩
      rw [hBEq] at hSig
      rcases hSig with ⟨_, _, _, _, _, hEq⟩
      exact hEq
    | @step P _ pIdT _ hBPrev hBId =>
      have hNat : natToTerm? B.id =
          Option.some (.hash (blockPreimage B
            (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)))) := by
        rw [hBId]
        exact natToTerm?_termToNat _
      rw [hNat] at hSig
      dsimp only [blockPreimage] at hSig
      cases hPrevOpt : B.prev with
      | none =>
        rw [hPrevOpt] at hBPrev
        cases hBPrev
      | some pid =>
        rw [hPrevOpt] at hSig
        simp only [Option.map_some, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte,
          Int.toNat_natCast, decide_eq_true_eq] at hSig
        have hBEq : Block.mk B.slot B.height (Option.some pid) B.id
            B.contentsHash B.keyIndex = B := by
          cases B
          simp only [Block.mk.injEq]
          exact ⟨trivial, trivial, hPrevOpt.symm, trivial, trivial, trivial⟩
        have hPreEq : SymTerm.pair (.nat 1) (.pair (.nat B.slot) (.pair (.nat B.height)
            (.pair (optNatTerm (some pid)) (.pair (.sig (symKeyOf n P).1 (symKeyOf n P).2
              (blockMsg P pIdT)) (.pair (.nat B.contentsHash) (.nat B.keyIndex)))))) =
            blockPreimage B (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) := by
          simp [blockPreimage, hPrevOpt]
        rw [hBEq, hPreEq] at hSig
        rcases hSig with ⟨_, _, _, _, hEq⟩
        exact hEq
  · rw [if_neg h0_ps] at hSig
    cases hSig

private lemma int_ofNat_toNat (m : Nat) : (Int.ofNat m).toNat = m := rfl

/-- Inductive bridge from `TSFormed n (tsSymSigOps gidSeed) G B` to `SymFormedTerm`. -/
theorem symFormedTerm_of_tsFormed {n gidSeed : Nat} {G : Block}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    {B : Block} (hTS : TSFormed n (tsSymSigOps gidSeed) G B) :
    ∃ idT, SymFormedTerm (symKeyOf n) gidSeed G B idT := by
  induction hTS with
  | genesis =>
    exact ⟨_, SymFormedTerm.genesis hG.1 hG.2⟩
  | @step P B ps _ hSigP hPrev hBId ih =>
    obtain ⟨pIdT, hFP⟩ := ih
    have hPs : ps = Int.ofNat (termToNat
        (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT))) :=
      tsSymSigOps_verify_of_symId hFP hSigP
    dsimp only [tsSymSigOps] at hBId
    have h0_slot : (0 : Int) ≤ Int.ofNat B.slot := Int.natCast_nonneg _
    have h0_height : (0 : Int) ≤ Int.ofNat B.height := Int.natCast_nonneg _
    have h0_ch : (0 : Int) ≤ Int.ofNat B.contentsHash := Int.natCast_nonneg _
    have h0_ki : (0 : Int) ≤ Int.ofNat B.keyIndex := Int.natCast_nonneg _
    have h0_ps : (0 : Int) ≤ ps := by rw [hPs]; exact Int.natCast_nonneg _
    rw [if_pos ⟨h0_slot, h0_height, h0_ch, h0_ki, h0_ps⟩] at hBId
    rw [hPrev] at hBId
    simp only [Option.map_some, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast] at hBId
    have hNatPs : natToTerm? ps.toNat =
        Option.some (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) := by
      rw [hPs, int_ofNat_toNat]
      exact natToTerm?_termToNat _
    rw [hNatPs] at hBId
    have hBlockEq : Block.mk B.slot B.height (Option.some P.id) 0 B.contentsHash B.keyIndex =
        { B with id := 0 } := by
      cases B
      simp only [Block.mk.injEq] at hPrev ⊢
      exact ⟨trivial, trivial, hPrev.symm, trivial, trivial, trivial⟩
    have hPreEq : blockPreimage { B with id := 0 }
        (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) =
        blockPreimage B (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)) := rfl
    dsimp only at hBId
    rw [hBlockEq, hPreEq] at hBId
    have hIdEq : B.id = termToNat (.hash (blockPreimage B
        (.sig (symKeyOf n P).1 (symKeyOf n P).2 (blockMsg P pIdT)))) :=
      (Int.ofNat.inj hBId).symm
    exact ⟨_, SymFormedTerm.step hFP hPrev hIdEq⟩

/-- Bridge `TSFormed n (tsSymSigOps gidSeed) G B` to `SymFormed (symKeyOf n) gidSeed G B`. -/
theorem symFormed_of_tsFormed {n gidSeed : Nat} {G : Block}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    {B : Block} (hTS : TSFormed n (tsSymSigOps gidSeed) G B) :
    SymFormed (symKeyOf n) gidSeed G B :=
  symFormedTerm_of_tsFormed hG hTS

/-- Extract per-element `TSSigOn` from `MoltPetit.sigsOk n sigOps (toTSSigned sc) = true`. -/
theorem ts_sigsOk_mem {n : Nat} {sigOps : MoltPetit.SigOps} :
    ∀ {sc : SignedChain MoltPetit.RawSignature},
      MoltPetit.sigsOk n sigOps (toTSSigned sc) = true →
      ∀ sb ∈ sc, TSSigOn n sigOps sb.block sb.sig
  | [], _, sb, hsb => by cases hsb
  | sb₀ :: rest, h, sb, hsb => by
    rw [show toTSSigned (sb₀ :: rest) =
      .cons sb₀.block.slot sb₀.block.height (sb₀.block.prev.map Int.ofNat)
        sb₀.block.id sb₀.block.contentsHash sb₀.block.keyIndex sb₀.sig
        (toTSSigned rest) from rfl,
      MoltPetit.sigsOk] at h
    try dsimp only at h
    rw [Bool.and_eq_true, ts_producerForSlot] at h
    rcases List.mem_cons.mp hsb with rfl | hmem
    · exact h.1
    · exact ts_sigsOk_mem h.2 sb hmem

/-- Lift TS `sigsOk` + `SymFormed` + `SymSignedTSChainAt` to `SymSignedAtNonGen`. -/
theorem symSignedAtNonGen_of_tsSigsOk
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : Block} {R : Nat}
    {sc : SignedChain MoltPetit.RawSignature}
    (hSigs : MoltPetit.sigsOk n (tsSymSigOps gidSeed) (toTSSigned sc) = true)
    (hSym : ∀ B ∈ stripSigs sc, B ≠ G → SymFormed (symKeyOf n) gidSeed G B)
    (hSc : SymSignedTSChainAt n events gidSeed G R sc) :
    ∀ B ∈ stripSigs sc, B ≠ G → SymSignedAtNonGen (symKeyOf n) events gidSeed G R B := by
  intro B hB hBG
  have hMem : ∃ sb ∈ sc, sb.block = B := by
    simpa [stripSigs] using hB
  obtain ⟨sb, hsb, rfl⟩ := hMem
  have hSigOn : TSSigOn n (tsSymSigOps gidSeed) sb.block sb.sig :=
    ts_sigsOk_mem hSigs sb hsb
  obtain ⟨idT, hFT⟩ := hSym sb.block hB hBG
  have hIsHash : IsHashTerm idT := by
    cases hFT <;> simp [IsHashTerm]
  have hIdEq : sb.block.id = termToNat idT := by
    cases hFT <;> assumption
  have hSigTerm : sb.sig = Int.ofNat (termToNat
      (.sig (symKeyOf n sb.block).1 (symKeyOf n sb.block).2 (blockMsg sb.block idT))) :=
    tsSymSigOps_verify_of_symId hFT hSigOn
  obtain ⟨sT, hsTEq, hDer⟩ := hSc sb hsb hBG
  have hsT : sT = .sig (symKeyOf n sb.block).1 (symKeyOf n sb.block).2
      (blockMsg sb.block idT) :=
    termToNat_injective (Int.ofNat.inj (hsTEq.symm.trans hSigTerm))
  rw [hsT] at hDer
  exact ⟨hBG, idT, .sig (symKeyOf n sb.block).1 (symKeyOf n sb.block).2
    (blockMsg sb.block idT), hIsHash, hIdEq, hDer, rfl⟩

/-- Convenience wrapper for `symSignedAtNonGen_of_tsSigsOk` starting from `TSFormed`. -/
theorem symSignedAtNonGen_of_tsSigsOk_tsFormed
    {n : Nat} {events : Nat → List SymEvent} {gidSeed : Nat} {G : Block} {R : Nat}
    (hG : G.prev = Option.none ∧ G.id = termToNat (.hash (genesisPreimage gidSeed G)))
    {sc : SignedChain MoltPetit.RawSignature}
    (hSigs : MoltPetit.sigsOk n (tsSymSigOps gidSeed) (toTSSigned sc) = true)
    (hTS : ∀ B ∈ stripSigs sc, TSFormed n (tsSymSigOps gidSeed) G B)
    (hSc : SymSignedTSChainAt n events gidSeed G R sc) :
    ∀ B ∈ stripSigs sc, B ≠ G → SymSignedAtNonGen (symKeyOf n) events gidSeed G R B :=
  symSignedAtNonGen_of_sigsOk_helper hSigs hTS hSc
where
  symSignedAtNonGen_of_sigsOk_helper
      (hSigs : MoltPetit.sigsOk n (tsSymSigOps gidSeed) (toTSSigned sc) = true)
      (hTS : ∀ B ∈ stripSigs sc, TSFormed n (tsSymSigOps gidSeed) G B)
      (hSc : SymSignedTSChainAt n events gidSeed G R sc) :=
    symSignedAtNonGen_of_tsSigsOk hSigs
      (fun B hB _ => symFormed_of_tsFormed hG (hTS B hB)) hSc

/-! ## `SigningCustodyIdOn` Helper -/

/-- Restrict `SigningCustodyIdOn` to a stronger admissibility predicate `Signed → Adm`. -/
def SigningCustodyIdOn.weaken {Adm Signed : Block → Prop} {exposed : Exposure}
    {log : TimedLog} {G : Block}
    (hexec : SigningCustodyIdOn Adm exposed log G)
    (hSub : ∀ ⦃B : Block⦄, Signed B → Adm B) :
    SigningCustodyIdOn Signed exposed log G where
  honest_once _ _ _ _ hB hB' hSB hSB' hSlot hU hU' :=
    hexec.honest_once hB hB' (hSub hSB) (hSub hSB') hSlot hU hU'
  id_inj _ _ hS hS' hB hB' hId :=
    hexec.id_inj hS hS' (hB.elim Or.inl (fun h => Or.inr (hSub h)))
      (hB'.elim Or.inl (fun h => Or.inr (hSub h))) hId

/-! ## I6 Theorems: Cross-Node Finality, Per-Mode Liveness, and `ever` Safety -/

/-- Symbolic-crypto corollary of `timed_safety_finality_cross`. -/
theorem symbolic_timed_safety_finality_cross :
    MoltPaper.thm_symbolic_timed_safety_finality_cross := by
  intro n Δ ℓ φ spec r hn hφ hBudget hL' v v' t t' k hDeep hDeep'
  exact timed_safety_finality_cross r.toTimedSafetyRun hn hφ hBudget hL' v v' t t' hDeep hDeep'

/-- Symbolic-crypto corollary of `liveness_finality`. -/
theorem symbolic_liveness_finality :
    MoltPaper.thm_symbolic_liveness_finality := by
  intro n Δ spec r hn hΔ hBudget v t t' ht k hDeep
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hDeep' : k + n < (r.toTimedSyncRun.postChain v t).length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep
  have h := liveness_finality r.toTimedSyncRun hn hΔ hBudget' v ht hDeep'
  simpa [r.toTimedSyncRun_postChain_eq] using h

/-- Symbolic-crypto corollary of `liveness_finality_cross`. -/
theorem symbolic_liveness_finality_cross :
    MoltPaper.thm_symbolic_liveness_finality_cross := by
  intro n Δ spec r hn hΔ hBudget v v' t t' k hDeep hDeep'
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hD₁ : k + n < (r.toTimedSyncRun.postChain v t).length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep
  have hD₂ : k + n < (r.toTimedSyncRun.postChain v' t').length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep'
  have h := liveness_finality_cross r.toTimedSyncRun hn hΔ hBudget' v v' t t' hD₁ hD₂
  simpa [r.toTimedSyncRun_postChain_eq] using h

/-- Symbolic-crypto corollary of `timed_run_finality`. -/
theorem symbolic_timed_run_finality :
    MoltPaper.thm_symbolic_timed_run_finality := by
  intro n Δ ℓ φ spec r hn hφ hBudget hL' v t t' ht k hDeep
  have hD : k + n < (r.toTimedSyncRun.postChain v t).length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep
  have h := timed_run_finality r.toTimedSyncRun hn hφ hBudget hL' v ht hD
  simpa [r.toTimedSyncRun_postChain_eq] using h

/-- Symbolic-crypto corollary of `timed_run_finality_cross`. -/
theorem symbolic_timed_run_finality_cross :
    MoltPaper.thm_symbolic_timed_run_finality_cross := by
  intro n Δ ℓ φ spec r hn hφ hBudget hL' v v' t t' k hDeep hDeep'
  have hD₁ : k + n < (r.toTimedSyncRun.postChain v t).length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep
  have hD₂ : k + n < (r.toTimedSyncRun.postChain v' t').length := by
    rw [r.toTimedSyncRun_postChain_eq]
    exact hDeep'
  have h := timed_run_finality_cross r.toTimedSyncRun hn hφ hBudget hL' v v' t t' hD₁ hD₂
  simpa [r.toTimedSyncRun_postChain_eq] using h

/-- Symbolic-crypto corollary of `liveness_global_timed_k` (Mode 1). -/
theorem symbolic_liveness_global_timed_k :
    MoltPaper.thm_symbolic_liveness_global_timed_k := by
  intro n Δ r hn hΔ hBudget t
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hLive := liveness_global_timed_k r.toTimedSyncRun hn hΔ hBudget' t
  refine ⟨?_, ?_⟩
  · intro ht hGood
    have hGood' : ¬ r.toTimedSyncRun.bad t := by rw [hBadEq]; exact hGood
    obtain ⟨_, p, b, hOwn, hIn, hProd, hVal⟩ := hLive.1 ht hGood'
    rw [r.toTimedSyncRun_produced_eq] at hProd
    rw [r.toTimedSyncRun_preChain_eq] at hVal
    exact ⟨p, b, hOwn, hIn, hProd, hVal⟩
  · intro v
    obtain ⟨hVal, hLen⟩ := hLive.2 v
    rw [hBadEq] at hLen
    rw [r.toTimedSyncRun_postChain_eq] at hVal hLen
    exact ⟨hVal, hLen⟩

/-- Symbolic-crypto corollary of `liveness_global_timed_sched` (Mode 2). -/
theorem symbolic_liveness_global_timed_sched :
    MoltPaper.thm_symbolic_liveness_global_timed_sched := by
  intro n Δ schedule _ r hn hΔ hBudget t
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hLive := liveness_global_timed_sched r.toTimedSyncRun hn hΔ hBudget' t
  refine ⟨?_, ?_⟩
  · intro ht hGood
    have hGood' : ¬ r.toTimedSyncRun.bad t := by rw [hBadEq]; exact hGood
    obtain ⟨_, p, b, hOwn, hIn, hProd, hVal, hPin⟩ := hLive.1 ht hGood'
    rw [r.toTimedSyncRun_produced_eq] at hProd
    rw [r.toTimedSyncRun_preChain_eq] at hVal hPin
    exact ⟨p, b, hOwn, hIn, hProd, hVal, hPin⟩
  · intro v
    obtain ⟨hVal, hPin, hLen⟩ := hLive.2 v
    rw [hBadEq] at hLen
    rw [r.toTimedSyncRun_postChain_eq] at hVal hPin hLen
    exact ⟨hVal, hPin, hLen⟩

/-- Symbolic-crypto corollary of `liveness_global_timed_lock` (Mode 3). -/
theorem symbolic_liveness_global_timed_lock :
    MoltPaper.thm_symbolic_liveness_global_timed_lock := by
  intro n Δ rosterGen _ _ r hn hΔ hBudget t
  have hBadEq : r.toTimedSyncRun.bad = r.bad := r.toTimedSyncRun_bad_eq
  have hBudget' : ByzantineBoundedG (livenessBudget n) n r.toTimedSyncRun.bad := by
    rw [hBadEq]
    exact hBudget
  have hLive := liveness_global_timed_lock r.toTimedSyncRun hn hΔ hBudget' t
  refine ⟨?_, ?_⟩
  · intro ht hGood
    have hGood' : ¬ r.toTimedSyncRun.bad t := by rw [hBadEq]; exact hGood
    obtain ⟨_, p, b, hOwn, hIn, hProd, hVal, hLock⟩ := hLive.1 ht hGood'
    rw [r.toTimedSyncRun_produced_eq] at hProd
    rw [r.toTimedSyncRun_preChain_eq] at hVal hLock
    exact ⟨p, b, hOwn, hIn, hProd, hVal, hLock⟩
  · intro v
    obtain ⟨hVal, hLock, hLen⟩ := hLive.2 v
    rw [hBadEq] at hLen
    rw [r.toTimedSyncRun_postChain_eq] at hVal hLock hLen
    exact ⟨hVal, hLock, hLen⟩

/-- Symbolic-crypto corollary of `exposure_agreement_ever_on`. -/
theorem symbolic_exposure_agreement_ever_on :
    MoltPaper.thm_symbolic_exposure_agreement_ever_on := by
  intro n φ hn Adm exposed G hexec hBudget c c' hc hc' hHead hHead'
    hAdm hAdm' R hSigned hSigned' tip tip' hTip hTip' hRecent hRecent' h hDeep hDeep'
  have hAvail : ∀ B ∈ c, AvailableAt (traceLog hexec.events) G B R := fun B hB =>
    sym_availableAt_of_signedAt hexec.hGFormed.2 hexec.hValidEv
      (if hBG : B = G then Or.inl hBG else Or.inr (hSigned B hB hBG))
  have hAvail' : ∀ B ∈ c', AvailableAt (traceLog hexec.events) G B R := fun B hB =>
    sym_availableAt_of_signedAt hexec.hGFormed.2 hexec.hValidEv
      (if hBG : B = G then Or.inl hBG else Or.inr (hSigned' B hB hBG))
  exact exposure_agreement_ever_on hn hexec.toSigningExecutionOn.toCustodyId hBudget
    hc hc' hHead hHead' hAdm hAdm' hAvail hAvail' hTip hTip' hRecent hRecent' hDeep hDeep'

/-- Symbolic-crypto corollary of `exposure_certified_agreement_ever_on`. -/
theorem symbolic_exposure_certified_agreement_ever_on :
    MoltPaper.thm_symbolic_exposure_certified_agreement_ever_on := by
  intro n φ hn Adm exposed G hexec hBudget R cl cl'
    s₁ s₁' srest srest' sTip sTip' hTipS hTipS' hLink hLinks hDense
    hLink' hLinks' hDense' hSigned hSigned' hRecent hRecent' c c' hc hc' h hDeep hDeep'
  have hAvail : ∀ B ∈ c ++ s₁ :: srest, AvailableAt (traceLog hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv (hSigned B hBs).1)
  have hAvail' : ∀ B ∈ c' ++ s₁' :: srest', AvailableAt (traceLog hexec.events) G B R := fun B hB => by
    rcases List.mem_append.mp hB with hBc | hBs
    · rcases hc'.signed B hBc with rfl | hSig
      · exact Or.inl rfl
      · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv hSig.1)
    · exact Or.inr (sym_hbridge_nonGen hexec.hGFormed.2 hexec.hValidEv (hSigned' B hBs).1)
  exact exposure_certified_agreement_ever_on hn
    (hexec.toSigningExecutionOn.toCustodyId.weaken (fun _ h => h.2))
    hBudget
    hTipS hTipS' hLink hLinks hDense hLink' hLinks' hDense'
    hSigned hSigned' hRecent hRecent' hc hc' hAvail hAvail' hDeep hDeep'

/-- Symbolic-crypto corollary of `exposure_no_early_signing_ever_on`. -/
theorem symbolic_exposure_no_early_signing_ever_on :
    MoltPaper.thm_symbolic_exposure_no_early_signing_ever_on := by
  intro n σ φ hn Adm exposed G hexec hClock hBudget c hc hHead hAdm
    R hSigned B hB hBG hSlot r hr
  have hAvail : ∀ B' ∈ c, AvailableAt (traceLog hexec.events) G B' R := fun B' hB' =>
    sym_availableAt_of_signedAt hexec.hGFormed.2 hexec.hValidEv
      (if hBG' : B' = G then Or.inl hBG' else Or.inr (hSigned B' hB' hBG'))
  exact exposure_no_early_signing_ever_on hn hexec.toChainOrder hClock hBudget
    hc hHead hAdm hAvail hB hBG hSlot hr

end MoltPetit.Model
