import Spec.SymbolicLock256
import Spec.StatementsLock256
import MoltPetit.Model.SymbolicCrypto
import MoltPetit.Model.KeyStealingLockstepCert
import MoltPetit.Model.KeyStealingLockstepCertGen
import Rust.Deployed
import Rust.SymbolicCrypto256

/-!
# Lemmas 2 and 3 for the deployed Rust client, unforgeability derived

1. `symLock_unforgeable`: the symbolic signature check satisfies
   `SchedUnforgeableOn`. A derivable signature is a published one
   (`derivable_sig_mem`), so it is the genesis signature or an event's signature.
2. `lock_fullChain_declared`: every block of an accepted chain verifies under the
   symbolic check, because its signature decodes and is held.
3. The generic mode 3 engines are applied with the symbolic check.
-/

namespace MoltPetit.Model

section SymLock

variable {InScope : Block → Prop} {h256 : SymTerm → molt_petit.Hash} {n : Nat}
  {rosterGen : Nat → Nat} {events : Nat → List SymEvent} {gidSeed gRand : Nat}
  {G : Block} {L : Nat} {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}

lemma symLockOps256_verify_iff {pk : Nat × Nat} {B : Block} {s : SymTerm} :
    (symLockOps256 h256 n events gidSeed gRand G L).verify pk B s = true ↔
      (pk = symKeyOf n B ∧
        ∃ (m : SymTerm) (ρ : Nat), s = SymTerm.sig pk.1 pk.2 m ρ ∧
          msgDigest256 h256 m = Option.some B.id ∧
          Derivable (publishedBy events (symKeyOf n) gidSeed gRand G L) s) := by
  classical
  simp only [symLockOps256, decide_eq_true_eq]

/-- A derivable signature on `B`'s id, under `B`'s own key, verifies for `B`. -/
lemma symLock_declared_of_term {B : Block} {m : SymTerm} {ρ : Nat}
    (hDig : msgDigest256 h256 m = Option.some B.id)
    (hDer : Derivable (publishedBy events (symKeyOf n) gidSeed gRand G L)
      (SymTerm.sig (symKeyOf n B).1 (symKeyOf n B).2 m ρ)) :
    SignedDeclared n (symLockOps256 h256 n events gidSeed gRand G L) symLockRegistry B := by
  refine ⟨SymTerm.sig (symKeyOf n B).1 (symKeyOf n B).2 m ρ, ?_⟩
  change (symLockOps256 h256 n events gidSeed gRand G L).verify (symKeyOf n B) B _ = true
  exact symLockOps256_verify_iff.mpr ⟨rfl, m, ρ, rfl, hDig, hDer⟩

/-- The genesis verifies: its signature is public from the start. -/
lemma symLock_declared_genesis
    (hGid : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G))) :
    SignedDeclared n (symLockOps256 h256 n events gidSeed gRand G L) symLockRegistry G := by
  have hDig : msgDigest256 h256 (SymTerm.hash (genesisPreimage gidSeed G)) =
      Option.some G.id := by
    change Option.some (Rust.hashToNat (h256 (genesisPreimage gidSeed G))) = Option.some G.id
    exact congrArg Option.some hGid.symm
  exact symLock_declared_of_term (ρ := gRand) hDig (Derivable.pub (Or.inl (Or.inr rfl)))

/-- Where a derivable signature on `B`'s id comes from: `B` is the genesis, or an
event up to `L` signs `B`'s id under `B`'s key. -/
lemma symLock_source {B : Block} {i j : Nat} {m : SymTerm} {ρ : Nat}
    (hGid : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hIdG : B.id = G.id → B = G)
    (hKey : (i, j) = symKeyOf n B)
    (hDig : msgDigest256 h256 m = Option.some B.id)
    (hDer : Derivable (publishedBy events (symKeyOf n) gidSeed gRand G L)
      (SymTerm.sig i j m ρ)) :
    B = G ∨ ∃ r, r ≤ L ∧ ∃ ev ∈ events r, EventSignsId256 h256 (symKeyOf n) ev B := by
  have hMem : SymTerm.sig i j m ρ ∈ publishedBy events (symKeyOf n) gidSeed gRand G L :=
    derivable_sig_mem (@publishedBy_atomic events (symKeyOf n) gidSeed gRand G L) hDer
  rcases hMem with hInit | ⟨r, hr, ev, hev, hPub⟩
  · rcases hInit with h1 | h2
    · simp at h1
    · left
      simp only [SymTerm.sig.injEq] at h2
      have hm : m = SymTerm.hash (genesisPreimage gidSeed G) := h2.2.2.1
      rw [hm] at hDig
      have hd : Option.some (Rust.hashToNat (h256 (genesisPreimage gidSeed G))) =
          Option.some B.id := hDig
      exact hIdG ((Option.some.inj hd).symm.trans hGid.symm)
  · right
    change SymTerm.sig i j m ρ = ev.sigTerm at hPub
    simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hPub
    obtain ⟨h1, h2, h3, _⟩ := hPub
    refine ⟨r, hr, ev, hev, ?_, ?_⟩
    · rw [← hKey]
      exact Prod.ext h1.symm h2.symm
    · rw [← h3]
      exact hDig

/-- Two honestly signed in-scope blocks of one slot are equal. -/
lemma symLockHonestBlock256_unique
    (hC : SymLockCustody256 InScope h256 n rosterGen events G L rented Stolen)
    (hSlotG : ∀ B, InScope B → B.slot = G.slot → B = G)
    {B B' : Block} (hB : InScope B) (hB' : InScope B')
    (h : SymLockHonestBlock256 h256 n events G L B)
    (h' : SymLockHonestBlock256 h256 n events G L B')
    (hSlot : B.slot = B'.slot) : B = B' := by
  by_cases hBG : B = G
  · have hB'G : B' = G := hSlotG B' hB' (hSlot.symm.trans (congrArg Block.slot hBG))
    exact hBG.trans hB'G.symm
  · by_cases hBG' : B' = G
    · exact absurd (hSlotG B hB (hSlot.trans (congrArg Block.slot hBG'))) hBG
    · obtain ⟨r, hr, ev, hev, hh, hs⟩ := Or.resolve_left h hBG
      obtain ⟨r', hr', ev', hev', hh', hs'⟩ := Or.resolve_left h' hBG'
      exact hC.honestOnce hr hr' hev hev' hh hh' hB hB' hBG hBG' hs hs' hSlot

/-- The honest log returns an honestly signed in-scope block at its own seat and slot. -/
lemma symLockHonest256_eq_of
    (hC : SymLockCustody256 InScope h256 n rosterGen events G L rented Stolen)
    (hSlotG : ∀ B, InScope B → B.slot = G.slot → B = G)
    {B : Block} (hB : InScope B) (h : SymLockHonestBlock256 h256 n events G L B) :
    symLockHonest256 InScope h256 n events G L (producerForSlot n B.slot) B.slot =
      Option.some B := by
  classical
  have hex : ∃ B', InScope B' ∧ B'.slot = B.slot ∧
      producerForSlot n B'.slot = producerForSlot n B.slot ∧
      SymLockHonestBlock256 h256 n events G L B' := ⟨B, hB, rfl, rfl, h⟩
  obtain ⟨h1, h2, _, h4⟩ := Classical.choose_spec hex
  unfold symLockHonest256
  rw [dif_pos hex]
  exact congrArg Option.some (symLockHonestBlock256_unique hC hSlotG h1 hB h4 h h2)

/-- **Unforgeability, derived.** The symbolic check satisfies `SchedUnforgeableOn`,
for any schedule and any recency window. -/
theorem symLock_unforgeable {schedule : Nat → Nat} {now Δ : Nat}
    (hC : SymLockCustody256 InScope h256 n rosterGen events G L rented Stolen)
    (hGid : G.id = Rust.hashToNat (h256 (genesisPreimage gidSeed G)))
    (hIdG : ∀ B, InScope B → B.id = G.id → B = G)
    (hSlotG : ∀ B, InScope B → B.slot = G.slot → B = G) :
    SchedUnforgeableOn InScope n schedule (symLockOps256 h256 n events gidSeed gRand G L)
      symLockRegistry rented Stolen (symLockHonest256 InScope h256 n events G L) now Δ := by
  refine ⟨?_⟩
  intro sc sb j _ _ hScope _ hVer hRent hStolen
  obtain ⟨hpk, m, ρ, hs, hDig, hDer⟩ := symLockOps256_verify_iff.mp hVer
  have hj : j = sb.block.keyIndex := congrArg Prod.snd hpk
  subst hj
  rw [hs] at hDer
  have hSrc : sb.block = G ∨ ∃ r, r ≤ L ∧ ∃ ev ∈ events r,
      EventSignsId256 h256 (symKeyOf n) ev sb.block :=
    symLock_source hGid (hIdG sb.block hScope) rfl hDig hDer
  by_cases hBG : sb.block = G
  · exact symLockHonest256_eq_of hC hSlotG hScope (Or.inl hBG)
  · obtain ⟨r, hr, ev, hev, hSign⟩ := Or.resolve_left hSrc hBG
    cases hh : ev.honest with
    | false =>
      rcases hC.custody hr hev hh hScope hBG hSign with h | h
      · exact absurd h hRent
      · exact absurd h hStolen
    | true =>
      exact symLockHonest256_eq_of hC hSlotG hScope (Or.inr ⟨r, hr, ev, hev, hh, hSign⟩)

/-- Every block of the honest log states the roster's version. -/
theorem symLock_declared
    (hC : SymLockCustody256 InScope h256 n rosterGen events G L rented Stolen) :
    ∀ ⦃i s : Nat⦄ ⦃B : Block⦄,
      symLockHonest256 InScope h256 n events G L i s = Option.some B →
      B.keyIndex = rosterGen (s / n) := by
  classical
  intro i s B hB
  unfold symLockHonest256 at hB
  split_ifs at hB with hex
  · obtain ⟨h1, h2, _, h4⟩ := Classical.choose_spec hex
    have hEq := Option.some.inj hB
    rw [hEq] at h1 h2 h4
    rw [← h2]
    by_cases hBG : B = G
    · rw [hBG]
      exact hC.genesisGen
    · obtain ⟨r, hr, ev, hev, hh, hs⟩ := Or.resolve_left h4 hBG
      exact hC.version hr hev hh h1 hBG hs

/-- In a chain with valid links every later block has a larger slot than the first. -/
lemma symLock_linksOk_head_lt :
    ∀ (rest : Chain) (a : Block), linksOk (a :: rest) = true →
      ∀ B ∈ rest, a.slot < B.slot
  | [], _, _, B, hB => by simp at hB
  | b :: rest, a, h, B, hB => by
    simp only [linksOk, Bool.and_eq_true] at h
    have hab : a.slot < b.slot := by
      have h1 := h.1
      simp only [childOk, decide_eq_true_eq] at h1
      exact h1.2.1
    rcases List.mem_cons.mp hB with hEq | hB'
    · rw [hEq]
      exact hab
    · exact lt_trans hab (symLock_linksOk_head_lt rest b h.2 B hB')

end SymLock

end MoltPetit.Model

namespace Rust

section Extract

open Aeneas Std Result molt_petit

/-- What one client that accepts gives to the engines (same steps as the private
`rust_deployed_lock_extract`, with the raw signature and id checks kept). -/
lemma lock_extract256
    {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {G : Block}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {now : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed_lock I n now Δ lead crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {bs : List (Block × Hash)} {ts : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts)
    {stO : CertStateG U64} {gO : U64}
    (hst : I.cert_state crypto cert = ok stO)
    (hgen : I.cert_gen crypto cert = ok gO)
    (hA : AttestsLock I crypto n q G sG bs stO gO ts) :
    ∃ (cl : MoltPetit.Model.CertClaim) (g : Nat) (s₁ : MoltPetit.Model.Block)
      (srest : MoltPetit.Model.Chain) (sTip : MoltPetit.Model.Block),
      fullChain G bs tl = (G :: bs.map Prod.fst).map toModelBlock ++ s₁ :: srest ∧
      MoltPetit.Model.GroundedHistoryLock n.val (DSigned I crypto n G) (toModelBlock G) cl g
        ((G :: bs.map Prod.fst).map toModelBlock) ∧
      (s₁ :: srest).getLast? = some sTip ∧
      (s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId) ∧
      MoltPetit.Model.linksOk (s₁ :: srest) = true ∧
      (∀ u : Nat, (cl.tipSlot : Int) + 2 - (n.val : Int) ≤ (u : Int) →
        u + n.val ≤ sTip.slot + 1 →
        MoltPetit.Model.quorum n.val ≤
          MoltPetit.Model.windowCount (cl.tail ++ s₁ :: srest) u n.val) ∧
      MoltPetit.Model.lockstepFrom n.val cl.tipSlot g (s₁ :: srest) = true ∧
      (∀ B ∈ s₁ :: srest, DSigned I crypto n G B) ∧
      now.val ≤ sTip.slot + Δ.val ∧
      MoltPetit.Model.validChain n.val (fullChain G bs tl) = true ∧
      sigs_ok I.CryptoInst n crypto suffix = ok true ∧
      ids_ok I crypto (some ts) suffix = ok true := by
  obtain ⟨hval_dep, st1, g1, str1, hst1, hg1, hstr1, hlock1⟩ :=
    validate_deployed_lock_sound hval
  rw [hst] at hst1; injection hst1 with hst1; subst hst1
  rw [hgen] at hg1; injection hg1 with hg1; subst hg1
  rw [hstr] at hstr1; injection hstr1 with hstr1; subst hstr1
  obtain ⟨st, cl, stripped, tip, s1, tl_sub, ts0,
          hst_val, hcl, hstrip, hcons, htip, hverify, hsig, hts_sig, hids, hsuf, hrecent, _⟩ :=
    validate_deployed_sound hval_dep
  rw [hstr] at hstrip; injection hstrip with hstrip; subst hstrip; subst hcons
  rw [hst] at hst_val; injection hst_val with hst_val; subst hst_val
  rw [hts] at hts_sig; injection hts_sig with hts_sig; subst hts_sig
  have htip_rw : molt_petit.tip_slot_from cl.tip_slot (molt_petit.Chain.Cons s1 tl_sub) =
                 molt_petit.tip_slot_from s1.slot tl_sub := by
    rw [molt_petit.tip_slot_from]
  rw [htip_rw] at htip
  obtain ⟨sTip, hTipS, hts_slot⟩ :=
    tip_slot_from_eq_getLast tl_sub s1.slot (toModelBlock s1) rfl htip
  obtain ⟨_, hhist, _, hview⟩ := attestsLock_history hn hq hG hSigG hA
  have hcv : MoltPetit.Model.claimView
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)) =
      MoltPetit.Model.claimView (toModelClaim cl) := by
    rw [← hview, claim_of_state_sound hcl]
  obtain ⟨hLink, hLinks, hDense⟩ := validate_suffix_sound_view hTipS hsuf hcv
  have ⟨_hh, _hs, hp⟩ := hLink
  have ⟨_, T, hT, hSigT, hstO_id, _, _⟩ := foldLockOut_history_formed hSigG hA.1 hA.2
  have h_tipId :
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipId =
        hashToNat T.id := by
    have h1 :
        (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipId =
          hashGToNat stO.tip_id :=
      congrArg (fun v => v.1) hview.symm
    rw [h1, hstO_id, hashGToNat_toHashG]
  have hprev_T : (toModelBlock s1).prev = some (hashToNat T.id) := by rw [hp, h_tipId]
  have hlinks : ChainLinks T.id (.Cons s1 tl_sub) :=
    chainLinks_of_toModel_linksOk tl_sub hprev_T hLinks
  have hSigned_ds := dsigned_of_sigs_ok_ids_ok hT hSigT hsig hstr hids hlinks
  have hLockS_st := lockstep_from_sound (.Cons s1 tl_sub) hlock1
  have hts_eq :
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot =
        stO.tip_slot.val :=
    (congr_arg (fun v => v.2.1) hview).symm
  have hLockS : MoltPetit.Model.lockstepFrom n.val
      (modelClaimOf n.val (toModelBlock G) ((bs.map Prod.fst).map toModelBlock)).tipSlot gO.val
      (toModelBlock s1 :: toModelChain tl_sub) = true := by
    rw [hts_eq]
    exact hLockS_st
  obtain ⟨hV, _, _, _, _, _, _⟩ :=
    MoltPetit.Model.groundedHistoryLock_suffix_history hn hhist hTipS hLink hLinks hDense
      hLockS hSigned_ds
  have hEq : fullChain G bs (.Cons s1 tl_sub) =
      (G :: bs.map Prod.fst).map toModelBlock ++ toModelBlock s1 :: toModelChain tl_sub := rfl
  have hrec := recent_ok_sound hrecent
  have hRecent : now.val ≤ sTip.slot + Δ.val := by
    rw [hts_slot]
    exact hrec
  exact ⟨_, _, _, _, sTip, hEq, hhist, hTipS, hLink, hLinks, hDense, hLockS, hSigned_ds,
    hRecent, hV, hsig, hids⟩

end Extract

section Declared

open Aeneas Std Result MoltPetit.Model

/-- In a valid full chain only the genesis has the genesis slot. -/
lemma lock_slot_genesis256 {k : Nat} {G : molt_petit.Block}
    {bs : List (molt_petit.Block × molt_petit.Hash)} {tl : molt_petit.Chain}
    (hV : validChain k (fullChain G bs tl) = true) :
    ∀ B ∈ fullChain G bs tl, B.slot = (toModelBlock G).slot → B = toModelBlock G := by
  intro B hB hs
  have hEq : fullChain G bs tl =
      toModelBlock G :: ((bs.map Prod.fst).map toModelBlock ++ toModelChain tl) := rfl
  rw [hEq] at hV hB
  simp only [validChain, Bool.and_eq_true] at hV
  rcases List.mem_cons.mp hB with h | h
  · exact h
  · have hlt : (toModelBlock G).slot < B.slot := symLock_linksOk_head_lt _ _ hV.1.2 B h
    omega

/-- Copy of the private `sigHist_ts_decoded`: the tip signature decodes. -/
lemma lock_sigHist_ts_decoded256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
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
    exact lock_sigHist_ts_decoded256 rest s ts hSig.2.2
      (hBs (b, s) (by simp)) (fun p hp => hBs p (by simp [hp]))

/-- A held Rust signature that verifies for a block with a hashed id also verifies
under the symbolic check. -/
lemma lock_declared_of_sigOn256 {C : Type} {I : molt_petit.Crypto C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {GM : MoltPetit.Model.Block} {L : Nat}
    (hVerify : RustVerify256 I crypto n h256 sigOfHash)
    {b : molt_petit.Block} {s : molt_petit.Hash} {pSig : SymTerm}
    (hbId : b.id = h256 (blockPreimage (toModelBlock b) pSig))
    (hSig : SigOn I crypto n b s)
    (hHeld : ∃ sT : SymTerm, sigOfHash s = Option.some sT ∧
      Derivable (publishedBy events (symKeyOf n.val) gidSeed gRand GM L) sT) :
    SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand GM L)
      symLockRegistry (toModelBlock b) := by
  obtain ⟨msg, ρ, hDig, hDec'⟩ := hVerify b s pSig hbId hSig
  obtain ⟨sT, hDec, hDer⟩ := hHeld
  have hSTEq : sT = SymTerm.sig (symKeyOf n.val (toModelBlock b)).1
      (symKeyOf n.val (toModelBlock b)).2 msg ρ := by
    rw [hDec] at hDec'
    exact Option.some.inj hDec'
  rw [hSTEq] at hDer
  have hDig' : msgDigest256 h256 msg = Option.some (toModelBlock b).id := hDig
  exact symLock_declared_of_term hDig' hDer

/-- Every block of the attested history verifies under the symbolic check. -/
lemma lock_hist_declared256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {GM : MoltPetit.Model.Block} {L : Nat}
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hGM : SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand GM L)
      symLockRegistry GM) :
    ∀ (bs : List (molt_petit.Block × molt_petit.Hash)) (ps ts : molt_petit.Hash),
      SigHist I crypto n ps bs ts →
      (∃ sT, sigOfHash ps = Option.some sT) →
      (∀ p ∈ bs, ∃ sT, sigOfHash p.2 = Option.some sT) →
      (∀ p ∈ bs, toModelBlock p.1 ≠ GM →
        ∃ sT : SymTerm, sigOfHash p.2 = Option.some sT ∧
          Derivable (publishedBy events (symKeyOf n.val) gidSeed gRand GM L) sT) →
      ∀ B ∈ (bs.map Prod.fst).map toModelBlock,
        SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand GM L)
          symLockRegistry B
  | [], _, _, _, _, _, _, B, hB => by simp at hB
  | (b, s) :: rest, ps, ts, hSig, hPs, hBs, hHeld, B, hB => by
    dsimp [SigHist] at hSig
    obtain ⟨hSigb, hBid, hRest⟩ := hSig
    obtain ⟨pSig, hpSig⟩ := hPs
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with hEqB | hB
    · rw [hEqB]
      by_cases hEq : toModelBlock b = GM
      · rw [hEq]
        exact hGM
      · exact lock_declared_of_sigOn256 hVerify (hBlockId b ps b.id pSig hpSig hBid) hSigb
          (hHeld (b, s) (by simp) hEq)
    · exact lock_hist_declared256 hVerify hBlockId hGM rest s ts hRest (hBs (b, s) (by simp))
        (fun p hp => hBs p (by simp [hp])) (fun p hp => hHeld p (by simp [hp])) B hB

/-- Every block of the signed suffix verifies under the symbolic check. -/
lemma lock_suffix_declared256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand : Nat} {GM : MoltPetit.Model.Block} {L : Nat}
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hGM : SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand GM L)
      symLockRegistry GM) :
    ∀ (sc : molt_petit.SignedChain) (ps : molt_petit.Hash) (tl : molt_petit.Chain),
      molt_petit.sigs_ok I.CryptoInst n crypto sc = ok true →
      molt_petit.ids_ok I crypto (Option.some ps) sc = ok true →
      molt_petit.strip_sigs sc = ok tl →
      (∃ sT, sigOfHash ps = Option.some sT) →
      SymSignedChainDecoded sigOfHash sc →
      SymHeldRustSuffixAt sigOfHash n.val events gidSeed gRand GM L sc →
      ∀ B ∈ toModelChain tl,
        SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand GM L)
          symLockRegistry B
  | .SNil, _, tl, _, _, hstrip, _, _, _, B, hB => by
    rw [molt_petit.strip_sigs] at hstrip
    injection hstrip with hstrip
    subst hstrip
    simp [toModelChain] at hB
  | .SCons b s rest, ps, tl, hsig, hids, hstrip, hPs, hDec, hHeld, B, hB => by
    rw [molt_petit.strip_sigs] at hstrip
    obtain ⟨tl_rest, hstrip_rest, hstrip_eq⟩ := molt_petit.bind_inv hstrip
    injection hstrip_eq with hstrip_eq
    subst hstrip_eq
    rw [molt_petit.sigs_ok] at hsig
    obtain ⟨i, hi, hsig⟩ := molt_petit.bind_inv hsig
    obtain ⟨key, hkey, hsig⟩ := molt_petit.bind_inv hsig
    obtain ⟨vb, hvb, hsig⟩ := molt_petit.bind_inv hsig
    split at hsig
    · rename_i hvbt
      rw [hvbt] at hvb
      rw [molt_petit.ids_ok.eq_def] at hids
      obtain ⟨id, hid, h1⟩ := molt_petit.bind_inv hids
      obtain ⟨b1, hb1, h2⟩ := molt_petit.bind_inv h1
      split at h2
      · rename_i hb1t
        rw [hb1t] at hb1
        have heq := hash_eq_sound hb1
        rw [heq] at hid
        obtain ⟨pSig, hpSig⟩ := hPs
        rw [toModelChain_cons] at hB
        rcases List.mem_cons.mp hB with hEqB | hB_rest
        · rw [hEqB]
          by_cases hEq : toModelBlock b = GM
          · rw [hEq]
            exact hGM
          · exact lock_declared_of_sigOn256 hVerify (hBlockId b ps b.id pSig hpSig hid)
              ⟨i, key, hi, hkey, hvb⟩ (hHeld.1 hEq)
        · exact lock_suffix_declared256 hVerify hBlockId hGM rest s tl_rest hsig h2 hstrip_rest
            hDec.1 hDec.2 hHeld.2 B hB_rest
      · simp at h2
    · simp at hsig

/-- Every block of the full chain of an accepting client verifies under the
symbolic check. -/
lemma lock_fullChain_declared256 {C : Type} {I : molt_petit.CryptoD C} {crypto : C}
    {n : U64} {h256 : SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option SymTerm}
    {events : Nat → List SymEvent} {gidSeed gRand L : Nat}
    {G : molt_petit.Block} {sG ts : molt_petit.Hash}
    {bs : List (molt_petit.Block × molt_petit.Hash)}
    {suffix : molt_petit.SignedChain} {tl : molt_petit.Chain}
    (hG256 : G.prev = Option.none ∧ G.id = h256 (genesisPreimage gidSeed (toModelBlock G)))
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hSig : SigHist I crypto n sG bs ts)
    (hsigs : molt_petit.sigs_ok I.CryptoInst n crypto suffix = ok true)
    (hids : molt_petit.ids_ok I crypto (Option.some ts) suffix = ok true)
    (hstr : molt_petit.strip_sigs suffix = ok tl)
    (hDec : SymLockSigsDecoded sigOfHash sG bs suffix)
    (hHeld : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix) :
    ∀ B ∈ fullChain G bs tl,
      SignedDeclared n.val (symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
        symLockRegistry B := by
  have hGid : (toModelBlock G).id =
      hashToNat (h256 (genesisPreimage gidSeed (toModelBlock G))) := congrArg hashToNat hG256.2
  have hGM : SignedDeclared n.val
      (symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
      symLockRegistry (toModelBlock G) := symLock_declared_genesis hGid
  have hTS := lock_sigHist_ts_decoded256 bs sG ts hSig hDec.1 hDec.2.1
  intro B hB
  rw [fullChain, List.mem_append, List.map_cons, List.mem_cons] at hB
  rcases hB with (hEqB | hBs) | hTl
  · rw [hEqB]
    exact hGM
  · exact lock_hist_declared256 hVerify hBlockId hGM bs sG ts hSig hDec.1 hDec.2.1 hHeld.1 B hBs
  · exact lock_suffix_declared256 hVerify hBlockId hGM suffix ts tl hsigs hids hstr hTS
      hDec.2.2 hHeld.2 B hTl

/-- The genesis is on every full chain. -/
lemma lock_genesis_mem256 {G : molt_petit.Block}
    {bs : List (molt_petit.Block × molt_petit.Hash)} {tl : molt_petit.Chain} :
    toModelBlock G ∈ fullChain G bs tl := by
  rw [fullChain, List.mem_append, List.map_cons, List.mem_cons]
  exact Or.inl (Or.inl rfl)

end Declared

section Side

open Aeneas Std Result molt_petit

/-- `lock_extract256` with the signature part moved to the symbolic check. -/
lemma lock_side256
    {n q Δ lead : U64} (hn : 1 ≤ n.val) (hq : quorum n = ok q)
    {C} (I : CryptoD C) (crypto : C)
    {G : Block}
    (hG : cert_genesis_ok_be UB () (toBlockG G) = ok true)
    {sG : Hash} (hSigG : SigOn I.CryptoInst crypto n G sG)
    {now : U64} {cert : Hash} {suffix : SignedChain}
    (hval : validate_deployed_lock I n now Δ lead crypto cert suffix = ok true)
    {tl : Chain} (hstr : strip_sigs suffix = ok tl)
    {bs : List (Block × Hash)} {ts : Hash}
    (hts : I.cert_tip_sig crypto cert = ok ts)
    {stO : CertStateG U64} {gO : U64}
    (hst : I.cert_state crypto cert = ok stO)
    (hgen : I.cert_gen crypto cert = ok gO)
    (hA : AttestsLock I crypto n q G sG bs stO gO ts)
    {gidSeed gRand L : Nat} {h256 : MoltPetit.Model.SymTerm → molt_petit.Hash}
    {sigOfHash : molt_petit.Hash → Option MoltPetit.Model.SymTerm}
    {events : Nat → List MoltPetit.Model.SymEvent}
    (hG256 : G.prev = Option.none ∧
      G.id = h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G)))
    (hVerify : RustVerify256 I.CryptoInst crypto n h256 sigOfHash)
    (hBlockId : RustBlockId256 I crypto h256 sigOfHash)
    (hDec : SymLockSigsDecoded sigOfHash sG bs suffix)
    (hHeld : SymHeldRustChainAt sigOfHash n.val events gidSeed gRand (toModelBlock G) L bs suffix) :
    ∃ (cl : MoltPetit.Model.CertClaim) (g : Nat) (s₁ : MoltPetit.Model.Block)
      (srest : MoltPetit.Model.Chain) (sTip : MoltPetit.Model.Block),
      fullChain G bs tl = (G :: bs.map Prod.fst).map toModelBlock ++ s₁ :: srest ∧
      MoltPetit.Model.GroundedHistoryLock n.val
        (MoltPetit.Model.SignedFormed n.val
          (MoltPetit.Model.symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
          MoltPetit.Model.symLockRegistry (RustFormed I crypto n G))
        (toModelBlock G) cl g ((G :: bs.map Prod.fst).map toModelBlock) ∧
      (s₁ :: srest).getLast? = some sTip ∧
      (s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId) ∧
      MoltPetit.Model.linksOk (s₁ :: srest) = true ∧
      (∀ u : Nat, (cl.tipSlot : Int) + 2 - (n.val : Int) ≤ (u : Int) →
        u + n.val ≤ sTip.slot + 1 →
        MoltPetit.Model.quorum n.val ≤
          MoltPetit.Model.windowCount (cl.tail ++ s₁ :: srest) u n.val) ∧
      MoltPetit.Model.lockstepFrom n.val cl.tipSlot g (s₁ :: srest) = true ∧
      (∀ B ∈ s₁ :: srest, MoltPetit.Model.SignedFormed n.val
        (MoltPetit.Model.symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
        MoltPetit.Model.symLockRegistry (RustFormed I crypto n G) B) ∧
      now.val ≤ sTip.slot + Δ.val ∧
      MoltPetit.Model.validChain n.val (fullChain G bs tl) = true ∧
      ids_ok I crypto (some ts) suffix = ok true ∧
      (∀ B ∈ fullChain G bs tl, RustFormed I crypto n G B) := by
  obtain ⟨cl, g, s₁, srest, sTip, hEq, hhist, hTipS, hLink, hLinks, hDense, hLockS, hSd,
      hRec, hV, hsig, hids⟩ :=
    lock_extract256 hn hq I crypto hG hSigG hval hstr hts hst hgen hA
  have hDecl := lock_fullChain_declared256 hG256 hVerify hBlockId hA.1 hsig hids hstr hDec hHeld
  have hFormed : ∀ B ∈ fullChain G bs tl, RustFormed I crypto n G B := by
    intro B hB
    rw [hEq] at hB
    rcases List.mem_append.mp hB with h | h
    · exact (hhist.signed B h).2
    · exact (hSd B h).2
  refine ⟨cl, g, s₁, srest, sTip, hEq, ?_, hTipS, hLink, hLinks, hDense, hLockS, ?_,
    hRec, hV, hids, hFormed⟩
  · refine groundedHistoryLock_mono hhist (fun B hBmem hB => ⟨hDecl B ?_, hB.2⟩)
    rw [hEq]
    exact List.mem_append_left _ hBmem
  · intro B hB
    refine ⟨hDecl B ?_, (hSd B hB).2⟩
    rw [hEq]
    exact List.mem_append_right _ hB

/-- **Lemma 2 for the deployed Rust client, unforgeability derived.** -/
theorem symbolic_rust_deployed_lock_agreement_dy :
    MoltPaper.thm_symbolic_rust_deployed_lock_agreement_dy := by
  intro n q Δ lead hn hq C I crypto rosterGen rented Stolen G now now'
    tl tl' bs bs' gidSeed gRand L h256 sigOfHash events hCust hBud hG sG hSigG
    cert cert' suffix suffix' hval hval' hstr hstr' ts ts' hts hts' stO stO' gO gO'
    hst hst' hgen hgen' hA hA' hG256 hVerify256 hBlockId256 hDec hDec' hHeld hHeld'
    h256Inj h hDeep hDeep'
  obtain ⟨cl, g, s₁, srest, sTip, hEq, hhist, hTipS, hLink, hLinks, hDense, hLockS, hSF,
      hRec, hV, hids, hForm⟩ :=
    lock_side256 hn hq I crypto hG hSigG hval hstr hts hst hgen hA
      hG256 hVerify256 hBlockId256 hDec hHeld
  obtain ⟨cl', g', s₁', srest', sTip', hEq', hhist', hTipS', hLink', hLinks', hDense', hLockS',
      hSF', hRec', hV', hids', hForm'⟩ :=
    lock_side256 hn hq I crypto hG hSigG hval' hstr' hts' hst' hgen' hA'
      hG256 hVerify256 hBlockId256 hDec' hHeld'
  have hIds : MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl') :=
    lock_chainsIdInjective_of_256 hG256 hBlockId256 hA.1 hA'.1
      hids hids' hstr hstr' hDec hDec' h256Inj
  have hGid : (toModelBlock G).id =
      hashToNat (h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G))) :=
    congrArg hashToNat hG256.2
  have hP : MoltPetit.Model.LockstepPackageGenOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen
      (MoltPetit.Model.symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
      MoltPetit.Model.symLockRegistry rented Stolen
      (MoltPetit.Model.symLockHonest256
        (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
        h256 n.val events (toModelBlock G) L)
      (min now.val now'.val) Δ.val := by
    refine ⟨MoltPetit.Model.symLock_unforgeable hCust hGid ?_ ?_,
      MoltPetit.Model.symLock_declared hCust, hBud.windowBound, hBud.genBound⟩
    · intro B hB hid
      exact hIds hB.1 (Or.inl lock_genesis_mem256) hid
    · intro B hB hs
      rcases hB.1 with hm | hm
      · exact lock_slot_genesis256 hV B hm hs
      · exact lock_slot_genesis256 hV' B hm hs
  have hScope : ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock ++ s₁ :: srest,
      (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B := by
    intro B hB
    have hB2 : B ∈ fullChain G bs tl := by rw [hEq]; exact hB
    exact ⟨Or.inl hB2, hForm B hB2⟩
  have hScope' : ∀ B ∈ (G :: bs'.map Prod.fst).map toModelBlock ++ s₁' :: srest',
      (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B := by
    intro B hB
    have hB2 : B ∈ fullChain G bs' tl' := by rw [hEq']; exact hB
    exact ⟨Or.inr hB2, hForm' B hB2⟩
  have hRecent : min now.val now'.val ≤ sTip.slot + Δ.val := _root_.le_trans (min_le_left _ _) hRec
  have hRecent' : min now.val now'.val ≤ sTip'.slot + Δ.val := _root_.le_trans (min_le_right _ _) hRec'
  rw [hEq, hEq'] at hIds
  rw [hEq] at hDeep
  rw [hEq'] at hDeep'
  rw [hEq, hEq']
  exact MoltPetit.Model.lockstepGen_recent_certified_history_agreement_on
    hn hP hhist hhist' hScope hScope' hTipS hTipS'
    hLink hLinks hDense hLockS hSF
    hLink' hLinks' hDense' hLockS' hSF'
    hRecent hRecent' hIds hDeep hDeep'

/-- **Lemma 3 for the deployed Rust client, unforgeability derived.** -/
theorem symbolic_rust_deployed_lock_lifetime_agreement_dy :
    MoltPaper.thm_symbolic_rust_deployed_lock_lifetime_agreement_dy := by
  intro n q Δ lead hn hq C I crypto rosterGen rented Stolen G now now' R T
    tl tl' bs bs' gidSeed gRand L h256 sigOfHash events hCust hBud hG sG hSigG
    cert cert' suffix suffix' hval hval' hstr hstr' ts ts' hts hts' stO stO' gO gO'
    hst hst' hgen hgen' hA hA' hG256 hVerify256 hBlockId256 hDec hDec' hHeld hHeld'
    h256Inj h hDeep hDeep'
  obtain ⟨cl, g, s₁, srest, sTip, hEq, hhist, hTipS, hLink, hLinks, hDense, hLockS, hSF,
      hRec, hV, hids, hForm⟩ :=
    lock_side256 hn hq I crypto hG hSigG hval hstr hts hst hgen hA
      hG256 hVerify256 hBlockId256 hDec hHeld
  obtain ⟨cl', g', s₁', srest', sTip', hEq', hhist', hTipS', hLink', hLinks', hDense', hLockS',
      hSF', hRec', hV', hids', hForm'⟩ :=
    lock_side256 hn hq I crypto hG hSigG hval' hstr' hts' hst' hgen' hA'
      hG256 hVerify256 hBlockId256 hDec' hHeld'
  have hIds : MoltPetit.Model.ChainsIdInjective (fullChain G bs tl) (fullChain G bs' tl') :=
    lock_chainsIdInjective_of_256 hG256 hBlockId256 hA.1 hA'.1
      hids hids' hstr hstr' hDec hDec' h256Inj
  have hGid : (toModelBlock G).id =
      hashToNat (h256 (MoltPetit.Model.genesisPreimage gidSeed (toModelBlock G))) :=
    congrArg hashToNat hG256.2
  have hP : MoltPetit.Model.LockstepPackageOn
      (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
      n.val rosterGen
      (MoltPetit.Model.symLockOps256 h256 n.val events gidSeed gRand (toModelBlock G) L)
      MoltPetit.Model.symLockRegistry rented Stolen
      (MoltPetit.Model.symLockHonest256
        (fun B => (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B)
        h256 n.val events (toModelBlock G) L)
      (min now.val now'.val) Δ.val (toModelBlock G) R T := by
    refine ⟨MoltPetit.Model.symLock_unforgeable hCust hGid ?_ ?_,
      MoltPetit.Model.symLock_declared hCust, hCust.genesisGen,
      hBud.rentBound, hBud.exposedBound, hBud.budget_le⟩
    · intro B hB hid
      exact hIds hB.1 (Or.inl lock_genesis_mem256) hid
    · intro B hB hs
      rcases hB.1 with hm | hm
      · exact lock_slot_genesis256 hV B hm hs
      · exact lock_slot_genesis256 hV' B hm hs
  have hScope : ∀ B ∈ (G :: bs.map Prod.fst).map toModelBlock ++ s₁ :: srest,
      (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B := by
    intro B hB
    have hB2 : B ∈ fullChain G bs tl := by rw [hEq]; exact hB
    exact ⟨Or.inl hB2, hForm B hB2⟩
  have hScope' : ∀ B ∈ (G :: bs'.map Prod.fst).map toModelBlock ++ s₁' :: srest',
      (B ∈ fullChain G bs tl ∨ B ∈ fullChain G bs' tl') ∧ RustFormed I crypto n G B := by
    intro B hB
    have hB2 : B ∈ fullChain G bs' tl' := by rw [hEq']; exact hB
    exact ⟨Or.inr hB2, hForm' B hB2⟩
  have hRecent : min now.val now'.val ≤ sTip.slot + Δ.val := _root_.le_trans (min_le_left _ _) hRec
  have hRecent' : min now.val now'.val ≤ sTip'.slot + Δ.val := _root_.le_trans (min_le_right _ _) hRec'
  rw [hEq, hEq'] at hIds
  rw [hEq] at hDeep
  rw [hEq'] at hDeep'
  rw [hEq, hEq']
  exact MoltPetit.Model.lockstep_recent_certified_history_agreement_on
    hn hP hhist hhist' hScope hScope' hTipS hTipS'
    hLink hLinks hDense hLockS hSF
    hLink' hLinks' hDense' hLockS' hSF'
    hRecent hRecent' hIds hDeep hDeep'

end Side

end Rust
