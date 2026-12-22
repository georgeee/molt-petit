import Rust.Wire
import Spec.SymbolicCrypto256H
import Rust.SymbolicCrypto256

/-!
# Lemma 2: 256-Bit Symbolic Formation and Signature Derivation for Wire Chains

Proves `wire_sigs_ok_symSigned256H`: under `RustBlockId256`, `RustVerify256`,
horizon-bounded `r_check ≤ H + 1`, genesis signature decoding `hSigGT`,
check-time signature holding `hHeld`, and `suffixPreimages256 sigOfHash sG sc_tail ⊆ S`,
every non-genesis block in a `sigs_ok`-passing reconstructed wire chain is both
`SymFormed256` and `SymSignedAtNonGen256`, with no premise on received ids.
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

private lemma optNatTerm_injective_wire : Function.Injective optNatTerm := by
  intro a b h
  cases a <;> cases b <;>
    simp only [optNatTerm, SymTerm.some.injEq, SymTerm.nat.injEq, reduceCtorEq] at h ⊢
  exact congrArg Option.some h

private lemma blockMsg_eq_fields_wire {B B' : MoltPetit.Model.Block} {idT idT' : SymTerm}
    (h : blockMsg B idT = blockMsg B' idT') :
    B.slot = B'.slot ∧ B.height = B'.height ∧ B.prev = B'.prev ∧
    idT = idT' ∧ B.contentsHash = B'.contentsHash ∧ B.keyIndex = B'.keyIndex := by
  simp only [blockMsg, SymTerm.pair.injEq, SymTerm.nat.injEq] at h
  rcases h with ⟨hSlot, hHeight, hPrev, hIdT, hCh, hKi⟩
  exact ⟨hSlot, hHeight, optNatTerm_injective_wire hPrev, hIdT, hCh, hKi⟩

private lemma symEventValid256_formed_wire {h256 : SymTerm → Hash} {S : Set SymTerm}
    {events : Nat → List SymEvent} {keyOf : MoltPetit.Model.Block → Nat × Nat}
    {gidSeed : Nat} {G : MoltPetit.Model.Block} {r j : Nat} {hj : j < (events r).length}
    (hVal : SymEventValid256 h256 S events keyOf gidSeed G r ⟨j, hj⟩)
    (hFormed : (events r)[j].formed = true) :
    blockPreimage (events r)[j].block (events r)[j].parentSig ∈ S ∧
    (events r)[j].block.id =
      hashToNat (h256 (blockPreimage (events r)[j].block (events r)[j].parentSig)) := by
  dsimp only [SymEventValid256] at hVal
  change (if (events r)[j].formed = true then _ else _) at hVal
  rw [if_pos hFormed] at hVal
  exact ⟨hVal.1, hVal.2.1⟩

private lemma mkGenesisBlock_formed256_wire (h256 : SymTerm → Hash) (gidSeed : Nat) :
    (genesisBlock (mkGenesisId256 h256 gidSeed)).prev = Option.none ∧
    (genesisBlock (mkGenesisId256 h256 gidSeed)).id =
      hashToNat (h256 (genesisPreimage gidSeed (genesisBlock (mkGenesisId256 h256 gidSeed)))) := by
  refine ⟨rfl, ?_⟩
  simp only [genesisPreimage, genesisBlock, mkGenesisId256]

private lemma wire_sigs_ok_symSigned256H_aux
    {C : Type} {I : CryptoD C} {crypto : C} {n : U64}
    {H Δ : Nat} {spec : ModeSpec n.val} (r : SymbolicSyncRun256H n.val spec Δ H)
    {sigOfHash : Hash → Option SymTerm}
    (hBlockId : RustBlockId256 I crypto r.h256 sigOfHash)
    (hVerify : RustVerify256 I.CryptoInst crypto n r.h256 sigOfHash)
    {r_check : Nat} (hR : r_check ≤ H + 1) :
    ∀ (wc : WireSignedChain) (p : molt_petit.Block) (sP : Hash) (pIdT : SymTerm)
      (sc_tail : SignedChain) (tl_tail : molt_petit.Chain),
      let S := OccPreimages256H r.events H r.gidSeed r.G r.extra
      SymFormedTerm256 r.h256 S (symKeyOf n.val) r.gidSeed r.G (toModelBlock p) pIdT →
      sigOfHash sP = Option.some
        (.sig (symKeyOf n.val (toModelBlock p)).1 (symKeyOf n.val (toModelBlock p)).2
          (blockMsg (toModelBlock p) pIdT)) →
      build_signed_chain_from I crypto p.id sP wc = ok sc_tail →
      sigs_ok I.CryptoInst n crypto sc_tail = ok true →
      strip_sigs sc_tail = ok tl_tail →
      SymHeldRustSuffixAt sigOfHash n.val r.events r.gidSeed r.G r_check sc_tail →
      suffixPreimages256 sigOfHash sP sc_tail ⊆ S →
      ∀ B ∈ toModelChain tl_tail,
        SymFormed256 r.h256 S (symKeyOf n.val) r.gidSeed r.G B ∧
        SymSignedAtNonGen256 r.h256 (symKeyOf n.val) r.events r.gidSeed r.G r_check B
  | .WNil, p, sP, pIdT, sc_tail, tl_tail,
    _, _, hBuild, _, hStrip, _, _ => by
    rw [build_signed_chain_from] at hBuild
    injection hBuild with hBuild
    subst hBuild
    simp only [strip_sigs] at hStrip
    injection hStrip with hStrip
    subst hStrip
    intro B hB
    simp [toModelChain] at hB
  | .WCons wb s tl_w, p, sP, pIdT, sc_tail, tl_tail,
    hp_formed, hp_sig, hBuild, hSigs, hStrip, hHeld, hSub => by
    let S := OccPreimages256H r.events H r.gidSeed r.G r.extra
    rw [build_signed_chain_from] at hBuild
    obtain ⟨bid, hbid, hBuild⟩ := molt_petit.bind_inv hBuild
    obtain ⟨sc_rest, hsc_rest, hBuild⟩ := molt_petit.bind_inv hBuild
    injection hBuild with hBuild
    subst hBuild
    let b : molt_petit.Block :=
      { slot := wb.slot
        height := wb.height
        prev := some p.id
        id := bid
        contents_hash := wb.contents_hash
        key_index := wb.key_index }
    obtain ⟨hSig_b, hSigs_rest⟩ := sigs_ok_cons hSigs
    rw [strip_sigs] at hStrip
    obtain ⟨tl_rest, hstrip_rest, hStrip⟩ := molt_petit.bind_inv hStrip
    injection hStrip with hStrip
    subst hStrip
    let pSigT : SymTerm :=
      .sig (symKeyOf n.val (toModelBlock p)).1 (symKeyOf n.val (toModelBlock p)).2
        (blockMsg (toModelBlock p) pIdT)
    let pre_new : SymTerm := blockPreimage (toModelBlock b) pSigT
    have hPreNewMem : pre_new ∈ suffixPreimages256 sigOfHash sP (.SCons b s sc_rest) := by
      left
      exact ⟨pSigT, hp_sig, rfl⟩
    have hPreNewInS : pre_new ∈ S := hSub hPreNewMem
    have hbIdEq : bid = r.h256 pre_new :=
      hBlockId b sP bid pSigT hp_sig hbid
    have hbPrevM : (toModelBlock b).prev = Option.some (toModelBlock p).id := rfl
    have hbIdM : (toModelBlock b).id = hashToNat (r.h256 pre_new) := by
      change hashToNat bid = hashToNat (r.h256 pre_new)
      rw [hbIdEq]
    have hb_formedTerm : SymFormedTerm256 r.h256 S (symKeyOf n.val) r.gidSeed r.G
        (toModelBlock b) (.hash pre_new) :=
      SymFormedTerm256.step hp_formed hPreNewInS hbPrevM hbIdM
    have hb_formed : SymFormed256 r.h256 S (symKeyOf n.val) r.gidSeed r.G (toModelBlock b) :=
      ⟨.hash pre_new, hb_formedTerm⟩
    have hbNeG : toModelBlock b ≠ r.G := by
      intro hEq
      have hPrevG : r.G.prev = Option.none := (mkGenesisBlock_formed256_wire r.h256 r.gidSeed).1
      have hPrevEq := congrArg MoltPetit.Model.Block.prev hEq
      rw [hbPrevM, hPrevG] at hPrevEq
      cases hPrevEq
    obtain ⟨sT, hsT_dec, hsT_der⟩ := hHeld.1 hbNeG
    obtain ⟨pre_b, sT', hbId_b, hsT'_dec, hsT'_eq⟩ := hVerify b s hSig_b
    rw [hsT_dec] at hsT'_dec
    injection hsT'_dec with hsT_eq
    rw [← hsT_eq] at hsT'_eq
    have hb_signed : SymSignedAtNonGen256 r.h256 (symKeyOf n.val) r.events r.gidSeed r.G
        r_check (toModelBlock b) :=
      ⟨hbNeG, pre_b, sT, hbId_b, hsT_der, hsT'_eq⟩
    have hsMem : sT ∈ publishedBy r.events (symKeyOf n.val) r.gidSeed r.G r_check := by
      rw [hsT'_eq]
      exact derivable_sig_mem (@publishedBy_atomic r.events (symKeyOf n.val) r.gidSeed r.G r_check)
        (by rw [← hsT'_eq]; exact hsT_der)
    have hsNotInit : sT ∉ initialPub (symKeyOf n.val) r.gidSeed r.G := by
      intro hInit
      rcases hInit with h1 | h2
      · rw [hsT'_eq] at h1; cases h1
      · rw [hsT'_eq] at h2
        simp only [SymTerm.sig.injEq] at h2
        have hPrevEq := (blockMsg_eq_fields_wire h2.2.2).2.2.1
        have hPrevG : r.G.prev = Option.none :=
          (mkGenesisBlock_formed256_wire r.h256 r.gidSeed).1
        rw [hbPrevM, hPrevG] at hPrevEq
        cases hPrevEq
    have hPreBInS : pre_b ∈ S := by
      rcases hsMem with hInit | ⟨r_ev, hr_ev, ev, hev, hPub⟩
      · exact absurd hInit hsNotInit
      · rcases hPub with ⟨_, hEqHash⟩ | hEqSig
        · rw [hsT'_eq] at hEqHash
          cases hf : ev.formed <;> simp [SymEvent.idTerm, hf] at hEqHash
        · rw [hsT'_eq] at hEqSig
          simp only [SymEvent.sigTerm, SymTerm.sig.injEq] at hEqSig
          have hIdTEq := (blockMsg_eq_fields_wire hEqSig.2.2).2.2.2.1
          have hEvFormed : ev.formed = true := by
            cases hf : ev.formed
            · simp [SymEvent.idTerm, hf] at hIdTEq
            · rfl
          have hPreEq : blockPreimage ev.block ev.parentSig = pre_b := by
            have hHashEq : SymTerm.hash (blockPreimage ev.block ev.parentSig) =
                SymTerm.hash pre_b := by
              simpa [SymEvent.idTerm, hEvFormed] using hIdTEq.symm
            exact SymTerm.hash.inj hHashEq
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hev
          have hVal := symEventValid256_formed_wire
            (r.hValidEv r_ev (Nat.le_trans hr_ev hR) ⟨j, hj⟩) hEvFormed
          rw [← hPreEq]
          exact hVal.1
    have hHashEq : r.h256 pre_b = r.h256 pre_new := by
      apply hashToNat_inj
      rw [← hbId_b, hbIdM]
    have hPreEq : pre_b = pre_new :=
      r.h256Inj hPreBInS hPreNewInS hHashEq
    have hb_sig : sigOfHash s = Option.some
        (.sig (symKeyOf n.val (toModelBlock b)).1 (symKeyOf n.val (toModelBlock b)).2
          (blockMsg (toModelBlock b) (.hash pre_new))) := by
      rw [hsT_dec, hsT'_eq, hPreEq]
    have hSub_rest : suffixPreimages256 sigOfHash s sc_rest ⊆ S :=
      fun t ht => hSub (Or.inr ht)
    intro B hB
    rw [toModelChain_cons] at hB
    rcases List.mem_cons.mp hB with rfl | hB_rest
    · exact ⟨hb_formed, hb_signed⟩
    · exact wire_sigs_ok_symSigned256H_aux r hBlockId hVerify hR
        tl_w b s (.hash pre_new) sc_rest tl_rest
        hb_formedTerm hb_sig hsc_rest hSigs_rest hstrip_rest hHeld.2 hSub_rest B hB_rest

/-- **Lemma 2 (`wire_sigs_ok_symSigned256H`)**:
Under 256-bit hash collision resistance `r.h256Inj` over `OccPreimages256H`
and horizon-`H` causal validity (`r_check ≤ H + 1`), if genesis setup signature `sG`
decodes to the genesis symbolic signature term (`hSigGT`), and a wire chain `wc`
builds to `.SCons g sG sc_tail` passing `sigs_ok`, check-time signature holding
`hHeld`, and `suffixPreimages256 sigOfHash sG sc_tail ⊆ S`, then every block `B`
in `toModelChain tl` is either `r.G` or both `SymFormed256` and
`SymSignedAtNonGen256` — with no premise about received ids.
- `r`: horizon-`H` 256-bit symbolic synchronous run.
- `hG`: model genesis `r.G` matches `toModelBlock g`.
- `hSigGT`: `sigOfHash sG` decodes to `r.G`'s symbolic signature over
  `genesisPreimage r.gidSeed r.G`.
- `hBlockId`, `hVerify`: Rust 256-bit `block_id` and `verify` specifications.
- `hR`: check slot `r_check` lies within horizon `H + 1`.
- `hBuild`: `wc` builds via `build_full_signed_chain` to `.SCons g sG sc_tail`.
- `hSigs`, `hStrip`: `.SCons g sG sc_tail` passes `sigs_ok` and strips to `tl`.
- `hHeld`: verifier holds derivable signature terms at `r_check` for non-genesis blocks in `.SCons g sG sc_tail`.
- `hSub`: `suffixPreimages256` on `sc_tail` lies in `r`'s collision-resistance domain. -/
theorem wire_sigs_ok_symSigned256H
    {C : Type} {I : CryptoD C} {crypto : C} {n : U64}
    {H Δ : Nat} {spec : ModeSpec n.val} (r : SymbolicSyncRun256H n.val spec Δ H)
    {g : molt_petit.Block} {sG : Hash} {sigOfHash : Hash → Option SymTerm}
    (hG : r.G = toModelBlock g)
    (hSigGT : sigOfHash sG = Option.some
      (.sig (symKeyOf n.val r.G).1 (symKeyOf n.val r.G).2
        (blockMsg r.G (.hash (genesisPreimage r.gidSeed r.G)))))
    (hBlockId : RustBlockId256 I crypto r.h256 sigOfHash)
    (hVerify : RustVerify256 I.CryptoInst crypto n r.h256 sigOfHash)
    {r_check : Nat} (hR : r_check ≤ H + 1)
    {wc : WireSignedChain} {sc_tail : SignedChain} {tl : molt_petit.Chain}
    (hBuild : build_full_signed_chain I crypto g sG wc = ok (.SCons g sG sc_tail))
    (hSigs : sigs_ok I.CryptoInst n crypto (.SCons g sG sc_tail) = ok true)
    (hStrip : strip_sigs (.SCons g sG sc_tail) = ok tl)
    (hHeld : SymHeldRustChainAt sigOfHash n.val r.events r.gidSeed r.G r_check [] (.SCons g sG sc_tail))
    (hSub : suffixPreimages256 sigOfHash sG sc_tail ⊆
      OccPreimages256H r.events H r.gidSeed r.G r.extra) :
    ∀ B ∈ toModelChain tl,
      B = r.G ∨
      (SymFormed256 r.h256 (OccPreimages256H r.events H r.gidSeed r.G r.extra)
         (symKeyOf n.val) r.gidSeed r.G B ∧
       SymSignedAtNonGen256 r.h256 (symKeyOf n.val) r.events r.gidSeed r.G r_check B) := by
  obtain ⟨tail', hTail', hScEq⟩ :=
    build_full_signed_chain_inv I crypto g sG wc (.SCons g sG sc_tail) hBuild
  injection hScEq with _ _ hTailEq
  subst tail'
  obtain ⟨_, hSigs_tail⟩ := sigs_ok_cons hSigs
  rw [strip_sigs] at hStrip
  obtain ⟨tl_tail, hstrip_tail, hStrip⟩ := molt_petit.bind_inv hStrip
  injection hStrip with hStrip
  subst hStrip
  let S := OccPreimages256H r.events H r.gidSeed r.G r.extra
  have hgFormed : SymFormedTerm256 r.h256 S (symKeyOf n.val) r.gidSeed r.G
      (toModelBlock g) (.hash (genesisPreimage r.gidSeed r.G)) := by
    rw [← hG]
    have hGF := mkGenesisBlock_formed256_wire r.h256 r.gidSeed
    exact SymFormedTerm256.genesis (Or.inl rfl) hGF.1 hGF.2
  have hgSig : sigOfHash sG = Option.some
      (.sig (symKeyOf n.val (toModelBlock g)).1 (symKeyOf n.val (toModelBlock g)).2
        (blockMsg (toModelBlock g) (.hash (genesisPreimage r.gidSeed r.G)))) := by
    rw [← hG]; exact hSigGT
  have hTailRes := wire_sigs_ok_symSigned256H_aux r hBlockId hVerify hR
    wc g sG (.hash (genesisPreimage r.gidSeed r.G)) sc_tail tl_tail
    hgFormed hgSig hTail' hSigs_tail hstrip_tail hHeld.2.2 hSub
  intro B hB
  rw [toModelChain_cons] at hB
  rcases List.mem_cons.mp hB with rfl | hB_tail
  · exact Or.inl hG.symm
  · exact Or.inr (hTailRes B hB_tail)

end Rust
