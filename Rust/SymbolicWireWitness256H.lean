import Spec.SymbolicCrypto256H
import Spec.SymbolicWire256H
import Rust.SymbolicSelectWireTimedH
import Rust.SymbolicWitness256H
import Rust.SymbolicWireWitnessCrypto256H

/-!
# Concrete Joint Witness for Horizon-`8` 256-Bit Symbolic Wire Theorems

Instantiates `SymbolicRustWireSignedTimedExecution` on the horizon-`8`, `n = 4`,
`delta = 2`, `.Plain` run reused directly from `Rust/SymbolicWitness256H.lean`,
upgraded with `witCryptoD : CryptoD Unit` carrying distinct signature hashes
`witSig0..6`, `witSigOfHash`, and adversarial wire chain `witWcBad` at slot `1`.
-/

namespace Rust

open Aeneas Std Result MoltPetit.Model Rust.WireWitness

/-! ## Named Lemmas (a) Accepted Wire Chain and (b) Rejected Wire Chain -/

/-- **(a) Accepted wire chain**: at slot `1`, `witWcHon1` builds to `witBuiltHon1`, passes
`sigs_ok`, and `select_wire_chain` switches the node's chain from `witChainR 0` (`[witG]`)
to `witChainR 1` (`[witG, witB1]`). -/
theorem wit_wire_accepted_changes_chain :
    molt_petit.sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltHon1 = ok true ∧
    molt_petit.select_wire_chain witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
      (witChainR 0) witWcHon1 = ok (witChainR 1) ∧
    witChainR 1 ≠ witChainR 0 := by
  have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig (n := 4#u64) (by decide)
    witBuiltHon1
  have hSigsOk1 : MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry
      (toModelSignedChain witBuiltHon1) = true := by
    rw [← wit_toModelSignedChain_eq]; exact witSigs_hon1
  have hSigsTrue : molt_petit.sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltHon1 = ok true := by
    rw [hSigs, hSigsOk1]
  refine ⟨hSigsTrue, ?_, by intro h; cases h⟩
  rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
    (witChainR 0) witWcHon1 witBuild_hon1_eq]
  obtain ⟨res, hSel, hResM⟩ := select_signed_chain_equiv witCryptoD.CryptoInst () witSigOps
    witRegistry wit_hSig (n := 4#u64) (delta := 2#u64) (now := 1#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    (g := witG) (cur := witChainR 0) (cand := witBuiltHon1)
    hSigsOk1 (fun B _ => Or.inr trivial) (wit_u64_le (by decide)) (Or.inl (wit_canonM_ov 1))
  have hResEq : toModelChain res = toModelChain (witChainR 1) := by
    rw [hResM]
    have hSelStep : MoltPetit.Model.sel 4 2 1 (toModelMode 4 witRosterGen .Plain) mB0
        (RustSigned witCryptoD.CryptoInst () 4#u64) (canonM 0) (canonM 1) = canonM 1 := by
      have hAdm1 : ∀ B ∈ canonM 1,
          B = mB0 ∨ (RustSigned witCryptoD.CryptoInst () 4#u64 B ∧ True) := by
        intro B hB
        simp only [canonM, List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · exact Or.inl rfl
        · right
          refine ⟨?_, trivial⟩
          obtain ⟨i, hi, _⟩ := u64_rem_tot (x := witB1.slot) (y := 4#u64) (by decide)
          have hSig1 : SigOn witCryptoD.CryptoInst () 4#u64 witB1 witSig1 :=
            ⟨i, witH0, by simpa [molt_petit.producer_for_slot] using hi, rfl, by
              simp only [witCryptoD, witCrypto]
              have h1 : hashEqb witB1.id witH1 = true := hashEqb_iff.mpr rfl
              have h2 : hashEqb witSig1 witSig1 = true := hashEqb_iff.mpr rfl
              simp [h1, h2]⟩
          exact rustSigned_of_sigOn hSig1
      unfold MoltPetit.Model.sel
      rw [if_pos ⟨by decide, rfl, by decide, hAdm1, by decide, by decide, fun _ => by decide,
        Or.inl (by decide)⟩]
    simpa [witChainR, canonM, toModelChain, toModelBlock_witG, toModelBlock_witB1] using hSelStep
  rw [hSel, wit_toModelChain_inj hResEq]

/-- **(b) Rejected wire chain**: `witWcBad` carries the valid signature `witSig1` of `witB1`
on a tampered wire block `witWb1Bad`. After `build_full_signed_chain` recomputes `witB1Bad`
with id `witH7`, `witSig1` fails verification on the recomputed block (`sigs_ok = ok false`),
so `select_wire_chain` rejects `witWcBad` and keeps `cur = witChainR 0`. -/
theorem wit_wire_rejected_bad_sig :
    molt_petit.build_full_signed_chain witCryptoD () witG witSig0 witWcBad = ok witBuiltBad ∧
    molt_petit.sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltBad = ok false ∧
    molt_petit.select_wire_chain witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
      (witChainR 0) witWcBad = ok (witChainR 0) := by
  have hSigs := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig (n := 4#u64) (by decide)
    witBuiltBad
  have hSigsFalse : molt_petit.sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltBad = ok false := by
    rw [hSigs, ← wit_toModelSignedChain_eq, show (4#u64).val = 4 from rfl, witSigs_bad]
  refine ⟨witBuild_bad_eq, hSigsFalse, ?_⟩
  rw [select_wire_chain_eq witCryptoD 4#u64 2#u64 1#u64 .Plain witG witSig0 ()
    (witChainR 0) witWcBad witBuild_bad_eq]
  rw [molt_petit.select_signed_chain]
  have hStrip : molt_petit.strip_sigs witBuiltBad = ok (.Cons witG (.Cons witB1Bad .Nil)) := by
    simp [witBuiltBad, witTailBad, molt_petit.strip_sigs]
  rw [hStrip, bind_tc_ok, hSigsFalse, bind_tc_ok]
  rfl


private lemma wit_hStepPost (p : Unit) (s : Nat) (sp1 : U64) (hs : s < 8)
    (hsp1 : sp1.val = s + 1) :
    molt_petit.select_wire_chain_list witCryptoD 4#u64 2#u64 sp1 .Plain witG witSig0 ()
      (witPreRust p (s + 1)) (toWireChainList256 (witRecvPostWire p (s + 1))) =
    ok (witPostRust p (s + 1)) := by
    rw [wit_toWireChainList256_eq]
    have hPreLen : (toModelChain (witPreRust p (s + 1))).length ≤ U64.max := by
      cases p
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact wit_u64_le (by decide)
    have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
    let builtAll := witBuiltPostList (s + 1)
    let filt := builtAll.filter
      (fun sc => MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain sc))
    have hSigs : ∀ cand ∈ filt,
        MoltPetit.Model.sigsOk (4#u64).val witSigOps witRegistry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hMapEq : filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc)) =
        witRecvPostM p (s + 1) := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_bad, witSigs_hon1, Bool.false_eq_true, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, toModelSignedChain256, MoltPetit.Model.stripSigs,
          canonM, toModelBlock_witG, toModelBlock_witB1]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, witSigs_hon3, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          witBuiltHon3, witTailHon3, toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4,
          toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4,
          toModelBlock_witB5]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5,
          toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4,
          toModelBlock_witB5, toModelBlock_witB6]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5,
          toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4,
          toModelBlock_witB5, toModelBlock_witB6]
      · simp only [filt, builtAll, witBuiltPostList, List.filter_cons, List.filter_nil,
          show (4#u64).val = 4 from rfl, ← wit_toModelSignedChain_eq,
          witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, witSigs_hon6,
          ↓reduceIte]
        simp [witRecvPostM, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2,
          witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5,
          witBuiltHon6, witTailHon6, toModelSignedChain256, MoltPetit.Model.stripSigs, canonM,
          toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4,
          toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]
    have hBuiltSpec : ∀ cand ∈ filt,
        ∃ j ≤ 6, MoltPetit.Model.stripSigs (toModelSignedChain cand) = canonM j := by
      intro cand hcand
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hm := List.mem_filter.mp hcand
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm.1 with rfl | rfl
        · rw [← wit_toModelSignedChain_eq, show (4#u64).val = 4 from rfl, witSigs_bad] at hm; cases hm.2
        · exact ⟨1, by omega, rfl⟩
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;>
          [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩;
           exact ⟨4, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩;
           exact ⟨4, by omega, rfl⟩; exact ⟨5, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩;
           exact ⟨4, by omega, rfl⟩; exact ⟨5, by omega, rfl⟩]
      · have hm := (List.mem_filter.mp hcand).1
        simp only [builtAll, witBuiltPostList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
          [exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩;
           exact ⟨4, by omega, rfl⟩; exact ⟨5, by omega, rfl⟩; exact ⟨6, by omega, rfl⟩]
    have hAdmR : ∀ cand ∈ filt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock witG ∨ (witAdm B ∧ (toModelMode 4 witRosterGen .Plain).blockFilter B) := by
      intro cand hcand B hB
      obtain ⟨j, _, hEq⟩ := hBuiltSpec cand hcand
      rw [hEq] at hB; exact wit_canonM_adm j B hB
    have hFilt : ∀ cand ∈ filt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock witG ∨ (toModelMode 4 witRosterGen .Plain).blockFilter B :=
      fun cand hcand B hB => (hAdmR cand hcand B hB).elim Or.inl (fun h => Or.inr h.2)
    obtain ⟨res, hres, hresM⟩ := selectSignedChainFold_equiv witCryptoD.CryptoInst () witSigOps
      witRegistry wit_hSig (n := 4#u64) (delta := 2#u64) (now := sp1) (by decide) (by scalar_tac)
      (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
      (g := witG) filt (witPreRust p (s + 1)) hSigs hFilt (Or.inr (by scalar_tac)) hPreLen
    have hPreEq : toModelChain (witPreRust p (s + 1)) = witPostChainM p s := by
      cases p
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [witPreRust, witPostChainM, witSlotIdx, toModelChain_witChainR]
    have hPostEq : toModelChain (witPostRust p (s + 1)) = witPostChainM p (s + 1) := by
      cases p
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [witPostRust, witPostChainM, witSlotIdx, toModelChain_witChainR]
    have hBridge : (filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0
          (RustSigned witCryptoD.CryptoInst () 4#u64)) (witPostChainM p s) =
        (witRecvPostM p (s + 1)).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0 witAdm)
        (witPostChainM p s) := by
      rw [hMapEq]
      refine wit_foldl_adm_eq (witRecvPostM p (s + 1)) (witPostChainM p s) ?_ ?_
      · intro c hc B hB
        rw [← hMapEq] at hc
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        rcases hAdmR sc hsc B hB with h | ⟨_, hf⟩
        · exact Or.inl h
        · right
          refine ⟨?_, hf⟩
          obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq sc
          have hS := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
            (n := 4#u64) (by decide) sc
          rw [hSigs sc hsc] at hS
          exact sigs_ok_signed sc hS hstrip B (by rw [hstripM]; exact hB)
      · intro c hc B hB
        rw [← hMapEq] at hc
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        exact hAdmR sc hsc B hB
    have hResM' : toModelChain res = toModelChain (witPostRust p (s + 1)) := by
      rw [hresM, hPreEq, hsp1]
      change (filt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
        (MoltPetit.Model.sel 4 2 (s + 1) (toModelMode 4 witRosterGen .Plain) mB0
          (RustSigned witCryptoD.CryptoInst () 4#u64)) (witPostChainM p s) =
        toModelChain (witPostRust p (s + 1))
      rw [hBridge, hPostEq]
      have hSucc := (wit_hPostSucc p s hs).symm
      simpa only [witRecvPreM, List.foldl_nil, toModelMode, toModelMode256] using hSucc
    have hResEq : res = witPostRust p (s + 1) := wit_toModelChain_inj hResM'
    cases p
    have hListEquiv :=
      select_wire_chain_list_of_built sp1 (witPreRust () (s + 1)) _ _
        (wit_wire_forall₂ (s + 1) hs1 (by omega))
    have hEqF : selectSignedChainFold witCryptoD.CryptoInst 4#u64 2#u64 sp1 .Plain witG ()
        (witPreRust () (s + 1)) builtAll = ok res := by
      rw [selectSignedChainFold_filter_sigsOk witCryptoD.CryptoInst () witSigOps witRegistry
        wit_hSig (by decide)]
      exact hres
    rw [hListEquiv, hEqF, hResEq]



private def witWireExec :
    SymbolicRustWireSignedTimedExecution witCryptoD () witSigOps witRegistry witSigOfHash
      (n := 4#u64) (delta := 2#u64) (mode := .Plain) (rosterGen := witRosterGen) (H := 8)
      witRun witG witSig0 where
  hG := by change genesisBlock (mkGenesisId256 witH256 0) = mB0; exact wit_genesis_eq
  hSigGT := wit_hSigGT
  hBlockId := wit_hBlockId
  hVerify := wit_hVerify
  hAdmOfSym := wit_hAdmOfSym
  recvPreWire := witRecvPreWire
  recvPostWire := witRecvPostWire
  hRecvPre := fun _ _ _ _ => ⟨[], .nil, rfl⟩
  hRecvPost := fun _ s hs1 hs8 => by
    refine ⟨_, wit_wire_forall₂ s hs1 hs8, ?_⟩
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_bad, witSigs_hon1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, witSigs_hon3, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
    · simp only [List.filter_cons, List.filter_nil, show (4#u64).val = 4 from rfl,
        witSigs_hon1, witSigs_hon2, witSigs_hon3, witSigs_hon4, witSigs_hon5, witSigs_hon6,
        ↓reduceIte, List.map_cons, List.map_nil, witRecvPostM, witBuiltBad, witTailBad, witBuiltHon1, witTailHon1, witBuiltHon2, witTailHon2, witBuiltHon3, witTailHon3, witBuiltHon4, witTailHon4, witBuiltHon5, witTailHon5, witBuiltHon6, witTailHon6, toModelSignedChain256, toModelSignedChain256, MoltPetit.Model.stripSigs, SignedBlock.block, canonM, toModelBlock_witG, toModelBlock_witB1, toModelBlock_witB2, toModelBlock_witB4, toModelBlock_witB5, toModelBlock_witB6, toModelBlock_witB8]; rfl
  hPreHeld := fun _ _ _ _ _ hc => by simp [witRecvPreWire] at hc
  hPostHeld := fun p s hs1 hs8 wc hwc sc hBuild hok => by
    have hPostDiv : witRun.post p s / witRun.K = s := by
      change (s * 10 + 9) / 10 = s; omega
    rw [hPostDiv]
    change SymHeldRustChainAt witSigOfHash 4 witEvents 0 0
      (genesisBlock (mkGenesisId256 witH256 0)) s [] sc
    rw [wit_genesis_eq]
    rcases wit_wire_spec hs1 hs8 hwc hBuild hok with
      ⟨_, rfl, hs'⟩ | ⟨_, rfl, hs'⟩ | ⟨_, rfl, hs'⟩ | ⟨_, rfl, hs'⟩ |
      ⟨_, rfl, hs'⟩ | ⟨_, rfl, hs'⟩
    · exact wit_held_hon1 hs'
    · exact wit_held_hon2 hs'
    · exact wit_held_hon3 hs'
    · exact wit_held_hon4 hs'
    · exact wit_held_hon5 hs'
    · exact wit_held_hon6 hs'
  hPreSub := fun _ _ _ _ _ hc => by simp [witRecvPreWire] at hc
  hPostSub := fun _ s hs1 hs8 wc hwc sc_tail hBuild hok => by
    change suffixPreimages256 witSigOfHash witSig0 sc_tail ⊆
      OccPreimages256H witEvents 8 0 (genesisBlock (mkGenesisId256 witH256 0)) ∅
    rw [wit_genesis_eq]
    rcases wit_wire_spec hs1 hs8 hwc hBuild hok with
      ⟨_, hSc, _⟩ | ⟨_, hSc, _⟩ | ⟨_, hSc, _⟩ | ⟨_, hSc, _⟩ | ⟨_, hSc, _⟩ | ⟨_, hSc, _⟩
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon1
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon2
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon3
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon4
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon5
    · injection hSc with _ _ hT; subst hT; exact wit_sub_hon6
  hPreFilter := fun _ _ _ _ _ hc => by simp [witRecvPreWire] at hc
  hPostFilter := fun _ _ _ _ _ _ _ _ _ _ _ => Or.inr trivial
  rustPre := witPreRust
  rustPost := witPostRust
  hInitPre := fun _ => rfl
  hInitPost := fun _ => rfl
  hStepPre := fun _ s su64 _ _ => by
    rw [witRecvPreWire, wit_toWireChainList256_eq, toWireChainList, molt_petit.select_wire_chain_list]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hStepPost := wit_hStepPost

/-! ## Joint Non-Vacuity Witness Theorems -/

/-- Concrete horizon-`8` non-vacuity witness applying
`thm_symbolic_rust_select_wire_chain_timed_liveness` with every premise discharged
(at honest slot `t = 8 ≥ 1` and slot `1` where `witWcBad` is rejected and `witWcHon1`
is accepted). -/
theorem symbolic_rust_wire_timed_liveness_witness :
    (∃ (p : witRun.Owner) (b : MoltPetit.Model.Block),
      witRun.ownerOf (producerForSlot (4#u64).val 8) = some p ∧ witRun.inNet p 8 ∧
      witRun.produced p 8 = some b ∧
      validChain (4#u64).val (toModelChain (witWireExec.rustPre p 8) ++ [b]) = true) ∧
    (toModelChain (witWireExec.rustPost () 8)).length ≥ 1 + honestSlotsIn witRun.bad 1 8 ∧
    validChain 4 (toModelChain (witWireExec.rustPost () 8)) = true := by
  have h := thm_symbolic_rust_select_wire_chain_timed_liveness witCryptoD () witSigOps witRegistry
    witSigOfHash wit_hSig (n := 4#u64) (delta := 2#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    witRun (g := witG) (sG := witSig0) (by scalar_tac) witWireExec (by decide) wit_budget 8 (by omega)
  have hNotBad : ¬ witRun.bad 8 := by
    simp only [SymbolicSyncRun256H.bad, witRun]
    rintro (hF | hF | (h3 | h7) | hF) <;> omega
  obtain ⟨p, b, hown, hin, hprod, hvalPre, _⟩ := h.1 (by omega) hNotBad
  have hv := (h.2 ()).1
  have hlen := (h.2 ()).2.2 (fun _ => trivial)
  exact ⟨⟨p, b, hown, hin, hprod, hvalPre⟩, hlen, hv⟩

/-- Concrete horizon-`8` finality witness applying
`symbolic_rust_select_wire_chain_timed_finality` at two distinct times `t = 6 < t' = 8`
with `k = 1` (`1 + 4 < 6`, showing produced block `mB1` stays put). -/
theorem symbolic_rust_wire_timed_finality_witness :
    blockAt? (toModelChain (witWireExec.rustPost () 6)) 1 =
      blockAt? (toModelChain (witWireExec.rustPost () 8)) 1 ∧
    blockAt? (toModelChain (witWireExec.rustPost () 6)) 1 = some mB1 ∧
    (toModelChain (witWireExec.rustPost () 6)).length = 6 ∧
    (toModelChain (witWireExec.rustPost () 8)).length = 7 := by
  have hDeep : 1 + (4#u64).val < (toModelChain (witWireExec.rustPost () 6)).length := by
    change 1 + 4 < (toModelChain (witChainR 5)).length
    decide
  have hFin := symbolic_rust_select_wire_chain_timed_finality witCryptoD () witSigOps witRegistry
    witSigOfHash wit_hSig (n := 4#u64) (delta := 2#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := witRosterGen) (fun _ h => by cases h)
    witRun (g := witG) (sG := witSig0) (by scalar_tac) witWireExec (by decide) wit_budget ()
    (t := 6) (t' := 8) (by omega) (by omega) hDeep
  refine ⟨hFin, rfl, ?_, ?_⟩
  · change (toModelChain (witChainR 5)).length = 6; decide
  · change (toModelChain (witChainR 6)).length = 7; decide

/-- The joint witness run `witRun` satisfies the non-symbolic `hAdmEq` condition on
every non-genesis `u64`-representable block under the real `witCryptoD.verify`
(which rejects `witWcBad`). -/
theorem wit_adm_eq_dsigned (b : molt_petit.Block)
    (hb : toModelBlock b ≠ toModelBlock witG) :
    witRun.Adm (toModelBlock b) ↔ DSigned witCryptoD () 4#u64 witG (toModelBlock b) := by
  have hSigs6 :
      molt_petit.sigs_ok witCryptoD.CryptoInst 4#u64 () witBuiltHon6 = ok true := by
    have hIff := sigs_ok_iff witCryptoD.CryptoInst () witSigOps witRegistry wit_hSig
      (n := 4#u64) (by decide) witBuiltHon6
    rw [hIff, ← wit_toModelSignedChain_eq, show (4#u64).val = 4 from rfl, witSigs_hon6]
  have hStrip6 : molt_petit.strip_sigs witBuiltHon6 = ok (witChainR 6) := by
    simp [witBuiltHon6, witTailHon6, witChainR, molt_petit.strip_sigs]
  have hChainDS :
      ∀ B ∈ toModelChain (witChainR 6), DSigned witCryptoD () 4#u64 witG B := fun B hB =>
    ⟨sigs_ok_signed witBuiltHon6 hSigs6 hStrip6 B hB,
     build_full_signed_chain_formed witCryptoD () witBuild_hon6_eq hSigs6 hStrip6 B hB⟩
  constructor
  · intro hAdm
    change witAdm (toModelBlock b) at hAdm
    have hMem : toModelBlock b ∈ toModelChain (witChainR 6) := by
      simp only [witChainR, toModelChain, List.mem_cons, List.not_mem_nil, or_false]
      rcases hAdm with h | h | h | h | h | h <;> rw [h] <;>
        simp [mB1, mB2, mB4, mB5, mB6, mB8]
    exact hChainDS (toModelBlock b) hMem
  · intro hDS
    obtain ⟨b', _, _, s, hbEq, _, _, hVer⟩ := hDS.1
    obtain ⟨bf, hbfEq, hFormed⟩ := hDS.2
    have hbf : bf = b' := wit_toModelBlock_inj (hbfEq.trans hbEq.symm)
    subst hbf
    cases hFormed with
    | genesis => exact absurd hbEq.symm hb
    | @step p bf sp hFp hSigP _ hBid =>
      obtain ⟨_, _, _, _, hVerP⟩ := hSigP
      dsimp only [witCryptoD, witCrypto] at hVer hVerP
      injection hVer with hVer
      injection hVerP with hVerP
      simp only [Bool.or_eq_true, Bool.and_eq_true, hashEqb_iff] at hVer hVerP
      have hpSig : ∃ pSig, witSigOfHash sp = Option.some pSig := by
        rcases hVerP with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
            ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
        · exact ⟨sig0, witSigOfHash_0⟩
        · exact ⟨sig1, witSigOfHash_1⟩
        · exact ⟨sig2, witSigOfHash_2⟩
        · exact ⟨sig4, witSigOfHash_3⟩
        · exact ⟨sig5, witSigOfHash_4⟩
        · exact ⟨sig6, witSigOfHash_5⟩
        · exact ⟨sig8, witSigOfHash_6⟩
      obtain ⟨pSig, hpSig⟩ := hpSig
      have hBId := wit_hBlockId bf sp bf.id pSig hpSig hBid
      change witAdm (toModelBlock b)
      rw [← hbEq]
      rcases hVer with (((((⟨hId, _⟩ | ⟨hId, _⟩) | ⟨hId, _⟩) | ⟨hId, _⟩) |
          ⟨hId, _⟩) | ⟨hId, _⟩) | ⟨hId, _⟩ <;>
        rw [hId] at hBId <;>
        dsimp only [witH256] at hBId <;>
        split_ifs at hBId with h0 h1 h2 h4 h5 h6 h8
      all_goals
        first
        | exact absurd h0 (pre0_ne_blockPreimage _ _)
        | exact absurd (congrArg (fun z => z.a.val) hBId) (by decide)
        | exact Or.inl (block_eq_of_preimage_id h1
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH1]; rfl))
        | exact Or.inr (Or.inl (block_eq_of_preimage_id h2
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH2]; rfl)))
        | exact Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id h4
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH3]; rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id h5
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH4]; rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (block_eq_of_preimage_id h6
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH5]; rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (block_eq_of_preimage_id h8
            (by rw [show (toModelBlock bf).id = hashToNat bf.id from rfl, hId, hashToNat_witH6]; rfl))))))

end Rust
