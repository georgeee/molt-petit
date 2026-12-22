import Spec.SymbolicWire256H
import Rust.SymbolicWire
import Rust.SymbolicSelectTimedH
import Rust.SelectWireTimed

/-!
# Horizon-Bounded 256-Bit Symbolic Live-Run Corollaries for Wire Chain Selection

Uses `SymbolicRustWireSignedTimedExecution` (defined in `Spec/SymbolicWire256H.lean`),
which executes `molt_petit.select_wire_chain_list` on unfiltered wire lists `recvPreWire` /
`recvPostWire` without `hPreAdm` / `hPostAdm`, proves Lemma 3
(`rust_wire_signed_timed_chains_eqH`) using Lemma 2 (`wire_sigs_ok_symSigned256H`)
and the `hAdmOfSym` bridge, and derives:
- `thm_symbolic_rust_select_wire_chain_timed_liveness`
- `symbolic_rust_select_wire_chain_timed_finality`
-/

open Aeneas Std Result

namespace Rust

open molt_petit MoltPetit.Model

private lemma pre_div_le_H1_wire {n Δ H : Nat} {spec : ModeSpec n}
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

private lemma post_div_le_H1_wire {n Δ H : Nat} {spec : ModeSpec n}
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

private lemma toModelMode256_eq_wire (n : Nat) (rosterGen : Nat → Nat) (mode : SelectMode) :
    toModelMode256 n rosterGen mode = toModelMode n rosterGen mode := by
  cases mode <;> rfl

private lemma toModelSignedChain256_eq_wire (sc : SignedChain) :
    toModelSignedChain256 sc = toModelSignedChain sc := by
  induction sc with
  | SNil => rfl
  | SCons _ _ _ ih => simp only [toModelSignedChain256, toModelSignedChain, ih]

private lemma selectSignedFold_eq_fold_wire {C : Type} (I : Crypto C)
    (n delta now : U64) (mode : SelectMode) (g : molt_petit.Block) (crypto : C) :
    ∀ (scs : List SignedChain) (cur : molt_petit.Chain),
      selectSignedFold I n delta now mode g crypto cur scs =
        selectSignedChainFold I n delta now mode g crypto cur scs
  | [], _ => rfl
  | sc :: rest, cur => by
    rw [selectSignedFold, selectSignedChainFold]
    cases select_signed_chain I n delta now mode g crypto cur sc with
    | ok next =>
      simp only [bind_tc_ok]
      exact selectSignedFold_eq_fold_wire I n delta now mode g crypto rest next
    | fail _ => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]

private lemma forall₂_build_unique_wire {C : Type} {I : CryptoD C} {crypto : C}
    {g : molt_petit.Block} {sG : Hash} :
    ∀ {wcs : List WireSignedChain} {scs₁ scs₂ : List SignedChain},
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc) wcs scs₁ →
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc) wcs scs₂ →
      scs₁ = scs₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 hr1, .cons h2 hr2 => by
    rw [h1] at h2
    injection h2 with hsc
    rw [hsc, forall₂_build_unique_wire hr1 hr2]

private lemma forall₂_mem_left_wire {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ R xs ys →
      ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], .nil, _, hy => by simp at hy
  | x :: xs, y :: ys, .cons hxy hrest, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x, by simp, hxy⟩
    · obtain ⟨x', hx', hrx'⟩ := forall₂_mem_left_wire hrest z hz
      exact ⟨x', by simp [hx'], hrx'⟩

private lemma foldl_sel_adm_eq_of_cand_wire
    {n delta now : Nat} {spec : ModeSpec n} {G : MoltPetit.Model.Block}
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
    exact foldl_sel_adm_eq_of_cand_wire cs _
      (fun c' hc' => h1 c' (by simp [hc']))
      (fun c' hc' => h2 c' (by simp [hc']))

private lemma toWireChainList256_eq (l : List WireSignedChain) :
    toWireChainList256 l = toWireChainList l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [toWireChainList256, toWireChainList, ih]

/-- **Lemma 3 (`rust_wire_signed_timed_chains_eqH`)**:
For any `SymbolicRustWireSignedTimedExecution`, the Rust chains `exec.rustPre p s`
and `exec.rustPost p s` match the model chains `r.toTimedSyncRunH.preChain p s`
and `r.toTimedSyncRunH.postChain p s` at every slot `s ≤ H`, with length bounded
by `U64.max` — without any premise on received block ids. -/
theorem rust_wire_signed_timed_chains_eqH
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : Hash → Option SymTerm)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : Hash),
      0 < n.val →
      ∃ i key, producer_for_slot n b.slot = ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = ok key ∧
        I.CryptoInst.verify crypto key b s =
          ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s))
    {n delta : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    {r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H}
    {g : molt_petit.Block} {sG : Hash} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustWireSignedTimedExecution I crypto sigOps registry sigOfHash r g sG) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.toTimedSyncRunH.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.toTimedSyncRunH.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _hs p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]; change [toModelBlock g] = [r.toTimedSyncRunH.G]; rw [← exec.hG]; rfl
    · rw [exec.hInitPost p]
      simp only [toModelChain, List.length_cons, List.length_nil, Nat.zero_add]
      exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
    obtain ⟨preBuilt, hPreForall, hPreRecv⟩ := exec.hRecvPre p (s + 1) hs1 hs
    let preFilt := preBuilt.filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPreFiltSigs : ∀ cand ∈ preFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPreFiltOv : ∀ cand ∈ preFilt,
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left_wire hPreForall cand hm.1
      rw [← toModelSignedChain256_eq_wire]
      exact exec.hPreOv p (s + 1) hs1 hs wc hwc cand hBuild
        (by rw [toModelSignedChain256_eq_wire]; exact hm.2)
    have hPreFiltAdmR : ∀ cand ∈ preFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro cand hcand B hB
      have hm := List.mem_filter.mp hcand
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left_wire hPreForall cand hm.1
      have hSigs256 :
          MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 cand) = true := by
        rw [toModelSignedChain256_eq_wire]; exact hm.2
      have hFilt := exec.hPreFilter p (s + 1) hs1 hs wc hwc cand hBuild hSigs256 B
        (by rw [toModelSignedChain256_eq_wire]; exact hB)
      rcases hFilt with hBG | hBF
      · exact Or.inl hBG
      · obtain ⟨sc_tail, _, rfl⟩ := build_full_signed_chain_inv I crypto g sG wc cand hBuild
        obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq (.SCons g sG sc_tail)
        have hSigsR := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
          (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (.SCons g sG sc_tail)
        rw [hm.2] at hSigsR
        have hSym := wire_sigs_ok_symSigned256H r exec.hG exec.hSigGT
          exec.hBlockId exec.hVerify (pre_div_le_H1_wire r p (s + 1) hs1 hs)
          hBuild hSigsR hstrip
          (exec.hPreHeld p (s + 1) hs1 hs wc hwc (.SCons g sG sc_tail) hBuild hSigs256)
          (exec.hPreSub p (s + 1) hs1 hs wc hwc sc_tail hBuild hSigs256)
          B (by rw [hstripM]; exact hB)
        rcases hSym with hBG | ⟨hForm, hSign⟩
        · exact Or.inl (by rw [← exec.hG]; exact hBG)
        · refine Or.inr ⟨exec.hAdmOfSym B (r.pre p (s + 1) / r.K)
            (pre_div_le_H1_wire r p (s + 1) hs1 hs) hForm hSign, ?_⟩
          rw [← toModelMode256_eq_wire]; exact hBF
    have hPreFiltBlock : ∀ cand ∈ preFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand B hB
      rcases hPreFiltAdmR cand hcand B hB with h | ⟨_, hf⟩
      · exact Or.inl h
      · exact Or.inr hf
    obtain ⟨resPre, hresPre, hresPreM⟩ :=
      selectSignedChainFold_equiv I.CryptoInst crypto sigOps registry hSig
        hn hnMax hEra preFilt (exec.rustPost p s)
        hPreFiltSigs hPreFiltBlock hPreFiltOv hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have hstep := exec.hStepPre p s su64 hs rfl
      rw [toWireChainList256_eq] at hstep
      obtain ⟨builtList, hForall, hFold⟩ := select_wire_chain_list_eq_signed _ _ _ hstep
      rw [wireChainListToList_toWireChainList] at hForall
      have hListEq := forall₂_build_unique_wire hForall hPreForall
      rw [hListEq, selectSignedFold_eq_fold_wire] at hFold
      rw [selectSignedChainFold_filter_sigsOk I.CryptoInst crypto sigOps registry hSig
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)] at hFold
      rw [hresPre] at hFold
      exact ok.inj hFold
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.toTimedSyncRunH.preChain p (s + 1) := by
      have hRecPre : (preFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) =
          r.recvPre p (s + 1) := by
        simpa only [preFilt, toModelSignedChain256_eq_wire] using hPreRecv
      have hModeEq := toModelMode256_eq_wire n.val rosterGen mode
      have hGen : genesisBlock (mkGenesisId256 r.h256 r.gidSeed) = toModelBlock g := exec.hG
      rw [hresPreM, hPostEq]
      simp only [MoltPetit.Model.TimedRunCoreH.preChain, SymbolicSyncRun256H.toTimedSyncRunH,
        SymbolicSyncRun256H.toCore, MoltPetit.Model.TimedRunCoreH.G, hModeEq, hGen]
      rw [← hRecPre]
      refine foldl_sel_adm_eq_of_cand_wire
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
          have hSigs := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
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
    obtain ⟨postBuilt, hPostForall, hPostRecv⟩ := exec.hRecvPost p (s + 1) hs1 hs
    let postFilt := postBuilt.filter
      (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))
    have hPostFiltSigs : ∀ cand ∈ postFilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true :=
      fun _ hcand => (List.mem_filter.mp hcand).2
    have hPostFiltOv : ∀ cand ∈ postFilt,
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand
      have hm := List.mem_filter.mp hcand
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left_wire hPostForall cand hm.1
      rw [← toModelSignedChain256_eq_wire]
      exact exec.hPostOv p (s + 1) hs1 hs wc hwc cand hBuild
        (by rw [toModelSignedChain256_eq_wire]; exact hm.2)
    have hPostFiltAdmR : ∀ cand ∈ postFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (r.Adm B ∧ (toModelMode n.val rosterGen mode).blockFilter B) := by
      intro cand hcand B hB
      have hm := List.mem_filter.mp hcand
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left_wire hPostForall cand hm.1
      have hSigs256 :
          MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain256 cand) = true := by
        rw [toModelSignedChain256_eq_wire]; exact hm.2
      have hFilt := exec.hPostFilter p (s + 1) hs1 hs wc hwc cand hBuild hSigs256 B
        (by rw [toModelSignedChain256_eq_wire]; exact hB)
      rcases hFilt with hBG | hBF
      · exact Or.inl hBG
      · obtain ⟨sc_tail, _, rfl⟩ := build_full_signed_chain_inv I crypto g sG wc cand hBuild
        obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq (.SCons g sG sc_tail)
        have hSigsR := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
          (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (.SCons g sG sc_tail)
        rw [hm.2] at hSigsR
        have hSym := wire_sigs_ok_symSigned256H r exec.hG exec.hSigGT
          exec.hBlockId exec.hVerify (post_div_le_H1_wire r p (s + 1) hs1 hs)
          hBuild hSigsR hstrip
          (exec.hPostHeld p (s + 1) hs1 hs wc hwc (.SCons g sG sc_tail) hBuild hSigs256)
          (exec.hPostSub p (s + 1) hs1 hs wc hwc sc_tail hBuild hSigs256)
          B (by rw [hstripM]; exact hB)
        rcases hSym with hBG | ⟨hForm, hSign⟩
        · exact Or.inl (by rw [← exec.hG]; exact hBG)
        · refine Or.inr ⟨exec.hAdmOfSym B (r.post p (s + 1) / r.K)
            (post_div_le_H1_wire r p (s + 1) hs1 hs) hForm hSign, ?_⟩
          rw [← toModelMode256_eq_wire]; exact hBF
    have hPostFiltBlock : ∀ cand ∈ postFilt,
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand B hB
      rcases hPostFiltAdmR cand hcand B hB with h | ⟨_, hf⟩
      · exact Or.inl h
      · exact Or.inr hf
    obtain ⟨resPost, hresPost, hresPostM⟩ :=
      selectSignedChainFold_equiv I.CryptoInst crypto sigOps registry hSig
        hn hnMax hEra postFilt (exec.rustPre p (s + 1))
        hPostFiltSigs hPostFiltBlock hPostFiltOv hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have hstep := exec.hStepPost p s sp1 hs rfl
      rw [toWireChainList256_eq] at hstep
      obtain ⟨builtList, hForall, hFold⟩ := select_wire_chain_list_eq_signed _ _ _ hstep
      rw [wireChainListToList_toWireChainList] at hForall
      have hListEq := forall₂_build_unique_wire hForall hPostForall
      rw [hListEq, selectSignedFold_eq_fold_wire] at hFold
      rw [selectSignedChainFold_filter_sigsOk I.CryptoInst crypto sigOps registry hSig
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)] at hFold
      rw [hresPost] at hFold
      exact ok.inj hFold
    subst hPostEq1
    have hPostEq' :
        toModelChain (exec.rustPost p (s + 1)) = r.toTimedSyncRunH.postChain p (s + 1) := by
      have hRecPost : (postFilt.map (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) =
          r.recvPost p (s + 1) := by
        simpa only [postFilt, toModelSignedChain256_eq_wire] using hPostRecv
      have hModeEq := toModelMode256_eq_wire n.val rosterGen mode
      have hGen : genesisBlock (mkGenesisId256 r.h256 r.gidSeed) = toModelBlock g := exec.hG
      rw [hresPostM, hPreEq]
      simp only [MoltPetit.Model.TimedRunCoreH.postChain]
      change List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _ =
        List.foldl _ (r.toTimedSyncRunH.preChain p (s + 1)) _
      simp only [SymbolicSyncRun256H.toTimedSyncRunH, SymbolicSyncRun256H.toCore,
        MoltPetit.Model.TimedRunCoreH.G, hModeEq, hGen]
      rw [← hRecPost]
      refine foldl_sel_adm_eq_of_cand_wire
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
          have hSigs := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) sc
          rw [hPostFiltSigs sc hsc] at hSigs
          exact sigs_ok_signed sc hSigs hstrip B (by rw [hstripM]; exact hB)
      · intro c hc B hB
        simp only [List.mem_map] at hc
        obtain ⟨sc, hsc, rfl⟩ := hc
        exact hPostFiltAdmR sc hsc B hB
    have hPostLen' : (toModelChain (exec.rustPost p (s + 1))).length ≤ U64.max := by
      rw [hresPostM]
      exact foldl_sel_signed_len_le postFilt (toModelChain (exec.rustPre p (s + 1)))
        hPostFiltOv hPreLen
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- **256-bit symbolic timed liveness for wire chain selection (`select_wire_chain_list`)**:
Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`), under 256-bit hash
collision resistance (`r.h256Inj` over `OccPreimages256H`), setup signature decoding
(`exec.hSigGT`), check-time signature holding (`hPreHeld`/`hPostHeld`), and
receiver-preimage coverage (`hPreSub`/`hPostSub`), `liveness_global_timedH` transfers
to nodes executing `molt_petit.select_wire_chain_list` on id-free and `prev`-free wire
inputs — with **no** `hPreAdm`/`hPostAdm` premise on received block ids.
- `I`, `crypto`, `sigOps`, `registry`, `sigOfHash`: Rust `CryptoD` and model signature decoder.
- `hSig`: Rust `verify` matches model `sigOps.verify`.
- `hn`, `hnMax`: committee bounds (`4 ≤ n` and `2n + 2 ≤ U64.max`).
- `hEra`: nonzero era for `Sched` mode.
- `r`: horizon-`H` 256-bit symbolic synchronous run.
- `hH`: horizon bound `H + 1 + n ≤ U64.max`.
- `exec`: wire-input symbolic Rust execution schedule (carrying `hSigGT`,
  `hBlockId`, `hVerify`, `hAdmOfSym`, `hPreHeld`/`hPostHeld`, `hPreSub`/`hPostSub`,
  `hRecvPre`/`hRecvPost`, `hPreOv`/`hPostOv`, and Mode-3 `hPreFilter`/`hPostFilter`).
- `hΔ`, `hBudget`: synchrony bound and horizon-truncated Byzantine slot budget. -/
theorem thm_symbolic_rust_select_wire_chain_timed_liveness
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : Hash → Option SymTerm)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : Hash),
      0 < n.val →
      ∃ i key, producer_for_slot n b.slot = ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = ok key ∧
        I.CryptoInst.verify crypto key b s =
          ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s))
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} {sG : Hash} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustWireSignedTimedExecution I crypto sigOps registry sigOfHash r g sG)
    (hΔ : delta.val + 1 ≤ c_max n.val)
    (hBudget : ByzantineBoundedG (livenessBudget n.val) n.val (badUpTo r.bad H)) :
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode256 n.val rosterGen mode).chainCheck
            (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode256 n.val rosterGen mode).chainCheck
          (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ lastHonest r.bad t → r.inNet v (lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥ 1 + honestSlotsIn r.bad 1 t) := by
  intro t ht
  have hLive := MoltPetit.Model.liveness_global_timedH r.toTimedSyncRunH hn hΔ hBudget t ht
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_wire_signed_timed_chains_eqH I crypto sigOps registry sigOfHash
      hSig (by omega) hnMax hEra hH exec t ht p
    have hprod' : r.produced p t = some b := by
      rw [← r.toCore_produced_eq p t ht]; exact hprod
    refine ⟨p, b, hown, hin, hprod', ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_wire_signed_timed_chains_eqH I crypto sigOps registry sigOfHash
      hSig (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

/-- **256-bit symbolic finality corollary for wire chain selection (`select_wire_chain_list`)**:
Any block buried at least `n` blocks deep in node `v`'s post-slot chain at slot `t ≤ t' ≤ H`
remains identical at `t'`, with no premise on received block ids.
- Premises are identical to `thm_symbolic_rust_select_wire_chain_timed_liveness`,
  plus node `v`, slots `t ≤ t' ≤ H`, and depth bound `k + n < (exec.rustPost v t).length`. -/
theorem symbolic_rust_select_wire_chain_timed_finality
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (sigOfHash : Hash → Option SymTerm)
    (hSig : ∀ (n : U64) (b : molt_petit.Block) (s : Hash),
      0 < n.val →
      ∃ i key, producer_for_slot n b.slot = ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = ok key ∧
        I.CryptoInst.verify crypto key b s =
          ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s))
    {n delta : U64} (hn : 4 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {H : Nat}
    (r : SymbolicSyncRun256H n.val (toModelMode256 n.val rosterGen mode) delta.val H)
    {g : molt_petit.Block} {sG : Hash} (hH : H + 1 + n.val ≤ U64.max)
    (exec : SymbolicRustWireSignedTimedExecution I crypto sigOps registry sigOfHash r g sG)
    (hΔ : delta.val + 1 ≤ c_max n.val)
    (hBudget : ByzantineBoundedG (livenessBudget n.val) n.val (badUpTo r.bad H))
    (v : r.Owner) {t t' : Nat} (ht : t ≤ t') (ht' : t' ≤ H)
    {k : Nat} (hDeep : k + n.val < (toModelChain (exec.rustPost v t)).length) :
    blockAt? (toModelChain (exec.rustPost v t)) k =
      blockAt? (toModelChain (exec.rustPost v t')) k := by
  obtain ⟨_, hPostEq_t, _⟩ := rust_wire_signed_timed_chains_eqH I crypto sigOps registry sigOfHash
    hSig (by omega) hnMax hEra hH exec t (Nat.le_trans ht ht') v
  obtain ⟨_, hPostEq_t', _⟩ := rust_wire_signed_timed_chains_eqH I crypto sigOps registry sigOfHash
    hSig (by omega) hnMax hEra hH exec t' ht' v
  rw [hPostEq_t, hPostEq_t']
  exact MoltPetit.Model.liveness_finalityH r.toTimedSyncRunH hn hΔ hBudget v ht ht'
    (by rw [← hPostEq_t]; exact hDeep)

end Rust
