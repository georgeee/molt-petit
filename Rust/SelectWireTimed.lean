import Rust.Wire
import Rust.SelectTimed

/-!
# Non-Symbolic Timed Liveness for Wire Chain Selection (`Rust.SelectWireTimed`)

Defines `RustWireSignedTimedExecution`, which executes `molt_petit.select_wire_chain_list`
on unfiltered lists of wire-format chains `recvPreWire`/`recvPostWire` (carrying no
block ids or `prev` pointers and assuming nothing about received block ids), proves
`rust_wire_signed_timed_chains_eq` via `select_wire_chain_equiv` against
`TimedRunCore`, and derives `rust_select_wire_chain_timed_liveness` from
`MoltPetit.Model.liveness_global_timed`.

Also proves `rust_wire_timed_chains_formed`: every chain held by any node at any
slot `t ≤ H` consists solely of `RustFormed` blocks rooted at `g`, with no
premise about received ids.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

private lemma forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ R xs ys →
      ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], .nil, _, hy => by simp at hy
  | x :: xs, y :: ys, .cons hxy hrest, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x, by simp, hxy⟩
    · obtain ⟨x', hx', hrx'⟩ := forall₂_mem_left hrest z hz
      exact ⟨x', by simp [hx'], hrx'⟩

private lemma foldl_sel_adm_congr_ne
    {n delta now : Nat} {spec : MoltPetit.Model.ModeSpec n} {G : MoltPetit.Model.Block}
    {Adm₁ Adm₂ : MoltPetit.Model.Block → Prop} :
    ∀ (l : List MoltPetit.Model.Chain) (acc : MoltPetit.Model.Chain),
      (∀ c ∈ l, ∀ B ∈ c, B ≠ G → (Adm₁ B ↔ Adm₂ B)) →
      l.foldl (MoltPetit.Model.sel n delta now spec G Adm₁) acc =
        l.foldl (MoltPetit.Model.sel n delta now spec G Adm₂) acc
  | [], acc, _ => rfl
  | c :: cs, acc, h => by
    have hc : ∀ B ∈ c, B ≠ G → (Adm₁ B ↔ Adm₂ B) := h c (by simp)
    have hcond : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c ↔
        MoltPetit.Model.selCond n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.selCond]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        intro B hB
        rcases h4 B hB with rfl | ⟨ha, hf⟩
        · exact Or.inl rfl
        · by_cases hBG : B = G
          · exact Or.inl hBG
          · exact Or.inr ⟨(hc B hB hBG).mp ha, hf⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        intro B hB
        rcases h4 B hB with rfl | ⟨ha, hf⟩
        · exact Or.inl rfl
        · by_cases hBG : B = G
          · exact Or.inl hBG
          · exact Or.inr ⟨(hc B hB hBG).mpr ha, hf⟩
    have hstep : MoltPetit.Model.sel n delta now spec G Adm₁ acc c =
        MoltPetit.Model.sel n delta now spec G Adm₂ acc c := by
      simp only [MoltPetit.Model.sel]
      by_cases hc1 : MoltPetit.Model.selCond n delta now spec G Adm₁ acc c
      · have hc2 := hcond.mp hc1
        rw [if_pos hc1, if_pos hc2]
      · have hc2 : ¬ MoltPetit.Model.selCond n delta now spec G Adm₂ acc c :=
          fun h' => hc1 (hcond.mpr h')
        rw [if_neg hc1, if_neg hc2]
    simp only [List.foldl_cons, hstep]
    exact foldl_sel_adm_congr_ne cs _ (fun c' hc' => h c' (by simp [hc']))

private lemma select_wire_chain_equiv_step
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : Block) (s : Hash),
      0 < n.val →
      ∃ i key, producer_for_slot n b.slot = ok i ∧
        I.CryptoInst.key_for crypto i b.key_index = ok key ∧
        I.CryptoInst.verify crypto key b s =
          ok (sigOps.verify
            (registry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s))
    {n delta now : U64} (hn : 1 ≤ n.val) (hnMax : 2 * n.val + 2 ≤ U64.max)
    {mode : SelectMode} {rosterGen : Nat → Nat}
    (hEra : ∀ era, mode = .Sched era → 0 < era.val)
    {g : Block} {sG : Hash} :
    ∀ {wcs : List WireSignedChain} {scs : List SignedChain},
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc) wcs scs →
      (∀ sc ∈ scs,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B) →
      (∀ sc ∈ scs,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain sc))) →
      ∀ (cur : Chain), (toModelChain cur).length ≤ U64.max →
        ∃ res : Chain,
          select_wire_chain_list I n delta now mode g sG crypto cur (toWireChainList wcs) = ok res ∧
          toModelChain res =
            ((scs.filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))).map
              (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))).foldl
              (MoltPetit.Model.sel n.val delta.val now.val
                (toModelMode n.val rosterGen mode) (toModelBlock g) (DSigned I crypto n g))
              (toModelChain cur) ∧
          (toModelChain res).length ≤ U64.max
  | [], [], .nil, _, _, cur, hCurLen =>
    ⟨cur, by rw [toWireChainList, select_wire_chain_list], rfl, hCurLen⟩
  | wc :: wcs', sc :: scs', .cons hBuild hRest, hFilter, hOv, cur, hCurLen => by
    have hFilter' : ∀ s ∈ scs',
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain s) = true →
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain s),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B :=
      fun s hs => hFilter s (by simp [hs])
    have hOv' : ∀ s ∈ scs',
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain s) = true →
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain s)) :=
      fun s hs => hOv s (by simp [hs])
    cases hsig : MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) with
    | true =>
      have hscOv := hOv sc (by simp) hsig
      have hscFilt := hFilter sc (by simp) hsig
      obtain ⟨next, hNext, hNextM⟩ :=
        select_wire_chain_equiv I crypto sigOps registry hSig hn hnMax hEra
          hBuild hsig hscFilt hCurLen hscOv
      have hNextLen : (toModelChain next).length ≤ U64.max := by
        rw [hNextM]
        rw [MoltPetit.Model.sel]
        split_ifs
        · exact hscOv.1
        · exact hCurLen
      obtain ⟨res, hRes, hResM, hResLen⟩ :=
        select_wire_chain_equiv_step I crypto sigOps registry hSig hn hnMax hEra
          hRest hFilter' hOv' next hNextLen
      refine ⟨res, ?_, ?_, hResLen⟩
      · rw [toWireChainList, select_wire_chain_list, hNext, bind_tc_ok]
        exact hRes
      · simp only [List.filter_cons, hsig, ↓reduceIte, List.map_cons, List.foldl_cons]
        rw [← hNextM]
        exact hResM
    | false =>
      obtain ⟨stripped, hstrip, _⟩ := strip_sigs_eq sc
      have hSigs := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) sc
      rw [hsig] at hSigs
      have hNext : select_wire_chain I n delta now mode g sG crypto cur wc = ok cur := by
        rw [select_wire_chain_eq I n delta now mode g sG crypto cur wc hBuild]
        rw [select_signed_chain, hstrip, bind_tc_ok, hSigs, bind_tc_ok]
        rfl
      obtain ⟨res, hRes, hResM, hResLen⟩ :=
        select_wire_chain_equiv_step I crypto sigOps registry hSig hn hnMax hEra
          hRest hFilter' hOv' cur hCurLen
      refine ⟨res, ?_, ?_, hResLen⟩
      · rw [toWireChainList, select_wire_chain_list, hNext, bind_tc_ok]
        exact hRes
      · simp only [List.filter_cons, hsig, Bool.false_eq_true, ↓reduceIte]
        exact hResM

/-- Wire-input Rust execution matching a `TimedRunCore` over a finite `u64` slot
horizon `H` using `molt_petit.select_wire_chain_list`.

Received wire lists `recvPreWire`/`recvPostWire` contain `WireSignedChain`s
with no `id` or `prev` fields (nothing is assumed about received ids);
`hStepPre`/`hStepPost` reconstruct each chain via `build_full_signed_chain`
from `(g, sG)` and run `select_signed_chain`, rejecting adversarial signatures
at runtime. `DSigned I crypto n g` means a block both passes Rust signature
verification (`RustSigned`) and is validly formed in a hash-linked chain
rooted at genesis `g` (`RustFormed`). -/
structure RustWireSignedTimedExecution
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    {n delta : U64} {mode : SelectMode} {rosterGen : Nat → Nat}
    (r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val)
    (g : Block) (sG : Hash) (H : Nat) where
  /-- Model genesis block `r.G` equals `toModelBlock g`. -/
  hG : r.G = toModelBlock g
  /-- Equivalence on non-genesis `u64`-representable blocks between model admissibility `r.Adm` and `DSigned I crypto n g` (both signature-verifying under `RustSigned` and hash-chain-formed from `g` under `RustFormed`). -/
  hAdmEq : ∀ b : Block, toModelBlock b ≠ toModelBlock g →
    (r.Adm (toModelBlock b) ↔ DSigned I crypto n g (toModelBlock b))
  /-- Wire-format chains (without `id` or `prev`) delivered to owner `p` before slot `s` production. -/
  recvPreWire : r.Owner → Nat → List WireSignedChain
  /-- Wire-format chains (without `id` or `prev`) delivered to owner `p` after slot `s` production. -/
  recvPostWire : r.Owner → Nat → List WireSignedChain
  /-- Reconstructing `recvPreWire p s` for `1 ≤ s ≤ H` via `build_full_signed_chain` and filtering by `sigsOk` yields `r.recvPre p s`; every received wire chain is assumed to build, that is, the id computation (`I.block_id`) never fails. -/
  hRecvPre : ∀ p s, 1 ≤ s → s ≤ H →
    ∃ built,
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc)
        (recvPreWire p s) built ∧
      ((built.filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))).map
        (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) = r.recvPre p s
  /-- Reconstructing `recvPostWire p s` for `1 ≤ s ≤ H` via `build_full_signed_chain` and filtering by `sigsOk` yields `r.recvPost p s`; every received wire chain is assumed to build, that is, the id computation (`I.block_id`) never fails. -/
  hRecvPost : ∀ p s, 1 ≤ s → s ≤ H →
    ∃ built,
      List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g sG wc = ok sc)
        (recvPostWire p s) built ∧
      ((built.filter (fun sc => MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc))).map
        (fun sc => MoltPetit.Model.stripSigs (toModelSignedChain sc))) = r.recvPost p s
  /-- `u64` length, slot, and height bounds for `sigsOk`-passing chains built from `recvPreWire p s` (`1 ≤ s ≤ H`). -/
  hPreOv : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc,
    build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain sc))
  /-- `u64` length, slot, and height bounds for `sigsOk`-passing chains built from `recvPostWire p s` (`1 ≤ s ≤ H`). -/
  hPostOv : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc,
    build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain sc))
  /-- Mode-specific block filter (trivial outside `Lock` mode) for `sigsOk`-passing chains built from `recvPreWire p s` (`1 ≤ s ≤ H`). -/
  hPreFilter : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPreWire p s, ∀ sc,
    build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B
  /-- Mode-specific block filter (trivial outside `Lock` mode) for `sigsOk`-passing chains built from `recvPostWire p s` (`1 ≤ s ≤ H`). -/
  hPostFilter : ∀ p s, 1 ≤ s → s ≤ H → ∀ wc ∈ recvPostWire p s, ∀ sc,
    build_full_signed_chain I crypto g sG wc = ok sc →
    MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true →
    ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B
  /-- Rust node chain held by owner `p` before slot `s` block production. -/
  rustPre : r.Owner → Nat → Chain
  /-- Rust node chain held by owner `p` at the end of slot `s`. -/
  rustPost : r.Owner → Nat → Chain
  /-- Initial pre-slot chain at slot `0` is the singleton genesis chain `[g]`. -/
  hInitPre : ∀ p, rustPre p 0 = .Cons g .Nil
  /-- Initial post-slot chain at slot `0` is the singleton genesis chain `[g]`. -/
  hInitPost : ∀ p, rustPost p 0 = .Cons g .Nil
  /-- Pre-slot step at `s + 1 ≤ H`: `select_wire_chain_list` on `recvPreWire p (s + 1)` updates `rustPost p s` to `rustPre p (s + 1)`. -/
  hStepPre : ∀ p s (su64 : U64), s + 1 ≤ H → su64.val = s →
    select_wire_chain_list I n delta su64 mode g sG crypto (rustPost p s)
      (toWireChainList (recvPreWire p (s + 1))) = ok (rustPre p (s + 1))
  /-- Post-slot step at `s + 1 ≤ H`: `select_wire_chain_list` on `recvPostWire p (s + 1)` updates `rustPre p (s + 1)` to `rustPost p (s + 1)`. -/
  hStepPost : ∀ p s (sp1 : U64), s + 1 ≤ H → sp1.val = s + 1 →
    select_wire_chain_list I n delta sp1 mode g sG crypto (rustPre p (s + 1))
      (toWireChainList (recvPostWire p (s + 1))) = ok (rustPost p (s + 1))

/-- Every chain held by any node (`exec.rustPre p s` / `exec.rustPost p s`) in a
`RustWireSignedTimedExecution` matches `r.preChain p s` / `r.postChain p s` at
every slot `s ≤ H`, with length bounded by `U64.max`. -/
theorem rust_wire_signed_timed_chains_eq
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : Block) (s : Hash),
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
    {r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val}
    {g : Block} {sG : Hash} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustWireSignedTimedExecution I crypto sigOps registry r g sG H) :
    ∀ (s : Nat) (hs : s ≤ H) (p : r.Owner),
      toModelChain (exec.rustPre p s) = r.preChain p s ∧
      toModelChain (exec.rustPost p s) = r.postChain p s ∧
      (toModelChain (exec.rustPost p s)).length ≤ U64.max := by
  intro s
  induction s with
  | zero =>
    intro _ p
    have h1 : 1 ≤ U64.max := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · rw [exec.hInitPre p, MoltPetit.Model.TimedRunCore.preChain, exec.hG]; rfl
    · rw [exec.hInitPost p, MoltPetit.Model.TimedRunCore.postChain, exec.hG]; rfl
    · rw [exec.hInitPost p]; simp [toModelChain]; exact h1
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPostEq, hPostLen⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
    obtain ⟨preBuilt, hPreForall, hPreRecv⟩ := exec.hRecvPre p (s + 1) hs1 hs
    have hPreFiltOv : ∀ cand ∈ preBuilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true →
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand hsig
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left hPreForall cand hcand
      exact exec.hPreOv p (s + 1) hs1 hs wc hwc cand hBuild hsig
    have hPreFiltBlock : ∀ cand ∈ preBuilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true →
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand hsig
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left hPreForall cand hcand
      exact exec.hPreFilter p (s + 1) hs1 hs wc hwc cand hBuild hsig
    obtain ⟨resPre, hresPre, hresPreM, hPreLen⟩ :=
      select_wire_chain_equiv_step I crypto sigOps registry hSig (by omega) hnMax hEra
        hPreForall hPreFiltBlock hPreFiltOv (exec.rustPost p s) hPostLen
    have hPreEq1 : resPre = exec.rustPre p (s + 1) := by
      have hstep := exec.hStepPre p s su64 hs rfl
      rw [hresPre] at hstep
      exact ok.inj hstep
    subst hPreEq1
    have hPreEq : toModelChain (exec.rustPre p (s + 1)) = r.preChain p (s + 1) := by
      rw [hresPreM, hPostEq, MoltPetit.Model.TimedRunCore.preChain, exec.hG]
      rw [← hPreRecv]
      apply foldl_sel_adm_congr_ne
      intro c hc B hB hBG
      simp only [List.mem_map] at hc
      obtain ⟨sc, _, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := mem_stripSigs_toModelSignedChain sc hB
      exact (exec.hAdmEq b hBG).symm
    obtain ⟨postBuilt, hPostForall, hPostRecv⟩ := exec.hRecvPost p (s + 1) hs1 hs
    have hPostFiltOv : ∀ cand ∈ postBuilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true →
        ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain cand)) := by
      intro cand hcand hsig
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left hPostForall cand hcand
      exact exec.hPostOv p (s + 1) hs1 hs wc hwc cand hBuild hsig
    have hPostFiltBlock : ∀ cand ∈ postBuilt,
        MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain cand) = true →
        ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain cand),
          B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B := by
      intro cand hcand hsig
      obtain ⟨wc, hwc, hBuild⟩ := forall₂_mem_left hPostForall cand hcand
      exact exec.hPostFilter p (s + 1) hs1 hs wc hwc cand hBuild hsig
    obtain ⟨resPost, hresPost, hresPostM, hPostLen'⟩ :=
      select_wire_chain_equiv_step I crypto sigOps registry hSig (by omega) hnMax hEra
        hPostForall hPostFiltBlock hPostFiltOv (exec.rustPre p (s + 1)) hPreLen
    have hPostEq1 : resPost = exec.rustPost p (s + 1) := by
      have hstep := exec.hStepPost p s sp1 hs rfl
      rw [hresPost] at hstep
      exact ok.inj hstep
    subst hPostEq1
    have hPostEq' : toModelChain (exec.rustPost p (s + 1)) = r.postChain p (s + 1) := by
      have hsp1Val : sp1.val = s + 1 := rfl
      rw [hresPostM, hsp1Val, hPreEq, MoltPetit.Model.TimedRunCore.postChain,
        MoltPetit.Model.TimedRunCore.preChain, exec.hG]
      rw [← hPostRecv]
      apply foldl_sel_adm_congr_ne
      intro c hc B hB hBG
      simp only [List.mem_map] at hc
      obtain ⟨sc, _, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := mem_stripSigs_toModelSignedChain sc hB
      exact (exec.hAdmEq b hBG).symm
    exact ⟨hPreEq, hPostEq', hPostLen'⟩

/-- **Non-symbolic `TimedSyncRun` liveness corollary for Rust `select_wire_chain_list`**:
Over any bounded `u64` horizon `H` (`H + 1 + n.val ≤ U64.max`), when `r.Adm`
agrees on non-genesis `u64`-representable blocks with `DSigned I crypto n g`
(meaning the block both passes Rust signature verification `RustSigned` and is
validly formed in a hash-linked chain from genesis `g` under `RustFormed`),
`MoltPetit.Model.liveness_global_timed` transfers via `select_wire_chain_equiv`
to nodes executing `molt_petit.select_wire_chain_list` on wire-format inputs at
every slot `t ≤ H` — with nothing assumed about received block ids.
- `hSig`: Rust key/signature check matches model `sigOps.verify`.
- `hn`, `hnMax`: committee size bounds (`4 ≤ n` and `2n + 2 ≤ U64.max`).
- `hEra`: nonzero era for `Sched` mode.
- `r`: synchronous timed model run.
- `hH`: horizon `H` fits in `u64` (`H + 1 + n ≤ U64.max`).
- `exec`: wire-format Rust execution schedule matching `r`.
- `hΔ`, `hBudget`: synchrony bound `Δ + 1 ≤ c_max n` and Byzantine slot budget. -/
theorem rust_select_wire_chain_timed_liveness
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    (hSig : ∀ (n : U64) (b : Block) (s : Hash),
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
    (r : MoltPetit.Model.TimedSyncRun n.val (toModelMode n.val rosterGen mode) delta.val)
    {g : Block} {sG : Hash} {H : Nat} (hH : H + 1 + n.val ≤ U64.max)
    (exec : RustWireSignedTimedExecution I crypto sigOps registry r.toTimedRunCore g sG H)
    (hΔ : delta.val + 1 ≤ MoltPetit.Model.c_max n.val)
    (hBudget : MoltPetit.Model.ByzantineBoundedG (MoltPetit.Model.livenessBudget n.val) n.val r.bad) :
    ∀ t : Nat, t ≤ H →
      (1 ≤ t → ¬ r.bad t →
        ∃ (p : r.Owner) (b : MoltPetit.Model.Block),
          r.ownerOf (MoltPetit.Model.producerForSlot n.val t) = some p ∧ r.inNet p t ∧
          r.produced p t = some b ∧
          MoltPetit.Model.validChain n.val (toModelChain (exec.rustPre p t) ++ [b]) = true ∧
          (toModelMode n.val rosterGen mode).chainCheck
            (toModelChain (exec.rustPre p t) ++ [b]) = true) ∧
      ∀ v : r.Owner,
        MoltPetit.Model.validChain n.val (toModelChain (exec.rustPost v t)) = true ∧
        (toModelMode n.val rosterGen mode).chainCheck (toModelChain (exec.rustPost v t)) = true ∧
        ((1 ≤ MoltPetit.Model.lastHonest r.bad t →
            r.inNet v (MoltPetit.Model.lastHonest r.bad t)) →
          (toModelChain (exec.rustPost v t)).length ≥
            1 + MoltPetit.Model.honestSlotsIn r.bad 1 t) := by
  intro t ht
  have hLive := MoltPetit.Model.liveness_global_timed r hn hΔ hBudget t
  refine ⟨?_, ?_⟩
  · intro ht1 hgood
    obtain ⟨_, p, b, hown, hin, hprod, hval, hchk⟩ := hLive.1 ht1 hgood
    obtain ⟨hPreEq, _, _⟩ := rust_wire_signed_timed_chains_eq I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht p
    refine ⟨p, b, hown, hin, hprod, ?_, ?_⟩ <;> rw [hPreEq] <;> assumption
  · intro v
    obtain ⟨hval, hchk, hlen⟩ := hLive.2 v
    obtain ⟨_, hPostEq, _⟩ := rust_wire_signed_timed_chains_eq I crypto sigOps registry hSig
      (by omega) hnMax hEra hH exec t ht v
    rw [hPostEq]
    exact ⟨hval, hchk, hlen⟩

/-- Every chain held by any node (`rustPre` or `rustPost`) in a
`RustWireSignedTimedExecution` at any slot `t ≤ H` consists solely of
`RustFormed I crypto n g` blocks — with no premise about received ids. -/
theorem rust_wire_timed_chains_formed
    {C : Type} (I : CryptoD C) (crypto : C)
    {pk sk : Type}
    (sigOps : MoltPetit.Model.SigOps Hash sk pk)
    (registry : MoltPetit.Model.KeyRegistry pk)
    {n delta : U64} {mode : SelectMode} {rosterGen : Nat → Nat}
    {r : MoltPetit.Model.TimedRunCore n.val (toModelMode n.val rosterGen mode) delta.val}
    {g : Block} {sG : Hash} {H : Nat} (hH : H ≤ U64.max)
    (exec : RustWireSignedTimedExecution I crypto sigOps registry r g sG H) :
    ∀ t : Nat, t ≤ H → ∀ p : r.Owner,
      (∀ B ∈ toModelChain (exec.rustPre p t), RustFormed I crypto n g B) ∧
      (∀ B ∈ toModelChain (exec.rustPost p t), RustFormed I crypto n g B) := by
  intro t
  induction t with
  | zero =>
    intro _ p
    have hg : ∀ B ∈ toModelChain (.Cons g .Nil), RustFormed I crypto n g B := by
      intro B hB
      rw [toModelChain_cons, toModelChain_nil, List.mem_singleton] at hB
      subst hB
      exact ⟨g, rfl, FormedFrom.genesis⟩
    refine ⟨?_, ?_⟩
    · rw [exec.hInitPre p]; exact hg
    · rw [exec.hInitPost p]; exact hg
  | succ s ih =>
    intro hs p
    obtain ⟨_, hPost⟩ := ih (by omega) p
    let su64 : U64 := ⟨s, by scalar_tac⟩
    let sp1 : U64 := ⟨s + 1, by scalar_tac⟩
    have hPre : ∀ B ∈ toModelChain (exec.rustPre p (s + 1)), RustFormed I crypto n g B := by
      rcases select_wire_chain_list_sound _ _ _ (exec.hStepPre p s su64 hs rfl) with
        hKeep | ⟨_, _, built, tail, tl_tail, hBuild, rfl, hEqR, hst_tail, _, _, hSigs⟩
      · rw [hKeep]; exact hPost
      · have hstrip : strip_sigs (.SCons g sG tail) = ok (exec.rustPre p (s + 1)) := by
          rw [hEqR, strip_sigs]; simp only [bind_tc_ok, hst_tail]
        exact build_full_signed_chain_formed I crypto hBuild hSigs hstrip
    refine ⟨hPre, ?_⟩
    rcases select_wire_chain_list_sound _ _ _ (exec.hStepPost p s sp1 hs rfl) with
      hKeep | ⟨_, _, built, tail, tl_tail, hBuild, rfl, hEqR, hst_tail, _, _, hSigs⟩
    · rw [hKeep]; exact hPre
    · have hstrip : strip_sigs (.SCons g sG tail) = ok (exec.rustPost p (s + 1)) := by
        rw [hEqR, strip_sigs]; simp only [bind_tc_ok, hst_tail]
      exact build_full_signed_chain_formed I crypto hBuild hSigs hstrip

end Rust
