import Spec.Statements
import Rust.SelectTimed
import Rust.SymbolicCrypto256

/-!
# 256-bit Symbolic `TimedSafetyRun` Corollary for Rust `select_chain_list`

Bridges `MoltPetit.Model.SymbolicSafetyRun256` into `MoltPetit.Model.TimedSafetyRun`
and lifts `Rust.rust_select_chain_timed_safety_finality`:
- `(C1)` (`hIdInj`) rests on `r.h256Inj : Hash256InjOn r.h256 (OccPreimages256 ...)` (`ass:hash`),
- `(C2)` (`hChainOrder`) and `(C3)` (`hRecvPreAvail`/`hRecvPostAvail`) are derived,
- `hUnforge` is projected from `hCustody` + `hHonestProd`.
-/

namespace MoltPetit.Model

private theorem mkGenesisBlock_formed256 (h256 : SymTerm → molt_petit.Hash) (gidSeed : Nat) :
    (genesisBlock (mkGenesisId256 h256 gidSeed)).prev = Option.none ∧
    (genesisBlock (mkGenesisId256 h256 gidSeed)).id =
      Rust.hashToNat (h256 (genesisPreimage gidSeed (genesisBlock (mkGenesisId256 h256 gidSeed)))) := by
  refine ⟨rfl, ?_⟩
  simp only [genesisPreimage, genesisBlock, mkGenesisId256]

/-- Proposition that `B` was produced honestly at some tick `τ ∈ [pre p s, pre p s + d_net]`
in real slot `r_sig = τ / K`. -/
def SymbolicSafetyRun256.HonestPart {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) (r_sig : Nat) (B : Block) : Prop :=
  ∃ (p : r.Owner) (s τ : Nat),
    r.produced p s = some B ∧ r.pre p s ≤ τ ∧ τ ≤ r.pre p s + r.d_net ∧ τ / r.K = r_sig

/-- `hUnforge` for `SymbolicSafetyRun256`, projected from `hCustody` and `hHonestProd`. -/
theorem SymbolicSafetyRun256.unforge {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) :
    ∀ (r_sig : Nat) (B : Block),
      B ∈ r.log r_sig → r.Adm B → spec.blockFilter B → B ≠ r.G →
      ¬ r.exposed B.slot r_sig → r.HonestPart r_sig B := by
  intro r_sig B hLog hAdm hFilt hNeG hUnexp
  have hMem : B ∈ (r.events r_sig).map SymEvent.block := by
    simpa [SymbolicSafetyRun256.log, traceLog] using hLog
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨k, hk, hEvEq⟩ := List.mem_iff_getElem.mp hev
  have hCust := r.hCustody r_sig ⟨k, hk⟩
  simp only [Fin.getElem_fin, hEvEq] at hCust
  rcases hCust hAdm hFilt hNeG with ⟨hHon, _⟩ | ⟨_, hExp⟩
  · have hProd := r.hHonestProd r_sig ⟨k, hk⟩
    simp only [Fin.getElem_fin, hEvEq] at hProd
    exact hProd hAdm hFilt hNeG hHon
  · exact False.elim (hUnexp hExp)

/-- Bridge a `SymbolicSafetyRun256` into `TimedSafetyRun` (`postChain` matches definitionally). -/
noncomputable def SymbolicSafetyRun256.toTimedSafetyRun {n Δ : Nat} {spec : ModeSpec n}
    (r : SymbolicSafetyRun256 n spec Δ) : TimedSafetyRun n spec Δ where
  Owner := r.Owner
  ownerOf := r.ownerOf
  gid := mkGenesisId256 r.h256 r.gidSeed
  Adm := r.Adm
  exposed := r.exposed
  offline := r.offline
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
  postChain := r.postChain
  hPostZero := r.hPostZero
  hPostSucc := r.hPostSucc
  hIdInj := sym256_id_inj r.h256Inj (Or.inl rfl)
    (mkGenesisBlock_formed256 r.h256 r.gidSeed) r.hAdmFormed r.log
  hChainOrder := sym256_chainOrderOn r.h256Inj (Or.inl rfl)
    (mkGenesisBlock_formed256 r.h256 r.gidSeed) r.hAdmFormed r.hValidEv
  hT := r.hT
  hPreLo := r.hPreLo
  hPreHi := r.hPreHi
  hPostHi := r.hPostHi
  hRecvPreAvail := fun p s c hs hc B hB =>
    sym256_availableAt_of_signedAt (mkGenesisBlock_formed256 r.h256 r.gidSeed).2 r.hValidEv
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPreSigned p s c hs hc B hB hBG))
  hRecvPostAvail := fun p s c hs hc B hB =>
    sym256_availableAt_of_signedAt (mkGenesisBlock_formed256 r.h256 r.gidSeed).2 r.hValidEv
      (if hBG : B = r.G then Or.inl hBG else Or.inr (r.hRecvPostSigned p s c hs hc B hB hBG))
  hUnforge := r.unforge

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

/-- Project a `SymbolicRustSafetyTimedExecution` into `RustSafetyTimedExecution`
over `r.toTimedSafetyRun`. -/
def SymbolicRustSafetyTimedExecution.toRustSafetyTimedExecution
    {n delta : U64} {mode : molt_petit.SelectMode} {rosterGen : Nat → Nat}
    {r : SymbolicSafetyRun256 n.val (toModelMode256 n.val rosterGen mode) delta.val}
    {g : molt_petit.Block} {H : Nat}
    (exec : SymbolicRustSafetyTimedExecution r g H) :
    RustSafetyTimedExecution r.toTimedSafetyRun g H where
  hG := exec.hG
  recvPreRust := exec.recvPreRust
  recvPostRust := exec.recvPostRust
  hRecvPre := fun p s hs => by rw [← toChainList256_eq]; exact exec.hRecvPre p s hs
  hRecvPost := fun p s hs => by rw [← toChainList256_eq]; exact exec.hRecvPost p s hs
  hPreOv := fun p s hs c hc => by
    rw [← toChainList256_eq] at hc; exact exec.hPreOv p s hs c hc
  hPostOv := fun p s hs c hc => by
    rw [← toChainList256_eq] at hc; exact exec.hPostOv p s hs c hc
  hPreAdm := fun p s hs c hc B hB => by
    rw [← toChainList256_eq] at hc
    rcases exec.hPreAdm p s hs c hc B hB with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [← toModelMode256_eq n.val rosterGen mode]
      exact h2
  hPostAdm := fun p s hs c hc B hB => by
    rw [← toChainList256_eq] at hc
    rcases exec.hPostAdm p s hs c hc B hB with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rw [← toModelMode256_eq n.val rosterGen mode]
      exact h2
  rustPre := exec.rustPre
  rustPost := exec.rustPost
  hInitPre := exec.hInitPre
  hInitPost := exec.hInitPost
  hStepPre := exec.hStepPre
  hStepPost := exec.hStepPost

/-- 256-bit symbolic corollary of `rust_select_chain_timed_safety_finality`:
`(C1)` assumed via `ass:hash` (`Hash256InjOn`), `(C2)`/`(C3)` derived from `SymbolicSafetyRun256`. -/
theorem symbolic_rust_select_chain_timed_safety_finality :
    MoltPaper.thm_symbolic_rust_select_chain_timed_safety_finality := by
  intro n delta hn hnMax mode rosterGen hEra ℓ φ r g H hH exec hφ hBudget hL' v t t' ht ht' k hDeep
  exact rust_select_chain_timed_safety_finality hn hnMax hEra r.toTimedSafetyRun hH
    exec.toRustSafetyTimedExecution hφ hBudget hL' v ht ht' hDeep

end Rust
