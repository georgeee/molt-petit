import Rust.Select

/-!
# Wire-Format Reconstruction and Reduction Lemmas for Rust

Proves Lemma 1 (reconstructed wire chains always satisfy `ids_ok`, `ChainLinks`,
and `RustFormed`), totality of `build_signed_chain_from` / `build_full_signed_chain`
when `block_id` never fails, and reductions from the wire validators and selectors
(`validate_deployed*_wire`, `select_deployed_wire`, `select_wire_chain`,
`select_wire_chain_list`) to the internal chain validators and selectors.

Every accepted wire chain is guaranteed to carry correctly recomputed block ids
and backward parent links without any premise on received ids.
-/

open Aeneas Std Result

namespace Rust

open molt_petit

/-- Convert an extracted `WireChainList` to a Lean `List WireSignedChain`. -/
def wireChainListToList : WireChainList → List WireSignedChain
  | .WCNil => []
  | .WCCons wc rest => wc :: wireChainListToList rest

/-- Convert a Lean `List WireSignedChain` to an extracted `WireChainList`. -/
def toWireChainList : List WireSignedChain → WireChainList
  | [] => .WCNil
  | wc :: rest => .WCCons wc (toWireChainList rest)

@[simp]
theorem wireChainListToList_toWireChainList (l : List WireSignedChain) :
    wireChainListToList (toWireChainList l) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [toWireChainList, wireChainListToList, ih]

/-! ## Lemma 1: Reconstructed Wire Chains Satisfy `ids_ok`, `ChainLinks`, and `RustFormed` -/

/-- **Lemma 1a (`build_signed_chain_from_ids_ok`)**:
Every chain `sc` built by `build_signed_chain_from I crypto pid psig wc` automatically
passes `ids_ok I crypto (some psig) sc = ok true` and strips to a chain `tl`
satisfying `ChainLinks pid tl`, with no premise on received ids. -/
theorem build_signed_chain_from_ids_ok {C : Type} (I : CryptoD C) (crypto : C)
    (pid psig : Hash) (wc : WireSignedChain) (sc : SignedChain)
    (hBuild : build_signed_chain_from I crypto pid psig wc = ok sc) :
    ids_ok I crypto (some psig) sc = ok true ∧
    ∃ tl, strip_sigs sc = ok tl ∧ ChainLinks pid tl := by
  induction wc generalizing pid psig sc with
  | WNil =>
    rw [build_signed_chain_from] at hBuild
    injection hBuild with hBuild
    subst hBuild
    refine ⟨?_, .Nil, ?_, trivial⟩
    · rw [ids_ok.eq_def]
    · rw [strip_sigs]
  | WCons wb sig tl_w ih =>
    rw [build_signed_chain_from] at hBuild
    obtain ⟨bid, hbid, hBuild⟩ := molt_petit.bind_inv hBuild
    obtain ⟨sc_rest, hsc_rest, hBuild⟩ := molt_petit.bind_inv hBuild
    injection hBuild with hBuild
    subst hBuild
    obtain ⟨hids_rest, tl_rest, hstrip_rest, hlinks_rest⟩ := ih bid sig sc_rest hsc_rest
    refine ⟨?_, .Cons
      { slot := wb.slot, height := wb.height, prev := some pid, id := bid,
        contents_hash := wb.contents_hash, key_index := wb.key_index }
      tl_rest, ?_, ?_⟩
    · rw [ids_ok.eq_def]
      simp only [bind_tc_ok, hbid, hash_eq_self, ite_true]
      exact hids_rest
    · rw [strip_sigs]
      simp only [bind_tc_ok, hstrip_rest]
    · exact ⟨rfl, hlinks_rest⟩

/-- Inversion of `build_full_signed_chain` into `build_signed_chain_from` and the
prepended genesis block `g`. -/
theorem build_full_signed_chain_inv {C : Type} (I : CryptoD C) (crypto : C)
    (g : Block) (sG : Hash) (wc : WireSignedChain) (sc : SignedChain)
    (hBuild : build_full_signed_chain I crypto g sG wc = ok sc) :
    ∃ tail, build_signed_chain_from I crypto g.id sG wc = ok tail ∧
      sc = .SCons g sG tail := by
  rw [build_full_signed_chain] at hBuild
  obtain ⟨tail, htail, hBuild⟩ := molt_petit.bind_inv hBuild
  obtain ⟨b, hb, hBuild⟩ := molt_petit.bind_inv hBuild
  rw [clone_block] at hb
  injection hb with hb
  subst hb
  injection hBuild with hBuild
  exact ⟨tail, htail, hBuild.symm⟩

/-- Every full chain built by `build_full_signed_chain` decomposes into `g` followed
by a tail passing `ids_ok` and `ChainLinks g.id`. -/
theorem build_full_signed_chain_ids_links {C : Type} (I : CryptoD C) (crypto : C)
    (g : Block) (sG : Hash) (wc : WireSignedChain)
    (sc : SignedChain) (tl : Chain)
    (hBuild : build_full_signed_chain I crypto g sG wc = ok sc)
    (hStrip : strip_sigs sc = ok tl) :
    ∃ tail tl_tail,
      sc = .SCons g sG tail ∧
      tl = .Cons g tl_tail ∧
      build_signed_chain_from I crypto g.id sG wc = ok tail ∧
      ids_ok I crypto (some sG) tail = ok true ∧
      strip_sigs tail = ok tl_tail ∧
      ChainLinks g.id tl_tail := by
  obtain ⟨tail, htail, rfl⟩ := build_full_signed_chain_inv I crypto g sG wc sc hBuild
  obtain ⟨hids, tl_tail, hstrip_tail, hlinks_tail⟩ :=
    build_signed_chain_from_ids_ok I crypto g.id sG wc tail htail
  rw [strip_sigs] at hStrip
  simp only [bind_tc_ok, hstrip_tail] at hStrip
  injection hStrip with htl
  exact ⟨tail, tl_tail, rfl, htl.symm, htail, hids, hstrip_tail, hlinks_tail⟩

/-- **Lemma 1b (`build_full_signed_chain_formed`)**:
If a wire chain `wc` builds from `(g, sG)` to `sc` passing `sigs_ok` and stripping
to `tl`, then every block in `toModelChain tl` is `RustFormed I crypto n g` (formed
from `g`), with no premise about received ids (genesis signature verification is
implied by `sigs_ok` on `sc`).
- `hBuild`: `build_full_signed_chain I crypto g sG wc` succeeds with `sc`.
- `hSigs`: `sigs_ok` passes on `sc`.
- `hStrip`: `strip_sigs sc` yields `tl`. -/
theorem build_full_signed_chain_formed {C : Type} (I : CryptoD C) (crypto : C)
    {n : U64} {g : Block} {sG : Hash}
    {wc : WireSignedChain} {sc : SignedChain} {tl : Chain}
    (hBuild : build_full_signed_chain I crypto g sG wc = ok sc)
    (hSigs : sigs_ok I.CryptoInst n crypto sc = ok true)
    (hStrip : strip_sigs sc = ok tl) :
    ∀ B ∈ toModelChain tl, RustFormed I crypto n g B := by
  obtain ⟨tail, tl_tail, rfl, rfl, _, hids, hstrip_tail, hlinks_tail⟩ :=
    build_full_signed_chain_ids_links I crypto g sG wc sc tl hBuild hStrip
  obtain ⟨hSigG, hsig_tail⟩ := sigs_ok_cons hSigs
  intro B hB
  rw [toModelChain_cons] at hB
  rcases List.mem_cons.mp hB with rfl | hB_tail
  · exact ⟨g, rfl, FormedFrom.genesis⟩
  · exact ids_ok_formed g sG tail tl_tail FormedFrom.genesis hSigG
      hstrip_tail hsig_tail hids hlinks_tail B hB_tail

/-! ## Totality of Wire Reconstruction -/

/-- If `I.block_id` never fails on reconstructed block arguments, then
`build_signed_chain_from` succeeds on every `WireSignedChain`. -/
theorem build_signed_chain_from_exists {C : Type} (I : CryptoD C) (crypto : C)
    (hTotal : ∀ (wb : WireBlock) (pid psig : Hash),
      ∃ id, I.block_id crypto wb.slot wb.height (some pid) (some psig)
        wb.contents_hash wb.key_index = ok id)
    (pid psig : Hash) (wc : WireSignedChain) :
    ∃ sc, build_signed_chain_from I crypto pid psig wc = ok sc := by
  induction wc generalizing pid psig with
  | WNil =>
    exact ⟨.SNil, by rw [build_signed_chain_from]⟩
  | WCons wb sig tl_w ih =>
    obtain ⟨bid, hbid⟩ := hTotal wb pid psig
    obtain ⟨sc_rest, hsc_rest⟩ := ih bid sig
    refine ⟨.SCons
      { slot := wb.slot, height := wb.height, prev := some pid, id := bid,
        contents_hash := wb.contents_hash, key_index := wb.key_index }
      sig sc_rest, ?_⟩
    rw [build_signed_chain_from]
    simp only [bind_tc_ok, hbid, hsc_rest]

/-- If `I.block_id` never fails on reconstructed block arguments, then
`build_full_signed_chain` succeeds on every `WireSignedChain`. -/
theorem build_full_signed_chain_exists {C : Type} (I : CryptoD C) (crypto : C)
    (hTotal : ∀ (wb : WireBlock) (pid psig : Hash),
      ∃ id, I.block_id crypto wb.slot wb.height (some pid) (some psig)
        wb.contents_hash wb.key_index = ok id)
    (g : Block) (sG : Hash) (wc : WireSignedChain) :
    ∃ sc, build_full_signed_chain I crypto g sG wc = ok sc := by
  obtain ⟨tail, htail⟩ := build_signed_chain_from_exists I crypto hTotal g.id sG wc
  refine ⟨.SCons g sG tail, ?_⟩
  rw [build_full_signed_chain]
  simp only [bind_tc_ok, htail, clone_block]

/-- If `I.cert_state`, `I.cert_tip_sig`, and `I.block_id` succeed, then
`build_deployed_suffix` succeeds on every `WireSignedChain`. -/
theorem build_deployed_suffix_exists {C : Type} (I : CryptoD C) (crypto : C)
    (hTotal : ∀ (wb : WireBlock) (pid psig : Hash),
      ∃ id, I.block_id crypto wb.slot wb.height (some pid) (some psig)
        wb.contents_hash wb.key_index = ok id)
    {cert : Hash} {st : CertStateG U64} {ts : Hash}
    (hst : I.cert_state crypto cert = ok st)
    (hts : I.cert_tip_sig crypto cert = ok ts)
    (wc : WireSignedChain) :
    ∃ sc, build_deployed_suffix I crypto cert wc = ok sc := by
  obtain ⟨sc, hsc⟩ := build_signed_chain_from_exists I crypto hTotal
    { a := st.tip_id.a, b := st.tip_id.b, c := st.tip_id.c, d := st.tip_id.d } ts wc
  refine ⟨sc, ?_⟩
  rw [build_deployed_suffix]
  simp only [bind_tc_ok, hst, hts]
  exact hsc

/-! ## Part 2: Reductions for `validate_deployed*_wire`, `select_deployed_wire`,
    `select_wire_chain`, and `select_wire_chain_list` -/

/-- Project the `tip_id` field of a `CertStateG U64` to `molt_petit.Hash`. -/
def tipHashOfState (st : CertStateG U64) : Hash :=
  { a := st.tip_id.a, b := st.tip_id.b, c := st.tip_id.c, d := st.tip_id.d }

/-- Every deployed suffix built by `build_deployed_suffix` automatically passes `ids_ok`
against the certificate's tip signature and satisfies `ChainLinks (tipHashOfState st)`. -/
theorem build_deployed_suffix_ids_links {C : Type} (I : CryptoD C) (crypto : C)
    {cert : Hash} {wc : WireSignedChain} {sc : SignedChain} {tl : Chain}
    (hBuild : build_deployed_suffix I crypto cert wc = ok sc)
    (hStrip : strip_sigs sc = ok tl) :
    ∃ st ts,
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      ids_ok I crypto (some ts) sc = ok true ∧
      ChainLinks (tipHashOfState st) tl := by
  rw [build_deployed_suffix] at hBuild
  obtain ⟨st, hst, hBuild⟩ := molt_petit.bind_inv hBuild
  obtain ⟨ts, hts, hBuild⟩ := molt_petit.bind_inv hBuild
  obtain ⟨hids, tl', hstrip', hlinks⟩ :=
    build_signed_chain_from_ids_ok I crypto (tipHashOfState st) ts wc sc hBuild
  rw [hStrip] at hstrip'
  injection hstrip' with htl
  subst htl
  exact ⟨st, ts, hst, hts, hids, hlinks⟩

theorem validate_deployed_wire_eq {C : Type} (I : CryptoD C) (n now delta lead : U64)
    (crypto : C) (cert : Hash) (suffix : WireSignedChain) {built : SignedChain}
    (hBuild : build_deployed_suffix I crypto cert suffix = ok built) :
    validate_deployed_wire I n now delta lead crypto cert suffix =
      validate_deployed I n now delta lead crypto cert built := by
  rw [validate_deployed_wire, hBuild, bind_tc_ok]

theorem validate_deployed_k_wire_eq {C : Type} (I : CryptoD C) (n now delta lead : U64)
    (crypto : C) (cert : Hash) (suffix : WireSignedChain) {built : SignedChain}
    (hBuild : build_deployed_suffix I crypto cert suffix = ok built) :
    validate_deployed_k_wire I n now delta lead crypto cert suffix =
      validate_deployed_k I n now delta lead crypto cert built := by
  rw [validate_deployed_k_wire, hBuild, bind_tc_ok]

theorem validate_deployed_sched_wire_eq {C : Type} (I : CryptoD C) (n era now delta lead : U64)
    (crypto : C) (cert : Hash) (suffix : WireSignedChain) {built : SignedChain}
    (hBuild : build_deployed_suffix I crypto cert suffix = ok built) :
    validate_deployed_sched_wire I n era now delta lead crypto cert suffix =
      validate_deployed_sched I n era now delta lead crypto cert built := by
  rw [validate_deployed_sched_wire, hBuild, bind_tc_ok]

theorem validate_deployed_lock_wire_eq {C : Type} (I : CryptoD C) (n now delta lead : U64)
    (crypto : C) (cert : Hash) (suffix : WireSignedChain) {built : SignedChain}
    (hBuild : build_deployed_suffix I crypto cert suffix = ok built) :
    validate_deployed_lock_wire I n now delta lead crypto cert suffix =
      validate_deployed_lock I n now delta lead crypto cert built := by
  rw [validate_deployed_lock_wire, hBuild, bind_tc_ok]

/-- Soundness of `validate_deployed_wire` without any premise on received ids:
accepting `suffix` produces a built `SignedChain` passing `validate_deployed`,
`ids_ok`, and `ChainLinks`. -/
theorem validate_deployed_wire_sound {C : Type} {I : CryptoD C} {n now delta lead : U64}
    {crypto : C} {cert : Hash} {suffix : WireSignedChain}
    (h : validate_deployed_wire I n now delta lead crypto cert suffix = ok true) :
    ∃ (built : SignedChain) (st : CertStateG U64) (ts : Hash) (tl : Chain),
      build_deployed_suffix I crypto cert suffix = ok built ∧
      validate_deployed I n now delta lead crypto cert built = ok true ∧
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      strip_sigs built = ok tl ∧
      ids_ok I crypto (some ts) built = ok true ∧
      ChainLinks (tipHashOfState st) tl := by
  rw [validate_deployed_wire] at h
  obtain ⟨built, hBuild, hVal⟩ := molt_petit.bind_inv h
  obtain ⟨st, _, tl, _, _, _, ts, _, _, hstrip, _, _, _, _, _, _, _, _, _⟩ :=
    validate_deployed_sound hVal
  obtain ⟨st', ts', hst', hts', hids, hlinks⟩ :=
    build_deployed_suffix_ids_links I crypto hBuild hstrip
  exact ⟨built, st', ts', tl, hBuild, hVal, hst', hts', hstrip, hids, hlinks⟩

theorem validate_deployed_k_wire_sound {C : Type} {I : CryptoD C} {n now delta lead : U64}
    {crypto : C} {cert : Hash} {suffix : WireSignedChain}
    (h : validate_deployed_k_wire I n now delta lead crypto cert suffix = ok true) :
    ∃ (built : SignedChain) (st : CertStateG U64) (ts : Hash) (tl : Chain),
      build_deployed_suffix I crypto cert suffix = ok built ∧
      validate_deployed_k I n now delta lead crypto cert built = ok true ∧
      validate_deployed I n now delta lead crypto cert built = ok true ∧
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      strip_sigs built = ok tl ∧
      ids_ok I crypto (some ts) built = ok true ∧
      ChainLinks (tipHashOfState st) tl := by
  rw [validate_deployed_k_wire] at h
  obtain ⟨built, hBuild, hValK⟩ := molt_petit.bind_inv h
  obtain ⟨hVal, _, _, tl, _, _, hstrip, _, _⟩ := validate_deployed_k_sound hValK
  obtain ⟨st, ts, hst, hts, hids, hlinks⟩ :=
    build_deployed_suffix_ids_links I crypto hBuild hstrip
  exact ⟨built, st, ts, tl, hBuild, hValK, hVal, hst, hts, hstrip, hids, hlinks⟩

theorem validate_deployed_sched_wire_sound {C : Type} {I : CryptoD C} {n era now delta lead : U64}
    {crypto : C} {cert : Hash} {suffix : WireSignedChain}
    (h : validate_deployed_sched_wire I n era now delta lead crypto cert suffix = ok true) :
    ∃ (built : SignedChain) (st : CertStateG U64) (ts : Hash) (tl : Chain),
      build_deployed_suffix I crypto cert suffix = ok built ∧
      validate_deployed_sched I n era now delta lead crypto cert built = ok true ∧
      validate_deployed I n now delta lead crypto cert built = ok true ∧
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      strip_sigs built = ok tl ∧
      ids_ok I crypto (some ts) built = ok true ∧
      ChainLinks (tipHashOfState st) tl := by
  rw [validate_deployed_sched_wire] at h
  obtain ⟨built, hBuild, hValS⟩ := molt_petit.bind_inv h
  obtain ⟨hVal, tl, hstrip, _⟩ := validate_deployed_sched_sound hValS
  obtain ⟨st, ts, hst, hts, hids, hlinks⟩ :=
    build_deployed_suffix_ids_links I crypto hBuild hstrip
  exact ⟨built, st, ts, tl, hBuild, hValS, hVal, hst, hts, hstrip, hids, hlinks⟩

theorem validate_deployed_lock_wire_sound {C : Type} {I : CryptoD C} {n now delta lead : U64}
    {crypto : C} {cert : Hash} {suffix : WireSignedChain}
    (h : validate_deployed_lock_wire I n now delta lead crypto cert suffix = ok true) :
    ∃ (built : SignedChain) (st : CertStateG U64) (ts : Hash) (tl : Chain),
      build_deployed_suffix I crypto cert suffix = ok built ∧
      validate_deployed_lock I n now delta lead crypto cert built = ok true ∧
      validate_deployed I n now delta lead crypto cert built = ok true ∧
      I.cert_state crypto cert = ok st ∧
      I.cert_tip_sig crypto cert = ok ts ∧
      strip_sigs built = ok tl ∧
      ids_ok I crypto (some ts) built = ok true ∧
      ChainLinks (tipHashOfState st) tl := by
  rw [validate_deployed_lock_wire] at h
  obtain ⟨built, hBuild, hValL⟩ := molt_petit.bind_inv h
  obtain ⟨hVal, _, _, tl, _, _, hstrip, _⟩ := validate_deployed_lock_sound hValL
  obtain ⟨st, ts, hst, hts, hids, hlinks⟩ :=
    build_deployed_suffix_ids_links I crypto hBuild hstrip
  exact ⟨built, st, ts, tl, hBuild, hValL, hVal, hst, hts, hstrip, hids, hlinks⟩

theorem select_deployed_wire_eq_invalid {C : Type} (I : CryptoD C) (n delta now : U64)
    (mode : SelectMode) (crypto : C) (cur : CertifiedChain) :
    select_deployed_wire I n delta now mode crypto cur .WInvalid = ok cur := by
  rw [select_deployed_wire]

theorem select_deployed_wire_eq_wcc {C : Type} (I : CryptoD C) (n delta now : U64)
    (mode : SelectMode) (crypto : C) (cur : CertifiedChain)
    (cert : Hash) (wsfx : WireSignedChain) {sc : SignedChain}
    (hBuild : build_deployed_suffix I crypto cert wsfx = ok sc) :
    select_deployed_wire I n delta now mode crypto cur (.WCC cert wsfx) =
      select_deployed I n delta now mode crypto cur (.CC cert sc) := by
  rw [select_deployed_wire, hBuild, bind_tc_ok]

/-- **Soundness of `select_deployed_wire`**:
Either `cur` is kept, or `cand = .WCC cert wsfx` builds to `sc` (`res = .CC cert sc`)
satisfying `ids_ok`, `ChainLinks`, `validate_deployed_mode` (lead `0`), extracted tip
height/slot (`signed_tip_height_from`, `signed_tip_slot_from`), and the startup,
recency, and future bounds — with no premise on received ids. -/
theorem select_deployed_wire_sound {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {crypto : C} {cur res : CertifiedChain} {cand : WireCertifiedChain}
    (h : select_deployed_wire I n delta now mode crypto cur cand = ok res) :
    res = cur ∨
      (∃ cert wsfx sc tl st ts tipH tipS,
        cand = .WCC cert wsfx ∧
        build_deployed_suffix I crypto cert wsfx = ok sc ∧
        res = .CC cert sc ∧
        I.cert_state crypto cert = ok st ∧
        I.cert_tip_sig crypto cert = ok ts ∧
        strip_sigs sc = ok tl ∧
        ids_ok I crypto (some ts) sc = ok true ∧
        ChainLinks (tipHashOfState st) tl ∧
        validate_deployed_mode I n now delta 0#u64 mode crypto cert sc = ok true ∧
        signed_tip_height_from st.tip_height sc = ok tipH ∧
        signed_tip_slot_from st.tip_slot sc = ok tipS ∧
        (3 ≤ delta.val + 1 → n.val ≤ now.val → n.val - 1 ≤ tipS.val) ∧
        tipS.val ≤ now.val ∧ now.val ≤ tipS.val + delta.val) := by
  cases cand with
  | WInvalid =>
    rw [select_deployed_wire] at h
    injection h with h
    exact Or.inl h.symm
  | WCC cert wsfx =>
    rw [select_deployed_wire] at h
    obtain ⟨sc, hBuild, hSel⟩ := molt_petit.bind_inv h
    rcases select_deployed_sound hSel with
        rfl | ⟨hres, cert', sfx', st, tipH, tipS, hcand, hmode, hst, htipH, htipS, hstart, hle, hrec⟩
    · exact Or.inl rfl
    · injection hcand with hcert hsc
      subst cert' sfx'
      have hbase := validate_deployed_mode_to_base hmode
      obtain ⟨_, _, _, _, _, _, _, _, _, hstrip, _, _, _, _, _, _, _, _, _⟩ :=
        validate_deployed_sound hbase
      obtain ⟨st', ts, hst', hts, hids, hlinks⟩ :=
        build_deployed_suffix_ids_links I crypto hBuild hstrip
      rw [hst] at hst'; injection hst' with hst'; subst st'
      exact Or.inr ⟨cert, wsfx, sc, _, st, ts, tipH, tipS, rfl, hBuild, hres,
        hst, hts, hstrip, hids, hlinks, hmode, htipH, htipS, hstart, hle, hrec⟩

theorem select_wire_chain_eq {C : Type} (I : CryptoD C) (n delta now : U64)
    (mode : SelectMode) (g : Block) (g_sig : Hash) (crypto : C)
    (cur : Chain) (cand : WireSignedChain) {sc : SignedChain}
    (hBuild : build_full_signed_chain I crypto g g_sig cand = ok sc) :
    select_wire_chain I n delta now mode g g_sig crypto cur cand =
      select_signed_chain I.CryptoInst n delta now mode g crypto cur sc := by
  rw [select_wire_chain, hBuild, bind_tc_ok]

/-- **Soundness of `select_wire_chain`**:
`select_wire_chain` reduces to `select_signed_chain` on the built chain `built`.
If a new candidate is accepted (`res ≠ cur`), it is `Cons g tl_tail` where
`tail` automatically passes `ids_ok I crypto (some g_sig) tail`, `ChainLinks g.id tl_tail`,
`sigs_ok`, and `should_select_chain` — with no premise on received ids. -/
theorem select_wire_chain_sound {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {g : Block} {g_sig : Hash} {crypto : C}
    {cur res : Chain} {cand : WireSignedChain}
    (h : select_wire_chain I n delta now mode g g_sig crypto cur cand = ok res) :
    ∃ built,
      build_full_signed_chain I crypto g g_sig cand = ok built ∧
      select_signed_chain I.CryptoInst n delta now mode g crypto cur built = ok res ∧
      (res = cur ∨
        (∃ tail tl_tail,
          built = .SCons g g_sig tail ∧
          res = .Cons g tl_tail ∧
          strip_sigs tail = ok tl_tail ∧
          ids_ok I crypto (some g_sig) tail = ok true ∧
          ChainLinks g.id tl_tail ∧
          sigs_ok I.CryptoInst n crypto built = ok true ∧
          should_select_chain n delta now mode g cur res = ok true)) := by
  rw [select_wire_chain] at h
  obtain ⟨built, hBuild, hSel⟩ := molt_petit.bind_inv h
  refine ⟨built, hBuild, hSel, ?_⟩
  rcases select_signed_chain_sound hSel with rfl | ⟨stripped, hstrip, rfl, hSigs, hShould⟩
  · exact Or.inl rfl
  · obtain ⟨tail, tl_tail, rfl, rfl, _, hids, hstrip_tail, hlinks_tail⟩ :=
      build_full_signed_chain_ids_links I crypto g g_sig cand built res hBuild hstrip
    exact Or.inr ⟨tail, tl_tail, rfl, rfl, hstrip_tail, hids, hlinks_tail, hSigs, hShould⟩

/-- Every newly accepted chain from `select_wire_chain` consists solely of
`RustFormed I crypto n g` blocks. -/
theorem select_wire_chain_accepted_formed {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {g : Block} {g_sig : Hash} {crypto : C}
    {cur res : Chain} {cand : WireSignedChain}
    (h : select_wire_chain I n delta now mode g g_sig crypto cur cand = ok res)
    (hNew : res ≠ cur) :
    ∀ B ∈ toModelChain res, RustFormed I crypto n g B := by
  obtain ⟨built, hBuild, hSel, hCases⟩ := select_wire_chain_sound h
  rcases hCases with rfl | ⟨tail, tl_tail, hEqB, hEqR, hstrip_tail, _, _, hSigs, _⟩
  · exact absurd rfl hNew
  · have hstrip : strip_sigs built = ok res := by
      rw [hEqB, hEqR, strip_sigs]
      simp only [bind_tc_ok, hstrip_tail]
    exact build_full_signed_chain_formed I crypto hBuild hSigs hstrip

/-- **Equivalence of `select_wire_chain` with model `sel` (`Adm := DSigned`)**:
When `cand` builds to `sc` passing `sigsOk` (and `blockFilter`, and either
`ChainNoOverflow` on `sc` or `now + 1 + n ≤ U64.max`),
`select_wire_chain` agrees with `MoltPetit.Model.sel` instantiated at
`Adm := DSigned I crypto n g` (both signed and formed from `g`). -/
theorem select_wire_chain_equiv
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
    {g : Block} {g_sig : Hash}
    {cur : Chain} {cand : WireSignedChain} {sc : SignedChain}
    (hBuild : build_full_signed_chain I crypto g g_sig cand = ok sc)
    (hSigsOk : MoltPetit.Model.sigsOk n.val sigOps registry (toModelSignedChain sc) = true)
    (hFilter : ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
      B = toModelBlock g ∨ (toModelMode n.val rosterGen mode).blockFilter B)
    (hCurLen : (toModelChain cur).length ≤ U64.max)
    (hCandOv : ChainNoOverflow n (MoltPetit.Model.stripSigs (toModelSignedChain sc)) ∨
      now.val + 1 + n.val ≤ U64.max) :
    ∃ res : Chain,
      select_wire_chain I n delta now mode g g_sig crypto cur cand = ok res ∧
      toModelChain res =
        MoltPetit.Model.sel n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) (DSigned I crypto n g)
          (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain sc)) := by
  obtain ⟨res, hSel, hModel⟩ :=
    select_signed_chain_equiv I.CryptoInst crypto sigOps registry hSig
      hn hnMax hEra hSigsOk hFilter hCurLen hCandOv
  refine ⟨res, ?_, ?_⟩
  · rw [select_wire_chain_eq I n delta now mode g g_sig crypto cur cand hBuild]
    exact hSel
  · rw [hModel]
    obtain ⟨stripped, hstrip, hstripM⟩ := strip_sigs_eq sc
    have hSigs := sigs_ok_iff I.CryptoInst crypto sigOps registry hSig
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) sc
    rw [hSigsOk] at hSigs
    have hFormed : ∀ B ∈ MoltPetit.Model.stripSigs (toModelSignedChain sc),
        RustFormed I crypto n g B := by
      intro B hB
      rw [← hstripM] at hB
      exact build_full_signed_chain_formed I crypto hBuild hSigs hstrip B hB
    have hcond :
        MoltPetit.Model.selCond n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I.CryptoInst crypto n)
          (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain sc)) ↔
        MoltPetit.Model.selCond n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) (DSigned I crypto n g)
          (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain sc)) := by
      simp only [MoltPetit.Model.selCond]
      constructor
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8⟩
        intro B hB
        rcases a4 B hB with rfl | ⟨hs, hf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hs, hFormed B hB⟩, hf⟩
      · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        refine ⟨a1, a2, a3, ?_, a5, a6, a7, a8⟩
        intro B hB
        rcases a4 B hB with rfl | ⟨⟨hs, _⟩, hf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hs, hf⟩
    simp only [MoltPetit.Model.sel]
    by_cases hc :
        MoltPetit.Model.selCond n.val delta.val now.val
          (toModelMode n.val rosterGen mode) (toModelBlock g) (RustSigned I.CryptoInst crypto n)
          (toModelChain cur) (MoltPetit.Model.stripSigs (toModelSignedChain sc))
    · rw [if_pos hc, if_pos (hcond.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]

/-- Helper: folding `select_signed_chain` over a `List SignedChain`. -/
def selectSignedFold {C : Type} (I : Crypto C) (n delta now : U64)
    (mode : SelectMode) (g : Block) (crypto : C)
    (cur : Chain) : List SignedChain → Result Chain
  | [] => ok cur
  | sc :: rest => do
    let next ← select_signed_chain I n delta now mode g crypto cur sc
    selectSignedFold I n delta now mode g crypto next rest

/-- A succeeding `select_wire_chain_list` builds every candidate in `cands` and
evaluates `selectSignedFold` on the resulting list of `SignedChain`s. -/
theorem select_wire_chain_list_eq_signed {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {g : Block} {g_sig : Hash} {crypto : C} :
    ∀ (cands : WireChainList) (cur res : Chain),
      select_wire_chain_list I n delta now mode g g_sig crypto cur cands = ok res →
      ∃ builtList : List SignedChain,
        List.Forall₂ (fun wc sc => build_full_signed_chain I crypto g g_sig wc = ok sc)
          (wireChainListToList cands) builtList ∧
        selectSignedFold I.CryptoInst n delta now mode g crypto cur builtList = ok res
  | .WCNil, cur, res, h => by
    rw [select_wire_chain_list] at h
    injection h with h
    subst h
    exact ⟨[], List.Forall₂.nil, by rw [selectSignedFold]⟩
  | .WCCons cand rest, cur, res, h => by
    rw [select_wire_chain_list] at h
    obtain ⟨next, hnext, hrest⟩ := molt_petit.bind_inv h
    obtain ⟨built, hBuild, hSel, _⟩ := select_wire_chain_sound hnext
    obtain ⟨builtRest, hForallRest, hFoldRest⟩ :=
      select_wire_chain_list_eq_signed rest next res hrest
    refine ⟨built :: builtRest, List.Forall₂.cons hBuild hForallRest, ?_⟩
    rw [selectSignedFold, hSel, bind_tc_ok]
    exact hFoldRest

/-- **Soundness of `select_wire_chain_list`**:
Either `cur` is returned unchanged, or the accepted chain `res` was built from
some candidate `wc` in `cands` and passes `ids_ok`, `ChainLinks g.id`, and
`sigs_ok` — with no premise on received ids. -/
theorem select_wire_chain_list_sound {C : Type} {I : CryptoD C} {n delta now : U64}
    {mode : SelectMode} {g : Block} {g_sig : Hash} {crypto : C} :
    ∀ (cands : WireChainList) (cur res : Chain),
      select_wire_chain_list I n delta now mode g g_sig crypto cur cands = ok res →
      res = cur ∨
        (∃ wc ∈ wireChainListToList cands, ∃ built tail tl_tail,
          build_full_signed_chain I crypto g g_sig wc = ok built ∧
          built = .SCons g g_sig tail ∧
          res = .Cons g tl_tail ∧
          strip_sigs tail = ok tl_tail ∧
          ids_ok I crypto (some g_sig) tail = ok true ∧
          ChainLinks g.id tl_tail ∧
          sigs_ok I.CryptoInst n crypto built = ok true)
  | .WCNil, cur, res, h => by
    rw [select_wire_chain_list] at h
    injection h with h
    exact Or.inl h.symm
  | .WCCons cand rest, cur, res, h => by
    rw [select_wire_chain_list] at h
    obtain ⟨next, hnext, hrest⟩ := molt_petit.bind_inv h
    obtain ⟨built, hBuild, _, hStep⟩ := select_wire_chain_sound hnext
    rcases select_wire_chain_list_sound rest next res hrest with
        rfl | ⟨wc, hwc, b', t', tl', hb', heqb', heqr', hst', hids', hlnk', hsig'⟩
    · rcases hStep with rfl | ⟨tail, tl_tail, heqb, heqr, hst, hids, hlnk, hsig, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨cand, by simp [wireChainListToList], built, tail, tl_tail,
          hBuild, heqb, heqr, hst, hids, hlnk, hsig⟩
    · exact Or.inr ⟨wc, by simp [wireChainListToList, hwc], b', t', tl',
        hb', heqb', heqr', hst', hids', hlnk', hsig'⟩

/-! ## Joint Witness: Wire Candidate Breaking Old `ChainNoOverflow` Covered by `now + 1 + n ≤ U64.max` -/

private def ovWireHash0 : Hash := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
private def ovWireG : Block :=
  { slot := 0#u64, height := 0#u64, prev := none, id := ovWireHash0, contents_hash := ovWireHash0, key_index := 0#u64 }
private def ovWireBMaxSlot : Block :=
  { slot := ⟨U64.max, by scalar_tac⟩, height := 1#u64, prev := some ovWireHash0,
    id := ovWireHash0, contents_hash := ovWireHash0, key_index := 0#u64 }
private def ovWireWcMaxSlot : WireSignedChain :=
  .WCons { slot := ⟨U64.max, by scalar_tac⟩, height := 1#u64, contents_hash := ovWireHash0, key_index := 0#u64 }
    ovWireHash0 .WNil
private def ovWireScMaxSlot : SignedChain :=
  .SCons ovWireG ovWireHash0 (.SCons ovWireBMaxSlot ovWireHash0 .SNil)

private def ovWireCryptoD : CryptoD Unit where
  CryptoInst := {
    verify := fun _ _ _ _ => ok true
    key_for := fun _ _ _ => ok ovWireHash0
    sign := fun _ _ _ => ok ovWireHash0
    cert_verify := fun _ _ => ok false
    cert_claim := fun _ _ => fail .panic
  }
  block_id := fun _ _ _ _ _ _ _ => ok ovWireHash0
  cert_tip_sig := fun _ _ => ok ovWireHash0
  cert_state := fun _ _ => fail .panic
  cert_floors_state := fun _ _ => fail .panic
  cert_gen := fun _ _ => ok 0#u64

private def ovWireSigOps : MoltPetit.Model.SigOps Hash Unit Unit where
  sign := fun _ _ => ovWireHash0
  verify := fun _ _ _ => true

private def ovWireRegistry : MoltPetit.Model.KeyRegistry Unit := fun _ _ => ()

/-- Joint witness for `select_wire_chain_equiv`: a wire candidate whose reconstructed chain
`ovWireScMaxSlot` breaks the old `ChainNoOverflow` premise (`slot = U64.max`) and is now covered
by `now + 1 + n ≤ U64.max`. -/
theorem select_wire_overflow_cand_witness :
    ¬ ChainNoOverflow 4#u64 (MoltPetit.Model.stripSigs (toModelSignedChain ovWireScMaxSlot)) ∧
    (2#u64 : U64).val + 1 + (4#u64 : U64).val ≤ U64.max ∧
    build_full_signed_chain ovWireCryptoD () ovWireG ovWireHash0 ovWireWcMaxSlot = ok ovWireScMaxSlot ∧
    select_wire_chain ovWireCryptoD 4#u64 2#u64 2#u64 .Plain ovWireG ovWireHash0 ()
      (.Cons ovWireG .Nil) ovWireWcMaxSlot = ok (.Cons ovWireG .Nil) := by
  have hNotOv : ¬ ChainNoOverflow 4#u64 (MoltPetit.Model.stripSigs (toModelSignedChain ovWireScMaxSlot)) := by
    intro h
    have hb := (h.2 (toModelBlock ovWireBMaxSlot)
      (by simp [ovWireScMaxSlot, toModelSignedChain, MoltPetit.Model.stripSigs])).1
    have hs : (toModelBlock ovWireBMaxSlot).slot = U64.max := rfl
    omega
  have hNow : (2#u64 : U64).val + 1 + (4#u64 : U64).val ≤ U64.max := by scalar_tac
  have hBuild : build_full_signed_chain ovWireCryptoD () ovWireG ovWireHash0 ovWireWcMaxSlot =
      ok ovWireScMaxSlot := by
    rw [build_full_signed_chain]
    rw [molt_petit.build_signed_chain_from.eq_def]
    simp only [ovWireWcMaxSlot, ovWireCryptoD, bind_tc_ok, ovWireG, ovWireHash0, clone_block]
    rw [molt_petit.build_signed_chain_from.eq_def]
    simp only [ovWireBMaxSlot, bind_tc_ok, ovWireScMaxSlot, ovWireG, ovWireHash0]
  have hSig : ∀ (n : U64) (b : Block) (s : Hash), 0 < n.val →
      ∃ i key, producer_for_slot n b.slot = ok i ∧
        ovWireCryptoD.CryptoInst.key_for () i b.key_index = ok key ∧
        ovWireCryptoD.CryptoInst.verify () key b s =
          ok (ovWireSigOps.verify
            (ovWireRegistry (MoltPetit.Model.producerForSlot n.val b.slot.val) b.key_index.val)
            (toModelBlock b) s) := by
    intro n b s hn
    obtain ⟨i, hi, _⟩ := u64_rem_tot (x := b.slot) (y := n) hn
    exact ⟨i, ovWireHash0, by simpa [producer_for_slot] using hi, rfl, rfl⟩
  have hCurLen : (toModelChain (.Cons ovWireG .Nil)).length ≤ U64.max := by
    simp [toModelChain]; scalar_tac
  obtain ⟨res, hres, _⟩ := select_wire_chain_equiv ovWireCryptoD () ovWireSigOps ovWireRegistry
    hSig (n := 4#u64) (delta := 2#u64) (now := 2#u64) (by decide) (by scalar_tac)
    (mode := .Plain) (rosterGen := fun _ => 0) (fun _ h => nomatch h)
    hBuild (by rfl) (fun _ _ => Or.inr trivial) hCurLen (Or.inr hNow)
  have hres_eq : res = .Cons ovWireG .Nil := by
    rw [select_wire_chain_eq ovWireCryptoD 4#u64 2#u64 2#u64 .Plain ovWireG ovWireHash0 ()
      (.Cons ovWireG .Nil) ovWireWcMaxSlot hBuild] at hres
    rcases select_signed_chain_sound hres with rfl | ⟨stripped, hstrip, _, _, hshould⟩
    · rfl
    · exfalso
      have hs : stripped = .Cons ovWireG (.Cons ovWireBMaxSlot .Nil) := by
        simp [ovWireScMaxSlot, strip_sigs] at hstrip; exact hstrip.symm
      subst hs
      rw [should_select_chain] at hshould
      obtain ⟨ct, hct, hshould⟩ := bind_inv hshould
      obtain ⟨_, _, hshould⟩ := bind_inv hshould
      have hctv : ct.val = U64.max := by
        simp [ovWireBMaxSlot, tip_slot_from] at hct
        rw [← hct]; rfl
      split at hshould
      · rename_i hle
        change ct.val ≤ (2#u64 : U64).val at hle
        rw [hctv] at hle
        have hfail : U64.max ≤ (2#u64 : U64).val → False := by intro h; scalar_tac
        exact hfail hle
      · exact Bool.noConfusion (ok.inj hshould)
  exact ⟨hNotOv, hNow, hBuild, by rw [hres, hres_eq]⟩

end Rust
