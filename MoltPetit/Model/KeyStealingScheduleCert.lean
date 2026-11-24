import MoltPetit.Results.KeyStealingScheduleResults
import Spec.Model

/-!
# MoltPetit — the scheduled certificate (no floor snapshot)

The certificate wrapper for the scheduled-rotation variant, mirroring
`KeyStealingCert.lean` — but **strictly simpler**, in exactly the way
`georgeee/mini-consensus-lean: KEY_ROTATION_SOUND.md` §10 promises:

**The scheduled certificate carries NO floor snapshot.** In the default model
the certificate had to thread an authenticated per-producer floor vector
(`GroundedCertK`) because the in-force index is chain-local: the only way a
`cert + suffix` verifier can check the rotation rules is to be handed the floor
the history built up. That floor was *security-critical* wire data — the
documented `(claim, floors)` authentication contract, with a concrete attack if
the floor arrives unauthenticated. Under the schedule, the in-force generation
is a **pure function of the slot**: the verifier computes `schedule b.slot`
itself and checks `schedule b.slot ≤ b.keyIndex` per suffix block. The
certificate carries exactly what the plain (non-rotation) certificate carries —
tip data + the tail buffer — and **the wire authentication contract
disappears**.

A second simplification, same cause: the corruption budget is a **single global
hypothesis** `ByzantineBounded n (badSched …)`. The default certificate theorem
had to quantify the budget over every attestable history (`AttestedHistoryK`)
because `badKeyrotOn` reads the chain under test; `badSched` takes no chain
argument, so there is nothing to quantify over.

**The core validator (honest accounting — read this).** The full scheduled
validator `validSignedChainSched` includes `validChainK = validChain ∧
keyMonoOk` — the in-band monotone-index bookkeeping inherited from the default
model (kept there for composition: emergency early rotation under
`max(gen s, inForce)`, §10.1 A1). Reconstructing `keyMonoOk` across a
certificate boundary is precisely what forces a floor snapshot — and it is the
**only** validator component that does. But the monotone rule is *not*
load-bearing for scheduled safety: in the default model its safety role was to
imply the in-force pin (`inForcePinned_of_validChainK`); here the pin is
supplied by the schedule directly. Since `validSignedChainSched` itself checks only signatures, structural/density
validity, and the scheduled pin (`sigsOk ∧ validChain ∧ schedPinned`, no
`keyMonoOk`), the certificate path runs directly over `validSignedChainSched`
and `SchedUnforgeable`, using `sched_deep_block_agreement_of_length` from
`KeyStealingScheduleResults.lean`.

Contents:
* `GroundedCertSched` — the scheduled certificate derivation: fold checks are
  link + signed + density + the pin `schedule b.slot ≤ b.keyIndex`. Pure
  per-block, **no threaded floor** — the state is exactly the plain
  certificate's (`GroundedCert`) state.
* `groundedCertSched_history` / `groundedCertSched_suffix_history` — history
  reconstruction: a grounded-sched claim + a validated suffix (links, density,
  **the pin**, blockwise declared signatures) rebuild a full core-accepted
  chain rooted at `G`.
* `sched_recent_certified_suffix_agreement` — the certificate-level headline:
  two verifying scheduled certificates grounded in the same genesis, each
  extended by a validated recent suffix, agree on every block `n`-deep in both
  suffixes — global budget, no `Δconf`, no floor, no anchor beyond genesis.
-/

namespace MoltPetit.Model

-- ===========================================================================
-- The scheduled certificate derivation — no threaded floor
-- ===========================================================================

/-- **History reconstruction for the scheduled certificate** (mirrors
`groundedCertK_history` minus every floor step, plus pin propagation). -/
theorem groundedCertSched_history {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Signed : Block → Prop} {G : Block} {cl : CertClaim}
    (h : GroundedCertSched n schedule Signed G cl) :
    ∃ c : Chain, GroundedHistorySched n schedule Signed G cl c := by
  induction h with
  | genesis hG hSlot hSig hPin =>
    refine ⟨[G], ?_, ?_, by simp [blockAt?], ⟨G, by simp, rfl, rfl, rfl⟩, rfl, ?_,
      fun B hB => by rw [List.mem_singleton] at hB; exact hB ▸ hSig⟩
    · -- validChain n [G]
      rw [validChain, show ([G] : Chain).getLast? = some G from rfl,
        Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hG, rfl⟩, ?_⟩
      show maturedWindowsDense n [G] G.slot = true
      rw [maturedWindowsDense, List.all_eq_true]
      intro u hu
      have hu' := List.mem_range.mp hu
      have hn1 : n = 1 ∧ u = 0 := by omega
      obtain ⟨rfl, rfl⟩ := hn1
      rw [windowDense, decide_eq_true_eq]
      have : windowCount [G] 0 1 = 1 := by
        simp [windowCount, blockInWindow, hSlot]
      rw [this]
      unfold quorum
      omega
    · -- schedPinned schedule [G]
      simp [schedPinned, hPin]
    · -- length
      have : G.height = 0 := by
        rw [genesisOk, decide_eq_true_eq] at hG
        exact hG.1
      simp [this]
  | extend cl b hcl hH hS hP hSig hPin hD ih =>
    obtain ⟨c, hist⟩ := ih
    obtain ⟨t, hTipEq, htId, htSlot, htHeight⟩ := hist.tip
    have hChild : childOk t b = true := by
      rw [childOk, decide_eq_true_eq]
      exact ⟨by omega, by omega, by rw [hP, htId]⟩
    have hMat := (validChain_sound hist.valid).2.2.2
    have hTipAt : blockAt? c (c.length - 1) = some t := blockAt_getLast hTipEq
    have hAllDense : ∀ u : Nat, u + n ≤ b.slot + 1 →
        windowDense n (c ++ [b]) u = true := by
      intro u hu
      rw [windowDense, decide_eq_true_eq]
      by_cases hOld : u + n ≤ t.slot + 1
      · calc quorum n ≤ windowCount c u n := hMat hTipAt u hOld
          _ ≤ windowCount (c ++ [b]) u n :=
              windowCount_mono (List.sublist_append_left c [b])
      · have hcount := hD u (by omega) hu
        have heq : windowCount (cl.tail ++ [b]) u n = windowCount (c ++ [b]) u n := by
          rw [windowCount_append, windowCount_append, hist.tail_eq,
            windowCount_filter_low (by omega)]
        omega
    refine ⟨c ++ [b], ?_, ?_, ?_, ⟨b, by simp, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact validChain_append_one hist.valid hTipEq hChild hAllDense
    · -- pin propagation
      rw [schedPinned, List.all_append, Bool.and_eq_true]
      constructor
      · have hPinC := hist.pinned
        rw [schedPinned] at hPinC
        exact hPinC
      · simp [hPin]
    · -- head preserved
      have hcLen : 0 < c.length := by
        have := hist.len_eq
        omega
      have hHead := hist.head
      unfold blockAt? at hHead ⊢
      rw [List.getElem?_append_left hcLen]
      exact hHead
    · -- tail re-filtering
      show (cl.tail ++ [b]).filter (fun x => decide (b.slot + 2 - n ≤ x.slot)) =
        (c ++ [b]).filter fun x => decide (b.slot + 2 - n ≤ x.slot)
      rw [List.filter_append, List.filter_append, hist.tail_eq, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases hx : b.slot + 2 - n ≤ x.slot
      · have hlo : cl.tipSlot + 2 - n ≤ x.slot := by omega
        simp [hx, hlo]
      · simp [hx]
    · simp [hist.len_eq, hH]
    · -- every block signed
      intro B hB
      rcases List.mem_append.mp hB with hBc | hBb
      · exact hist.signed B hBc
      · rw [List.mem_singleton] at hBb
        exact hBb ▸ hSig

/-- **Grounded-sched prefix + validated suffix = full core-accepted chain.**
Mirrors `groundedCertK_suffix_history`; the suffix-side rotation check is the
**pin alone** (`schedPinned` over the suffix — computable from each block's own
slot), replacing the default certificate's `keyMonoFrom` against a carried
floor snapshot. -/
theorem groundedHistorySched_suffix_history {n : Nat} (_hn : 1 ≤ n) {schedule : Nat → Nat}
    {Signed : Block → Prop} {G : Block} {cl : CertClaim} {c : Chain}
    (hist : GroundedHistorySched n schedule Signed G cl c)
    {s₁ : Block} {srest : Chain} {sTip : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hPinS : schedPinned schedule (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B) :
    validChain n (c ++ s₁ :: srest) = true ∧
    schedPinned schedule (c ++ s₁ :: srest) = true ∧
    blockAt? (c ++ s₁ :: srest) 0 = some G ∧
    c.length = cl.tipHeight + 1 ∧
    (∀ B ∈ c ++ s₁ :: srest, Signed B) := by
  obtain ⟨t, hTipEq, htId, htSlot, htHeight⟩ := hist.tip
  have hMat := (validChain_sound hist.valid).2.2.2
  have hTipAt : blockAt? c (c.length - 1) = some t := blockAt_getLast hTipEq
  have hSuffixStrict : StrictSlots (s₁ :: srest) :=
    strictSlots_of_checks (linksOk_isChain hLinks)
  have hSlotsLe : ∀ x ∈ s₁ :: srest, x.slot ≤ sTip.slot := fun x hx =>
    slot_le_tip_of_mem hSuffixStrict hTipS hx
  have hs₁Tip : s₁.slot ≤ sTip.slot := hSlotsLe s₁ (List.mem_cons_self ..)
  have hFullDense : ∀ u, u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (c ++ s₁ :: srest) u n := by
    intro u hu
    by_cases hOld : u + n ≤ t.slot + 1
    · calc quorum n ≤ windowCount c u n := hMat hTipAt u hOld
        _ ≤ windowCount (c ++ s₁ :: srest) u n :=
            windowCount_mono (List.sublist_append_left ..)
    · have hcount := hDense u (by push_cast; omega) hu
      have heq : windowCount (cl.tail ++ s₁ :: srest) u n =
          windowCount (c ++ s₁ :: srest) u n := by
        rw [windowCount_append, windowCount_append, hist.tail_eq,
          windowCount_filter_low (by omega)]
      omega
  have hLinksT : linksOk (t :: s₁ :: srest) = true := by
    rw [show linksOk (t :: s₁ :: srest) =
      (childOk t s₁ && linksOk (s₁ :: srest)) from rfl, Bool.and_eq_true]
    refine ⟨?_, hLinks⟩
    rw [childOk, decide_eq_true_eq]
    exact ⟨by omega, by omega, by rw [hLink.2.2, htId]⟩
  refine ⟨?_, ?_, ?_, hist.len_eq, ?_⟩
  · exact validChain_append_suffix hFullDense (s₁ :: srest) c t rfl
      hist.valid hTipEq hLinksT hSlotsLe
  · -- the pin over the full chain: prefix from the derivation, suffix as checked
    rw [schedPinned, List.all_append, Bool.and_eq_true]
    constructor
    · have hPinC := hist.pinned
      rw [schedPinned] at hPinC
      exact hPinC
    · have hPinS' := hPinS
      rw [schedPinned] at hPinS'
      exact hPinS'
  · have hcLen : 0 < c.length := by
      have := hist.len_eq
      omega
    have hHead := hist.head
    unfold blockAt? at hHead ⊢
    rw [List.getElem?_append_left hcLen]
    exact hHead
  · intro B hB
    rcases List.mem_append.mp hB with hBc | hBs
    · exact hist.signed B hBc
    · exact hSigned B hBs

theorem groundedCertSched_suffix_history {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Signed : Block → Prop} {G : Block} {cl : CertClaim}
    (hG : GroundedCertSched n schedule Signed G cl)
    {s₁ : Block} {srest : Chain} {sTip : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) → u + n ≤ sTip.slot + 1 →
      quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hPinS : schedPinned schedule (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Signed B) :
    ∃ c : Chain,
      validChain n (c ++ s₁ :: srest) = true ∧
      schedPinned schedule (c ++ s₁ :: srest) = true ∧
      blockAt? (c ++ s₁ :: srest) 0 = some G ∧
      c.length = cl.tipHeight + 1 ∧
      (∀ B ∈ c ++ s₁ :: srest, Signed B) := by
  obtain ⟨c, hist⟩ := groundedCertSched_history hn hG
  exact ⟨c, groundedHistorySched_suffix_history hn hist hTipS hLink hLinks hDense hPinS hSigned⟩

-- ===========================================================================
-- The certificate-level headline — no floor, global budget, no anchor
-- ===========================================================================

/-- **Certificate-level light-client safety under the scheduled adversary**
(the scheduled analogue of `keyrot_recent_certified_suffix_agreement` — and
strictly simpler, in all three of the promised ways):

1. **No floor snapshot.** The certificate carries the claim alone (tip data +
   tail buffer); the suffix rotation check is `schedPinned` — the verifier
   computes `schedule b.slot` from each block's own slot. The default
   certificate's `(claim, floors)` wire-authentication contract **disappears**:
   there is no floor to authenticate, hence no unauthenticated-floor attack
   surface.
2. **Global budget.** `hBudget` is a single chain-independent hypothesis —
   `badSched` reads no chain, so the default theorem's quantification over
   every attestable history (`AttestedHistoryK`) has nothing to range over.
3. **No `Δconf`.** The scheduled uniqueness proof needs no confirmation gate.

A light client runs this from `O(n)` blocks: claim (tip data + tail of `≤ n−1`
blocks), suffix, and a clock — with `schedule` a public protocol parameter
(e.g. `fun s => s / R`), not wire data.

**Residual static contract (the dynamic one is gone, this one is not).** In
this statement one `schedule` binder couples the certificate derivation
(`hcl`), the suffix pin (`hPinS`), the EUF-CMA surface (`hUnf`), and the
budget (`hBudget`). At the wire level that means: `schedule` is a deployment
constant baked into the verifier alongside `n`, `G`, and the registry — a
verifier that let a certificate or peer *supply* `schedule*` would
reintroduce exactly the attack this theorem removes (with `schedule* ≡ 0`, a
suffix block signed with a stolen retired-generation key passes the pin, and
the budget hypothesis silently becomes near-unsatisfiable). What disappeared
is the **per-certificate dynamic** authentication contract (the floor
vector); the static parameter contract is the same one every deployment
already has for `n` and `G`.

Budget read retroactively — see the honest-scope note in
`KeyStealingScheduleResults.lean` (early windows accumulate later-generation
thefts; the anchor *hypothesis* is what is removed).

Crypto surface: `SchedUnforgeable` (registry EUF-CMA over
`validSignedChainSched`) + collision resistance over the `SignedDeclared` domain. The corruption
predicate is `badSched` — a pure function of the slot; the two certificates'
histories and both suffixes are judged by the *same* predicate, which is the
anchor-removal device in certificate form. -/
theorem sched_recent_certified_suffix_agreement
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    (hUnf : SchedUnforgeable n schedule ops registry rented Stolen honestSigned now Δ)
    {Occurred : Block → Prop}
    (hHash : SignedHashInjective (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    {cl cl' : CertClaim}
    (hcl  : GroundedCertSched n schedule (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl)
    (hcl' : GroundedCertSched n schedule (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS  : (s₁  :: srest ).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink  : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧
        s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
        u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hPinS : schedPinned schedule (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
        u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hPinS' : schedPinned schedule (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry Formed B)
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB  : blockAt? (s₁  :: srest ) i  = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep  : i  + n < (s₁  :: srest ).length)
    (hDeep' : i' + n < (s₁' :: srest').length) :
    B = B' := by
  -- reconstruct the two full scheduled-accepted chains
  obtain ⟨c, hV, hPin, hHead, hLen, hCov⟩ :=
    groundedCertSched_suffix_history hn hcl hTipS hLink hLinks hDense hPinS hSigned
  obtain ⟨c', hV', hPin', hHead', hLen', hCov'⟩ :=
    groundedCertSched_suffix_history hn hcl' hTipS' hLink' hLinks' hDense' hPinS' hSigned'
  -- materialize the signed chains
  obtain ⟨sc, hstrip, hsigs⟩ :=
    exists_signedChain_of_covered (Sig := Sig) fun B hB => (hCov B hB).2.1
  obtain ⟨sc', hstrip', hsigs'⟩ :=
    exists_signedChain_of_covered (Sig := Sig) fun B hB => (hCov' B hB).2.1
  have hVal : validSignedChainSched n schedule ops registry sc = true := by
    rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hsigs, by rw [hstrip]; exact hV⟩, by rw [hstrip]; exact hPin⟩
  have hVal' : validSignedChainSched n schedule ops registry sc' = true := by
    rw [validSignedChainSched, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hsigs', by rw [hstrip']; exact hV'⟩, by rw [hstrip']; exact hPin'⟩
  -- recent tips of the full chains
  have hfullTip : (c ++ s₁ :: srest).getLast? = some sTip := by
    rw [List.getLast?_append, hTipS]
    rfl
  have hfullTip' : (c' ++ s₁' :: srest').getLast? = some sTip' := by
    rw [List.getLast?_append, hTipS']
    rfl
  -- locate the blocks at their global heights
  have hBfull : blockAt? (c ++ s₁ :: srest) (c.length + i) = some B := by
    unfold blockAt? at hB ⊢
    rw [List.getElem?_append_right (by omega)]
    simpa using hB
  have hB'full : blockAt? (c' ++ s₁' :: srest') (c'.length + i') = some B' := by
    unfold blockAt? at hB' ⊢
    rw [List.getElem?_append_right (by omega)]
    simpa using hB'
  have hkEq : c'.length + i' = c.length + i := by omega
  rw [hkEq] at hB'full
  have hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc') :=
    chainsIdInjective_of_signedHashInjective hHash
      (fun b hb => Or.inr (hCov b (by rw [← hstrip]; exact hb)))
      (fun b hb => Or.inr (hCov' b (by rw [← hstrip']; exact hb)))
  -- assemble via scheduled deep-block agreement, at the common global index
  refine sched_deep_block_agreement_of_length hn hUnf hBudget hVal hVal'
    (fun b hb _ => by rw [hstrip] at hb; exact (hCov b hb).2.2)
    (fun b hb _ => by rw [hstrip'] at hb; exact (hCov' b hb).2.2)
    hIds
    (by rw [hstrip]; exact hHead) (by rw [hstrip']; exact hHead')
    ⟨sTip, by rw [hstrip]; exact hfullTip, hRecent⟩
    ⟨sTip', by rw [hstrip']; exact hfullTip', hRecent'⟩
    (k := c.length + i)
    (by rw [hstrip]; exact hBfull)
    (by rw [hstrip']; exact hB'full)
    ?_ ?_
  · rw [hstrip, List.length_append]
    omega
  · rw [hstrip', List.length_append]
    omega

end MoltPetit.Model
