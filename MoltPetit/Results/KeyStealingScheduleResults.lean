import MoltPetit.Model.KeyStealingSchedule

/-!
# MoltPetit — the scheduled main-theorem set (anchor-free light-client safety)

`KeyStealingSchedule.lean` established the anchor-discharging device (the
position-determined generation `schedule s`, the chain-independent `badSched`)
and proved the genesis-shared **deep-block** headline
`sched_deep_block_agreement` directly — no `confirmed_mem_iff_le`, no strong
slot-induction, and **no `Δconf ≥ 2n`**.

This module derives the rest of the main-theorem set in the scheduled model,
mirroring `KeyStealingResults.lean` over `validSignedChainSched`/`badSched`. The
statements read **without any anchor assumption** — only shared genesis, recency
(as the domain scope of `SchedUnforgeable`), and the **chain-independent** global
budget `ByzantineBounded n (badSched …)`:

* `sched_deep_block_agreement_of_length` — the verifier-facing depth-from-length
  form (block `n`-deep in both means `k + n < length`).
* `sched_recent_tip_ancestor_agreement` — the stateless-client statement: two
  scheduled-validated chains sharing genesis, with recent equal-height tips,
  agree on the block `n` below each tip. **No anchor hypothesis beyond genesis.**
* `sched_recent_tip_ancestor_mem` — the consistency (unequal-height) form: the
  `n`-deep ancestor of the lower chain is a block of the other chain too.

Contrast the default-model `keyrot_*` theorems: they carry a confirmation gate
(`hΔ : n ≤ Δconf`, lowered from `2 * n` by the σ-localized route of
`KeyStealingHorizonCore.lean`) and key the budget to a *specific* chain
(`badKeyrotOn … (stripSigs sc)`), reconciled by the confirmed-prefix
induction. Here neither is present —
`badSched` takes no chain argument, so the two chains are judged by the *same*
corruption predicate by construction, so the recency anchor is discharged.

## Honest scope (read before relying on the anchor-free reading)

* **The budget's retroactive reading.** `Stolen` has no time index, so
  `ByzantineBounded n (badSched …)` must hold in the same retroactive reading
  the default model documents for its budget (`KeyStealingResults.lean`,
  "operational reading"): slot `s` is charged for a theft of ANY generation
  `j ≥ schedule s` *whenever it occurs* — early windows therefore accumulate
  the thefts of all later generations (`j ≥ schedule s` is upward-unbounded,
  reflecting the real capability that a stolen current-generation key can
  forge old slots: the pin is a lower bound, and monotonicity permits a fork
  to start high). A genesis-only stateless client is covered exactly when the
  deployment can assert the budget in this cumulative reading; one that cannot
  keeps the default model's rolling re-anchor. What the schedule removes is
  the **anchor hypothesis** — the fork is judged by the same predicate as the
  real chain, so no checkpoint appears in any statement — not the budget's
  reading. Package A's "retired-key secrecy is not required" is delivered in its
  precise formal scope: (i) a theft of generation `j` charges exactly the
  slots `s` with `schedule s ≤ j` — the schedule-free per-slot form; for a
  *monotone* schedule that reads "no window at-or-after the generation's
  retirement" (nothing constrains `schedule` in the statements, so the
  per-slot form is the precise one) — and (ii) any accepted chain whose
  **tip** declares a generation whose era ended more than `Δ` ago fails the
  plain recency check with no budget consulted — `sched_oldkey_fork_stale`
  below (tip-only, so hybrid forks that copy an honest prefix and extend with
  retired keys are covered) — formally, "old-key forks have old tips".
* **Recency.** `hRecent`/`hRecent'` are consumed *only* as the domain scope of
  `SchedUnforgeable` (verified: no other use); the recency premise itself is
  assumed, not derived from a timed model — the temporal theft seam, same as the
  default development. "Anchor discharged" is a statement-level fact: recency
  is a stateless clock check, not a persisted checkpoint.
* **Instantiation obligations** (transfer verbatim from `KeyStealingEUFCMA`,
  `KeyStealingUnique.lean`): the `SchedUnforgeable` conclusion must hold for
  every version `j` the total registry reaches (a registry reusing key
  material across versions makes the surface unsatisfiable — silently
  vacating the theorems), and block ids must commit `keyIndex` (else
  `SignedHashInjective` is uninstantiable once a producer has two live
  versions).
-/

namespace MoltPetit.Model

/-- Scoped form of `sched_deep_block_agreement_of_length`.
Two chains accepted by the scheduled signed validator, sharing genesis and with recent
tips, agree on any block `B`/`B'` at the same global height `k` that is at least `n` blocks from
the end of **both** chains (`k + n < length`), under `SchedUnforgeableOn InScope`. -/
theorem sched_deep_block_agreement_of_length_on
    {InScope : Block → Prop}
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeableOn InScope n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hScope : ∀ B ∈ stripSigs sc, InScope B)
    (hScope' : ∀ B ∈ stripSigs sc', InScope B)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hRecent  : ∃ t,  (stripSigs sc ).getLast? = some t ∧ now ≤ t.slot + Δ)
    (hRecent' : ∃ t', (stripSigs sc').getLast? = some t' ∧ now ≤ t'.slot + Δ)
    {k : Nat} {B B' : Block}
    (hB  : blockAt? (stripSigs sc ) k = some B)
    (hB' : blockAt? (stripSigs sc') k = some B')
    (hLen  : k + n < (stripSigs sc ).length)
    (hLen' : k + n < (stripSigs sc').length) :
    B = B' := by
  obtain ⟨D, hD⟩ : ∃ D, blockAt? (stripSigs sc) (k + n) = some D := by
    unfold blockAt?
    exact ⟨(stripSigs sc)[k + n]'hLen, List.getElem?_eq_getElem hLen⟩
  obtain ⟨D', hD'⟩ : ∃ D', blockAt? (stripSigs sc') (k + n) = some D' := by
    unfold blockAt?
    exact ⟨(stripSigs sc')[k + n]'hLen', List.getElem?_eq_getElem hLen'⟩
  exact sched_deep_block_agreement_on hn hUnf hBudget hVal hVal' hScope hScope'
    hFormed hFormed' hIds hHead hHead' hRecent hRecent' hB hB' hD hD' (Nat.le_refl _) (Nat.le_refl _)

theorem sched_deep_block_agreement_of_length
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeable n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    (hRecent  : ∃ t,  (stripSigs sc ).getLast? = some t ∧ now ≤ t.slot + Δ)
    (hRecent' : ∃ t', (stripSigs sc').getLast? = some t' ∧ now ≤ t'.slot + Δ)
    {k : Nat} {B B' : Block}
    (hB  : blockAt? (stripSigs sc ) k = some B)
    (hB' : blockAt? (stripSigs sc') k = some B')
    (hLen  : k + n < (stripSigs sc ).length)
    (hLen' : k + n < (stripSigs sc').length) :
    B = B' :=
  sched_deep_block_agreement_of_length_on hn hUnf hBudget hVal hVal'
    (fun _ _ => trivial) (fun _ _ => trivial)
    hFormed hFormed' hIds hHead hHead' hRecent hRecent' hB hB' hLen hLen'

-- ===========================================================================
-- The scheduled final light-client theorem: tip-ancestor agreement, no anchor
-- ===========================================================================

/-- Scoped form of `sched_recent_tip_ancestor_agreement` (see below for full explanation). -/
theorem sched_recent_tip_ancestor_agreement_on
    {InScope : Block → Prop}
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeableOn InScope n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hScope : ∀ B ∈ stripSigs sc, InScope B)
    (hScope' : ∀ B ∈ stripSigs sc', InScope B)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLong' : n < (stripSigs sc').length)
    (hTipHeight : sTip.height = sTip'.height)
    {B B' : Block}
    (hB  : blockAt? (stripSigs sc ) ((stripSigs sc ).length - 1 - n) = some B)
    (hB' : blockAt? (stripSigs sc') ((stripSigs sc').length - 1 - n) = some B') :
    B = B' := by
  have hVc  : ValidChain n (stripSigs sc)  := validChain_of_validSignedChainSched hVal
  have hVc' : ValidChain n (stripSigs sc') := validChain_of_validSignedChainSched hVal'
  -- height = list index (SequentialHeights), so equal tip heights ⇒ equal length
  have hTipIdx  : sTip.height  = (stripSigs sc ).length - 1 := hVc.1  (blockAt_getLast hTipS)
  have hTipIdx' : sTip'.height = (stripSigs sc').length - 1 := hVc'.1 (blockAt_getLast hTipS')
  have hLenEq : (stripSigs sc).length - 1 - n = (stripSigs sc').length - 1 - n := by omega
  -- realign the second ancestor to the common global index
  rw [← hLenEq] at hB'
  exact sched_deep_block_agreement_of_length_on hn hUnf hBudget hVal hVal' hScope hScope'
    hFormed hFormed' hIds hHead hHead' ⟨sTip, hTipS, hRecent⟩ ⟨sTip', hTipS', hRecent'⟩ hB hB'
    (by omega) (by omega)

theorem sched_recent_tip_ancestor_agreement
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeable n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLong' : n < (stripSigs sc').length)
    (hTipHeight : sTip.height = sTip'.height)
    {B B' : Block}
    (hB  : blockAt? (stripSigs sc ) ((stripSigs sc ).length - 1 - n) = some B)
    (hB' : blockAt? (stripSigs sc') ((stripSigs sc').length - 1 - n) = some B') :
    B = B' :=
  sched_recent_tip_ancestor_agreement_on hn hUnf hBudget hVal hVal'
    (fun _ _ => trivial) (fun _ _ => trivial)
    hFormed hFormed' hIds hHead hHead' hTipS hTipS' hRecent hRecent' hLong hLong' hTipHeight hB hB'

/-- Scoped form of `sched_recent_tip_ancestor_mem`. When two recent
scheduled-validated chains have **unequal** tip heights, the `n`-deep ancestor
`B` of the chain with the **lower-or-equal** tip is a **block of the other chain
too**, at least `n` deep there. -/
theorem sched_recent_tip_ancestor_mem_on
    {InScope : Block → Prop}
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeableOn InScope n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hScope : ∀ B ∈ stripSigs sc, InScope B)
    (hScope' : ∀ B ∈ stripSigs sc', InScope B)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block}
    (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - n) = some B) :
    ∃ i', i' + n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B := by
  have hVc  : ValidChain n (stripSigs sc)  := validChain_of_validSignedChainSched hVal
  have hVc' : ValidChain n (stripSigs sc') := validChain_of_validSignedChainSched hVal'
  have hTipIdx  : sTip.height  = (stripSigs sc ).length - 1 := hVc.1  (blockAt_getLast hTipS)
  have hTipIdx' : sTip'.height = (stripSigs sc').length - 1 := hVc'.1 (blockAt_getLast hTipS')
  -- the ancestor index k is also n-deep in the taller chain sc'
  set k : Nat := (stripSigs sc).length - 1 - n with hk
  have hkn' : k + n < (stripSigs sc').length := by omega
  obtain ⟨X, hX⟩ : ∃ X, blockAt? (stripSigs sc') k = some X := by
    unfold blockAt?
    exact ⟨(stripSigs sc')[k]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hBX : B = X :=
    sched_deep_block_agreement_of_length_on hn hUnf hBudget hVal hVal' hScope hScope'
      hFormed hFormed' hIds hHead hHead' ⟨sTip, hTipS, hRecent⟩ ⟨sTip', hTipS', hRecent'⟩
      hB hX (by omega) hkn'
  exact ⟨k, hkn', by rw [hBX]; exact hX⟩

theorem sched_recent_tip_ancestor_mem
    {n : Nat} (hn : 1 ≤ n) {schedule : Nat → Nat}
    {Sig sk pk : Type} {ops : SigOps Sig sk pk} {registry : KeyRegistry pk}
    {rented : ByzantineSlots} {Stolen : Nat → Nat → Prop}
    {honestSigned : Nat → Nat → Option Block} {now Δ : Nat} {G : Block}
    {Formed : Block → Prop}
    {sc sc' : SignedChain Sig}
    (hUnf : SchedUnforgeable n schedule ops registry rented Stolen honestSigned now Δ)
    (hBudget : ByzantineBounded n (badSched n schedule rented Stolen))
    (hVal  : validSignedChainSched n schedule ops registry sc  = true)
    (hVal' : validSignedChainSched n schedule ops registry sc' = true)
    (hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B)
    (hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B)
    (hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc'))
    (hHead  : blockAt? (stripSigs sc ) 0 = some G)
    (hHead' : blockAt? (stripSigs sc') 0 = some G)
    {sTip sTip' : Block}
    (hTipS  : (stripSigs sc ).getLast? = some sTip)
    (hTipS' : (stripSigs sc').getLast? = some sTip')
    (hRecent  : now ≤ sTip.slot  + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hLong  : n < (stripSigs sc ).length)
    (hLe : sTip.height ≤ sTip'.height)
    {B : Block}
    (hB : blockAt? (stripSigs sc) ((stripSigs sc).length - 1 - n) = some B) :
    ∃ i', i' + n < (stripSigs sc').length ∧ blockAt? (stripSigs sc') i' = some B :=
  sched_recent_tip_ancestor_mem_on hn hUnf hBudget hVal hVal'
    (fun _ _ => trivial) (fun _ _ => trivial)
    hFormed hFormed' hIds hHead hHead' hTipS hTipS' hRecent hRecent' hLong hLe hB

-- ===========================================================================
-- A retired-generation fork is stale
-- ===========================================================================

/-- **An old-generation tip is stale** — a rotated-out key is rule-dead at
recent slots, so old-key forks have old tips, and retired-key secrecy is not
required.

**Tip-only**: if an accepted scheduled chain's tip
declares an index at-or-below `J`, and every era-`≤ J` slot is more than `Δ`
old (`hEraOver`; for `schedule s = s / R` with `R ≥ 1` this is exactly "era
`J` ended more than `Δ` ago" — for a schedule that stops advancing it is
unsatisfiable, correctly: no staleness argument exists then), the tip **fails
the client's plain recency check**. Interior indices are irrelevant, so this
covers the realistic *hybrid* fork — an honest prefix (arbitrary indices)
extended with retired-generation keys: its TIP still declares a retired
generation. In particular it covers a fork built entirely from generations
`≤ J`. The rejection consumes NO corruption budget and no honesty assumption:
it is the pin (`rotated_key_dead_sched`) plus arithmetic — retired-key theft
never threatens a recent-tip client. What such theft still charges is only
the *historical* windows of the budget's retroactive reading (module doc). -/
theorem sched_oldkey_fork_stale {σ sk pk : Type} {n : Nat} {schedule : Nat → Nat}
    {ops : SigOps σ sk pk} {registry : KeyRegistry pk} {sc : SignedChain σ}
    {J now Δ : Nat}
    (hVal : validSignedChainSched n schedule ops registry sc = true)
    (hEraOver : ∀ s, schedule s ≤ J → s + Δ < now)
    {t : Block} (hTip : (stripSigs sc).getLast? = some t)
    (hJt : t.keyIndex ≤ J) :
    ¬ now ≤ t.slot + Δ := by
  intro hRec
  have htmem : t ∈ stripSigs sc := by
    have h := blockAt_getLast hTip
    unfold blockAt? at h
    exact List.mem_of_getElem? h
  obtain ⟨sb, hsbmem, hsbeq⟩ := List.mem_map.mp htmem
  have hpin := (rotated_key_dead_sched hVal hsbmem).2
  rw [hsbeq] at hpin
  have hgen : schedule t.slot ≤ J := le_trans hpin hJt
  have := hEraOver t.slot hgen
  omega

end MoltPetit.Model
