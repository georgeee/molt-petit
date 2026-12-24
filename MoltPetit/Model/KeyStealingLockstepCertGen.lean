import MoltPetit.Model.KeyStealingLockstepCert
import MoltPetit.Model.KeyStealingLockstepGen

/-!
# Mode 3 certificates under the per-generation census

The statement of `lockstepGen_recent_certified_suffix_agreement` is pinned in
`Molt/AxiomsLockstepCertGen.lean`. It is `lockstep_recent_certified_suffix_agreement`
with the cumulative package `LockstepPackage` replaced by the per-generation
`LockstepPackageGen`, at confirmation depth `2n` as in
`lockstepGen_recent_tip_ancestor_agreement`.
-/

namespace MoltPetit.Model

/-- Scoped form of `lockstepGen_recent_certified_suffix_agreement`. -/
theorem lockstepGen_recent_certified_suffix_agreement_on
    {InScope : Block → Prop}
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    (hP : LockstepPackageGenOn InScope n rosterGen ops registry rented Stolen honestSigned now Δ)
    {Occurred : Block → Prop}
    (hHash : SignedHashInjective (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G)
    (hScope : ∀ B, Occurred B → Formed B → InScope B)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + 2 * n < (s₁ :: srest).length)
    (hDeep' : i' + 2 * n < (s₁' :: srest').length) :
    B = B' := by
  obtain ⟨c, hV, hLock, _, hLen, hCov, _, _⟩ :=
    groundedCertLock_suffix_history hn hcl hTipS hLink hLinks hDense hLockS hSigned
  obtain ⟨c', hV', hLock', _, hLen', hCov', _, _⟩ :=
    groundedCertLock_suffix_history hn hcl' hTipS' hLink' hLinks' hDense' hLockS' hSigned'
  obtain ⟨sc, hstrip, hsigs⟩ :=
    exists_signedChain_of_covered (Sig := Sig) fun B hB => (hCov B hB).2.1
  obtain ⟨sc', hstrip', hsigs'⟩ :=
    exists_signedChain_of_covered (Sig := Sig) fun B hB => (hCov' B hB).2.1
  have hValL : validSignedChainLock n ops registry sc = true := by
    rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨hsigs, ?_⟩, ?_⟩
    · rw [validChainK, Bool.and_eq_true]
      exact ⟨by rw [hstrip]; exact hV, keyMonoOk_of_lockstepOk (by rw [hstrip]; exact hLock)⟩
    · rw [hstrip]; exact hLock
  have hValL' : validSignedChainLock n ops registry sc' = true := by
    rw [validSignedChainLock, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨hsigs', ?_⟩, ?_⟩
    · rw [validChainK, Bool.and_eq_true]
      exact ⟨by rw [hstrip']; exact hV', keyMonoOk_of_lockstepOk (by rw [hstrip']; exact hLock')⟩
    · rw [hstrip']; exact hLock'
  have hfullTip : (stripSigs sc).getLast? = some sTip := by
    rw [hstrip, List.getLast?_append, hTipS]; rfl
  have hfullTip' : (stripSigs sc').getLast? = some sTip' := by
    rw [hstrip', List.getLast?_append, hTipS']; rfl
  have hFormed : ∀ B ∈ stripSigs sc, B ≠ G → Formed B := fun B hB _ =>
    (hCov B (by rw [← hstrip]; exact hB)).2.2
  have hFormed' : ∀ B ∈ stripSigs sc', B ≠ G → Formed B := fun B hB _ =>
    (hCov' B (by rw [← hstrip']; exact hB)).2.2
  have hSc : ∀ B ∈ stripSigs sc, InScope B := fun B hB =>
    let hc := hCov B (hstrip ▸ hB); hScope B hc.1 hc.2.2
  have hSc' : ∀ B ∈ stripSigs sc', InScope B := fun B hB =>
    let hc := hCov' B (hstrip' ▸ hB); hScope B hc.1 hc.2.2
  have hIds : ChainsIdInjective (stripSigs sc) (stripSigs sc') :=
    chainsIdInjective_of_signedHashInjective hHash
      (fun b hb => Or.inr (hCov b (by rw [← hstrip]; exact hb)))
      (fun b hb => Or.inr (hCov' b (by rw [← hstrip']; exact hb)))
  have hBfull : blockAt? (stripSigs sc) (c.length + i) = some B := by
    rw [hstrip]
    unfold blockAt? at hB ⊢
    rw [List.getElem?_append_right (by omega)]
    simpa using hB
  have hB'full : blockAt? (stripSigs sc') (c'.length + i') = some B' := by
    rw [hstrip']
    unfold blockAt? at hB' ⊢
    rw [List.getElem?_append_right (by omega)]
    simpa using hB'
  have hkEq : c'.length + i' = c.length + i := by omega
  rw [hkEq] at hB'full
  rcases Nat.le_total sTip.slot sTip'.slot with hle | hle
  · obtain ⟨P, hPc, hPc'⟩ :=
      lockstepGen_shared_prefix_deep_on hn hP hValL hValL' hSc hSc' hFormed hFormed' hIds
        hfullTip hfullTip' hRecent hRecent' hle hBfull (k := c.length + i)
        (by rw [hstrip, List.length_append]; omega)
    rw [hBfull] at hPc
    rw [hB'full] at hPc'
    rw [Option.some.inj hPc, Option.some.inj hPc']
  · obtain ⟨P, hPc', hPc⟩ :=
      lockstepGen_shared_prefix_deep_on hn hP hValL' hValL hSc' hSc hFormed' hFormed hIds.symm
        hfullTip' hfullTip hRecent' hRecent hle hB'full (k := c.length + i)
        (by rw [hstrip', List.length_append]; omega)
    rw [hBfull] at hPc
    rw [hB'full] at hPc'
    rw [Option.some.inj hPc, Option.some.inj hPc']

/-- **Certificate-level mode-3 safety under the per-generation census.** -/
theorem lockstepGen_recent_certified_suffix_agreement
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    {Occurred : Block → Prop}
    (hP : LockstepPackageGenOn (fun B => Occurred B ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    (hHash : SignedHashInjective (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G)
    {cl cl' : CertClaim} {g g' : Nat}
    (hcl : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl g)
    (hcl' : GroundedCertLock n (fun B => Occurred B ∧ SignedFormed n ops registry Formed B) G cl' g')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, Occurred B ∧ SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', Occurred B ∧ SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    {i i' : Nat} {B B' : Block}
    (hB : blockAt? (s₁ :: srest) i = some B)
    (hB' : blockAt? (s₁' :: srest') i' = some B')
    (hHeight : cl.tipHeight + 1 + i = cl'.tipHeight + 1 + i')
    (hDeep : i + 2 * n < (s₁ :: srest).length)
    (hDeep' : i' + 2 * n < (s₁' :: srest').length) :
    B = B' :=
  lockstepGen_recent_certified_suffix_agreement_on hn hP hHash
    (fun _ hO hF => ⟨hO, hF⟩) hcl hcl' hTipS hTipS'
    hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' hB hB' hHeight hDeep hDeep'

/-- Scoped form of `lockstepGen_recent_certified_history_agreement`. -/
theorem lockstepGen_recent_certified_history_agreement_on
    {InScope : Block → Prop}
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    (hP : LockstepPackageGenOn InScope n rosterGen ops registry rented Stolen honestSigned now Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    {c : Chain} (hc : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl g c)
    {c' : Chain} (hc' : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl' g' c')
    {s₁ s₁' : Block} {srest srest' : Chain} {sTip sTip' : Block}
    (hScope : ∀ B ∈ c ++ s₁ :: srest, InScope B)
    (hScope' : ∀ B ∈ c' ++ s₁' :: srest', InScope B)
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest'))
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  obtain ⟨sc, hstrip, hValL, hHead, hfullTip, hLen, _, _, hFormed⟩ :=
    groundedHistoryLock_signedChain hn hc hTipS hLink hLinks hDense hLockS hSigned
  obtain ⟨sc', hstrip', hValL', hHead', hfullTip', hLen', _, _, hFormed'⟩ :=
    groundedHistoryLock_signedChain hn hc' hTipS' hLink' hLinks' hDense' hLockS' hSigned'
  have hSc : ∀ B ∈ stripSigs sc, InScope B := fun B hB => hScope B (hstrip ▸ hB)
  have hSc' : ∀ B ∈ stripSigs sc', InScope B := fun B hB => hScope' B (hstrip' ▸ hB)
  have hIds' : ChainsIdInjective (stripSigs sc) (stripSigs sc') := by
    rw [hstrip, hstrip']; exact hIds
  have hk : k < (stripSigs sc).length := by rw [hstrip]; omega
  have hk' : k < (stripSigs sc').length := by rw [hstrip']; omega
  obtain ⟨B, hB⟩ : ∃ B, blockAt? (stripSigs sc) k = some B :=
    ⟨(stripSigs sc)[k]'hk, List.getElem?_eq_getElem hk⟩
  obtain ⟨B', hB'⟩ : ∃ B', blockAt? (stripSigs sc') k = some B' :=
    ⟨(stripSigs sc')[k]'hk', List.getElem?_eq_getElem hk'⟩
  have heq : B = B' := by
    rcases Nat.le_total sTip.slot sTip'.slot with hle | hle
    · obtain ⟨P, hPc, hPc'⟩ :=
        lockstepGen_shared_prefix_deep_on hn hP hValL hValL' hSc hSc' hFormed hFormed' hIds'
          hfullTip hfullTip' hRecent hRecent' hle hB (k := k)
          (by rw [hstrip]; exact hDeep)
      rw [hB] at hPc
      rw [hB'] at hPc'
      obtain rfl := Option.some.inj hPc
      obtain rfl := Option.some.inj hPc'
      rfl
    · obtain ⟨P, hPc', hPc⟩ :=
        lockstepGen_shared_prefix_deep_on hn hP hValL' hValL hSc' hSc hFormed' hFormed hIds'.symm
          hfullTip' hfullTip hRecent' hRecent hle hB' (k := k)
          (by rw [hstrip']; exact hDeep')
      rw [hB] at hPc
      rw [hB'] at hPc'
      obtain rfl := Option.some.inj hPc
      obtain rfl := Option.some.inj hPc'
      rfl
  rw [hstrip] at hB
  rw [hstrip'] at hB'
  rw [hB, hB', heq]

/-- Paper: cited in sec:rotation. Like `lockstepGen_recent_certified_suffix_agreement`,
but for any histories behind the two certificates: every block at least 2 * n
below the tip of the full chain, certified prefix included. -/
theorem lockstepGen_recent_certified_history_agreement
    {n : Nat} (hn : 1 ≤ n) {rosterGen : Nat → Nat} {Sig sk pk : Type}
    {ops : SigOps Sig sk pk} {registry : KeyRegistry pk} {rented : ByzantineSlots}
    {Stolen : Nat → Nat → Prop} {honestSigned : Nat → Nat → Option Block}
    {now Δ : Nat} {G : Block} {Formed : Block → Prop}
    {c c' : Chain} {s₁ s₁' : Block} {srest srest' : Chain}
    (hP : LockstepPackageGenOn (fun B => (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B)
      n rosterGen ops registry rented Stolen honestSigned now Δ)
    {cl cl' : CertClaim} {g g' : Nat}
    (hc : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl g c)
    (hc' : GroundedHistoryLock n (SignedFormed n ops registry Formed) G cl' g' c')
    {sTip sTip' : Block}
    (hTipS : (s₁ :: srest).getLast? = some sTip)
    (hTipS' : (s₁' :: srest').getLast? = some sTip')
    (hLink : s₁.height = cl.tipHeight + 1 ∧ cl.tipSlot < s₁.slot ∧ s₁.prev = some cl.tipId)
    (hLinks : linksOk (s₁ :: srest) = true)
    (hDense : ∀ u : Nat, (cl.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip.slot + 1 → quorum n ≤ windowCount (cl.tail ++ s₁ :: srest) u n)
    (hLockS : lockstepFrom n cl.tipSlot g (s₁ :: srest) = true)
    (hSigned : ∀ B ∈ s₁ :: srest, SignedFormed n ops registry Formed B)
    (hLink' : s₁'.height = cl'.tipHeight + 1 ∧ cl'.tipSlot < s₁'.slot ∧
        s₁'.prev = some cl'.tipId)
    (hLinks' : linksOk (s₁' :: srest') = true)
    (hDense' : ∀ u : Nat, (cl'.tipSlot : Int) + 2 - n ≤ (u : Int) →
      u + n ≤ sTip'.slot + 1 → quorum n ≤ windowCount (cl'.tail ++ s₁' :: srest') u n)
    (hLockS' : lockstepFrom n cl'.tipSlot g' (s₁' :: srest') = true)
    (hSigned' : ∀ B ∈ s₁' :: srest', SignedFormed n ops registry Formed B)
    (hRecent : now ≤ sTip.slot + Δ)
    (hRecent' : now ≤ sTip'.slot + Δ)
    (hIds : ChainsIdInjective (c ++ s₁ :: srest) (c' ++ s₁' :: srest'))
    {k : Nat}
    (hDeep : k + 2 * n < (c ++ s₁ :: srest).length)
    (hDeep' : k + 2 * n < (c' ++ s₁' :: srest').length) :
    blockAt? (c ++ s₁ :: srest) k = blockAt? (c' ++ s₁' :: srest') k := by
  have hSc : ∀ B ∈ c ++ s₁ :: srest, (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B :=
    fun B hB => ⟨Or.inl hB, by
      rcases List.mem_append.mp hB with hBc | hBs
      · exact (hc.signed B hBc).2
      · exact (hSigned B hBs).2⟩
  have hSc' : ∀ B ∈ c' ++ s₁' :: srest', (B ∈ c ++ s₁ :: srest ∨ B ∈ c' ++ s₁' :: srest') ∧ Formed B :=
    fun B hB => ⟨Or.inr hB, by
      rcases List.mem_append.mp hB with hBc | hBs
      · exact (hc'.signed B hBc).2
      · exact (hSigned' B hBs).2⟩
  exact lockstepGen_recent_certified_history_agreement_on hn hP hc hc' hSc hSc'
    hTipS hTipS' hLink hLinks hDense hLockS hSigned hLink' hLinks' hDense' hLockS' hSigned'
    hRecent hRecent' hIds hDeep hDeep'

end MoltPetit.Model
