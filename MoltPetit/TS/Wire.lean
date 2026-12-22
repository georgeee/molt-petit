import MoltPetit.TS.StateBridge

/-!
# Wire-Format Reduction Lemmas for TypeScript (`MoltPetit`)

Proves that `MoltPetit.buildSignedChainFrom` always produces a `SignedChain`
satisfying `idsOk` and backward parent links, and reduces `validateDeployedWire`
and `validateDeployedStateWire` to `validateDeployed` and `validateDeployedState`
on the reconstructed `SignedChain` — with no premise about received ids.
-/

namespace MoltPetit.Model

/-- Backward parent-id linking on a TS `MoltPetit.Chain`, starting from `prevId`. -/
def TSWireChainLinks (prevId : MoltPetit.Hash) : MoltPetit.Chain → Prop
  | .nil => True
  | .cons _ _ prev id _ _ tail => prev = some prevId ∧ TSWireChainLinks id tail

/-- Every TS `SignedChain` reconstructed by `buildSignedChainFrom` automatically
passes `MoltPetit.idsOk` against `parentSig`, with no premise on received ids. -/
theorem ts_buildSignedChainFrom_idsOk (sigOps : MoltPetit.SigOps)
    (parentId : MoltPetit.Hash) (parentSig : MoltPetit.RawSignature)
    (wc : MoltPetit.WireSignedChain) :
    MoltPetit.idsOk sigOps parentSig
      (MoltPetit.buildSignedChainFrom sigOps parentId parentSig wc) = true := by
  induction wc generalizing parentId parentSig with
  | wnil => rfl
  | wcons slot height contentsHash keyIndex sig tail ih =>
    dsimp [MoltPetit.buildSignedChainFrom, MoltPetit.idsOk]
    simp only [beq_self_eq_true, Bool.true_and]
    exact ih _ sig

/-- Every TS `SignedChain` reconstructed by `buildSignedChainFrom` strips to a
chain whose `prev` pointers link backward from `parentId`. -/
theorem ts_buildSignedChainFrom_links (sigOps : MoltPetit.SigOps)
    (parentId : MoltPetit.Hash) (parentSig : MoltPetit.RawSignature)
    (wc : MoltPetit.WireSignedChain) :
    TSWireChainLinks parentId
      (MoltPetit.stripSigs (MoltPetit.buildSignedChainFrom sigOps parentId parentSig wc)) := by
  induction wc generalizing parentId parentSig with
  | wnil => trivial
  | wcons slot height contentsHash keyIndex sig tail ih =>
    dsimp [MoltPetit.buildSignedChainFrom, MoltPetit.stripSigs, TSWireChainLinks]
    exact ⟨rfl, ih _ sig⟩

theorem ts_validateDeployedWire_invalid (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps) :
    MoltPetit.validateDeployedWire n now delta lead sigOps certOps .winvalid = false := rfl

/-- Reduction of `validateDeployedWire` to `validateDeployed` on the reconstructed suffix. -/
theorem ts_validateDeployedWire_eq (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (cert : MoltPetit.RawCertificate) (suffix : MoltPetit.WireSignedChain) :
    MoltPetit.validateDeployedWire n now delta lead sigOps certOps (.wcc cert suffix) =
      MoltPetit.validateDeployed n now delta lead sigOps certOps
        (.cc cert (MoltPetit.buildSignedChainFrom sigOps
          (certOps.claim cert).tipId (certOps.tipSig cert) suffix)) := rfl

theorem ts_validateDeployedStateWire_invalid (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (stateOf : MoltPetit.RawCertificate → MoltPetit.CertState) :
    MoltPetit.validateDeployedStateWire n now delta lead sigOps certOps stateOf .winvalid = false := rfl

/-- Reduction of `validateDeployedStateWire` to `validateDeployedState` on the
reconstructed suffix. -/
theorem ts_validateDeployedStateWire_eq (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (stateOf : MoltPetit.RawCertificate → MoltPetit.CertState)
    (cert : MoltPetit.RawCertificate) (suffix : MoltPetit.WireSignedChain) :
    MoltPetit.validateDeployedStateWire n now delta lead sigOps certOps stateOf (.wcc cert suffix) =
      MoltPetit.validateDeployedState n now delta lead sigOps certOps stateOf
        (.cc cert (MoltPetit.buildSignedChainFrom sigOps
          (stateOf cert).tipId (certOps.tipSig cert) suffix)) := rfl

/-- Reduction of `validateDeployedStateWire` to `validateDeployed` via `claimOfState`. -/
theorem ts_validateDeployedStateWire_eq_deployed (n now delta lead : Int)
    (sigOps : MoltPetit.SigOps) (certOps : MoltPetit.CertOps)
    (stateOf : MoltPetit.RawCertificate → MoltPetit.CertState)
    (cert : MoltPetit.RawCertificate) (suffix : MoltPetit.WireSignedChain) :
    MoltPetit.validateDeployedStateWire n now delta lead sigOps certOps stateOf (.wcc cert suffix) =
      MoltPetit.validateDeployed n now delta lead sigOps
        { verify := certOps.verify
          claim := fun c => MoltPetit.claimOfState n (stateOf c)
          certFor := certOps.certFor
          tipSig := certOps.tipSig }
        (.cc cert (MoltPetit.buildSignedChainFrom sigOps
          (stateOf cert).tipId (certOps.tipSig cert) suffix)) := by
  rw [ts_validateDeployedStateWire_eq]
  exact ts_validate_deployed_state_eq n now delta lead sigOps certOps stateOf _

/-- Soundness of `validateDeployedWire` with no premise on received ids:
an accepted `WireCertifiedChain` is `.wcc cert suffix` whose reconstructed suffix
passes `validateDeployed`, `idsOk`, and `TSWireChainLinks`. -/
theorem ts_validateDeployedWire_sound {n now delta lead : Int}
    {sigOps : MoltPetit.SigOps} {certOps : MoltPetit.CertOps}
    {wcc : MoltPetit.WireCertifiedChain}
    (h : MoltPetit.validateDeployedWire n now delta lead sigOps certOps wcc = true) :
    ∃ cert suffix built,
      wcc = .wcc cert suffix ∧
      built = MoltPetit.buildSignedChainFrom sigOps
        (certOps.claim cert).tipId (certOps.tipSig cert) suffix ∧
      MoltPetit.validateDeployed n now delta lead sigOps certOps (.cc cert built) = true ∧
      MoltPetit.idsOk sigOps (certOps.tipSig cert) built = true ∧
      TSWireChainLinks (certOps.claim cert).tipId (MoltPetit.stripSigs built) := by
  cases wcc with
  | winvalid => simp [MoltPetit.validateDeployedWire] at h
  | wcc cert suffix =>
    refine ⟨cert, suffix, _, rfl, rfl, h, ?_, ?_⟩
    · exact ts_buildSignedChainFrom_idsOk sigOps (certOps.claim cert).tipId (certOps.tipSig cert) suffix
    · exact ts_buildSignedChainFrom_links sigOps (certOps.claim cert).tipId (certOps.tipSig cert) suffix

/-- Soundness of `validateDeployedStateWire` with no premise on received ids:
an accepted `WireCertifiedChain` is `.wcc cert suffix` whose reconstructed suffix
passes `validateDeployedState`, `idsOk`, and `TSWireChainLinks`. -/
theorem ts_validateDeployedStateWire_sound {n now delta lead : Int}
    {sigOps : MoltPetit.SigOps} {certOps : MoltPetit.CertOps}
    {stateOf : MoltPetit.RawCertificate → MoltPetit.CertState}
    {wcc : MoltPetit.WireCertifiedChain}
    (h : MoltPetit.validateDeployedStateWire n now delta lead sigOps certOps stateOf wcc = true) :
    ∃ cert suffix built,
      wcc = .wcc cert suffix ∧
      built = MoltPetit.buildSignedChainFrom sigOps
        (stateOf cert).tipId (certOps.tipSig cert) suffix ∧
      MoltPetit.validateDeployedState n now delta lead sigOps certOps stateOf (.cc cert built) = true ∧
      MoltPetit.idsOk sigOps (certOps.tipSig cert) built = true ∧
      TSWireChainLinks (stateOf cert).tipId (MoltPetit.stripSigs built) := by
  cases wcc with
  | winvalid => simp [MoltPetit.validateDeployedStateWire] at h
  | wcc cert suffix =>
    refine ⟨cert, suffix, _, rfl, rfl, h, ?_, ?_⟩
    · exact ts_buildSignedChainFrom_idsOk sigOps (stateOf cert).tipId (certOps.tipSig cert) suffix
    · exact ts_buildSignedChainFrom_links sigOps (stateOf cert).tipId (certOps.tipSig cert) suffix

end MoltPetit.Model
