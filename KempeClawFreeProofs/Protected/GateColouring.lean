import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Protected.Gates
import KempeClawFreeProofs.Three.GateColouring

/-! # Canonical Gate Colorings for the Nine Protected-Source Transitions -/

namespace KempeClawFreeProofs.Protected.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
open KempeClawFreeProofs.Source (Slot State IsLegalState)
open KempeClawFreeProofs.Gates (OrIdx orFamily orPairs orNegEmb)
open KempeClawFreeProofs.Three (third missing w3Colouring w3Colouring_isColouring
  starColouring starColouring_isColouring ne_third vec_apply)

/- The local states used by the encoder. Protection is justified globally in the source. -/
export KempeClawFree.CanonicalColourings.Protected.Three (Allowed)

export KempeClawFree.CanonicalColourings.Protected.Three (allowedDecidable)

export KempeClawFree.CanonicalColourings.Protected.Three (slotSecond)

export KempeClawFree.CanonicalColourings.Protected.Three (slotColour)

theorem slot_rule_bit (t : VertexType) (j : Slot) (bit : Bool) :
    xor (decide (gamma t j = slotSecond t j bit)) (pBit t j) = bit := by
  cases t <;> revert j bit <;> decide


export KempeClawFree.CanonicalColourings.Protected.Three (orRow)

export KempeClawFree.CanonicalColourings.Protected.Three (orRing)

/- Physical output coordinates, before the logical order reversal at slot zero. -/
export KempeClawFree.CanonicalColourings.Protected.Three (orOutput)

theorem orCoord_involutive (j : Slot) (b : Bool) : orCoord j (orCoord j b) = b := by
  by_cases h : j = 0 <;> simp [orCoord, h]


theorem or_check (b0 b1 b2 : Bool) (h : Allowed .or ![b0, b1, b2]) :
    (∀ j : Slot, orRow b0 b1 b2 j.castSucc = orRow b0 b1 b2 j.succ ↔
      orOutput ![b0, b1, b2] j false ≠ orOutput ![b0, b1, b2] j true) ∧
    orRow b0 b1 b2 0 ≠ orRow b0 b1 b2 3 := by
  revert b0 b1 b2
  decide


export KempeClawFree.CanonicalColourings.Protected.Three (orComp)

theorem orComp_output (hk : 3 ≤ 3) (β : State) (j : Slot) (b : Bool) :
    orComp β (.inl j) (KempeClawFreeProofs.Gates.output hk b) = orOutput β j b := by
  cases b <;> rfl


export KempeClawFree.CanonicalColourings.Protected.Three (andD)
export KempeClawFree.CanonicalColourings.Protected.Three (andB1)
export KempeClawFree.CanonicalColourings.Protected.Three (andR2)

export KempeClawFree.CanonicalColourings.Protected.Three (andComp)

theorem and_check (b0 b1 b2 : Bool) (h : IsLegalState .and ![b0, b1, b2]) :
    (2 = slotSecond .and 0 b0 ↔ slotSecond .and 1 b1 ≠ andD ![b0,b1,b2]) ∧
    (andD ![b0,b1,b2] = andB1 ![b0,b1,b2] ↔ 1 ≠ slotSecond .and 2 b2) ∧
    (andD ![b0,b1,b2] ≠ 0 ∧
      andD ![b0,b1,b2] ≠ missing (andD ![b0,b1,b2]) (andB1 ![b0,b1,b2]) 1 (slotSecond .and 2 b2) ∧
      0 ≠ missing (andD ![b0,b1,b2]) (andB1 ![b0,b1,b2]) 1 (slotSecond .and 2 b2)) ∧
    (andB1 ![b0,b1,b2] ≠ andR2 ![b0,b1,b2] ∧ andB1 ![b0,b1,b2] ≠ 2 ∧
      andR2 ![b0,b1,b2] ≠ 2) := by
  revert b0 b1 b2
  unfold IsLegalState
  decide


variable (hk : 3 ≤ 3)

theorem orComp_agree (β : State) :
    ∀ e r, (orPairs hk).toPairing.drop e = some r → orComp β e.1 e.2 = orComp β r.1 r.2 :=
  (orPairs hk).agree _ (by
    rintro (i | b)
    · fin_cases i <;> rfl
    · cases b <;> rfl)


theorem andComp_agree (β : State) :
    ∀ e r, (andPairs hk).toPairing.drop e = some r → andComp β e.1 e.2 = andComp β r.1 r.2 :=
  (andPairs hk).agree _ (by
    rintro (j | m)
    · fin_cases j <;> rfl
    · rfl)


export KempeClawFree.CanonicalColourings.Protected.Three (sigmaOr)

export KempeClawFree.CanonicalColourings.Protected.Three (sigmaAnd)

export KempeClawFree.CanonicalColourings.Protected.Three (sigma)

theorem sigmaOr_isColouring (β : State) (hβ : Allowed .or β) :
    (KempeClawFreeProofs.Gates.orGate hk).IsColouring 3 (sigmaOr hk β) := by
  have hvec : ![β 0, β 1, β 2] = β := funext (vec_apply β)
  have h := or_check (β 0) (β 1) (β 2) (by simpa only [hvec] using hβ)
  rw [hvec] at h
  refine (orPairs hk).toPairing.isColouring_colouring (orComp β) (orComp_agree hk β) ?_
  rintro (j | u)
  · exact w3Colouring_isColouring _ _ _ _ (h.1 j)
  · exact starColouring_isColouring ⟨h.2, ne_third h.2⟩


theorem sigmaAnd_isColouring (β : State) (hβ : IsLegalState .and β) :
    (andGate hk).IsColouring 3 (sigmaAnd hk β) := by
  have h := and_check (β 0) (β 1) (β 2) hβ
  refine (andPairs hk).toPairing.isColouring_colouring (andComp β) (andComp_agree hk β) ?_
  rintro (j | j)
  · fin_cases j
    · exact w3Colouring_isColouring _ _ _ _ h.1
    · exact w3Colouring_isColouring _ _ _ _ h.2.1
  · fin_cases j
    · exact starColouring_isColouring (by decide)
    · exact starColouring_isColouring h.2.2.1
    · exact starColouring_isColouring h.2.2.2


theorem sigma_isColouring (t : VertexType) (β : State) (hβ : Allowed t β) :
    (gate hk t).IsColouring 3 (sigma hk t β) := by
  cases t
  · exact sigmaAnd_isColouring hk β hβ.1
  · exact sigmaOr_isColouring hk β hβ


theorem sigmaAnd_slot (β : State) (j : Slot) (b : Bool) :
    sigmaAnd hk β (andSlot hk j b) = slotColour .and j (β j) b := by
  unfold sigmaAnd andSlot
  rw [(andPairs hk).toPairing.colouring_emb_emap (andComp β) (andComp_agree hk β)]
  fin_cases j <;> cases b <;> rfl


theorem sigmaOr_slot (β : State) (j : Slot) (b : Bool) :
    sigmaOr hk β (slot hk .or j b) = slotColour .or j (β j) b := by
  change sigmaOr hk β ((orNegEmb hk j).emap
    (KempeClawFreeProofs.Gates.output hk (orCoord j b))) = _
  unfold sigmaOr orNegEmb
  rw [(orPairs hk).toPairing.colouring_emb_emap (orComp β) (orComp_agree hk β)]
  rw [orComp_output]
  simp only [orOutput, orCoord_involutive]


theorem sigma_slot (t : VertexType) (β : State) (j : Slot) (b : Bool) :
    sigma hk t β (slot hk t j b) = slotColour t j (β j) b := by
  cases t
  · exact sigmaAnd_slot hk β j b
  · exact sigmaOr_slot hk β j b


theorem gateState_sigma (t : VertexType) (β : State) :
    gateState hk t (sigma hk t β) = β := by
  funext j
  unfold gateState slotBit
  rw [sigma_slot, sigma_slot]
  exact slot_rule_bit t j (β j)


theorem andNeg_restrict_sigma (β : State) (j : Fin 2) :
    (andNegEmb hk j).restrict (sigmaAnd hk β) = andComp β (.inl j) :=
  (andPairs hk).toPairing.restrict_colouring (andComp β) (andComp_agree hk β) (.inl j)


theorem orNeg_restrict_sigma (β : State) (j : Fin 3) :
    (orNegEmb hk j).restrict (sigmaOr hk β) = orComp β (.inl j) :=
  (orPairs hk).toPairing.restrict_colouring (orComp β) (orComp_agree hk β) (.inl j)


end KempeClawFreeProofs.Protected.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Protected.Three
export KempeClawFreeProofs.Protected.Three (slot_rule_bit orCoord_involutive or_check orComp_output and_check orComp_agree andComp_agree sigmaOr_isColouring sigmaAnd_isColouring sigma_isColouring sigmaAnd_slot sigmaOr_slot sigma_slot gateState_sigma andNeg_restrict_sigma orNeg_restrict_sigma)
end KempeClawFree.CanonicalColourings.Protected.Three
