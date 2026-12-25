import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Protected.GateColouring
import KempeClawFreeProofs.Protected.ChainTools
import KempeClawFreeProofs.Three.CModel
import KempeClawFreeProofs.IsoMoves

/-!
# The Paths of the Nine Local Transitions

The setting for `lem:direct-gates`. For each of the nine transitions, a finite check
(`Certificate`) covers the color pair, the complete set of changed edges, and adjacency along an
explicit list. The checks are in the folder `KempeClawFreeProofs/Protected/DirectChecks`. By
properness and connectivity, the changed set is one Kempe chain, which is proved in
`KempeClawFreeProofs.Protected.DirectPaths`.
-/

namespace KempeClawFreeProofs.Protected.DirectPaths

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Protected.Three
  KempeClawFreeProofs.Protected.ChainTools
open KempeClawFreeProofs.Source (Slot State)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (andFamilyEdgeDecEq)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (andFamilyVertexDecEq)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (orFamilyVertexDecEq)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cAndGate)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGate)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateIso)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateEdgeDecEq)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateVertexDecEq)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cSlot)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cSigma)

theorem cSigma_apply (t : VertexType) (β : State) (e : (cGate t).Edge) :
    sigma (le_refl 3) t β ((cGateIso t).edgeEquiv e) = cSigma t β e := by
  cases t <;> rfl


theorem cSigma_restrict (t : VertexType) (β : State) :
    (cGateIso t).restrict (sigma (le_refl 3) t β) = cSigma t β := by
  cases t <;> rfl


theorem cSlot_apply (t : VertexType) (j : Slot) (b : Bool) :
    (cGateIso t).edgeEquiv (cSlot t j b) = slot (le_refl 3) t j b := by
  cases t
  · exact Subtype.ext (andSlot_val (le_refl 3) j b).symm
  · exact KempeClawFreeProofs.Three.corSlot_eq j (orCoord j b)


theorem cSigma_proper (t : VertexType) (β : State) (hβ : Allowed t β) :
    (cGate t).IsColouring 3 (cSigma t β) := by
  cases t
  · exact (cGateIso .and).toEmbedding.isColouring_restrict
      (sigma_isColouring (le_refl 3) .and β hβ)
  · exact (cGateIso .or).toEmbedding.isColouring_restrict
      (sigma_isColouring (le_refl 3) .or β hβ)


/- A raw negator edge of the AND gate is never dropped by its star-to-negator gluing. -/
export KempeClawFree.CanonicalColourings.Protected.DirectPaths (aNeg)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (aR2)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (oNeg)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (oT)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (Transition)
namespace Transition
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (and011_111 and100_101 and100_110 and101_111 and110_111 casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType ofNat ofNat_ctorIdx or001_011 or010_110 or011_010 or110_100 rec recOn)
end Transition

instance : Fintype Transition where
  elems := {.or001_011, .or011_010, .or010_110, .or110_100, .and011_111,
    .and100_110, .and101_111, .and100_101, .and110_111}
  complete r := by cases r <;> simp

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (pairLeft)
export KempeClawFree.CanonicalColourings.Protected.DirectPaths (pairRight)

theorem pair_ne (s : Slot) : pairLeft s ≠ pairRight s := by revert s; decide


theorem pair_avoid (s : Slot) : pairLeft s ≠ s ∧ pairRight s ≠ s := by revert s; decide


namespace Transition

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (kind)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (before)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (after)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (slot)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (source)
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (target)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (leftColour)
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (rightColour)

/- The list starts after the changing second slot edge. -/
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (tail)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Transition (route)

end Transition

/- A finite list with an adjacency check on every consecutive pair. -/
export KempeClawFree.CanonicalColourings.Protected.DirectPaths (Follows)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (decidableFollows)

theorem reachable_of_follows {E : Type*} {H : SimpleGraph E} {x : E} {xs : List E}
    (h : Follows H.Adj x xs) {z : E} (hz : z ∈ x :: xs) : H.Reachable x z := by
  induction xs generalizing x with
  | nil =>
    have hx : z = x := by simpa using hz
    subst hx
    exact SimpleGraph.Reachable.refl _
  | cons y ys ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact SimpleGraph.Reachable.refl _
    · exact h.1.reachable.trans (ih h.2 hz)


export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateIncidentDecidable)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateShareDecidable)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (cGateTwoColourDecidable)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (Certificate)
namespace Certificate
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.Certificate (after_allowed before_allowed casesOn colours_ne follows mk rec recOn related slots support)
end Certificate

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (relatedDecidable)

/- A legal local transition changes exactly one specified bit. -/
export KempeClawFree.CanonicalColourings.Protected.DirectPaths (IsTransition)

export KempeClawFree.CanonicalColourings.Protected.DirectPaths (transitionDecidable)


end KempeClawFreeProofs.Protected.DirectPaths

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Protected.DirectPaths
export KempeClawFreeProofs.Protected.DirectPaths (cSigma_apply cSigma_restrict cSlot_apply cSigma_proper pair_ne pair_avoid reachable_of_follows)
end KempeClawFree.CanonicalColourings.Protected.DirectPaths
