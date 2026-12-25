import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Three.CGlue
import KempeClawFreeProofs.Three.W3

/-!
# A Computable Copy of the OR Gate with Three Colors

The slot edges of `orGate` are built through `Pairing.emb` and are therefore noncomputable.
`KempeClawFree.CanonicalColourings.Three` defines a computable copy `corGate` of the OR gate for
`k = 3`, with the isomorphism `corGateIso` to `orGate le_rfl`, the slot edges `corSlot` and the
residual edge `corGateDangling`. This module shows that `corSlot` agrees with `orSlot le_rfl`
(`corSlot_eq`).
-/

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Gates KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Source (Slot)

export KempeClawFree.CanonicalColourings.Three (instDecidableEqOrFamilyEdge)

/- The computable copy of the OR gate (`k = 3`). -/
export KempeClawFree.CanonicalColourings.Three (corGate)

/- The isomorphism from the computable OR gate to the OR gate. -/
export KempeClawFree.CanonicalColourings.Three (corGateIso)

/-! ## The Slot and Residual Edges of the Computable OR Gate -/

/- The slot edges of the computable OR gate, as their raw (unpaired) edges of `orFamily 3`. -/
export KempeClawFree.CanonicalColourings.Three (corSlot)

/- The residual edge `e(T)` of the computable OR gate, as its raw edge of `orFamily 3`. -/
export KempeClawFree.CanonicalColourings.Three (corGateDangling)

/-- `corSlot` agrees with `orSlot`, as elements of the same edge type. -/
theorem corSlot_eq (j : Slot) (b : Bool) : corSlot j b = orSlot (le_rfl : 3 ≤ 3) j b :=
  Subtype.ext (orSlot_val le_rfl j b).symm

export KempeClawFree.CanonicalColourings.Three (instDecidableEqCorGateEdge)

end KempeClawFreeProofs.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Three
export KempeClawFreeProofs.Three (corSlot_eq)
end KempeClawFree.CanonicalColourings.Three
