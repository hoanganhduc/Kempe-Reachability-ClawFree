import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto
import KempeClawFree.ProtectedNetworks
import KempeClawFree.MultipoleKempe

/-!
# Projection of Network Colorings

The triangle color pairs and the source orientation read from an arbitrary network coloring.
-/

open KempeClawFree.ProtectedNetworks
open KempeClawFree.MultipoleKempe
open KempeClawFree.ProtectedNetworks.Protected
namespace KempeClawFree.NetworkProjection.Protected.Projection

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator KempeClawFree.ProtectedSource
  KempeClawFree.ProtectedGates.Protected.Gates KempeClawFree.ProtectedNetworks.Protected.Network
  KempeClawFree.ProtectedNetworks.Protected.Network.Input Finset

open KempeClawFree.ProtectedGates.Gates (triangle side pendant input output)


open scoped Classical

variable {k : ℕ} (hk : 3 ≤ k) (I : Network.Input)

section Triangle

variable (c : (I.network hk).Edge → Fin k)

noncomputable def piSet (z : I.X.V) (j : Fin 3) : Finset (Fin k) :=
  {c (I.sideEdge hk z j), c (I.sideEdge hk z (j + 2))}

end Triangle

section ProjectionMap

variable (c : (I.network hk).Edge → Fin k)

def ConnectorEq (f : I.X.E) (i : Fin (I.wireLength f + 1)) : Prop :=
  c (I.connector hk f i false) = c (I.connector hk f i true)

noncomputable def project : I.X.Orientation := fun f =>
  !(slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
    ((I.gateEmb hk (I.endV f false)).restrict c))

end ProjectionMap

end KempeClawFree.NetworkProjection.Protected.Projection

