import KempeClawFreeProofs.Protected.Source.SimpleAdapter
import KempeClawFreeProofs.Protected.Source.OR2009
import KempeClawFreeProofs.Protected.Source.Tait

/-! # Preparing an Ordinary Source for the Protected Target Construction

The graph and the encoder below compose the passage from a simple constraint graph to a graph with
named edges (`SimpleAdapter`), the replacement of the OR vertices (`OR2009`) and the Tait
construction (`Tait`). Protection and a Tait coloring are proved for the result and are not
assumptions on `X`. The definitions are noncomputable.
-/

namespace KempeClawFreeProofs.Protected.Source.PreparedSource

open KempeClawFree.ConstraintLogic

noncomputable section
variable (X : ConstraintGraph) (hX : X.IsCubicAndOr)

/-- The graph after the explicit protected-OR replacement. -/
abbrev protectedGraph : Graph := OR2009.graph (SimpleAdapter.graph X hX)

private theorem protectedGraph_loopless : (protectedGraph X hX).Loopless :=
  OR2009.loopless_graph (SimpleAdapter.graph X hX) (SimpleAdapter.loopless X hX)

/-- The fixed pairing used by the explicit Tait construction. -/
def pairing : Tait.PortPairing (protectedGraph X hX) :=
  Tait.pairing (protectedGraph X hX) (protectedGraph_loopless X hX)

/-- The named final prepared source, chosen independently of endpoint configurations. -/
abbrev graph : Graph := Tait.tGraph (protectedGraph X hX) (pairing X hX)

def tait : (graph X hX).TaitColouring :=
  Tait.suppliedTait (protectedGraph X hX) (pairing X hX) (protectedGraph_loopless X hX)

/-- The legal configuration of the prepared source for a legal configuration of `X`. -/
def encode (x : X.LegalConfiguration) : (graph X hX).LegalConfiguration :=
  (Tait.reduction (protectedGraph X hX) (pairing X hX) (protectedGraph_loopless X hX)).up
    (OR2009.up (SimpleAdapter.graph X hX) (SimpleAdapter.configEquiv X hX x))

theorem reachable_iff (x y : X.LegalConfiguration) :
    X.Reachable x y ↔ (graph X hX).Reachable (encode X hX x) (encode X hX y) :=
  (SimpleAdapter.reachable_iff X hX x y).trans
    ((OR2009.reachable_iff (SimpleAdapter.graph X hX) (SimpleAdapter.loopless X hX) _ _).trans
      ((Tait.reduction (protectedGraph X hX) (pairing X hX)
        (protectedGraph_loopless X hX)).reachable_iff _ _))

theorem loopless : (graph X hX).Loopless :=
  Tait.loopless_tGraph (protectedGraph X hX) (pairing X hX) (protectedGraph_loopless X hX)

theorem connected : (graph X hX).Connected :=
  Tait.connected_tGraph (protectedGraph X hX) (pairing X hX)
    (OR2009.connected_graph (SimpleAdapter.graph X hX) (SimpleAdapter.connected X hX))

theorem isProtected : (graph X hX).Protected :=
  Tait.protected_tGraph (protectedGraph X hX) (pairing X hX)
    (OR2009.protected_graph (SimpleAdapter.graph X hX))

theorem card_vertex_le : Nat.card (graph X hX).V ≤ 130 * Nat.card X.V := by
  have ht := Tait.card_vertex_le (protectedGraph X hX) (pairing X hX)
  have ho := OR2009.card_vertex_le (SimpleAdapter.graph X hX)
  rw [SimpleAdapter.card_vertex] at ho
  have ho' : Nat.card (protectedGraph X hX).V ≤ 13 * Nat.card X.V := ho
  exact ht.trans (by omega)


include hX in
/--
The passage to named edges, the replacement of the OR vertices and the Tait construction together:
the new source graph is loopless, connected and protected, has a Tait coloring and at most 130 times
as many vertices, and reachability is preserved in both directions.
-/
theorem prepare_ordinary :
    ∃ (Y : Graph) (_τ : Y.TaitColouring)
      (enc : X.LegalConfiguration → Y.LegalConfiguration),
      Y.Loopless ∧ Y.Connected ∧ Y.Protected ∧ Nat.card Y.V ≤ 130 * Nat.card X.V ∧
      ∀ x y, X.Reachable x y ↔ Y.Reachable (enc x) (enc y) :=
  ⟨graph X hX, tait X hX, encode X hX, loopless X hX, connected X hX,
    isProtected X hX, card_vertex_le X hX, reachable_iff X hX⟩

end
end KempeClawFreeProofs.Protected.Source.PreparedSource
