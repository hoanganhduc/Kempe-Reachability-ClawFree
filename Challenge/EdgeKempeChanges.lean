import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edge-Kempe changes

This file repeats the definitions of an edge-Kempe chain, an edge-Kempe change and edge-Kempe
equivalence, with the same names and the same bodies as in `KempeClawFree/EdgeKempeChanges.lean`.
-/

namespace KempeClawFree.EdgeKempeChanges

variable {V : Type*} (G : SimpleGraph V) {k : ℕ}

/-- A proper `k`-edge-coloring of `G`, that is, a proper `k`-coloring of its line graph. -/
abbrev EdgeColouring (G : SimpleGraph V) (k : ℕ) := G.lineGraph.Coloring (Fin k)

/-- The subgraph of `G` formed by the edges of color `a` or `b`. -/
def twoColourEdges (φ : EdgeColouring G k) (a b : Fin k) : SimpleGraph V where
  Adj u w := ∃ h : G.Adj u w, φ ⟨s(u, w), h⟩ = a ∨ φ ⟨s(u, w), h⟩ = b
  symm := ⟨fun u w ⟨h, hc⟩ => ⟨h.symm, by
    have e : (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ := Subtype.ext Sym2.eq_swap
    rw [e]; exact hc⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v h⟩

/-- `S` is an edge-Kempe chain of `φ` for `{a, b}`: the edge set of the component, in the subgraph
formed by the edges of color `a` or `b`, that contains some edge of color `a` or `b`. -/
def IsEdgeKempeChain (φ : EdgeColouring G k) (a b : Fin k) (S : Set G.edgeSet) : Prop :=
  ∃ e₀ : G.edgeSet, (φ e₀ = a ∨ φ e₀ = b) ∧
    S = {e | (φ e = a ∨ φ e = b) ∧
      ∃ x ∈ (e : Sym2 V), ∃ y ∈ (e₀ : Sym2 V), (twoColourEdges G φ a b).Reachable y x}

/-- The map that exchanges the colors `a` and `b` on the set `S` of edges. -/
noncomputable def swapOn (f : G.edgeSet → Fin k) (a b : Fin k) (S : Set G.edgeSet)
    (e : G.edgeSet) : Fin k :=
  open Classical in if e ∈ S then Equiv.swap a b (f e) else f e

/-- `ψ` is obtained from `φ` by one edge-Kempe change. -/
def IsEdgeKempeChange (φ ψ : EdgeColouring G k) : Prop :=
  ∃ a b S, a ≠ b ∧ IsEdgeKempeChain G φ a b S ∧ ⇑ψ = swapOn G (⇑φ) a b S

/-- Edge-Kempe equivalence: a finite, possibly empty, sequence of edge-Kempe changes. -/
def EdgeKempeEquivalent : EdgeColouring G k → EdgeColouring G k → Prop :=
  Relation.ReflTransGen (IsEdgeKempeChange G)

end KempeClawFree.EdgeKempeChanges
