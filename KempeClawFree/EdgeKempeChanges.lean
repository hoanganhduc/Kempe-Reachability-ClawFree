import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edge-Kempe Changes

Let $G$ be a graph.
A *proper $k$-edge-coloring* of $G$ gives distinct colors to any two edges with a common end;
these are exactly the proper $k$-colorings of the line graph $L(G)$, and we use that type.
For two distinct colors $a$ and $b$, an *edge-Kempe change* exchanges $a$ and $b$ on the edge set
of one component of the subgraph of $G$ formed by the edges colored $a$ or $b$.
Two proper $k$-edge-colorings $\varphi$ and $\varphi'$ satisfy $\varphi\sim_G\varphi'$ if $\varphi'$
is obtained from $\varphi$ by a finite, possibly empty, sequence of edge-Kempe changes.
The chain and move relations are defined on the edges of the original graph; the line graph is used
only to represent the type of proper edge-colorings.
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
