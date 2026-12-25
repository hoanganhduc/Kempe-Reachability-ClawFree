import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Kempe changes

This file repeats the definitions of a Kempe chain, a Kempe change and Kempe equivalence, with the
same names and the same bodies as in `KempeClawFree/KempeChanges.lean`.
-/

namespace KempeClawFree.KempeChanges

variable {V : Type*} (G : SimpleGraph V) {k : ℕ}

/-- The subgraph of `G` induced by the vertices of color `a` or `b`, on all vertices of `G`;
vertices of other colors are isolated. -/
def twoColourSubgraph (c : G.Coloring (Fin k)) (a b : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (c u = a ∨ c u = b) ∧ (c v = a ∨ c v = b)
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- `S` is a Kempe chain of `c` for `{a, b}`: the vertex set of the component, in the subgraph
induced by the colors `a` and `b`, of some vertex colored `a` or `b`. -/
def IsKempeChain (c : G.Coloring (Fin k)) (a b : Fin k) (S : Set V) : Prop :=
  ∃ w, (c w = a ∨ c w = b) ∧ S = {v | (twoColourSubgraph G c a b).Reachable w v}

/-- The map that exchanges the colors `a` and `b` on the set `S` and keeps all other values. -/
noncomputable def swapOn (f : V → Fin k) (a b : Fin k) (S : Set V) (v : V) : Fin k :=
  open Classical in if v ∈ S then Equiv.swap a b (f v) else f v

/-- `d` is obtained from `c` by one Kempe change. -/
def IsKempeChange (c d : G.Coloring (Fin k)) : Prop :=
  ∃ a b S, a ≠ b ∧ IsKempeChain G c a b S ∧ ⇑d = swapOn (⇑c) a b S

/-- Kempe equivalence: a finite, possibly empty, sequence of Kempe changes. -/
def KempeEquivalent : G.Coloring (Fin k) → G.Coloring (Fin k) → Prop :=
  Relation.ReflTransGen (IsKempeChange G)

end KempeClawFree.KempeChanges
