import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Claw-Free Graphs

A graph is *claw-free* if it has no induced subgraph isomorphic to the star $K_{1,3}$.
-/

namespace KempeClawFree.ClawFree

open SimpleGraph

/-- `G` has no induced copy of the claw `K_{1,3}`. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G

end KempeClawFree.ClawFree
