import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Claw-free graphs

This file repeats the definition of a claw-free graph, with the same name and the same body as in
`KempeClawFree/ClawFree.lean`.
-/

namespace KempeClawFree.ClawFree

open SimpleGraph

/-- `G` has no induced copy of the claw `K_{1,3}`. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G

end KempeClawFree.ClawFree
