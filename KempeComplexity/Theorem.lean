import KempeComplexity.Main
import KempeComplexity.Hardness.Hard

/-!
# The main theorem

**Theorem 1.1** (`thm:main` of *Kempe Reachability with `k ≥ 3` Colors Is `PSPACE`-Complete on
Claw-Free Graphs*). For every fixed `k ≥ 3`:

* Kempe Reachability with `k` colors is `PSPACE`-complete, even on line graphs of connected
  simple `k`-regular graphs;
* it is `PSPACE`-complete even on connected `(2k - 2)`-regular claw-free graphs;
* Edge-Kempe Reachability with `k` colors is `PSPACE`-complete, even on connected simple
  `k`-regular graphs.

The statement is `KempeComplexity.MainStatement` (`KempeComplexity.Defs`). Membership in `PSPACE`
is `kempeReachability_mem_PSPACE` and `edgeKempeReachability_mem_PSPACE`; hardness comes from TQBF
through the AND/OR NCL reduction of cslib-frontier and the reduction of the paper
(`KempeComplexity.Hardness`).
-/

namespace KempeComplexity

/-- **Theorem 1.1** (`thm:main`) of the paper, stated in `KempeComplexity/Defs.lean`. -/
theorem mainStatement : MainStatement := fun k hk =>
  mainTheorem_of_hard k (Hardness.kempeReachability_lineGraph_hard k hk)
    (Hardness.kempeReachability_clawFree_hard k hk) (Hardness.edgeKempeReachability_regular_hard k hk)

end KempeComplexity
