import KempeComplexity.Edge

/-!
# `thm:main` from its three hardness statements

The membership halves of `MainTheorem k` are proved (`kempeReachability_mem_PSPACE`,
`edgeKempeReachability_mem_PSPACE`). `mainTheorem_of_hard` records that `thm:main` follows from
the three hardness statements, which `KempeComplexity.Hardness.Hard` proves.
-/

open Cslib.Complexity

namespace KempeComplexity

/-- Both languages of `thm:main` are in `PSPACE`. -/
theorem membership (k : ℕ) :
    KempeReachability k ∈ PSPACE encInstance ∧ EdgeKempeReachability k ∈ PSPACE encInstance :=
  ⟨kempeReachability_mem_PSPACE k, edgeKempeReachability_mem_PSPACE k⟩

/-- **`thm:main` from the three hardness statements.** -/
theorem mainTheorem_of_hard (k : ℕ)
    (h₁ : PromisePSPACEHard encInstance
      ((PromiseProblem.ofSet (KempeReachability k)).restrict
        (LineGraphClass k ∩ VertexInstance k)))
    (h₂ : PromisePSPACEHard encInstance
      ((PromiseProblem.ofSet (KempeReachability k)).restrict
        (ClawFreeClass (2 * k - 2) ∩ VertexInstance k)))
    (h₃ : PromisePSPACEHard encInstance
      ((PromiseProblem.ofSet (EdgeKempeReachability k)).restrict
        (RegularClass k ∩ EdgeInstance k))) :
    MainTheorem k :=
  ⟨⟨kempeReachability_mem_PSPACE k, h₁⟩, ⟨kempeReachability_mem_PSPACE k, h₂⟩,
    ⟨edgeKempeReachability_mem_PSPACE k, h₃⟩⟩

end KempeComplexity
