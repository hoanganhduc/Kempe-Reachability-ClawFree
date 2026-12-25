import KempeClawFree.MultipoleOperations
import KempeClawFree.Multipoles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Multipoles: P-Related Colorings, Embeddings and Counting

General facts on the definition `Multipole` that the construction of `sec:construction` uses.
A multipole is represented by its internal vertices and its edges; a dangling edge has one end.

* Two colorings are *P-related* for a pair `P = {a, b}` of colors when they agree on every edge
  or exchange `a` and `b` there. The reverse implication of `thm:equivalence` only needs this
  relation between the colorings before and after an edge-Kempe change.
* An *embedding* of a multipole `F'` into a multipole `F` maps vertices and edges injectively,
  preserves and reflects incidence, and covers every edge at an image vertex. A coloring of `F`
  restricts along an embedding to a coloring of `F'`, and P-related pairs restrict to P-related
  pairs. Embeddings compose.
* At an internal vertex of a colored multipole of degree `k`, every color occurs on exactly one
  edge; hence two groups of edges at the vertex have complementary color sets.
* When the edges are given by multiple edges with multiplicities, the edges whose multiple edge
  satisfies a condition are counted by summing the multiplicities.
-/

namespace KempeClawFreeProofs.Multipole

open KempeClawFree.Multipoles Finset

variable {F F' F'' : Multipole} {k : ℕ}

/-! ## P-Related Colorings -/

/- The colorings `c` and `c'` are P-related for the pair `P = {a, b}`: on every edge they agree
or exchange the colors `a` and `b`. -/
export KempeClawFree.MultipoleOperations.Multipole (PRelated)

namespace PRelated
export KempeClawFree.MultipoleOperations.Multipole.PRelated (symm)
end PRelated

/-! ## Embeddings -/

/- An embedding of the multipole `F'` into the multipole `F`: injective maps of the vertices and
of the edges, such that an edge of `F'` is at a vertex exactly when its image is at the image
vertex, and every edge of `F` at an image vertex is the image of an edge of `F'`. A dangling edge
of `F'` may be attached to a vertex or identified with another edge in `F`. -/
export KempeClawFree.MultipoleOperations.Multipole (Embedding)
namespace Embedding
export KempeClawFree.MultipoleOperations.Multipole.Embedding (casesOn ctorIdx emap emap_injective exists_emap_eq incident_iff mk noConfusion noConfusionType rec recOn vmap vmap_injective)
end Embedding

namespace Embedding

variable (φ : Embedding F' F)

/- The restriction of a coloring of `F` to `F'` along the embedding. -/
export KempeClawFree.MultipoleOperations.Multipole.Embedding (restrict)

@[simp] theorem restrict_apply (c : F.Edge → Fin k) (e : F'.Edge) :
    φ.restrict c e = c (φ.emap e) := rfl


/-- The restriction of a coloring is a coloring. -/
theorem isColouring_restrict {c : F.Edge → Fin k} (hc : F.IsColouring k c) :
    F'.IsColouring k (φ.restrict c) := fun v e f he hf hef =>
  hc (φ.vmap v) (φ.emap e) (φ.emap f) ((φ.incident_iff v e).1 he) ((φ.incident_iff v f).1 hf)
    (fun h => hef (φ.emap_injective h))


/-- The restrictions of a P-related pair are P-related. -/
theorem pRelated_restrict {a b : Fin k} {c c' : F.Edge → Fin k} (h : PRelated a b c c') :
    PRelated a b (φ.restrict c) (φ.restrict c') := fun e => h (φ.emap e)


/- The composite of the embeddings `φ : F' → F` and `ψ : F → F''`. -/
export KempeClawFree.MultipoleOperations.Multipole.Embedding (comp)

/-- The edges of `F` at an image vertex are the images of the edges of `F'` at the vertex, so
the two vertices have the same number of edges. -/
theorem card_incident (v : F'.Vertex) :
    Nat.card {e // F.Incident (φ.vmap v) e} = Nat.card {e // F'.Incident v e} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun e : {e // F'.Incident v e} => ⟨φ.emap e.1, (φ.incident_iff v e.1).1 e.2⟩) ⟨?_, ?_⟩)).symm
  · intro e f hef
    exact Subtype.ext (φ.emap_injective (congrArg Subtype.val hef))
  · intro e
    obtain ⟨e', he'⟩ := φ.exists_emap_eq v e.1 e.2
    exact ⟨⟨e', (φ.incident_iff v e').2 (he' ▸ e.2)⟩, Subtype.ext he'⟩


end Embedding

/-! ## Colors at an Internal Vertex -/

/- At an internal vertex of a colored multipole of degree `k`, every color occurs on exactly
one edge. -/
export KempeClawFree.MultipoleOperations.Multipole (existsUnique_incident)

/-- Two groups of edges at an internal vertex have complementary color sets: a color occurs on
an edge at `v` in the group `P` exactly when it occurs on no edge at `v` outside `P`. -/
theorem exists_incident_and_iff_not (hF : F.IsOfDegree k) {c : F.Edge → Fin k}
    (hc : F.IsColouring k c) (v : F.Vertex) (P : F.Edge → Prop) (h : Fin k) :
    (∃ e, F.Incident v e ∧ P e ∧ c e = h) ↔ ¬ ∃ e, F.Incident v e ∧ ¬ P e ∧ c e = h := by
  obtain ⟨e₀, ⟨he₀, hc₀⟩, huniq⟩ := existsUnique_incident hF hc v h
  constructor
  · rintro ⟨e, he, hP, hce⟩ ⟨f, hf, hnP, hcf⟩
    rw [huniq e ⟨he, hce⟩] at hP
    rw [huniq f ⟨hf, hcf⟩] at hnP
    exact hnP hP
  · intro hn
    by_cases hP : P e₀
    · exact ⟨e₀, he₀, hP, hc₀⟩
    · exact absurd ⟨e₀, he₀, hP, hc₀⟩ hn


/-! ## Counting by Multiple Edges -/

/-- When the edges form the multiple edges `p` of multiplicities `μ p`, the number of edges whose
multiple edge satisfies `Q` is the sum of the multiplicities of the multiple edges satisfying
`Q`. -/
theorem card_subtype_sigma_fin {P : Type} [Fintype P] (μ : P → ℕ) (Q : P → Prop)
    [DecidablePred Q] :
    Nat.card {e : Σ p : P, Fin (μ p) // Q e.1} = ∑ p ∈ univ.filter Q, μ p := by
  rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun p => Fin (μ p)) Q), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype (univ.filter Q) (fun p => by simp) μ).symm


end KempeClawFreeProofs.Multipole

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.MultipoleOperations.Multipole.Embedding
export KempeClawFreeProofs.Multipole.Embedding (restrict_apply isColouring_restrict pRelated_restrict card_incident)
end KempeClawFree.MultipoleOperations.Multipole.Embedding

namespace KempeClawFree.MultipoleOperations.Multipole
export KempeClawFreeProofs.Multipole (exists_incident_and_iff_not card_subtype_sigma_fin)
end KempeClawFree.MultipoleOperations.Multipole
