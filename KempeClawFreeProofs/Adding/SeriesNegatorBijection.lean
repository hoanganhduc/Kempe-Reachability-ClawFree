import KempeClawFreeProofs.Adding.SeriesNegatorEdges

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ}

theorem edgeFromSeries_toSeries (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    edgeFromSeries hk (edgeToSeries hk e) = e := by
  rcases e with ⟨⟨⟨⟨j, hj⟩, x⟩, ⟨r, hr⟩⟩, hn⟩
  have hn' : ¬ IsAddedRaw ⟨j, hj⟩ x r := hn
  by_cases hJ : j = 0
  · subst j
    have hr0 : r = 0 := (nc_not_isAdded_zero_iff rfl x ⟨r, hr⟩).mp hn
    subst r
    apply Subtype.ext
    apply edge_ext
    · cases x <;>
        simp [edgeToSeries, edgeFromSeries, firstEdge, serialEdge,
          SeriesExpansion.segment, clsEdge3, mkEdge]
    · cases x <;>
        simp [edgeToSeries, edgeFromSeries, firstEdge, serialEdge,
          SeriesExpansion.segment, clsEdge3, mkEdge]
  · have hraw : r = 0 ∨ r = j := by
      have hr' := hr
      cases x <;> simp [IsAddedRaw, Negator.mult,
        KempeClawFree.InvertingComponent.multiplicity, hJ] at hn' hr' <;> omega
    rcases hraw with rfl | rfl <;> cases x <;>
      simp only [IsAddedRaw] at hn'
    all_goals try contradiction
    all_goals try { have hr' := hr; simp [Negator.mult,
      KempeClawFree.InvertingComponent.multiplicity, hJ] at hr'; omega }
    all_goals try { simp [mult, hJ] at hr }
    all_goals dsimp only [edgeToSeries]
    all_goals rw [dite_eq_right hJ]
    all_goals dsimp only [edgeFromSeries, SeriesExpansion.segment, SeriesExpansion.parallel,
      clsEdge3, cDigon, dDigon, Fin.val_mk]
    all_goals simp only [reduceCtorEq, ↓reduceDIte]
    all_goals try (split_ifs <;> try omega)
    all_goals apply Subtype.ext
    all_goals apply edge_ext
    all_goals simp [serialEdge, parallelEdge, mkEdge,
      hJ, Nat.add_div, Fin.ext_iff]
    all_goals first | omega | (have hr' : r < 1 := hr; omega)


end KempeClawFreeProofs.Adding.NegatorSeries
