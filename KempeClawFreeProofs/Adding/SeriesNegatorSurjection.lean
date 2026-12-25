import KempeClawFreeProofs.Adding.SeriesNegatorBijection

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ}

theorem edgeToSeries_fromSeries (hk : 3 ≤ k) (e : (Model k).Edge) :
    edgeToSeries hk (edgeFromSeries hk e) = e := by
  rcases e with ⟨e, t⟩
  obtain ⟨x, rfl⟩ : ∃ x, e = clsEdge3 x := ⟨e.1.2, edge3_eq e⟩
  rcases t with i | ⟨i, b⟩
  · have hi := i.isLt
    cases x <;> simp only [negatorSeriesCount, clsEdge3, reduceCtorEq, ↓reduceIte] at hi
    all_goals try
        (have hi0 : i = 0 := by
           apply Fin.ext
           change i.val = 0
           omega
         subst i
         rfl)
    all_goals dsimp only [edgeFromSeries, clsEdge3]
    all_goals simp only [reduceCtorEq, ↓reduceDIte]
    all_goals try (split_ifs <;> try omega)
    all_goals dsimp only [firstEdge, serialEdge, mkEdge, edgeToSeries]
    all_goals (split_ifs <;> try omega)
    all_goals try contradiction
    all_goals refine Sigma.ext (by rfl) ?_
    all_goals apply heq_of_eq
    all_goals apply congrArg Sum.inl
    all_goals apply Fin.ext
    all_goals first | rfl | (simp only [Fin.val_zero]; omega)
  · have hi := i.isLt
    cases x <;> simp only [negatorSeriesCount, clsEdge3, reduceCtorEq, ↓reduceIte] at hi
    all_goals try omega
    all_goals cases b
    all_goals dsimp only [edgeFromSeries, clsEdge3]
    all_goals simp only [reduceCtorEq, ↓reduceDIte]
    all_goals try (split_ifs <;> try omega)
    all_goals dsimp only [parallelEdge, mkEdge, edgeToSeries]
    all_goals (split_ifs <;> try omega)
    all_goals try contradiction
    all_goals refine Sigma.ext (by rfl) ?_
    all_goals apply heq_of_eq
    all_goals apply congrArg Sum.inr
    all_goals apply Prod.ext
    all_goals first
      | rfl
      | (apply Fin.ext; dsimp [cDigon, dDigon]; omega)

noncomputable def edgeEquiv (hk : 3 ≤ k) : (Retained hk).Edge ≃ (Model k).Edge where
  toFun := edgeToSeries hk
  invFun := edgeFromSeries hk
  left_inv := edgeFromSeries_toSeries hk
  right_inv := edgeToSeries_fromSeries hk

end KempeClawFreeProofs.Adding.NegatorSeries
