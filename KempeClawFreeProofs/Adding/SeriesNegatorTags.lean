import KempeClawFreeProofs.Adding.SeriesNegatorEdges

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ}

theorem vertex_tag (hk : 3 ≤ k) (v : (negator k).Vertex) :
    SeriesExpansion.vertex (vertexToSeries v) = (negatorCover hk).vertex v := by
  rcases v with ⟨J, v⟩ | j
  · by_cases hJ : J.val = 0
    · simp [vertexToSeries, hJ, SeriesExpansion.vertex, negatorCover, negVertex]
    · cases v <;> simp [vertexToSeries, hJ, SeriesExpansion.vertex, cDigon, dDigon,
        negatorCover, negVertex, digonCls]
  · rfl

theorem retained_raw_cases (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    e.val.2.val = 0 ∨ e.val.2.val = e.val.1.1.val := by
  rcases e with ⟨⟨⟨J, x⟩, r⟩, h⟩
  change r.val = 0 ∨ r.val = J.val
  have hr := r.isLt
  have hn : ¬ IsAddedRaw J x r.val := h
  cases x <;> simp [IsAddedRaw, Negator.mult,
    KempeClawFree.InvertingComponent.multiplicity] at hn hr <;>
    first | omega | (split_ifs at hr <;> omega)

theorem edge_over_tag (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    SeriesExpansion.overEdge (edgeToSeries hk e) = (negatorCover hk).overEdge e.val := by
  rcases e with ⟨⟨⟨J, x⟩, r⟩, h⟩
  have hn : ¬ IsAddedRaw J x r.val := h
  by_cases hJ : J.val = 0
  · simp [edgeToSeries, hJ, SeriesExpansion.overEdge, SeriesExpansion.segment,
      negatorCover, overCls]
  · cases x <;> simp only [IsAddedRaw] at hn
    all_goals try contradiction
    all_goals first
      | (have hr := r.isLt; simp [Negator.mult, hJ] at hr)
    all_goals dsimp only [edgeToSeries]
    all_goals rw [dite_eq_right hJ]
    all_goals simp [SeriesExpansion.overEdge, SeriesExpansion.segment,
      SeriesExpansion.parallel, negatorCover, overCls, hJ]

theorem edge_parallel_tag (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    SeriesExpansion.IsParallel (edgeToSeries hk e) ↔ (negatorCover hk).IsParallel e.val := by
  have hr := retained_raw_cases hk e
  rcases e with ⟨⟨⟨J, x⟩, r⟩, h⟩
  have hn : ¬ IsAddedRaw J x r.val := h
  change r.val = 0 ∨ r.val = J.val at hr
  by_cases hJ : J.val = 0
  · dsimp only [edgeToSeries]
    rw [dite_eq_left hJ]
    simp [hJ, SeriesExpansion.IsParallel, SeriesExpansion.segment,
      negatorCover, isParallelCls]
  · cases x <;> simp only [IsAddedRaw] at hn
    all_goals try contradiction
    all_goals first
      | (have hr' := r.isLt; simp [Negator.mult, hJ] at hr')
    all_goals dsimp only [edgeToSeries]
    all_goals rw [dite_eq_right hJ]
    all_goals simp [SeriesExpansion.IsParallel, SeriesExpansion.segment,
      SeriesExpansion.parallel, negatorCover, isParallelCls, hJ, hr]

theorem edge_first_tag (hk : 3 ≤ k) (e : (Retained hk).Edge)
    (hp : SeriesExpansion.IsParallel (edgeToSeries hk e)) :
    SeriesExpansion.IsFirst (edgeToSeries hk e) ↔ (negatorCover hk).IsFirst e.val := by
  have hp' := (edge_parallel_tag hk e).mp hp
  rcases e with ⟨⟨⟨J, x⟩, r⟩, h⟩
  obtain ⟨⟨hJ, hx⟩, hr⟩ := hp'
  rcases hx with rfl | rfl | rfl | rfl <;>
    dsimp only [edgeToSeries] <;> rw [dite_eq_right hJ] <;>
    simp [SeriesExpansion.IsFirst, SeriesExpansion.parallel, negatorCover]

end KempeClawFreeProofs.Adding.NegatorSeries
