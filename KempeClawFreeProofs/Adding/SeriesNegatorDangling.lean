import KempeClawFreeProofs.Adding.SeriesNegatorTags

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ}

theorem dangling_toSeries (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    (negator k).IsDangling e.val ↔ (Model k).IsDangling (edgeToSeries hk e) := by
  rcases e with ⟨⟨⟨J, x⟩, r⟩, hn⟩
  have hret : ¬ IsAddedRaw J x r.val := hn
  have hj := J.isLt
  have hr := r.isLt
  by_cases hJ : J.val = 0
  · cases x
    all_goals dsimp only [edgeToSeries]
    all_goals rw [dite_eq_left hJ]
    all_goals simp [Multipole.IsDangling, negator, secondEnd, classEnds,
      SeriesExpansion.ends, SeriesExpansion.segment, SeriesExpansion.after,
      clsEdge3, negatorSeriesCount, hJ]
  · cases x <;> simp only [IsAddedRaw] at hret
    all_goals try contradiction
    all_goals (simp [Negator.mult, hJ] at hr)
    all_goals dsimp only [edgeToSeries]
    all_goals rw [dite_eq_right hJ]
    all_goals simp [Multipole.IsDangling, negator, secondEnd, classEnds,
      SeriesExpansion.ends, SeriesExpansion.segment, SeriesExpansion.parallel,
      SeriesExpansion.after, clsEdge3, negatorSeriesCount, hJ]
    all_goals omega

end KempeClawFreeProofs.Adding.NegatorSeries
