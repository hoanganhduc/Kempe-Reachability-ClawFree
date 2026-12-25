import KempeClawFreeProofs.Adding.SeriesNegatorSurjection
import KempeClawFreeProofs.Adding.SeriesNegatorIncidence
import KempeClawFreeProofs.Adding.SeriesNegatorDangling

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Negator

namespace NegatorSeries

noncomputable def retainedIso {k : ℕ} (hk : 3 ≤ k) : Iso (Retained hk) (Model k) where
  vertexEquiv := vertexEquiv hk
  edgeEquiv := edgeEquiv hk
  incident_iff := incident_toSeries hk
  isDangling_iff := dangling_toSeries hk

end NegatorSeries

/-- The cover of the negator inserts digons in series into the two output edges of `W_3`: for every
inverting component after the first, three digons into `c` and one into `d`. -/
noncomputable def negatorSeriesWitness {k : ℕ} (hk : 3 ≤ k) :
    SeriesWitness (negatorCover hk) (negatorSeriesCount k) where
  iso := (NegatorSeries.retainedIso hk).symm
  vertex_eq := by
    intro v
    change (negatorCover hk).vertex ((NegatorSeries.vertexEquiv hk).symm v) = _
    have h := NegatorSeries.vertex_tag hk ((NegatorSeries.vertexEquiv hk).symm v)
    have hv : NegatorSeries.vertexToSeries ((NegatorSeries.vertexEquiv hk).symm v) = v :=
      (NegatorSeries.vertexEquiv hk).apply_symm_apply v
    rw [hv] at h
    exact h.symm
  overEdge_eq := by
    intro e
    change (negatorCover hk).overEdge ((NegatorSeries.edgeEquiv hk).symm e).val = _
    have h := NegatorSeries.edge_over_tag hk ((NegatorSeries.edgeEquiv hk).symm e)
    have he : NegatorSeries.edgeToSeries hk ((NegatorSeries.edgeEquiv hk).symm e) = e :=
      (NegatorSeries.edgeEquiv hk).apply_symm_apply e
    rw [he] at h
    exact h.symm
  parallel_iff := by
    intro e
    change (negatorCover hk).IsParallel ((NegatorSeries.edgeEquiv hk).symm e).val ↔ _
    have h := NegatorSeries.edge_parallel_tag hk ((NegatorSeries.edgeEquiv hk).symm e)
    have he : NegatorSeries.edgeToSeries hk ((NegatorSeries.edgeEquiv hk).symm e) = e :=
      (NegatorSeries.edgeEquiv hk).apply_symm_apply e
    rw [he] at h
    exact h.symm
  first_iff := by
    intro e hp
    change (negatorCover hk).IsFirst ((NegatorSeries.edgeEquiv hk).symm e).val ↔ _
    have he : NegatorSeries.edgeToSeries hk ((NegatorSeries.edgeEquiv hk).symm e) = e :=
      (NegatorSeries.edgeEquiv hk).apply_symm_apply e
    have h := NegatorSeries.edge_first_tag hk ((NegatorSeries.edgeEquiv hk).symm e)
      (he.symm ▸ hp)
    rw [he] at h
    exact h.symm

end KempeClawFreeProofs.Adding
