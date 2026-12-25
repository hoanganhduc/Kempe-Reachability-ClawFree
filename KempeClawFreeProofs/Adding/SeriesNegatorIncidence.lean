import KempeClawFreeProofs.Adding.SeriesNegatorEdges
import KempeClawFreeProofs.Adding.SeriesGlueIncidence

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ}

private theorem clsEdge3_copy (x : Cls) : (clsEdge3 x).1.1 = 0 := rfl
private theorem clsEdge3_class (x : Cls) : (clsEdge3 x).1.2 = x := rfl
private theorem count_clsEdge3 (k : ℕ) (x : Cls) :
    negatorSeriesCount k (clsEdge3 x) =
      if x = .c then 3 * (k - 3) else if x = .d then k - 3 else 0 := rfl

private theorem digon_eq_iff
    (d e : SeriesExpansion.Digon (negator 3) (negatorSeriesCount k)) :
    d = e ↔ d.1.1.2 = e.1.1.2 ∧ d.2.val = e.2.val := by
  constructor
  · intro h
    exact ⟨congrArg (fun z => z.1.1.2) h, congrArg (fun z => z.2.val) h⟩
  · rintro ⟨hx, hi⟩
    have he : d.1 = e.1 := by rw [edge3_eq d.1, edge3_eq e.1, hx]
    exact Sigma.ext he ((Fin.heq_ext_iff (by rw [he])).mpr hi)

private theorem digonSide_eq_iff
    (d e : SeriesExpansion.Digon (negator 3) (negatorSeriesCount k)) (b c : Bool) :
    (d, b) = (e, c) ↔ d.1.1.2 = e.1.1.2 ∧ d.2.val = e.2.val ∧ b = c := by
  constructor
  · intro h
    exact ⟨congrArg (fun z => z.1.1.1.2) h,
      congrArg (fun z => z.1.2.val) h, congrArg Prod.snd h⟩
  · rintro ⟨hx, hi, rfl⟩
    have he : d.1 = e.1 := by rw [edge3_eq d.1, edge3_eq e.1, hx]
    have hd : d = e := Sigma.ext he ((Fin.heq_ext_iff (by rw [he])).mpr hi)
    rw [hd]

set_option maxHeartbeats 1000000 in
theorem ends_toSeries (hk : 3 ≤ k) (e : (Retained hk).Edge) :
    SeriesGlue.EndsCorrespond (F := Retained hk) (G := Model k)
      (vertexEquiv hk) e (edgeToSeries hk e) := by
  rcases e with ⟨⟨⟨J, x⟩, r⟩, hn⟩
  have hret : ¬ IsAddedRaw J x r.val := hn
  have hJlt := J.isLt
  have hr := r.isLt
  by_cases hJ : J.val = 0 <;> cases x
  all_goals simp only [IsAddedRaw] at hret
  all_goals try contradiction
  all_goals have hr' := hr
  all_goals simp [Negator.mult, KempeClawFree.InvertingComponent.multiplicity, hJ] at hr'
  all_goals unfold SeriesGlue.EndsCorrespond
  all_goals dsimp only [vertexEquiv, Equiv.ofBijective]
  all_goals dsimp only [edgeToSeries]
  all_goals first | rw [dite_eq_left hJ] | rw [dite_eq_right hJ]
  all_goals simp [vertexToSeries, hJ,
    negator, secondEnd, classEnds, SeriesExpansion.ends, SeriesExpansion.segment,
    SeriesExpansion.parallel, SeriesExpansion.before, SeriesExpansion.after,
    cDigon, dDigon, clsEdge3, negatorSeriesCount]
  all_goals try omega
  all_goals try (split_ifs <;> simp_all <;> omega)
  left
  constructor
  · apply Prod.ext
    · refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply Fin.ext
      change 3 * (J.val - 1) + 2 = 3 * J.val - 1
      omega
    · rfl
  · split_ifs <;> simp_all <;> omega

theorem incident_toSeries (hk : 3 ≤ k) (v : (negator k).Vertex) (e : (Retained hk).Edge) :
    (negator k).Incident v e.val ↔
      (Model k).Incident (vertexToSeries v) (edgeToSeries hk e) :=
  (ends_toSeries hk e).incident v

end KempeClawFreeProofs.Adding.NegatorSeries
