import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.SeriesCounts

/-! # Enumeration of Every Physical Digon Before and After Network Gluing -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Gates
open scoped Classical

theorem negatorDigon_output (k : ℕ)
    (d : SeriesExpansion.Digon (KempeClawFreeProofs.Negator.negator 3) (negatorSeriesCount k)) :
    d.1 = clsEdge3 .c ∨ d.1 = clsEdge3 .d := by
  by_cases hc : d.1.1.2 = .c
  · exact Or.inl ((edge3_class_eq_iff d.1 .c).mp hc)
  · have hi := d.2.isLt
    by_cases hd : d.1.1.2 = .d
    · exact Or.inr ((edge3_class_eq_iff d.1 .d).mp hd)
    · have hz := negatorSeriesCount_other k d.1 hc hd
      omega

theorem sum_orSeriesCount (k : ℕ) :
    ∑ e, orSeriesCount k e = 12 * (k - 3) := by
  rw [orSeriesCount, SeriesGlue.sum_count_components]
  calc
    _ = ∑ i : OrIdx, (match i with | .inl _ => 4 * (k - 3) | .inr _ => 0) := by
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | inl j => exact sum_negatorSeriesCount k
      | inr u => exact Finset.sum_const_zero
    _ = _ := by simp [Fintype.sum_sum_type]; omega

end KempeClawFreeProofs.Adding

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Adding
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open scoped Classical

theorem sum_andSeriesCount (k : ℕ) :
    ∑ e, andSeriesCount k e = 8 * (k - 3) := by
  rw [andSeriesCount, SeriesGlue.sum_count_components]
  calc
    _ = ∑ i : AndIdx, (match i with | .inl _ => 4 * (k - 3) | .inr _ => 0) := by
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | inl j => exact sum_negatorSeriesCount k
      | inr u => exact Finset.sum_const_zero
    _ = _ := by simp [Fintype.sum_sum_type]; omega

/- The number of negators inside a gate: two in the AND gate and three in the OR gate. -/
export KempeClawFree.AddedColours.Protected.Adding (gateNegatorCount)

theorem sum_gateSeriesCount (k : ℕ) (t : VertexType) :
    ∑ e, gateSeriesCount k t e = gateNegatorCount t * (4 * (k - 3)) := by
  cases t
  · exact (sum_andSeriesCount k).trans (by simp only [gateNegatorCount]; omega)
  · exact (sum_orSeriesCount k).trans (by simp only [gateNegatorCount]; omega)

export KempeClawFree.AddedColours.Protected.Adding (GatePhysicalDigon)

export KempeClawFree.AddedColours.Protected.Adding (ComponentPhysicalDigon)

export KempeClawFree.AddedColours.Protected.Adding (PhysicalDigon)

export KempeClawFree.AddedColours.Protected.Adding (componentPhysicalDigonEquiv)

export KempeClawFree.AddedColours.Protected.Adding (componentPhysicalDigonFintype)

export KempeClawFree.AddedColours.Protected.Adding (physicalDigonEquiv)

/--
Proves part of Lemma 4.12 (`lem:reduct`) of the paper.
-/
theorem seriesCount_eq_physical_sum (I : Network.Input) (k : ℕ)
    (e : (I.network (le_refl 3)).Edge) :
    seriesCount I k e = ∑ d : PhysicalDigon I k,
      if (physicalDigonEquiv I k d).1 = e then 1 else 0 := by
  rw [(physicalDigonEquiv I k).sum_comp
    (fun d => if d.1 = e then (1 : ℕ) else 0)]
  change seriesCount I k e = ∑ d : (Σ f, Fin (seriesCount I k f)),
    if d.1 = e then (1 : ℕ) else 0
  rw [Fintype.sum_sigma]
  have hinner (f : (I.network (le_refl 3)).Edge) :
      (∑ _ : Fin (seriesCount I k f), if f = e then (1 : ℕ) else 0) =
        if f = e then seriesCount I k f else 0 := by
    by_cases h : f = e <;> simp [h]
  change seriesCount I k e = ∑ f, ∑ _ : Fin (seriesCount I k f),
    if f = e then (1 : ℕ) else 0
  simp_rw [hinner]
  simp

/--
Proves part of Lemma 4.12 (`lem:reduct`) of the paper.
In total, every negator of the network has four digons for each of its `k - 3` later inverting
components.
-/
theorem sum_seriesCount (I : Network.Input) (k : ℕ) :
    ∑ e, seriesCount I k e =
      ((∑ z, gateNegatorCount (I.X.vertexType z)) + ∑ f, I.wireLength f) *
        (4 * (k - 3)) := by
  rw [seriesCount, SeriesGlue.sum_count_components]
  calc
    _ = ∑ i : I.Idx, (match i with
      | .inl (.inl z) => gateNegatorCount (I.X.vertexType z) * (4 * (k - 3))
      | .inl (.inr _) => 0
      | .inr _ => 4 * (k - 3)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases i with (z | z) | w
      · exact sum_gateSeriesCount k (I.X.vertexType z)
      · exact Finset.sum_const_zero
      · exact sum_negatorSeriesCount k
    _ = _ := by
      simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_mul, ← Nat.add_mul]
      simp

theorem card_physicalDigon (I : Network.Input) (k : ℕ) :
    Nat.card (PhysicalDigon I k) =
      ((∑ z, gateNegatorCount (I.X.vertexType z)) + ∑ f, I.wireLength f) *
        (4 * (k - 3)) := by
  rw [Nat.card_congr (physicalDigonEquiv I k)]
  simpa only [SeriesExpansion.Digon, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Fintype.card_fin] using sum_seriesCount I k

theorem seriesCount_three (I : Network.Input) (e : (I.network (le_refl 3)).Edge) :
    seriesCount I 3 e = 0 := by
  have h := sum_seriesCount I 3
  simp only [Nat.sub_self, Nat.mul_zero] at h
  exact (Finset.sum_eq_zero_iff.mp h) e (Finset.mem_univ e)

theorem card_physicalDigon_three (I : Network.Input) : Nat.card (PhysicalDigon I 3) = 0 := by
  rw [card_physicalDigon]
  simp

theorem card_physicalDigon_four (I : Network.Input) :
    Nat.card (PhysicalDigon I 4) =
      4 * ((∑ z, gateNegatorCount (I.X.vertexType z)) + ∑ f, I.wireLength f) := by
  rw [card_physicalDigon]
  omega

end KempeClawFreeProofs.Protected.Adding
