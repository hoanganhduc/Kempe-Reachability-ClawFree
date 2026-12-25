import KempeClawFree.DigonSeries
import KempeClawFreeProofs.Adding.SeriesModel

/-! # Connectivity of Prescribed Lifts Through Indexed Serial Digons -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

private theorem reachable_common {G : Multipole} {d : G.Edge → Fin 3}
    {x y : G.Edge} {v : G.Vertex} (hx : d x = a ∨ d x = b)
    (hy : d y = a ∨ d y = b) (hvx : G.Incident v x) (hvy : G.Incident v y) :
    (twoColourGraph d a b).Reachable x y := by
  by_cases hxy : x = y
  · subst y; exact .refl _
  · exact (twoColourGraph_adj.mpr ⟨hxy, hx, hy, v, hvx, hvy⟩).reachable

private theorem otherTwo_in_pair (a b x : Fin 3) (hab : a ≠ b)
    (hx : x = a ∨ x = b) :
    ((otherTwoD x).1 = a ∨ (otherTwoD x).1 = b) ∨
      ((otherTwoD x).2 = a ∨ (otherTwoD x).2 = b) := by
  revert a b x; decide

theorem exists_parallel_colour (hab : a ≠ b) (e : F.Edge) (i : Fin (n e))
    (he : c e = a ∨ c e = b) :
    ∃ second : Bool, seriesLift c (parallel F n e i second) = a ∨
      seriesLift c (parallel F n e i second) = b := by
  rcases otherTwo_in_pair a b (c e) hab he with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (exists_parallel_colour)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

/-- Two consecutive over-segments are joined through the parallel edge with the other
selected color. The unselected parallel edge is not needed in this path. -/
theorem reachable_consecutive (hab : a ≠ b) (e : F.Edge) (i : Fin (n e))
    (he : c e = a ∨ c e = b) :
    (twoColourGraph (seriesLift (n := n) c) a b).Reachable
      (segment F n e ⟨i.val, by omega⟩) (segment F n e ⟨i.val + 1, by omega⟩) := by
  obtain ⟨second, hp⟩ := exists_parallel_colour (n := n) hab e i he
  exact (reachable_common (d := seriesLift c)
    (x := segment F n e ⟨i.val, by omega⟩)
    (y := parallel F n e i second) he hp (incident_over_left e i)
    ((incident_parallel _ e i second).mpr (Or.inl rfl))).trans
      (reachable_common (d := seriesLift c)
        (x := parallel F n e i second)
        (y := segment F n e ⟨i.val + 1, by omega⟩) hp he ((incident_parallel _ e i second).mpr (Or.inr rfl))
        (incident_over_right e i))

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (reachable_consecutive)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

theorem reachable_segment (hab : a ≠ b) (e : F.Edge) (he : c e = a ∨ c e = b)
    (i : Fin (n e + 1)) :
    (twoColourGraph (seriesLift (n := n) c) a b).Reachable
      (segment F n e 0) (segment F n e i) := by
  have key : ∀ (j : ℕ) (hj : j < n e + 1),
      (twoColourGraph (seriesLift (n := n) c) a b).Reachable
        (segment F n e 0) (segment F n e ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => intro hj; exact .refl _
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (reachable_consecutive hab e ⟨j, by omega⟩ he)
  exact key i.val i.isLt

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (reachable_segment)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

/-- Every selected edge above a selected base edge belongs to the same serial component. -/
theorem reachable_fiber (hab : a ≠ b) (x : (SeriesExpansion F n).Edge)
    (hx : c x.1 = a ∨ c x.1 = b)
    (hx' : seriesLift c x = a ∨ seriesLift c x = b) :
    (twoColourGraph (seriesLift c) a b).Reachable (segment F n x.1 0) x := by
  rcases x with ⟨e, i | ⟨i, second⟩⟩
  · exact reachable_segment hab e hx i
  · exact (reachable_segment hab e hx ⟨i.val, by omega⟩).trans
      (reachable_common (d := seriesLift c)
        (x := segment F n e ⟨i.val, by omega⟩)
        (y := parallel F n e i second) hx hx' (incident_over_left e i)
        ((incident_parallel _ e i second).mpr (Or.inl rfl)))

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (reachable_fiber)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

theorem exists_incident_segment {v : F.Vertex} {e : F.Edge} (h : F.Incident v e) :
    ∃ i : Fin (n e + 1), (SeriesExpansion F n).Incident (.inl v) (segment F n e i) := by
  rcases h with h | h
  · exact ⟨0, h ▸ incident_over_start e⟩
  · exact ⟨⟨n e, Nat.lt_succ_self _⟩, incident_over_end e h⟩

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (exists_incident_segment)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

theorem reachable_segments_of_adj (hab : a ≠ b) {e f : F.Edge}
    (h : (twoColourGraph c a b).Adj e f) :
    (twoColourGraph (seriesLift (n := n) c) a b).Reachable
      (segment F n e 0) (segment F n f 0) := by
  obtain ⟨hne, he, hf, v, hve, hvf⟩ := twoColourGraph_adj.mp h
  obtain ⟨i, hi⟩ := exists_incident_segment (n := n) hve
  obtain ⟨j, hj⟩ := exists_incident_segment (n := n) hvf
  exact (reachable_segment hab e he i).trans
    ((reachable_common (d := seriesLift c)
      (x := segment F n e i) (y := segment F n f j) he hf hi hj).trans (reachable_segment hab f hf j).symm)

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (reachable_segments_of_adj)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ} {c : F.Edge → Fin 3} {a b : Fin 3}

theorem reachable_segments (hab : a ≠ b) {e f : F.Edge}
    (h : (twoColourGraph c a b).Reachable e f) :
    (twoColourGraph (seriesLift (n := n) c) a b).Reachable
      (segment F n e 0) (segment F n f 0) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact ih.trans (reachable_segments_of_adj hab hadj)

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (reachable_segments)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

/-- The isomorphism of the series structure as a homomorphism of the graphs of the edges colored in
`{a, b}`, from the series expansion of `F` to `F'`. -/
def twoColourHom (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) :
    twoColourGraph (SeriesExpansion.seriesLift (n := n) c) a b →g
      twoColourGraph (D.lift hk c) (a.castLE hk) (b.castLE hk) where
  toFun e := (W.iso.edgeEquiv e).val
  map_rel' := by
    intro e f h
    obtain ⟨hne, he, hf, v, hve, hvf⟩ := twoColourGraph_adj.mp h
    refine twoColourGraph_adj.mpr ⟨?_, ?_, ?_, W.iso.vertexEquiv v,
      (W.iso.incident_iff v e).mp hve, (W.iso.incident_iff v f).mp hvf⟩
    · exact fun h => hne (W.iso.edgeEquiv.injective (Subtype.ext h))
    · rw [W.lift_eq_seriesLift]
      exact he.imp (congrArg (Fin.castLE hk)) (congrArg (Fin.castLE hk))
    · rw [W.lift_eq_seriesLift]
      exact hf.imp (congrArg (Fin.castLE hk)) (congrArg (Fin.castLE hk))

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (twoColourHom)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem mem_liftChain_image (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3)
    (Y : Set F.Edge) (e : (SeriesExpansion F n).Edge) :
    (W.iso.edgeEquiv e).val ∈ D.liftChain hk c a b Y ↔
      e.1 ∈ Y ∧ (SeriesExpansion.seriesLift c e = a ∨ SeriesExpansion.seriesLift c e = b) := by
  change (¬ D.IsAdded _ ∧ D.overEdge _ ∈ Y ∧ _) ↔ _
  rw [W.overEdge_eq, W.lift_eq_seriesLift]
  simp only [SeriesExpansion.overEdge, (W.iso.edgeEquiv e).property, not_false_eq_true, true_and,
    Fin.castLE_inj]

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (mem_liftChain_image)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

include W in
/--
Proves part of Lemma 4.13 (`lem:digon`) of the paper.
The lift of one chain is one chain. A local cover alone gives only a closed set; the proof uses the
series of digons that `SeriesWitness` records.
-/
theorem isChain_liftChain (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) {Y : Set F.Edge} (hY : IsChain c a b Y) :
    IsChain (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) := by
  have hcl := D.isClosed_liftChain hk
    ((isClosed_iff_forall_closedAt c a b Y).mp hY.isClosed).2
  obtain ⟨e₀, he₀, hYeq⟩ := hY
  let x₀ := SeriesExpansion.segment F n e₀ 0
  have hx₀ : (W.iso.edgeEquiv x₀).val ∈ D.liftChain hk c a b Y := by
    apply (W.mem_liftChain_image hk c a b Y x₀).mpr
    exact ⟨by rw [hYeq]; exact .refl _, he₀⟩
  refine isChain_of_isClosed hcl hx₀ ?_
  intro f hf
  let f' : D.retained.Edge := ⟨f, hf.1⟩
  let x := W.iso.edgeEquiv.symm f'
  have hxf : (W.iso.edgeEquiv x).val = f := congrArg Subtype.val
    (W.iso.edgeEquiv.apply_symm_apply f')
  have hx := (W.mem_liftChain_image hk c a b Y x).mp (hxf ▸ hf)
  have hxbase : c x.1 = a ∨ c x.1 = b := by
    exact IsChainOf.colour ⟨e₀, he₀, hYeq⟩ hx.1
  have hreach : (twoColourGraph c a b).Reachable e₀ x.1 := by
    rw [hYeq] at hx
    exact hx.1
  have hmodel := (SeriesExpansion.reachable_segments (n := n) hab hreach).trans
    (SeriesExpansion.reachable_fiber hab x hxbase hx.2)
  have := hmodel.map (W.twoColourHom hk c a b)
  change (twoColourGraph (D.lift hk c) (a.castLE hk) (b.castLE hk)).Reachable
    (W.iso.edgeEquiv x₀).val (W.iso.edgeEquiv x).val at this
  rwa [hxf] at this

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (isChain_liftChain)
end KempeClawFree.DigonSeries.Adding.SeriesWitness
