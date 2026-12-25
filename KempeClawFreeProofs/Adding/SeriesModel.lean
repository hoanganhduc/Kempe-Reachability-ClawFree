import KempeClawFree.DigonSeries
import KempeClawFreeProofs.Adding.DigonCover

/-!
# Indexed Serial Digon Expansions

The two edges of a digon have separate identities. The index of an over-segment
runs from zero through `n e`; the index of a digon runs from zero through `n e - 1`.
The Boolean label of a parallel edge is independent of the orientation of the series.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical

namespace SeriesExpansion

variable (F : Multipole) (n : F.Edge → ℕ)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (Digon)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (Vertex)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (Edge)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (segment)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (parallel)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (before)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (after)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (ends)

end SeriesExpansion

/- Replace each edge `e` by `n e` digons in series, preserving the original vertices. -/
export KempeClawFree.DigonSeries.Adding (SeriesExpansion)

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ}

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (overEdge)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (IsParallel)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (IsFirst)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (vertex)

export KempeClawFree.DigonSeries.Adding.SeriesExpansion (seriesLift)

@[simp] theorem seriesLift_over (c : F.Edge → Fin 3) (e : F.Edge)
    (i : Fin (n e + 1)) : seriesLift c (segment F n e i) = c e := rfl

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (seriesLift_over)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

@[simp] theorem seriesLift_parallel_false (c : F.Edge → Fin 3) (e : F.Edge)
    (i : Fin (n e)) : seriesLift c (parallel F n e i false) = (otherTwoD (c e)).1 := rfl

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (seriesLift_parallel_false)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

@[simp] theorem seriesLift_parallel_true (c : F.Edge → Fin 3) (e : F.Edge)
    (i : Fin (n e)) : seriesLift c (parallel F n e i true) = (otherTwoD (c e)).2 := rfl

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (seriesLift_parallel_true)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem seriesLift_eq (c : F.Edge → Fin 3) (e : (SeriesExpansion F n).Edge) :
    seriesLift c e = if IsParallel e then
      (if IsFirst e then (otherTwoD (c (overEdge e))).1
        else (otherTwoD (c (overEdge e))).2) else c (overEdge e) := by
  rcases e with ⟨e, i | ⟨i, b⟩⟩
  · simp [seriesLift, IsParallel, overEdge]
  · cases b <;> simp [seriesLift, IsParallel, IsFirst, overEdge]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (seriesLift_eq)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

@[simp] theorem ends_over (e : F.Edge) (i : Fin (n e + 1)) :
    (SeriesExpansion F n).ends (segment F n e i) = (before F n e i, after F n e i) := rfl

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (ends_over)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

@[simp] theorem ends_parallel (e : F.Edge) (i : Fin (n e)) (b : Bool) :
    (SeriesExpansion F n).ends (parallel F n e i b) =
      (.inr (⟨e, i⟩, false), some (.inr (⟨e, i⟩, true))) := rfl

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (ends_parallel)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

@[simp] theorem incident_parallel (v : (SeriesExpansion F n).Vertex)
    (e : F.Edge) (i : Fin (n e)) (b : Bool) :
    (SeriesExpansion F n).Incident v (parallel F n e i b) ↔
      v = .inr (⟨e, i⟩, false) ∨ v = .inr (⟨e, i⟩, true) := by
  change (Sum.inr (⟨e, i⟩, false) = v ∨
    some (Sum.inr (⟨e, i⟩, true)) = some v) ↔ _
  simp only [Option.some.injEq, eq_comm]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (incident_parallel)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem incident_over_left (e : F.Edge) (i : Fin (n e)) :
    (SeriesExpansion F n).Incident (.inr (⟨e, i⟩, false))
      (segment F n e ⟨i.val, by omega⟩) := by
  apply Or.inr
  simp [ends, segment, after, i.isLt]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (incident_over_left)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem incident_over_right (e : F.Edge) (i : Fin (n e)) :
    (SeriesExpansion F n).Incident (.inr (⟨e, i⟩, true))
      (segment F n e ⟨i.val + 1, by omega⟩) := by
  apply Or.inl
  simp [ends, segment, before]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (incident_over_right)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem incident_over_start (e : F.Edge) :
    (SeriesExpansion F n).Incident (.inl (F.ends e).1) (segment F n e 0) := by
  apply Or.inl
  simp [ends, segment, before]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (incident_over_start)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem incident_over_end (e : F.Edge) {v : F.Vertex} (hv : (F.ends e).2 = some v) :
    (SeriesExpansion F n).Incident (.inl v) (segment F n e ⟨n e, Nat.lt_succ_self _⟩) := by
  apply Or.inr
  simp [ends, segment, after, hv]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (incident_over_end)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

/- The indexed pair has exactly two distinct physical edges. -/
export KempeClawFree.DigonSeries.Adding.SeriesExpansion (digonPair)

theorem parallel_ne (e : F.Edge) (i : Fin (n e)) :
    parallel F n e i false ≠ parallel F n e i true := by
  simp [parallel]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (parallel_ne)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem card_vertex : Nat.card (SeriesExpansion F n).Vertex =
    Nat.card F.Vertex + 2 * ∑ e, n e := by
  simp [Vertex, Digon, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Nat.mul_comm]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (card_vertex)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem card_edge : Nat.card (SeriesExpansion F n).Edge =
    Nat.card F.Edge + 3 * ∑ e, n e := by
  simp only [Edge, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  simp [Finset.sum_add_distrib, ← Finset.sum_mul]
  omega

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (card_edge)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace DigonCover

variable {F' F : Multipole} {k : ℕ} (D : DigonCover F' F k)

/- Delete only added edges. All internal vertices and all remaining endpoints are retained. -/
export KempeClawFree.DigonSeries.Adding.DigonCover (retained)

@[simp] theorem retained_incident (v : D.retained.Vertex) (e : D.retained.Edge) :
    D.retained.Incident v e ↔ F'.Incident v e.val := Iff.rfl

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (retained_incident)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace DigonCover
variable {F' F : Multipole} {k : ℕ} (D : DigonCover F' F k)

/-- The inclusion after deletion preserves two-color adjacency without claiming incidence
surjectivity at the original higher-degree vertices. -/
def retainedTwoColourHom (c : F'.Edge → Fin k) (a b : Fin k) :
    twoColourGraph (fun e : D.retained.Edge => c e.val) a b →g twoColourGraph c a b where
  toFun := Subtype.val
  map_rel' := by
    intro e f h
    rw [twoColourGraph_adj] at h ⊢
    obtain ⟨hne, he, hf, v, hve, hvf⟩ := h
    exact ⟨fun heq => hne (Subtype.ext heq), he, hf, v, hve, hvf⟩

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (retainedTwoColourHom)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
namespace DigonCover
variable {F' F : Multipole} {k : ℕ} (D : DigonCover F' F k)

theorem retained_reachable_iff (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3)
    (e f : D.retained.Edge) :
    (twoColourGraph (fun x : D.retained.Edge => D.lift hk c x.val)
      (a.castLE hk) (b.castLE hk)).Reachable e f ↔
    (twoColourGraph (D.lift hk c) (a.castLE hk) (b.castLE hk)).Reachable e.val f.val := by
  constructor
  · exact fun h => h.map (D.retainedTwoColourHom (D.lift hk c) _ _)
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
    have key : ∀ {x : F'.Edge}, Relation.ReflTransGen
        (twoColourGraph (D.lift hk c) (a.castLE hk) (b.castLE hk)).Adj e.val x →
        ∀ hx : ¬ D.IsAdded x, Relation.ReflTransGen
          (twoColourGraph (fun z : D.retained.Edge => D.lift hk c z.val)
            (a.castLE hk) (b.castLE hk)).Adj e ⟨x, hx⟩ := by
      intro x h
      induction h with
      | refl => intro hx; exact .refl
      | @tail x y hxy hadj ih =>
        intro hy
        obtain ⟨hne, hxcol, hycol, v, hvx, hvy⟩ := twoColourGraph_adj.mp hadj
        have hx := D.not_isAdded_of_mem_pair hk c hxcol
        exact (ih hx).tail (twoColourGraph_adj.mpr
          ⟨fun heq => hne (congrArg Subtype.val heq), hxcol, hycol, v, hvx, hvy⟩)
    exact key h f.property

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (retained_reachable_iff)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Glue SimpleGraph
open scoped Classical
/- A structural certificate for an existing cover. The fields contain only incidence,
dangling status, and the three tags used by its prescribed lift. -/
export KempeClawFree.DigonSeries.Adding (SeriesWitness)
namespace SeriesWitness
export KempeClawFree.DigonSeries.Adding.SeriesWitness (noConfusionType mk parallel_iff casesOn noConfusion rec vertex_eq ctorIdx recOn first_iff iso overEdge_eq)
end SeriesWitness

namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

/- The prescribed lift agrees pointwise with the explicit serial lift. -/
theorem lift_eq_seriesLift (hk : 3 ≤ k) (c : F.Edge → Fin 3)
    (e : (SeriesExpansion F n).Edge) :
    D.lift hk c (W.iso.edgeEquiv e).val = (SeriesExpansion.seriesLift c e).castLE hk := by
  rw [DigonCover.lift, dite_eq_right (W.iso.edgeEquiv e).property,
    SeriesExpansion.seriesLift_eq, W.overEdge_eq]
  by_cases hp : SeriesExpansion.IsParallel e
  · rw [ite_eq_left ((W.parallel_iff e).mpr hp), ite_eq_left hp]
    by_cases hf : SeriesExpansion.IsFirst e
    · rw [ite_eq_left ((W.first_iff e hp).mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun h => hf ((W.first_iff e hp).mp h)), ite_eq_right hf]
  · rw [ite_eq_right (fun h => hp ((W.parallel_iff e).mp h)), ite_eq_right hp]

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (lift_eq_seriesLift)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

