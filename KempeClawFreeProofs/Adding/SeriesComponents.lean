import KempeClawFreeProofs.Adding.SeriesZero
import KempeClawFreeProofs.Adding.ComponentCovers

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Gates
open scoped Classical

variable {k : ℕ}

noncomputable def starRetainedIso (hk : 3 ≤ k) :
    Iso (Gates.star 3) (starCover hk).retained where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun
        | .inl b => ⟨.inl b, id⟩
        | .inr _ => ⟨.inr ⟨0, by omega⟩, by simp [starCover, starAdded]⟩
      invFun := fun e => starOver e.val
      left_inv := by
        rintro (b | m)
        · rfl
        · apply congrArg Sum.inr
          apply Fin.ext
          have := m.isLt
          change 0 = m.val
          omega
      right_inv := by
        rintro ⟨b | m, hm⟩
        · rfl
        · apply Subtype.ext
          apply congrArg Sum.inr
          apply Fin.ext
          change 0 = m.val
          have h : ¬ (m.val ≠ 0) := hm
          omega }
  incident_iff := by
    intro v e
    cases v
    exact iff_of_true (Or.inl rfl) (Or.inl rfl)
  isDangling_iff := fun _ => Iff.rfl

/-- The retained star has no inserted digons. -/
noncomputable def starSeriesWitness (hk : 3 ≤ k) :
    SeriesWitness (starCover hk) (fun _ => 0) :=
  SeriesWitness.ofZero (starRetainedIso hk)
    (fun v => by cases v; rfl)
    (fun e => (starRetainedIso hk).edgeEquiv.left_inv e)
    (fun _ => id)

noncomputable def triangleRetainedIso (hk : 3 ≤ k) :
    Iso (triangle 3) (triangleCover hk).retained where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun e =>
        ⟨⟨e.1, ⟨0, by cases e.1 <;> simp [triMult]; omega⟩⟩,
          by cases e.1 <;> simp [triangleCover, triAdded]⟩
      invFun := fun e => triOver e.val
      left_inv := by
        rintro ⟨x | x, m⟩ <;> refine triangle_edge_ext ?_ ?_
        all_goals first | rfl | (change 0 = m.val; have h : m.val < 1 := m.isLt; omega)
      right_inv := by
        intro e
        apply Subtype.ext
        refine triangle_edge_ext ?_ ?_
        · rfl
        exact (triangle_val_eq_zero e.property).symm }
  incident_iff := fun _ _ => Iff.rfl
  isDangling_iff := fun _ => Iff.rfl

/-- Deleting the extra pendant edges of the triangle leaves the cubic triangle unchanged. -/
noncomputable def triangleSeriesWitness (hk : 3 ≤ k) :
    SeriesWitness (triangleCover hk) (fun _ => 0) :=
  SeriesWitness.ofZero (triangleRetainedIso hk)
    (fun _ => rfl)
    (fun e => (triangleRetainedIso hk).edgeEquiv.left_inv e)
    (fun _ => id)

end KempeClawFreeProofs.Adding
