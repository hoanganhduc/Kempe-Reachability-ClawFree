import KempeClawFreeProofs.Adding.SeriesModel

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole
open scoped Classical

namespace SeriesExpansion

/-- Inserting zero digons gives the original multipole, with the same edges. -/
def zeroIso (F : Multipole) : Iso (SeriesExpansion F (fun _ => 0)) F where
  vertexEquiv :=
    { toFun := fun
        | .inl v => v
        | .inr (⟨_, i⟩, _) => Fin.elim0 i
      invFun := Sum.inl
      left_inv := by rintro (v | ⟨⟨e, i⟩, b⟩); rfl; exact Fin.elim0 i
      right_inv := fun _ => rfl }
  edgeEquiv :=
    { toFun := Sigma.fst
      invFun := fun e => segment F (fun _ => 0) e 0
      left_inv := by
        rintro ⟨e, i | ⟨i, b⟩⟩
        · have hi : i = 0 := by
            apply Fin.ext
            change i.val = 0
            have h : i.val < 1 := i.isLt
            omega
          subst i; rfl
        · exact Fin.elim0 i
      right_inv := fun _ => rfl }
  incident_iff := by
    rintro (v | ⟨⟨e, i⟩, b⟩) ⟨f, j | ⟨j, t⟩⟩
    · have hj : j = 0 := by
        apply Fin.ext
        change j.val = 0
        have h : j.val < 1 := j.isLt
        omega
      subst j
      change (Sum.inl (F.ends f).1 = (Sum.inl v : Vertex F (fun _ => 0)) ∨
        (F.ends f).2.map Sum.inl = some (Sum.inl v)) ↔
          (F.ends f).1 = v ∨ (F.ends f).2 = some v
      cases h : (F.ends f).2 <;> simp
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  isDangling_iff := by
    rintro ⟨e, i | ⟨i, b⟩⟩
    · have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        have h : i.val < 1 := i.isLt
        omega
      subst i
      change (after F (fun _ => 0) e 0 = none) ↔ (F.ends e).2 = none
      simp [after]
    · exact Fin.elim0 i

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (zeroIso)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole
open scoped Classical
namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k}

/-- A retained isomorphism with no parallel edges certifies the zero-digon case. -/
noncomputable def ofZero (Z : Iso F D.retained)
    (hv : ∀ v, D.vertex (Z.vertexEquiv v) = .inl v)
    (he : ∀ e, D.overEdge (Z.edgeEquiv e).val = e)
    (hp : ∀ e, ¬ D.IsParallel (Z.edgeEquiv e).val) : SeriesWitness D (fun _ => 0) where
  iso := (SeriesExpansion.zeroIso F).trans Z
  vertex_eq := by
    rintro (v | ⟨⟨e, i⟩, b⟩)
    · exact hv v
    · exact Fin.elim0 i
  overEdge_eq := fun e => he e.1
  parallel_iff := by
    rintro ⟨e, i | ⟨i, b⟩⟩
    · exact iff_of_false (hp e) id
    · exact Fin.elim0 i
  first_iff := by
    rintro ⟨e, i | ⟨i, b⟩⟩ h
    · exact h.elim
    · exact Fin.elim0 i

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (ofZero)
end KempeClawFree.DigonSeries.Adding.SeriesWitness
