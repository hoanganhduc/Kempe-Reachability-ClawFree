import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.DigonCover
import KempeClawFreeProofs.Gates

/-!
# The Digon Covers of the Stars and of the Triangle

`lem:reduct`(b) for the components of `F^k_X` other than the negators. A star (the vertex `T` of
an OR gate, and the vertices `x_0`, `x_1`, `x_2` of an AND gate) and a triangle have no digons:
every vertex is original, the edges of `F^3_X` persist, and the further dangling edges
`Sum.inr m` of a star and `pendant j m` of a triangle with `m ≠ 0` are added edges with the color
`m + 2` (`def:added-colours`).

* `starCover hk` is the digon cover of `star k` over `star 3`.
* `triangleCover hk` is the digon cover of `triangle k` over `triangle 3`.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Gates

variable {k : ℕ}

/-! ## The Star -/

/- An edge of a star is added when it is a further dangling edge `Sum.inr m` with `m ≠ 0`. -/
export KempeClawFree.AddedColours.Adding (starAdded)

export KempeClawFree.AddedColours.Adding (starColour)

export KempeClawFree.AddedColours.Adding (starOver)

def starCover (hk : 3 ≤ k) : DigonCover (Gates.star k) (Gates.star 3) k where
  IsAdded := starAdded
  addedColour := starColour
  addedColour_mem := by
    rintro (b | m) h
    · exact h.elim
    · have := m.isLt
      simp only [starAdded] at h
      simp only [starColour]
      omega
  existsUnique_added := by
    intro v h h3
    have hh := h.isLt
    refine ⟨.inr ⟨h.val - 2, by omega⟩, ⟨Or.inl rfl, ?_, ?_⟩, ?_⟩
    · simp only [starAdded]; omega
    · simp only [starColour]; omega
    · rintro (b | m) ⟨-, ha, hc⟩
      · exact ha.elim
      · simp only [starColour] at hc
        exact congrArg Sum.inr (Fin.ext (by simp only; omega))
  overEdge := starOver
  IsParallel _ := False
  IsFirst _ := False
  not_isAdded_of_isParallel h := h.elim
  vertex _ := .inl ()
  original_of_nonadded := fun _ _ _ => ⟨id, Or.inl rfl⟩
  original_existsUnique := by
    intro v vF _ f _
    rcases f with b | m
    · refine ⟨.inl b, ⟨Or.inl rfl, id, rfl⟩, ?_⟩
      rintro (b' | m') ⟨-, -, ho⟩
      · simp only [starOver, Sum.inl.injEq] at ho
        rw [ho]
      · simp [starOver] at ho
    · refine ⟨.inr ⟨0, by omega⟩, ⟨Or.inl rfl, by simp [starAdded], ?_⟩, ?_⟩
      · simp only [starOver, Sum.inr.injEq]
        exact Fin.ext (by have := m.isLt; omega)
      · rintro (b' | m') ⟨-, ha, ho⟩
        · simp [starOver] at ho
        · simp only [starAdded, not_not] at ha
          exact congrArg Sum.inr (Fin.ext ha)
  digon_of_nonadded h := absurd h Sum.inl_ne_inr
  digon_over h := absurd h Sum.inl_ne_inr
  digon_first h := absurd h Sum.inl_ne_inr
  digon_second h := absurd h Sum.inl_ne_inr

/-! ## The Triangle -/

/-- Two edges of the triangle are equal when their multiple edges and raw indices are. -/
theorem triangle_edge_ext {e e' : (triangle k).Edge} (h₁ : e.1 = e'.1) (h₂ : e.2.val = e'.2.val) :
    e = e' := by
  obtain ⟨x, m⟩ := e
  obtain ⟨x', m'⟩ := e'
  simp only at h₁
  subst h₁
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext h₂

/- An edge of the triangle is added when it is a dangling edge `pendant j m` with `m ≠ 0`. -/
export KempeClawFree.AddedColours.Adding (triAdded)

export KempeClawFree.AddedColours.Adding (triColour)

export KempeClawFree.AddedColours.Adding (triOver)

theorem triangle_val_eq_zero {e : (triangle k).Edge} (h : ¬ triAdded e) : e.2.val = 0 := by
  rcases e with ⟨x | x, m⟩
  · have := m.isLt
    simp only [triMult] at this
    simp only
    omega
  · simpa [triAdded] using h

/-- **The digon cover of the triangle.** -/
def triangleCover (hk : 3 ≤ k) : DigonCover (triangle k) (triangle 3) k where
  IsAdded := triAdded
  addedColour := triColour
  addedColour_mem := by
    rintro ⟨x | x, m⟩ h
    · exact h.elim
    · have := m.isLt
      simp only [triAdded] at h
      simp only [triColour]
      simp only [triMult] at this
      omega
  existsUnique_added := by
    intro j h h3
    have hh := h.isLt
    refine ⟨pendant j ⟨h.val - 2, by omega⟩, ⟨Or.inl rfl, ?_, ?_⟩, ?_⟩
    · simp only [pendant, triAdded]; omega
    · simp only [pendant, triColour]; omega
    · rintro ⟨x | x, m⟩ ⟨hj, ha, hc⟩
      · exact ha.elim
      · simp only [triColour] at hc
        have hx : x = j := by
          rcases hj with hj | hj
          · exact hj
          · simp [triEnds] at hj
        subst hx
        exact triangle_edge_ext rfl (by simp only [pendant]; omega)
  overEdge := triOver
  IsParallel _ := False
  IsFirst _ := False
  not_isAdded_of_isParallel h := h.elim
  vertex j := .inl j
  original_of_nonadded := by
    intro v vF e hv hve _
    simp only [Sum.inl.injEq] at hv
    subst hv
    exact ⟨id, hve⟩
  original_existsUnique := by
    intro v vF hv f hf
    simp only [Sum.inl.injEq] at hv
    subst hv
    have hf0 : f.2.val = 0 := by
      have := f.2.isLt
      rcases f with ⟨x | x, m⟩ <;> simp [triMult] at this <;> simp only <;> omega
    refine ⟨⟨f.1, ⟨0, by rcases f with ⟨x | x, m⟩ <;> simp [triMult]; omega⟩⟩,
      ⟨hf, ?_, triangle_edge_ext rfl (by simp only [triOver]; omega)⟩, ?_⟩
    · rcases f with ⟨x | x, m⟩ <;> simp [triAdded]
    · rintro e ⟨-, ha, ho⟩
      have h1 : e.1 = f.1 := by rw [← ho]; rfl
      exact triangle_edge_ext h1 (by rw [triangle_val_eq_zero ha])
  digon_of_nonadded h := absurd h Sum.inl_ne_inr
  digon_over h := absurd h Sum.inl_ne_inr
  digon_first h := absurd h Sum.inl_ne_inr
  digon_second h := absurd h Sum.inl_ne_inr

end KempeClawFreeProofs.Adding
