import KempeClawFreeProofs.Adding.SeriesGlueIndices

/-! # Vertices of Concatenated Series, Including Reversal of the Dropped Part -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
open scoped Classical

variable {ι : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

def flattenVertices : Vertex (expandedFamily n) ≃ Vertex A ⊕ (LocalDigon n × Bool) where
  toFun
    | ⟨i, .inl v⟩ => .inl ⟨i, v⟩
    | ⟨i, .inr (⟨e, j⟩, b)⟩ => .inr (⟨⟨i, e⟩, j⟩, b)
  invFun
    | .inl ⟨i, v⟩ => ⟨i, .inl v⟩
    | .inr (⟨⟨i, e⟩, j⟩, b) => ⟨i, .inr (⟨e, j⟩, b)⟩
  left_inv v := by
    rcases v with ⟨i, v | ⟨⟨e, j⟩, b⟩⟩ <;> rfl
  right_inv v := by
    rcases v with ⟨i, v⟩ | ⟨⟨⟨i, e⟩, j⟩, b⟩ <;> rfl

/-- Reverse vertex sides precisely on the dropped local edge. Parallel-edge
labels use their own Boolean and are not affected by this reversal. -/
noncomputable def side (d : LocalDigon n) (b : Bool) : Bool :=
  if p.drop d.1 = none then b else !b

omit [Fintype ι] in
@[simp] theorem side_side (d : LocalDigon n) (b : Bool) :
    side n p d (side n p d b) = b := by
  by_cases hd : p.drop d.1 = none <;> simp [side, hd]

omit [Fintype ι] in
theorem side_kept (d : LocalDigon n) (hd : p.drop d.1 = none) (b : Bool) :
    side n p d b = b := ite_eq_left hd

omit [Fintype ι] in
theorem side_dropped (d : LocalDigon n) (r : Edge A) (hd : p.drop d.1 = some r) (b : Bool) :
    side n p d b = !b := by simp [side, hd]

noncomputable def orientedDigonEquiv : (LocalDigon n × Bool) ≃ (GlobalDigon n p × Bool) where
  toFun d := (digonEquiv n p d.1, side n p d.1 d.2)
  invFun d := ((digonEquiv n p).symm d.1, side n p ((digonEquiv n p).symm d.1) d.2)
  left_inv d := by simp
  right_inv d := by simp

/-- The vertex bijection from glued local expansions to the expansion of the glue. -/
noncomputable def vertexToGlobal : Vertex (expandedFamily n) ≃
    (SeriesExpansion (glue p) (count n p)).Vertex :=
  (flattenVertices n).trans (Equiv.sumCongr (Equiv.refl _) (orientedDigonEquiv n p))

@[simp] theorem vertexToGlobal_original (i : ι) (v : (A i).Vertex) :
    vertexToGlobal n p ⟨i, .inl v⟩ = .inl ⟨i, v⟩ := rfl

@[simp] theorem vertexToGlobal_digon (e : Edge A) (j : Fin (localCount n e)) (b : Bool) :
    vertexToGlobal n p ⟨e.1, .inr (⟨e.2, j⟩, b)⟩ =
      .inr (digonToGlobal n p ⟨e, j⟩, side n p ⟨e, j⟩ b) := rfl

end KempeClawFreeProofs.Adding.SeriesGlue
