import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source

/-! # The Constraint Graph `Q` of the Tait Construction -/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFreeProofs.Source (Slot State slotWeight IsLegalState)

export KempeClawFree.SourcePreprocessing.Tait (QVertex)

namespace QVertex
export KempeClawFree.SourcePreprocessing.Tait.QVertex (L)
export KempeClawFree.SourcePreprocessing.Tait.QVertex (T)
export KempeClawFree.SourcePreprocessing.Tait.QVertex (R)
export KempeClawFree.SourcePreprocessing.Tait.QVertex (B)
end QVertex

instance : Fintype QVertex :=
  ⟨{.L, .T, .R, .B}, fun w => by cases w <;> simp⟩

export KempeClawFree.SourcePreprocessing.Tait (qNbr)

/-- Every internal core edge has the same numbered slot at both ends. -/
theorem qNbr_symm {w w' : QVertex} {j : Slot} (h : qNbr w j = some w') :
    qNbr w' j = some w := by
  cases w <;> fin_cases j <;> simp [qNbr] at h <;> subst h <;> rfl

/--
Proves Lemma 2.10 (`lem:q-core`) of the paper. The argument uses only the legality at the four AND
vertices and the opposite bits at the two ends of every internal edge.
-/
theorem q_core (o : QVertex → State)
    (ho : ∀ w j w', qNbr w j = some w' → o w' j = !o w j)
    (h : ∀ w, IsLegalState .and (o w)) : o .L 0 = true ∧ o .R 0 = true := by
  have hq : ∀ w, o w 0 = true ∨ (o w 1 = true ∧ o w 2 = true) := h
  constructor
  · by_contra h0
    have h12 : o .L 1 = true ∧ o .L 2 = true := by simpa [h0] using hq .L
    have hT0 : o .T 0 = true := by
      have hT := hq .T
      rw [ho .L 1 .T rfl, h12.1] at hT
      simpa using hT
    have hB0 : o .B 0 = true := by
      have hB := hq .B
      rw [ho .L 2 .B rfl, h12.2] at hB
      simpa using hB
    rw [ho .T 0 .B rfl, hT0] at hB0
    exact Bool.false_ne_true hB0
  · by_contra h0
    have h12 : o .R 1 = true ∧ o .R 2 = true := by simpa [h0] using hq .R
    have hT0 : o .T 0 = true := by
      have hT := hq .T
      rw [ho .R 2 .T rfl, h12.2] at hT
      simpa using hT
    have hB0 : o .B 0 = true := by
      have hB := hq .B
      rw [ho .R 1 .B rfl, h12.1] at hB
      simpa using hB
    rw [ho .T 0 .B rfl, hT0] at hB0
    exact Bool.false_ne_true hB0

/- The five internal edges, in the order LT, TR, RB, BL, TB. -/
export KempeClawFree.SourcePreprocessing.Tait (qInc)

export KempeClawFree.SourcePreprocessing.Tait (qPort)

export KempeClawFree.SourcePreprocessing.Tait (qUp)

end KempeClawFreeProofs.Protected.Source.Tait
