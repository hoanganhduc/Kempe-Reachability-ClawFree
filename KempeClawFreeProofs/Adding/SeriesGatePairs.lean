import KempeClawFreeProofs.Adding.SeriesGlueCompatibility
import KempeClawFreeProofs.Protected.GateCover

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates KempeClawFreeProofs.Negator
open scoped Classical

variable {k : ℕ} {hk : 3 ≤ k} {Dn : DigonCover (negator k) (negator 3) k}

theorem orPair_survives (hD : NegIface hk Dn) (j : Fin 2 ⊕ Bool) :
    ¬ (orCovers hk Dn ((orPairs hk).d j).1).IsAdded ((orPairs hk).d j).2 := by
  rcases j with i | b
  · exact hD.inputA.1
  · exact id

/-- Every physical OR pair survives, and the correspondence commutes with both ends. -/
noncomputable def orExactPairs (hD : NegIface hk Dn) :
    SeriesGlue.ExactPairs (orCovers hk Dn) (orPairs hk) (orPairs (le_refl 3)) where
  compatible := orPairCompat hD
  pairEquiv := Equiv.subtypeUnivEquiv (orPair_survives hD)
  dropped_eq := by
    rintro ⟨i | b, h⟩
    · change (⟨.inl i.succ, Dn.overEdge (inputA hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputA.2.2]
      rfl
    · rfl
  representative_eq := by
    rintro ⟨i | b, h⟩
    · change (⟨.inl i.castSucc, Dn.overEdge (inputB hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputB.2.2]
      rfl
    · cases b
      · change (⟨.inl 0, Dn.overEdge (inputA hk)⟩ : Edge (orFamily 3)) = _
        rw [hD.inputA.2.2]
        rfl
      · change (⟨.inl 2, Dn.overEdge (inputB hk)⟩ : Edge (orFamily 3)) = _
        rw [hD.inputB.2.2]
        rfl

end KempeClawFreeProofs.Adding

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
open KempeClawFreeProofs.Adding (DigonCover NegIface)
open scoped Classical

variable {k : ℕ} {hk : 3 ≤ k} {Dn : DigonCover (negator k) (negator 3) k}

noncomputable def andPairEquiv :
    KempeClawFreeProofs.Adding.SeriesGlue.SurvivingPair (andCovers hk Dn) (andPairs hk) ≃
      (Fin 3 ⊕ Fin (3 - 2)) where
  toFun j := match j.val with
    | .inl i => .inl i
    | .inr _ => .inr 0
  invFun j := match j with
    | .inl i => ⟨.inl i, id⟩
    | .inr _ => ⟨.inr ⟨0, by omega⟩, by
        change ¬ ((0 : ℕ) ≠ 0)
        simp⟩
  left_inv := by
    rintro ⟨i | m, h⟩
    · rfl
    · apply Subtype.ext
      apply congrArg Sum.inr
      apply Fin.ext
      change 0 = m.val
      have hm : ¬ (m.val ≠ 0) := h
      omega
  right_inv := by
    rintro (i | m)
    · rfl
    · apply congrArg Sum.inr
      apply Fin.ext
      change 0 = m.val
      have hm : m.val < 1 := m.isLt
      omega

/-- The three fixed joins and exactly the residual join of raw index zero survive in the AND
gate. -/
noncomputable def andExactPairs (hD : NegIface hk Dn) :
    KempeClawFreeProofs.Adding.SeriesGlue.ExactPairs (andCovers hk Dn)
      (andPairs hk) (andPairs (le_refl 3)) where
  compatible := andPairCompat hD
  pairEquiv := andPairEquiv
  dropped_eq := by
    rintro ⟨i | m, h⟩ <;> rfl
  representative_eq := by
    rintro ⟨i | m, h⟩
    · fin_cases i
      · change (⟨.inl 0, Dn.overEdge (inputA hk)⟩ : Edge (andFamily 3)) = _
        rw [hD.inputA.2.2]
        rfl
      · change (⟨.inl 0, Dn.overEdge (outputD hk)⟩ : Edge (andFamily 3)) = _
        rw [hD.outputD.2.2]
        rfl
      · change (⟨.inl 1, Dn.overEdge (inputB hk)⟩ : Edge (andFamily 3)) = _
        rw [hD.inputB.2.2]
        rfl
    · have hm : m.val = 0 := by
        have h' : ¬ (m.val ≠ 0) := h
        omega
      change (⟨.inl 1, Dn.overEdge (residual m)⟩ : Edge (andFamily 3)) = _
      rw [hD.residual_overEdge m hm]
      rfl

end KempeClawFreeProofs.Protected.Adding
