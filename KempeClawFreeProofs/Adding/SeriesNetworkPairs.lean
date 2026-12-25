import KempeClawFreeProofs.Adding.SeriesGatePairs
import KempeClawFreeProofs.Protected.NetworkCover

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Adding (DigonCover NegIface)
open scoped Classical

variable {k : ℕ} (I : Network.Input) {hk : 3 ≤ k}
  {Dn : DigonCover (negator k) (negator 3) k}

noncomputable def networkPairEquiv (hD : NegIface hk Dn) :
    KempeClawFreeProofs.Adding.SeriesGlue.SurvivingPair (netCovers I hD) (I.netPairs hk) ≃
      I.PairIdx 3 where
  toFun j := match j.val with
    | ⟨f, .inl (i, b)⟩ => ⟨f, .inl (i, b)⟩
    | ⟨f, .inr (.inl (e, b))⟩ => ⟨f, .inr (.inl (e, b))⟩
    | ⟨f, .inr (.inr (e, _))⟩ => ⟨f, .inr (.inr (e, 0))⟩
  invFun j := match j with
    | ⟨f, .inl (i, b)⟩ => ⟨⟨f, .inl (i, b)⟩, (hD.input b).1⟩
    | ⟨f, .inr (.inl (e, b))⟩ => ⟨⟨f, .inr (.inl (e, b))⟩, by
        cases e
        · exact (hD.input b).1
        · exact (hD.output b).1⟩
    | ⟨f, .inr (.inr (e, _))⟩ => ⟨⟨f, .inr (.inr (e, ⟨0, by omega⟩))⟩, by
        exact fun h => (hD.residual_isAdded ⟨0, by omega⟩).mp h rfl⟩
  left_inv := by
    rintro ⟨⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩, h⟩
    · rfl
    · rfl
    · have hm : m.val = 0 := by
        by_contra hm
        exact h ((hD.residual_isAdded m).mpr hm)
      apply Subtype.ext
      refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply congrArg Sum.inr
      apply congrArg Sum.inr
      apply congrArg (fun z => (e, z))
      apply Fin.ext
      exact hm.symm
  right_inv := by
    rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
    · rfl
    · rfl
    · refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply congrArg Sum.inr
      apply congrArg Sum.inr
      apply congrArg (fun z => (e, z))
      apply Fin.ext
      change 0 = m.val
      have hm : m.val < 1 := m.isLt
      omega

/-- Exact matching of all surviving network joins. In particular each cubic residual join
has exactly one surviving high-color preimage. Both named ends commute with the cover. -/
noncomputable def networkExactPairs (hD : NegIface hk Dn) :
    KempeClawFreeProofs.Adding.SeriesGlue.ExactPairs (netCovers I hD)
      (I.netPairs hk) (I.netPairs (le_refl 3)) where
  compatible := netPairCompat hD
  pairEquiv := networkPairEquiv I hD
  dropped_eq := by
    rintro ⟨⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩, h⟩
    · exact Sigma.ext rfl (heq_of_eq (hD.input b).2.2)
    · cases e
      · exact Sigma.ext rfl (heq_of_eq (hD.input b).2.2)
      · exact Sigma.ext rfl (heq_of_eq (hD.output b).2.2)
    · have hm : m.val = 0 := by
        by_contra hm
        exact h ((hD.residual_isAdded m).mpr hm)
      exact Sigma.ext rfl (heq_of_eq (hD.residual_overEdge m hm))
  representative_eq := by
    rintro ⟨⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩, h⟩
    · exact Sigma.ext rfl (heq_of_eq (hD.output b).2.2)
    · exact Sigma.ext rfl (heq_of_eq
        (gateCover_slot hD (I.X.vertexType (I.endV f e)) (I.endSlot f e) b).2.2)
    · rfl

end KempeClawFreeProofs.Protected.Adding
