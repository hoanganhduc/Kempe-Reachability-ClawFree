import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.SeriesGlueIndices
import KempeClawFreeProofs.Adding.SeriesNegator
import KempeClawFreeProofs.Protected.Network

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Glue KempeClawFreeProofs.Gates
  KempeClawFreeProofs.Negator

export KempeClawFree.AddedColours.Adding (orLocalSeriesCount)

export KempeClawFree.AddedColours.Adding (orSeriesCount)

theorem orSeriesCount_slot (k : ℕ) (j : Fin 3) (b : Bool) :
    orSeriesCount k (orSlot (le_refl 3) j b) = if b then k - 3 else 3 * (k - 3) := by
  change SeriesGlue.count _ _
    (((orPairs (le_refl 3)).toPairing.emb (.inl j)).emap (output (le_refl 3) b)) = _
  rw [SeriesGlue.count_emb_unpaired (orLocalSeriesCount k)
    (orPairs (le_refl 3)).toPairing ⟨.inl j, output (le_refl 3) b⟩
    ((orPairs (le_refl 3)).drop_eq_none_iff.mpr (orDrop_ne_output (le_refl 3) j b))
    ((orPairs (le_refl 3)).partner_eq_none_iff _ |>.mpr
      (orName_ne_output (le_refl 3) j b))]
  cases b <;> rfl

end KempeClawFreeProofs.Adding

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Source (Slot)
open KempeClawFreeProofs.Adding (negatorSeriesCount orSeriesCount orSeriesCount_slot)

export KempeClawFree.AddedColours.Protected.Adding (andLocalSeriesCount)

export KempeClawFree.AddedColours.Protected.Adding (andSeriesCount)

export KempeClawFree.AddedColours.Protected.Adding (andSlotSeriesCount)

theorem andSeriesCount_slot (k : ℕ) (j : Slot) (b : Bool) :
    andSeriesCount k (andSlot (le_refl 3) j b) = andSlotSeriesCount k j b := by
  change KempeClawFreeProofs.Adding.SeriesGlue.count _ _
    (((andPairs (le_refl 3)).toPairing.emb (andSlotEdge (le_refl 3) j b).1).emap
      (andSlotEdge (le_refl 3) j b).2) = _
  rw [KempeClawFreeProofs.Adding.SeriesGlue.count_emb_unpaired (andLocalSeriesCount k)
    (andPairs (le_refl 3)).toPairing (andSlotEdge (le_refl 3) j b)
    ((andPairs (le_refl 3)).drop_eq_none_iff.mpr (andDrop_ne_slot (le_refl 3) j b))
    ((andPairs (le_refl 3)).partner_eq_none_iff _ |>.mpr
      (andName_ne_slot (le_refl 3) j b))]
  fin_cases j <;> cases b <;> rfl

export KempeClawFree.AddedColours.Protected.Adding (gateSeriesCount)

export KempeClawFree.AddedColours.Protected.Adding (slotSeriesCount)

theorem gateSeriesCount_slot (k : ℕ) (t : VertexType) (j : Slot) (b : Bool) :
    gateSeriesCount k t (slot (le_refl 3) t j b) = slotSeriesCount k t j b := by
  cases t
  · exact andSeriesCount_slot k j b
  · exact orSeriesCount_slot k j (orCoord j b)

export KempeClawFree.AddedColours.Protected.Adding (networkLocalSeriesCount)

export KempeClawFree.AddedColours.Protected.Adding (seriesCount)

theorem seriesCount_internal (I : Network.Input) (k : ℕ) (f : I.X.E)
    (i : Fin (I.wireLength f - 1)) (b : Bool) :
    seriesCount I k
      (((I.netPairs (le_refl 3)).toPairing.emb
        ((I.netPairs (le_refl 3)).d ⟨f, .inl (i, b)⟩).1).emap
          ((I.netPairs (le_refl 3)).d ⟨f, .inl (i, b)⟩).2) =
      if b then k - 3 else 3 * (k - 3) := by
  rw [seriesCount, KempeClawFreeProofs.Adding.SeriesGlue.count_emb_of_drop (networkLocalSeriesCount I k)
    (I.netPairs (le_refl 3)).toPairing _ _
    ((I.netPairs (le_refl 3)).drop_d ⟨f, .inl (i, b)⟩)]
  cases b <;> rfl

theorem seriesCount_end (I : Network.Input) (k : ℕ) (f : I.X.E) (e b : Bool) :
    seriesCount I k
      (((I.netPairs (le_refl 3)).toPairing.emb
        ((I.netPairs (le_refl 3)).d ⟨f, .inr (.inl (e, b))⟩).1).emap
          ((I.netPairs (le_refl 3)).d ⟨f, .inr (.inl (e, b))⟩).2) =
      slotSeriesCount k (I.X.vertexType (I.endV f e)) (I.endSlot f e) b +
        (if e then (if b then k - 3 else 3 * (k - 3)) else 0) := by
  rw [seriesCount, KempeClawFreeProofs.Adding.SeriesGlue.count_emb_of_drop (networkLocalSeriesCount I k)
    (I.netPairs (le_refl 3)).toPairing _ _
    ((I.netPairs (le_refl 3)).drop_d ⟨f, .inr (.inl (e, b))⟩)]
  change gateSeriesCount k _ (slot (le_refl 3) _ _ b) +
    negatorSeriesCount k (Input.endConnector (le_refl 3) e b) = _
  rw [gateSeriesCount_slot]
  cases e <;> cases b <;> rfl

end KempeClawFreeProofs.Protected.Adding
