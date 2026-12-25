import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.Reduction
import Mathlib.Data.Fintype.Pi

/-! # The Thirteen-Vertex Protected OR Replacement

The eleven core edges retain the order of the intermediate replacement. The
last seven edges form the paired converter and are directed to their second
ends in every selected endpoint. No restriction is imposed on arbitrary legal
orientations of the expanded gadget.
-/

namespace KempeClawFreeProofs.Protected.Source.OR2009

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State IsLegalState slotWeight)

export KempeClawFree.SourcePreprocessing.OR2009 (Vertex)
export KempeClawFree.SourcePreprocessing.OR2009 (InternalEdge)
export KempeClawFree.SourcePreprocessing.OR2009 (CoreEdge)
export KempeClawFree.SourcePreprocessing.OR2009 (Boundary)
export KempeClawFree.SourcePreprocessing.OR2009 (Interior)
export KempeClawFree.SourcePreprocessing.OR2009 (Expanded)

export KempeClawFree.SourcePreprocessing.OR2009 (tL)
export KempeClawFree.SourcePreprocessing.OR2009 (tM)
export KempeClawFree.SourcePreprocessing.OR2009 (tR)
export KempeClawFree.SourcePreprocessing.OR2009 (bL)
export KempeClawFree.SourcePreprocessing.OR2009 (bR)
export KempeClawFree.SourcePreprocessing.OR2009 (uL)
export KempeClawFree.SourcePreprocessing.OR2009 (uR)
export KempeClawFree.SourcePreprocessing.OR2009 (aL)
export KempeClawFree.SourcePreprocessing.OR2009 (aR)
export KempeClawFree.SourcePreprocessing.OR2009 (t)
export KempeClawFree.SourcePreprocessing.OR2009 (l)
export KempeClawFree.SourcePreprocessing.OR2009 (r)
export KempeClawFree.SourcePreprocessing.OR2009 (b)

export KempeClawFree.SourcePreprocessing.OR2009 (kind)

/- An exterior port, or a named end of an internal edge. -/
export KempeClawFree.SourcePreprocessing.OR2009 (LocalIncidence)

/- Endpoints and slots in the fixed eighteen-edge order. -/
export KempeClawFree.SourcePreprocessing.OR2009 (inc)

/- The full incidence list, with the designated protected pairs in slots 0 and 2. -/
export KempeClawFree.SourcePreprocessing.OR2009 (localAt)

set_option maxRecDepth 4096 in
private theorem at_inc : ∀ q : LocalIncidence, localAt (inc q).1 (inc q).2 = q := by decide

set_option maxRecDepth 4096 in
private theorem inc_at : ∀ v j, inc (localAt v j) = (v, j) := by decide

export KempeClawFree.SourcePreprocessing.OR2009 (localIncidence)

theorem weight_compatible : ∀ e : InternalEdge,
    slotWeight (kind (inc (.inr (e, false))).1) (inc (.inr (e, false))).2 =
      slotWeight (kind (inc (.inr (e, true))).1) (inc (.inr (e, true))).2 := by decide

theorem port_weight : ∀ j : Slot,
    slotWeight (kind (inc (.inl j)).1) (inc (.inl j)).2 = 2 := by decide

export KempeClawFree.SourcePreprocessing.OR2009 (localState)


export KempeClawFree.SourcePreprocessing.OR2009 (ExpandedLegal)

instance (β : Boundary) (x : Expanded) : Decidable (ExpandedLegal β x) :=
  inferInstanceAs (Decidable (∀ v, IsLegalState (kind v) (localState β x v)))

/- Ordinary legality of the seven core vertices and the two degree-two
attachments with threshold one. This intermediate object is not cubic. -/
export KempeClawFree.SourcePreprocessing.OR2009 (IntermediateLegal)

instance (β : Boundary) (x : Interior) : Decidable (IntermediateLegal β x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/- The fixed paired-converter completion used in both endpoints. -/
export KempeClawFree.SourcePreprocessing.OR2009 (complete)

export KempeClawFree.SourcePreprocessing.OR2009 (restrict)

@[simp] theorem restrict_complete (x : Interior) : restrict (complete x) = x := by
  funext e
  simp [restrict, complete]

export KempeClawFree.SourcePreprocessing.OR2009 (bits)

/- The canonical intermediate orientation, prioritizing inward ports C, A, B. -/
export KempeClawFree.SourcePreprocessing.OR2009 (canonical)

/- Changing one of the eleven intermediate edges, with the boundary fixed. -/
export KempeClawFree.SourcePreprocessing.OR2009 (InteriorStep)

export KempeClawFree.SourcePreprocessing.OR2009 (IntermediateReachable)

end KempeClawFreeProofs.Protected.Source.OR2009
