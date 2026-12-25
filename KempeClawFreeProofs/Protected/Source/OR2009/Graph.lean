import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.OR2009.Certificates

/-! # Simultaneous Replacement of Every OR Vertex -/

namespace KempeClawFreeProofs.Protected.Source.OR2009

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot IsLegalState slotWeight)

noncomputable section

variable (X : Graph)

export KempeClawFree.SourcePreprocessing.OR2009 (AndVertex)
export KempeClawFree.SourcePreprocessing.OR2009 (OrVertex)
export KempeClawFree.SourcePreprocessing.OR2009 (NewVertex)
export KempeClawFree.SourcePreprocessing.OR2009 (NewEdge)

instance : Fintype (AndVertex X) := Fintype.ofFinite _
instance : Fintype (OrVertex X) := Fintype.ofFinite _

/- The old incidence is retained at an AND vertex and attached to the appropriate
blue port at an OR replacement. -/
export KempeClawFree.SourcePreprocessing.OR2009 (oldInc)

export KempeClawFree.SourcePreprocessing.OR2009 (newInc)

export KempeClawFree.SourcePreprocessing.OR2009 (newAt)

private theorem newAt_oldInc (v : X.V) (j : Slot) :
    newAt X (oldInc X v j) = (.inl (X.edgeAt v j), X.endAt v j) := by
  unfold oldInc
  split
  · rfl
  · simp only [newAt]
    rw [show localAt (inc (.inl j)).1 (inc (.inl j)).2 = .inl j from
      localIncidence.symm_apply_apply (.inl j)]

private theorem newAt_newInc (p : NewEdge X × Bool) : newAt X (newInc X p) = p := by
  rcases p with ⟨e | ⟨v, e⟩, d⟩
  · simp [newInc, newAt_oldInc]
  · simp only [newInc, newAt]
    rw [show localAt (inc (.inr (e, d))).1 (inc (.inr (e, d))).2 = .inr (e, d) from
      localIncidence.symm_apply_apply (.inr (e, d))]

private theorem newInc_newAt (p : NewVertex X × Slot) : newInc X (newAt X p) = p := by
  rcases p with ⟨v | ⟨v, q⟩, j⟩
  · simp [newAt, newInc, oldInc, v.2]
  · have hi : inc (localAt q j) = (q, j) := localIncidence.apply_symm_apply (q, j)
    cases ha : localAt q j with
    | inl s =>
      simp only [ha] at hi
      simp only [newAt, ha, newInc, Graph.endV_edgeAt_endAt, Graph.endSlot_edgeAt_endAt]
      have hv : X.vertexType v.1 ≠ .and := by rw [v.2]; decide
      simp only [oldInc, dite_eq_right hv]
      exact congrArg (fun p : Vertex × Slot =>
        ((Sum.inr (v, p.1) : NewVertex X), p.2)) hi
    | inr ed =>
      rcases ed with ⟨e, d⟩
      simp only [ha] at hi
      simp only [newAt, ha, newInc]
      exact congrArg (fun p : Vertex × Slot =>
        ((Sum.inr (v, p.1) : NewVertex X), p.2)) hi

export KempeClawFree.SourcePreprocessing.OR2009 (incidence)

export KempeClawFree.SourcePreprocessing.OR2009 (newKind)

private theorem oldInc_weight (v : X.V) (j : Slot) :
    slotWeight (newKind X (oldInc X v j).1) (oldInc X v j).2 =
      slotWeight (X.vertexType v) j := by
  unfold oldInc
  split
  · rename_i h
    simp [newKind, h]
  · rename_i h
    have hv : X.vertexType v = .or := by cases hv : X.vertexType v <;> simp_all
    rw [hv]
    exact port_weight j

/- The graph after the replacement of all OR vertices. -/
export KempeClawFree.SourcePreprocessing.OR2009 (graph)

/- All old edge bits are retained; each replacement receives its own interior. -/
export KempeClawFree.SourcePreprocessing.OR2009 (assemble)

export KempeClawFree.SourcePreprocessing.OR2009 (oldOrientation)
export KempeClawFree.SourcePreprocessing.OR2009 (cellOrientation)

@[simp] theorem assemble_old_cell (y : (graph X).Orientation) :
    assemble X (oldOrientation X y) (cellOrientation X y) = y := by
  funext e
  cases e <;> rfl

@[simp] theorem state_and (x : X.Orientation) (z : OrVertex X → Expanded) (v : AndVertex X) :
    (graph X).localState (assemble X x z) (.inl v) = X.localState x v.1 := rfl

@[simp] theorem state_or (x : X.Orientation) (z : OrVertex X → Expanded)
    (v : OrVertex X) (q : Vertex) :
    (graph X).localState (assemble X x z) (.inr (v, q)) =
      localState (X.localState x v.1) (z v) q := by
  funext j
  unfold Graph.localState Graph.edgeAt Graph.endAt
  change decide (assemble X x z (newAt X (.inr (v, q), j)).1 =
    (newAt X (.inr (v, q), j)).2) = _
  cases ha : localAt q j with
  | inl s =>
    simp only [newAt, ha, assemble, localState]
    rfl
  | inr ed => rcases ed with ⟨e, d⟩; simp [newAt, ha, assemble, localState]

theorem assemble_legal_iff (x : X.Orientation) (z : OrVertex X → Expanded) :
    (graph X).IsLegal (assemble X x z) ↔
      (∀ v : AndVertex X, IsLegalState .and (X.localState x v.1)) ∧
      ∀ v : OrVertex X, ExpandedLegal (X.localState x v.1) (z v) := by
  constructor
  · intro h
    exact ⟨fun v => by simpa [newKind] using h (.inl v),
      fun v q => by simpa [newKind] using h (.inr (v, q))⟩
  · rintro ⟨ha, ho⟩ (v | ⟨v, q⟩)
    · simpa [newKind] using ha v
    · simpa [newKind] using ho v q

/-- Every legal orientation of the expanded graph projects to a legal orientation of `X`. -/
theorem oldOrientation_legal (y : (graph X).Orientation) (hy : (graph X).IsLegal y) :
    X.IsLegal (oldOrientation X y) := by
  have hh := (assemble_legal_iff X (oldOrientation X y) (cellOrientation X y)).mp
    (by simpa using hy)
  intro v
  cases hv : X.vertexType v with
  | and => exact hh.1 ⟨v, hv⟩
  | or => exact expanded_or _ _ (hh.2 ⟨v, hv⟩)

/- A legal independent intermediate choice for every replaced OR vertex. -/
export KempeClawFree.SourcePreprocessing.OR2009 (IntermediateChoice)

def canonicalChoice (x : X.LegalConfiguration) : IntermediateChoice X x := fun v =>
  ⟨canonical (X.localState x.1 v.1), canonical_legal _ (by simpa [v.2] using x.2 v.1)⟩

def upWith (x : X.LegalConfiguration) (z : IntermediateChoice X x) :
    (graph X).LegalConfiguration :=
  ⟨assemble X x.1 (fun v => complete (z v).1), (assemble_legal_iff X _ _).mpr
    ⟨fun v => by simpa [v.2] using x.2 v.1,
      fun v => (complete_legal _ _).mpr (z v).2⟩⟩

def up (x : X.LegalConfiguration) : (graph X).LegalConfiguration :=
  upWith X x (canonicalChoice X x)

def down (y : (graph X).LegalConfiguration) : X.LegalConfiguration :=
  ⟨oldOrientation X y.1, oldOrientation_legal X y.1 y.2⟩

@[simp] theorem down_upWith (x : X.LegalConfiguration) (z : IntermediateChoice X x) :
    down X (upWith X x z) = x := rfl

@[simp] theorem down_up (x : X.LegalConfiguration) : down X (up X x) = x := rfl

/-- The expanded graph is protected. -/
theorem protected_graph : (graph X).Protected := by
  intro y hy v hv
  have hh := (assemble_legal_iff X (oldOrientation X y) (cellOrientation X y)).mp
    (by simpa using hy)
  rcases v with v | ⟨v, q⟩
  · cases hv
  · have hs := state_or X (oldOrientation X y) (cellOrientation X y) v q
    rw [assemble_old_cell] at hs
    rw [hs]
    exact expanded_protected _ _ (hh.2 v) q hv

end
end KempeClawFreeProofs.Protected.Source.OR2009
