import KempeClawFreeProofs.Protected.Source.Choice.TaitPairing
import KempeClawFreeProofs.Protected.Source.QCore

/-!
# The Tait-Coloring Preprocessing Graph with Distinct Edge IDs

As in `Protected/Source/TaitGraph.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.

An old edge ID names the original edge when matched and the first outer segment
when mismatched. Each mismatch has two additional path segments. Each new OR
vertex has its own port edge. Each paired pair of ports has five internal core
edges. No quotient identifies parallel old edges.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Protected.Source.Tait (QVertex qPort qInc)
open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State Colour slotWeight IsLegalState third)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour) (P : PortPairing X χ)

abbrev TVertex := X.V ⊕ (Port X χ ⊕ (P.Core × QVertex))
abbrev TEdge := X.E ⊕ ((MismatchEdge X χ × Bool) ⊕ (Port X χ ⊕ (P.Core × Fin 5)))

abbrev oldV (v : X.V) : TVertex X χ P := .inl v
abbrev newV (g : Port X χ) : TVertex X χ P := .inr (.inl g)
abbrev coreV (c : P.Core) (q : QVertex) : TVertex X χ P := .inr (.inr (c, q))
abbrev oldE (e : X.E) : TEdge X χ P := .inl e
abbrev pathE (e : MismatchEdge X χ) (s : Bool) : TEdge X χ P := .inr (.inl (e, s))
abbrev portE (g : Port X χ) : TEdge X χ P := .inr (.inr (.inl g))
abbrev coreE (c : P.Core) (i : Fin 5) : TEdge X χ P := .inr (.inr (.inr (c, i)))

noncomputable def tIncFun : (TEdge X χ P × Bool) → (TVertex X χ P × Slot)
  | (.inl e, b) =>
      if h : Mismatch X χ e then
        if b then (newV X χ P (⟨e, h⟩, false), 0)
        else (oldV X χ P (X.endV e false), X.endSlot e false)
      else (oldV X χ P (X.endV e b), X.endSlot e b)
  | (.inr (.inl (e, false)), b) => (newV X χ P (e, b), 1)
  | (.inr (.inl (e, true)), false) => (newV X χ P (e, true), 0)
  | (.inr (.inl (e, true)), true) => (oldV X χ P (X.endV e.1 true), X.endSlot e.1 true)
  | (.inr (.inr (.inl g)), false) => (newV X χ P g, 2)
  | (.inr (.inr (.inl g)), true) =>
      (coreV X χ P (P.equiv g).1 (qPort (P.equiv g).2), 0)
  | (.inr (.inr (.inr (c, i))), b) => (coreV X χ P c (qInc i b).1, (qInc i b).2)

noncomputable def tIncInv : (TVertex X χ P × Slot) → (TEdge X χ P × Bool)
  | (.inl v, j) =>
      if h : Mismatch X χ (X.edgeAt v j) then
        if X.endAt v j then (pathE X χ P ⟨X.edgeAt v j, h⟩ true, true)
        else (oldE X χ P (X.edgeAt v j), false)
      else (oldE X χ P (X.edgeAt v j), X.endAt v j)
  | (.inr (.inl (e, false)), 0) => (oldE X χ P e.1, true)
  | (.inr (.inl (e, true)), 0) => (pathE X χ P e true, false)
  | (.inr (.inl (e, b)), 1) => (pathE X χ P e false, b)
  | (.inr (.inl g), 2) => (portE X χ P g, false)
  | (.inr (.inr (c, .L)), 0) => (portE X χ P (P.equiv.symm (c, true)), true)
  | (.inr (.inr (c, .L)), 1) => (coreE X χ P c 0, false)
  | (.inr (.inr (c, .L)), 2) => (coreE X χ P c 3, true)
  | (.inr (.inr (c, .T)), 0) => (coreE X χ P c 4, false)
  | (.inr (.inr (c, .T)), 1) => (coreE X χ P c 0, true)
  | (.inr (.inr (c, .T)), 2) => (coreE X χ P c 1, false)
  | (.inr (.inr (c, .R)), 0) => (portE X χ P (P.equiv.symm (c, false)), true)
  | (.inr (.inr (c, .R)), 1) => (coreE X χ P c 2, false)
  | (.inr (.inr (c, .R)), 2) => (coreE X χ P c 1, true)
  | (.inr (.inr (c, .B)), 0) => (coreE X χ P c 4, true)
  | (.inr (.inr (c, .B)), 1) => (coreE X χ P c 2, true)
  | (.inr (.inr (c, .B)), 2) => (coreE X χ P c 3, false)

theorem tInc_left_inv : Function.LeftInverse (tIncInv X χ P) (tIncFun X χ P) := by
  rintro ⟨e, b⟩
  rcases e with e | (⟨e, s⟩ | (g | ⟨c, i⟩))
  · by_cases h : Mismatch X χ e <;> cases b <;>
      simp [tIncFun, tIncInv, h, oldV, newV, oldE]
  · cases s <;> cases b <;>
      simp [tIncFun, tIncInv, e.2, oldV, newV, pathE]
  · cases b
    · rcases g with ⟨e, s⟩
      cases s <;> rfl
    · have hp := P.equiv.symm_apply_apply g
      cases h : P.equiv g with
      | mk c b =>
        rw [h] at hp
        cases b <;>
          simpa [tIncFun, tIncInv, h, coreV, qPort] using
            congrArg (fun p => (portE X χ P p, true)) hp
  · fin_cases i <;> cases b <;> rfl

theorem tInc_right_inv : Function.RightInverse (tIncInv X χ P) (tIncFun X χ P) := by
  rintro ⟨v, j⟩
  rcases v with v | (⟨e, b⟩ | ⟨c, q⟩)
  · have hv := X.endV_edgeAt_endAt v j
    have hj := X.endSlot_edgeAt_endAt v j
    by_cases h : Mismatch X χ (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
      simp [hb] at hv hj <;>
      simp [tIncFun, tIncInv, h, hb, hv, hj, oldV, oldE, pathE]
  · fin_cases j <;> cases b <;>
      simp [tIncFun, tIncInv, e.2, newV, oldE, pathE, portE]
  · cases q <;> fin_cases j <;> simp [tIncFun, tIncInv, coreE, portE, coreV, qPort, qInc]

noncomputable def tIncidence : (TEdge X χ P × Bool) ≃ (TVertex X χ P × Slot) where
  toFun := tIncFun X χ P
  invFun := tIncInv X χ P
  left_inv := tInc_left_inv X χ P
  right_inv := tInc_right_inv X χ P

def tKind : TVertex X χ P → VertexType
  | .inl v => X.vertexType v
  | .inr (.inl _) => .or
  | .inr (.inr _) => .and

def tWeight : TEdge X χ P → ℕ
  | .inl e => X.weight e
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (_, i))) => if i = 4 then 2 else 1

theorem tInc_weight (e : TEdge X χ P) (b : Bool) :
    slotWeight (tKind X χ P (tIncFun X χ P (e, b)).1) (tIncFun X χ P (e, b)).2 = tWeight X χ P e := by
  rcases e with e | (⟨e, s⟩ | (g | ⟨c, i⟩))
  · by_cases h : Mismatch X χ e
    · have hw := mismatch_heavy X χ h
      cases b
      · simpa [tIncFun, h, oldV, tKind, tWeight] using (X.weight_end e false).symm
      · simp [tIncFun, h, newV, tKind, tWeight, slotWeight, hw]
    · simpa [tIncFun, h, oldV, tKind, tWeight] using (X.weight_end e b).symm
  · have hw := mismatch_heavy X χ e.2
    cases s <;> cases b
    · rfl
    · rfl
    · rfl
    · simpa [tIncFun, oldV, tKind, tWeight] using (X.weight_end e.1 true).symm.trans hw
  · cases b <;> rfl
  · fin_cases i <;> cases b <;> rfl

/-- The cubic multigraph after the Tait construction. -/
noncomputable abbrev tGraph : Graph where
  V := TVertex X χ P
  E := TEdge X χ P
  vertexType := tKind X χ P
  incidence := tIncidence X χ P
  weight_compatible e := (tInc_weight X χ P e false).trans (tInc_weight X χ P e true).symm

end KempeClawFreeProofs.Protected.Source.TaitChoice
