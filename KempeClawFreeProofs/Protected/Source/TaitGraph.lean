import KempeClawFreeProofs.Protected.Source.TaitPairing
import KempeClawFreeProofs.Protected.Source.QCore

/-!
# The Tait-Coloring Preprocessing Graph with Distinct Edge IDs

An old edge ID names the original edge when matched and the first outer segment
when mismatched. Each mismatch has two additional path segments. Each new OR
vertex has its own port edge. Each paired pair of ports has five internal core
edges. No quotient identifies parallel old edges.
-/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State Colour slotWeight IsLegalState third)

variable (X : Graph) (P : PortPairing X)

abbrev TVertex := X.V ⊕ (Port X ⊕ (P.Core × QVertex))
abbrev TEdge := X.E ⊕ ((MismatchEdge X × Bool) ⊕ (Port X ⊕ (P.Core × Fin 5)))

abbrev oldV (v : X.V) : TVertex X P := .inl v
abbrev newV (g : Port X) : TVertex X P := .inr (.inl g)
abbrev coreV (c : P.Core) (q : QVertex) : TVertex X P := .inr (.inr (c, q))
abbrev oldE (e : X.E) : TEdge X P := .inl e
abbrev pathE (e : MismatchEdge X) (s : Bool) : TEdge X P := .inr (.inl (e, s))
abbrev portE (g : Port X) : TEdge X P := .inr (.inr (.inl g))
abbrev coreE (c : P.Core) (i : Fin 5) : TEdge X P := .inr (.inr (.inr (c, i)))

noncomputable def tIncFun : (TEdge X P × Bool) → (TVertex X P × Slot)
  | (.inl e, b) =>
      if h : Mismatch X e then
        if b then (newV X P (⟨e, h⟩, false), 0)
        else (oldV X P (X.endV e false), X.endSlot e false)
      else (oldV X P (X.endV e b), X.endSlot e b)
  | (.inr (.inl (e, false)), b) => (newV X P (e, b), 1)
  | (.inr (.inl (e, true)), false) => (newV X P (e, true), 0)
  | (.inr (.inl (e, true)), true) => (oldV X P (X.endV e.1 true), X.endSlot e.1 true)
  | (.inr (.inr (.inl g)), false) => (newV X P g, 2)
  | (.inr (.inr (.inl g)), true) =>
      (coreV X P (P.equiv g).1 (qPort (P.equiv g).2), 0)
  | (.inr (.inr (.inr (c, i))), b) => (coreV X P c (qInc i b).1, (qInc i b).2)

noncomputable def tIncInv : (TVertex X P × Slot) → (TEdge X P × Bool)
  | (.inl v, j) =>
      if h : Mismatch X (X.edgeAt v j) then
        if X.endAt v j then (pathE X P ⟨X.edgeAt v j, h⟩ true, true)
        else (oldE X P (X.edgeAt v j), false)
      else (oldE X P (X.edgeAt v j), X.endAt v j)
  | (.inr (.inl (e, false)), 0) => (oldE X P e.1, true)
  | (.inr (.inl (e, true)), 0) => (pathE X P e true, false)
  | (.inr (.inl (e, b)), 1) => (pathE X P e false, b)
  | (.inr (.inl g), 2) => (portE X P g, false)
  | (.inr (.inr (c, .L)), 0) => (portE X P (P.equiv.symm (c, true)), true)
  | (.inr (.inr (c, .L)), 1) => (coreE X P c 0, false)
  | (.inr (.inr (c, .L)), 2) => (coreE X P c 3, true)
  | (.inr (.inr (c, .T)), 0) => (coreE X P c 4, false)
  | (.inr (.inr (c, .T)), 1) => (coreE X P c 0, true)
  | (.inr (.inr (c, .T)), 2) => (coreE X P c 1, false)
  | (.inr (.inr (c, .R)), 0) => (portE X P (P.equiv.symm (c, false)), true)
  | (.inr (.inr (c, .R)), 1) => (coreE X P c 2, false)
  | (.inr (.inr (c, .R)), 2) => (coreE X P c 1, true)
  | (.inr (.inr (c, .B)), 0) => (coreE X P c 4, true)
  | (.inr (.inr (c, .B)), 1) => (coreE X P c 2, true)
  | (.inr (.inr (c, .B)), 2) => (coreE X P c 3, false)

theorem tInc_left_inv : Function.LeftInverse (tIncInv X P) (tIncFun X P) := by
  rintro ⟨e, b⟩
  rcases e with e | (⟨e, s⟩ | (g | ⟨c, i⟩))
  · by_cases h : Mismatch X e <;> cases b <;>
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
            congrArg (fun p => (portE X P p, true)) hp
  · fin_cases i <;> cases b <;> rfl

theorem tInc_right_inv : Function.RightInverse (tIncInv X P) (tIncFun X P) := by
  rintro ⟨v, j⟩
  rcases v with v | (⟨e, b⟩ | ⟨c, q⟩)
  · have hv := X.endV_edgeAt_endAt v j
    have hj := X.endSlot_edgeAt_endAt v j
    by_cases h : Mismatch X (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
      simp [hb] at hv hj <;>
      simp [tIncFun, tIncInv, h, hb, hv, hj, oldV, oldE, pathE]
  · fin_cases j <;> cases b <;>
      simp [tIncFun, tIncInv, e.2, newV, oldE, pathE, portE]
  · cases q <;> fin_cases j <;> simp [tIncFun, tIncInv, coreE, portE, coreV, qPort, qInc]

noncomputable def tIncidence : (TEdge X P × Bool) ≃ (TVertex X P × Slot) where
  toFun := tIncFun X P
  invFun := tIncInv X P
  left_inv := tInc_left_inv X P
  right_inv := tInc_right_inv X P

def tKind : TVertex X P → VertexType
  | .inl v => X.vertexType v
  | .inr (.inl _) => .or
  | .inr (.inr _) => .and

def tWeight : TEdge X P → ℕ
  | .inl e => X.weight e
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (_, i))) => if i = 4 then 2 else 1

theorem tInc_weight (e : TEdge X P) (b : Bool) :
    slotWeight (tKind X P (tIncFun X P (e, b)).1) (tIncFun X P (e, b)).2 = tWeight X P e := by
  rcases e with e | (⟨e, s⟩ | (g | ⟨c, i⟩))
  · by_cases h : Mismatch X e
    · have hw := mismatch_heavy X h
      cases b
      · simpa [tIncFun, h, oldV, tKind, tWeight] using (X.weight_end e false).symm
      · simp [tIncFun, h, newV, tKind, tWeight, slotWeight, hw]
    · simpa [tIncFun, h, oldV, tKind, tWeight] using (X.weight_end e b).symm
  · have hw := mismatch_heavy X e.2
    cases s <;> cases b
    · rfl
    · rfl
    · rfl
    · simpa [tIncFun, oldV, tKind, tWeight] using (X.weight_end e.1 true).symm.trans hw
  · cases b <;> rfl
  · fin_cases i <;> cases b <;> rfl

/-- The cubic multigraph after the Tait construction. -/
noncomputable abbrev tGraph : Graph where
  V := TVertex X P
  E := TEdge X P
  vertexType := tKind X P
  incidence := tIncidence X P
  weight_compatible e := (tInc_weight X P e false).trans (tInc_weight X P e true).symm

end KempeClawFreeProofs.Protected.Source.Tait
