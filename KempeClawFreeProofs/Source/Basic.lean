import KempeClawFree.ProtectedSource
import KempeClawFree.ConstraintLogic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Slots, Weights, Local States and Colors

The vocabulary of the slotted form of the source graphs of `sec:ncl`. The three edges at a vertex
are numbered by the slots `0`, `1` and `2`, and slot `0` holds the edge of weight `2` at an AND
vertex, so the weight of the edge at a slot is read from the type of the vertex (`slotWeight`).
The local state of a vertex records, for every slot, whether the edge at the slot is directed
towards the vertex, and `IsLegalState` singles out the states with inflow at least `2`
(`two_le_sum_iff_legal`). The colors are `0`, `1` and `2`, and `third a b` is the color other
than `a` and `b`.
-/

namespace KempeClawFreeProofs.Source

open KempeClawFree.ConstraintLogic

/- The three slots of a vertex; slot `0` holds the edge of weight `2` of an AND vertex. -/
export KempeClawFree.ProtectedSource (Slot)

/- The weight of the edge at slot `j` of a vertex of type `K`: `2` at an OR vertex, and `2`, `1`
and `1` at slots `0`, `1` and `2` of an AND vertex. -/
export KempeClawFree.ProtectedSource (slotWeight)

theorem slotWeight_eq_one_or_two (K : VertexType) (j : Slot) :
    slotWeight K j = 1 ∨ slotWeight K j = 2 := by
  cases K <;> fin_cases j <;> simp [slotWeight]

/-- At an AND vertex, only slot `0` has weight `2`. -/
theorem slotWeight_and_eq_two_iff (j : Slot) : slotWeight .and j = 2 ↔ j = 0 := by
  fin_cases j <;> simp [slotWeight]

/- A local state: for every slot, whether the edge at the slot is directed towards the vertex. -/
export KempeClawFree.ProtectedSource (State)

/- The legal local states of a vertex of type `K`, that is, the states of inflow at least `2`: at
an OR vertex, some edge is directed towards the vertex; at an AND vertex, the edge of weight `2`
is, or both edges of weight `1` are. -/
export KempeClawFree.ProtectedSource (IsLegalState)

/-- The inflow of a local state is at least `2` exactly when the state is legal. -/
theorem two_le_sum_iff_legal (K : VertexType) (β : State) :
    2 ≤ ∑ j, (if β j then slotWeight K j else 0) ↔ IsLegalState K β := by
  rw [Fin.sum_univ_three]
  cases K <;> cases h0 : β 0 <;> cases h1 : β 1 <;> cases h2 : β 2 <;>
    simp [slotWeight, IsLegalState, h0, h1, h2]

/-- A state with more inward edges than a legal state is legal. -/
theorem IsLegalState.mono {K : VertexType} {β β' : State} (h : ∀ j, β j = true → β' j = true)
    (hβ : IsLegalState K β) : IsLegalState K β' := by
  cases K
  · rcases hβ with h0 | ⟨h1, h2⟩
    · exact Or.inl (h _ h0)
    · exact Or.inr ⟨h _ h1, h _ h2⟩
  · rcases hβ with h0 | h1 | h2
    · exact Or.inl (h _ h0)
    · exact Or.inr (Or.inl (h _ h1))
    · exact Or.inr (Or.inr (h _ h2))

/-- A function on the slots whose three values are distinct is injective. -/
theorem slot_injective_of_ne {α : Type*} {f : Slot → α} (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2)
    (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | (exfalso; first
        | exact h01 hjk | exact h02 hjk | exact h12 hjk
        | exact h01 hjk.symm | exact h02 hjk.symm | exact h12 hjk.symm)

theorem card_slot : Nat.card Slot = 3 := Nat.card_fin 3

/- The three colors of a Tait coloring. -/
export KempeClawFree.ProtectedSource (Colour)

/-- Every color is one of three distinct colors. -/
theorem colour_eq_of_ne {a b c : Colour} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Colour) :
    x = a ∨ x = b ∨ x = c := by
  revert a b c x
  decide

/- The color other than `a` and `b`; when `a = b`, one of the two other colors. -/
export KempeClawFree.ProtectedSource (third)

theorem third_ne_left (a b : Colour) : third a b ≠ a :=
  (Classical.choose_spec (Fin.exists_ne_and_ne_of_two_lt a b (by omega))).1

theorem third_ne_right (a b : Colour) : third a b ≠ b :=
  (Classical.choose_spec (Fin.exists_ne_and_ne_of_two_lt a b (by omega))).2

/-- For `a ≠ b`, the color `third a b` is the color outside `{a, b}`. -/
theorem third_unique {a b c : Colour} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    third a b = c := by
  rcases colour_eq_of_ne hab hca.symm hcb.symm (third a b) with h | h | h
  · exact absurd h (third_ne_left a b)
  · exact absurd h (third_ne_right a b)
  · exact h

theorem third_comm (a b : Colour) : third a b = third b a := by
  by_cases h : a = b
  · rw [h]
  · exact (third_unique (fun h' => h h'.symm) (third_ne_right a b) (third_ne_left a b)).symm

end KempeClawFreeProofs.Source

namespace KempeClawFree.ProtectedSource.IsLegalState
export KempeClawFreeProofs.Source.IsLegalState (mono)
end KempeClawFree.ProtectedSource.IsLegalState
