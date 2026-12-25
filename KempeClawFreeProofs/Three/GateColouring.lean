import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Gates
import KempeClawFreeProofs.Three.W3

/-!
# Lemmas for the Gate Colorings with Three Colors

With `k = 3`, a gate is a glue of copies of `W_3` and of stars, and its coloring is given by
`Pairing.colouring` from colorings of these components that agree on every pair
(`PairData.agree`). A star receives three distinct colors (`starColouring_isColouring`). The gate
colorings of `def:gate-colouring` are in `KempeClawFreeProofs.Protected.GateColouring`.
-/

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Gates
open KempeClawFreeProofs.Source (Slot State IsLegalState)

/-! ## Agreement on the Pairs -/

/-- Component colorings that agree on the two edges of every pair of `P` agree in the form
needed by `Pairing.colouring_emb_emap`, `Pairing.restrict_colouring` and
`Pairing.isColouring_colouring`. -/
theorem _root_.KempeClawFreeProofs.Gates.PairData.agree {ι : Type} {F : ι → Multipole} {J : Type}
    (P : PairData F J) {k : ℕ} (c : ∀ i, (F i).Edge → Fin k)
    (h : ∀ j, c (P.d j).1 (P.d j).2 = c (P.r j).1 (P.r j).2) :
    ∀ e r, P.toPairing.drop e = some r → c e.1 e.2 = c r.1 r.2 := by
  intro e r hd
  obtain ⟨j, rfl, rfl⟩ := P.drop_eq_some_iff.1 hd
  exact h j

end KempeClawFreeProofs.Three

namespace KempeClawFree.ProtectedGates.Gates.PairData
export KempeClawFreeProofs.Gates.PairData (agree)
end KempeClawFree.ProtectedGates.Gates.PairData

namespace KempeClawFreeProofs.Three
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Gates
open KempeClawFreeProofs.Source (Slot State IsLegalState)

/-! ## States -/

/-- A state is the vector of its three bits. -/
theorem vec_apply (β : State) (j : Slot) : ![β 0, β 1, β 2] j = β j := by
  fin_cases j <;> rfl

/-! ## Stars -/

/- The coloring of a star with the colors `x` and `y` on its attachment edges `Sum.inl false`
and `Sum.inl true` and the color `z` on its further dangling edge. -/
export KempeClawFree.CanonicalColourings.Three (starColouring)

/-- A star with three distinct colors is properly colored. -/
theorem starColouring_isColouring {x y z : Fin 3} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (KempeClawFreeProofs.Gates.star 3).IsColouring 3 (starColouring x y z) := by
  rintro v e f - - hef
  rcases e with (_ | _) | m <;> rcases f with (_ | _) | m'
  · exact absurd rfl hef
  · exact h.1
  · exact h.2.1
  · exact h.1.symm
  · exact absurd rfl hef
  · exact h.2.2
  · exact h.2.1.symm
  · exact h.2.2.symm
  · exact absurd (congrArg Sum.inr (Fin.ext (by have := m.2; have := m'.2; omega))) hef

/-! ## The Third Color -/

/-- The third color of two distinct colors differs from both. -/
theorem ne_third {x y : Fin 3} (h : x ≠ y) : x ≠ third x y ∧ y ≠ third x y := by
  revert x y
  decide

end KempeClawFreeProofs.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Three
export KempeClawFreeProofs.Three (vec_apply starColouring_isColouring ne_third)
end KempeClawFree.CanonicalColourings.Three
