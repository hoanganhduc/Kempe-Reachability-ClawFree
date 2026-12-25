import KempeClawFreeProofs.Source.Slotted
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A Counting Fact for the Tait Coloring

`lem:free-parity` says that every color is the color of an even number of ports. Its proofs in
`KempeClawFreeProofs.Protected.Source.TaitPairing` and
`KempeClawFreeProofs.Protected.Source.Choice.TaitPairing` use the following fact.
-/

namespace KempeClawFreeProofs.Source.Tait

open KempeClawFree.ConstraintLogic

noncomputable section

/-- A finite type with an involution without fixed points has an even number of elements. -/
theorem even_card_of_involution {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Involutive f) (hne : ∀ a, f a ≠ a) : Even (Nat.card α) := by
  classical
  have := Fintype.ofFinite α
  have h2 : (hf.toPerm f) ^ 2 = 1 := by
    ext a
    simp [sq, hf a]
  have hsupp : (hf.toPerm f).supportFinset = Finset.univ := by
    ext a
    simp [Equiv.Perm.mem_supportFinset_iff, hne a]
  have := Equiv.Perm.two_dvd_card_supportFinset h2
  rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  exact even_iff_two_dvd.mpr this

end

end KempeClawFreeProofs.Source.Tait
