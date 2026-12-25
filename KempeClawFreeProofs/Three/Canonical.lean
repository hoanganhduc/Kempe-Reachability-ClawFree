import Mathlib.Data.Fintype.Perm
import KempeClawFreeProofs.Source.Slotting
import KempeClawFreeProofs.Three.GateColouring

/-!
# Lemmas for the Canonical Coloring with Three Colors

Facts on the three colors and on parities, each checked by cases. The canonical coloring of
`def:encoder` and its properties (`lem:encoder-local`) are in
`KempeClawFreeProofs.Protected.Canonical`.
-/

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Gates
open KempeClawFreeProofs.Source (Slot State IsLegalState)

/-! ## A Bijection of Three Colors Commutes with `third` -/

/-- A permutation of the three colors commutes with `third`. -/
theorem perm_third (σ : Equiv.Perm (Fin 3)) (x y : Fin 3) : σ (third x y) = third (σ x) (σ y) := by
  revert σ x y; decide

/-- Applying `third a` twice, on the left, returns the original color. -/
theorem third_third_left (a c : Fin 3) : third a (third a c) = c := by
  revert a c; decide

/-! ## Parities -/

/-- A helper: `xor a b = true` exactly when `a ≠ b`. -/
theorem xor_eq_true_iff (a b : Bool) : xor a b = true ↔ a ≠ b := by
  revert a b; decide

/-- A pure parity identity: with `decide (pu = pv)` recording whether `pu = pv`, the equality type
at `pu` carries over to the complemented bit at `pv`. -/
theorem xor_parity_bool (a pu pv : Bool) : xor (xor a pu) (decide (pu = pv)) = xor (!a) pv := by
  revert a pu pv; decide

theorem decide_succ_mod_two (n : ℕ) : decide ((n + 1) % 2 = 1) = !(decide (n % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (n + 1) % 2 = 1 := by omega
    simp [h, h2]
  · have h2 : (n + 1) % 2 = 0 := by omega
    simp [h, h2]

end KempeClawFreeProofs.Three
