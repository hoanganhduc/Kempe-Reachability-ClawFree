import KempeClawFreeProofs.Adding.GateCover
import KempeClawFreeProofs.Adding.NegatorCover
import KempeClawFreeProofs.Source.Bridge
import KempeClawFreeProofs.Source.Colour
import KempeClawFreeProofs.Projection
import KempeClawFreeProofs.ClosureMoves
import KempeClawFreeProofs.BlocksMoves
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The Digon Cover of a Negator on Its Dangling Edges

`negatorCover_negIface` says that the digon cover `negatorCover` of one negator has the behavior on
the dangling edges (`NegIface`) that the covers of the gates and of the network need.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Kempe KempeClawFreeProofs.Projection

variable {k : ℕ}

/-- The digon cover of one negator has the expected behavior on its dangling edges. -/
theorem negatorCover_negIface (hk : 3 ≤ k) : NegIface hk (negatorCover hk) where
  inputA := negatorCover_inputA hk
  inputB := negatorCover_inputB hk
  outputC := negatorCover_outputC hk
  outputD := negatorCover_outputD hk
  residual_isAdded := negatorCover_residual_isAdded hk
  residual_addedColour := negatorCover_residual_addedColour hk
  residual_isParallel := negatorCover_residual_isParallel hk
  residual_overEdge := negatorCover_residual_overEdge hk

end KempeClawFreeProofs.Adding
