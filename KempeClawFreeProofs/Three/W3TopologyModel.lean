import KempeClawFree.CubicNegators
import KempeClawFreeProofs.Three.W3TopologyBase

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut SimpleGraph

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

export KempeClawFree.CubicNegators.Three (classList)

export KempeClawFree.CubicNegators.Three (followPair)

export KempeClawFree.CubicNegators.Three (danglingPath)

export KempeClawFree.CubicNegators.Three (DanglingClass)

export KempeClawFree.CubicNegators.Three (danglingClassDecidable)

theorem danglingClass_iff (s₀ : Cls) :
    DanglingClass s₀ ↔ (negator 3).IsDangling (edge s₀) := by
  revert s₀
  decide


export KempeClawFree.CubicNegators.Three (equalConnector)
export KempeClawFree.CubicNegators.Three (unequalConnector)

/- The endpoint alternatives in `lem:w3`(c), symmetric in the two endpoints. -/
export KempeClawFree.CubicNegators.Three (DanglingPair)

export KempeClawFree.CubicNegators.Three (danglingPairDecidable)


end KempeClawFreeProofs.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CubicNegators.Three
export KempeClawFreeProofs.Three (danglingClass_iff)
end KempeClawFree.CubicNegators.Three
