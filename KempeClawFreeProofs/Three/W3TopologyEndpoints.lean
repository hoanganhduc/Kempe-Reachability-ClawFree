import KempeClawFreeProofs.Three.W3TopologyCertificates

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut SimpleGraph

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 0 in
theorem danglingPath_endpoints (a b c d x y : Fin 3) (s₀ t₀ : Cls)
    (h : a = b ↔ c ≠ d) (hxy : x ≠ y)
    (hnot : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y) ∧
      (c = x ∨ c = y) ∧ (d = x ∨ d = y)))
    (hs : DanglingClass s₀) (ht : DanglingClass t₀) (hst : s₀ ≠ t₀)
    (hsc : w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y) :
    t₀ ∈ danglingPath a b c d x y s₀ ↔ DanglingPair a b c d x y s₀ t₀ := by
  revert a b c d x y s₀ t₀
  decide

theorem missing_not_pair_equal_colour (a b c d x y : Fin 3)
    (h : a = b ↔ c ≠ d) (hxy : x ≠ y)
    (hnot : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y) ∧
      (c = x ∨ c = y) ∧ (d = x ∨ d = y)))
    (hx : missing a b c d ≠ x) (hy : missing a b c d ≠ y) :
    (if a = b then a else c) = missing a b c d := by
  revert a b c d x y
  decide


end KempeClawFreeProofs.Three
