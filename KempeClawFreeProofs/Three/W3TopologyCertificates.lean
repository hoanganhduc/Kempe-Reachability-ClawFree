import KempeClawFreeProofs.Three.W3TopologyModel

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut SimpleGraph

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 0 in
theorem danglingPath_certificate (a b c d x y : Fin 3) (s₀ : Cls)
    (h : a = b ↔ c ≠ d) (hxy : x ≠ y) (hs : DanglingClass s₀)
    (hsc : w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y) :
    (∀ u₀ ∈ danglingPath a b c d x y s₀,
      w3Cls a b c d u₀ = x ∨ w3Cls a b c d u₀ = y) ∧
    (danglingPath a b c d x y s₀).IsChain (PairAdj a b c d x y) ∧
    (∀ u₀ ∈ danglingPath a b c d x y s₀, ∀ v₀,
      PairAdj a b c d x y u₀ v₀ → v₀ ∈ danglingPath a b c d x y s₀) := by
  revert a b c d x y s₀
  decide

theorem danglingPath_isChain (a b c d x y : Fin 3) (s₀ : Cls)
    (h : a = b ↔ c ≠ d) (hxy : x ≠ y) (hs : DanglingClass s₀)
    (hsc : w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y) :
    IsChain (w3Colouring a b c d) x y {e | e.1.2 ∈ danglingPath a b c d x y s₀} := by
  have hc := danglingPath_certificate a b c d x y s₀ h hxy hs hsc
  exact isChain_of_list a b c d x y _ s₀ rfl hc.1 hc.2.1 hc.2.2


end KempeClawFreeProofs.Three
