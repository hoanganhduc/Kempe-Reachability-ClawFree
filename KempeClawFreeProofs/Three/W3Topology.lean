import KempeClawFreeProofs.Three.W3TopologyEndpoints

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut SimpleGraph

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

/-- The endpoint classification holds for every proper coloring, not merely a
chosen canonical extension. -/
theorem dangling_chain_classification (col : (negator 3).Edge → Fin 3)
    (hcol : (negator 3).IsColouring 3 col) (x y : Fin 3) (hxy : x ≠ y)
    (hnot : ¬ ((col (edge .a) = x ∨ col (edge .a) = y) ∧
      (col (edge .b) = x ∨ col (edge .b) = y) ∧
      (col (edge .c) = x ∨ col (edge .c) = y) ∧
      (col (edge .d) = x ∨ col (edge .d) = y)))
    (S : Set (negator 3).Edge) (hS : IsChain col x y S)
    (s₀ t₀ : Cls) (hs : DanglingClass s₀) (ht : DanglingClass t₀)
    (hst : s₀ ≠ t₀) (hsS : edge s₀ ∈ S) :
    (edge t₀ ∈ S ↔ DanglingPair (col (edge .a)) (col (edge .b))
      (col (edge .c)) (col (edge .d)) x y s₀ t₀) := by
  let a := col (edge .a)
  let b := col (edge .b)
  let c := col (edge .c)
  let d := col (edge .d)
  have hstate : a = b ↔ c ≠ d := law_a le_rfl col hcol
  have heq : col = w3Colouring a b c d := eq_w3Colouring col hcol rfl rfl rfl rfl
  have hsc : w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y := by
    have h := IsChainOf.colour hS hsS
    simpa only [heq, w3Colouring, edge] using h
  have hpath := danglingPath_isChain a b c d x y s₀ hstate hxy hs hsc
  have hseed : edge s₀ ∈ {e | e.1.2 ∈ danglingPath a b c d x y s₀} := by
    simp [danglingPath, followPair, edge]
  have hmem : edge t₀ ∈ S ↔ t₀ ∈ danglingPath a b c d x y s₀ := by
    rw [MultipolePaths.chain_mem_iff_reachable col x y hS hsS, heq]
    exact (MultipolePaths.chain_mem_iff_reachable _ x y hpath hseed (edge t₀)).symm
  exact hmem.trans (danglingPath_endpoints a b c d x y s₀ t₀ hstate hxy hnot hs ht hst hsc)

end KempeClawFreeProofs.Three
