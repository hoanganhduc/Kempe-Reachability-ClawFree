import KempeClawFree.CubicNegators
import KempeClawFreeProofs.Three.W3
import KempeClawFreeProofs.Cut
import KempeClawFreeProofs.MultipolePaths
import Mathlib.Data.List.Chain

/-! # Paths of the Three-Color Negator -/

namespace KempeClawFreeProofs.Three

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut SimpleGraph

theorem pathRule_iff (α β γ ξ ξ' : Fin 3) :
    ((α ≠ β ∧ α ≠ ξ ∧ β ≠ ξ) ∧ (β ≠ γ ∧ β ≠ ξ' ∧ γ ≠ ξ')) ↔
      ((ξ ≠ ξ' ∧ α = ξ' ∧ β = third ξ ξ' ∧ γ = ξ) ∨
       (ξ = ξ' ∧ α = γ ∧ α ≠ ξ ∧ β = third ξ α)) := by
  revert α β γ ξ ξ'
  decide


export KempeClawFree.CubicNegators.Three (PairAdj)

export KempeClawFree.CubicNegators.Three (pairAdjDecidable)

theorem pairAdj_iff (a b c d x y : Fin 3) (u₀ v₀ : Cls) :
    PairAdj a b c d x y u₀ v₀ ↔
      (twoColourGraph (w3Colouring a b c d) x y).Adj (edge u₀) (edge v₀) := by
  rw [twoColourGraph_adj]
  change (u₀ ≠ v₀ ∧ _ ∧ _ ∧ _) ↔ (edge u₀ ≠ edge v₀ ∧ _ ∧ _ ∧ _)
  simp only [edge_injective.ne_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w, hu, hv⟩
    exact ⟨vtx w, (incident_vtx_edge_iff _ _).2 hu, (incident_vtx_edge_iff _ _).2 hv⟩
  · rintro ⟨w, hu, hv⟩
    obtain ⟨w, rfl⟩ := exists_eq_vtx w
    exact ⟨w, (incident_vtx_edge_iff _ _).1 hu, (incident_vtx_edge_iff _ _).1 hv⟩


theorem isChain_of_list (a b c d x y : Fin 3) (l : List Cls) (seed : Cls)
    (hseed : l.head? = some seed)
    (hcolors : ∀ u₀ ∈ l, w3Cls a b c d u₀ = x ∨ w3Cls a b c d u₀ = y)
    (hlist : l.IsChain (PairAdj a b c d x y))
    (hclosed : ∀ u₀ ∈ l, ∀ v₀, PairAdj a b c d x y u₀ v₀ → v₀ ∈ l) :
    IsChain (w3Colouring a b c d) x y {e | e.1.2 ∈ l} := by
  have hmem : seed ∈ l := List.mem_of_mem_head? hseed
  apply isChain_of_isClosed
    (W := {e : (negator 3).Edge | e.1.2 ∈ l}) (e₀ := edge seed)
  · refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨u₀, rfl⟩ := exists_eq_edge e
      exact hcolors u₀ he
    · intro e he f hef
      obtain ⟨u₀, rfl⟩ := exists_eq_edge e
      obtain ⟨v₀, rfl⟩ := exists_eq_edge f
      exact hclosed u₀ he v₀ ((pairAdj_iff a b c d x y u₀ v₀).2 hef)
  · exact hmem
  · intro e he
    obtain ⟨u₀, rfl⟩ := exists_eq_edge e
    have hp : ∀ u₀ ∈ l, (twoColourGraph (w3Colouring a b c d) x y).Reachable
        (edge seed) (edge u₀) := by
      refine List.IsChain.induction
        (fun u₀ => (twoColourGraph (w3Colouring a b c d) x y).Reachable (edge seed) (edge u₀))
        l hlist ?_ ?_
      · intro u₀ v₀ huv hr
        exact hr.trans ((pairAdj_iff a b c d x y u₀ v₀).1 huv).reachable
      · intro hl
        have hh : l.head hl = seed :=
          Option.some.inj ((List.head?_eq_some_head hl).symm.trans hseed)
        rw [hh]
    exact hp u₀ he


theorem firstPath_isChain {x y a b c d : Fin 3} (hxy : x ≠ y)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d) :
    IsChain (w3Colouring a b c d) x y {e | e.1.2 ∈ firstPath a c} := by
  apply isChain_of_list a b c d x y (firstPath a c) .a
  · by_cases hac : a = c <;> simp [firstPath, hac]
  · revert x y a b c d; decide
  · revert x y a b c d; decide
  · revert x y a b c d; decide


theorem secondPath_isChain {x y a b c d : Fin 3} (hxy : x ≠ y)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d) :
    IsChain (w3Colouring a b c d) x y {e | e.1.2 ∈ secondPath a c} := by
  apply isChain_of_list a b c d x y (secondPath a c) .b
  · by_cases hac : a = c <;> simp [secondPath, hac]
  · revert x y a b c d; decide
  · revert x y a b c d; decide
  · revert x y a b c d; decide


export KempeClawFree.CubicNegators.Three (HasPhysicalPath)

theorem hasPhysicalPath_of_chain {col : (negator 3).Edge → Fin 3} {x y : Fin 3}
    (hcol : (negator 3).IsColouring 3 col) (hxy : x ≠ y)
    {S : Set (negator 3).Edge} (hS : IsChain col x y S) (s₀ t₀ : Cls)
    (hs : edge s₀ ∈ S) (ht : edge t₀ ∈ S) (hst : s₀ ≠ t₀)
    (ds : (negator 3).IsDangling (edge s₀)) (dt : (negator 3).IsDangling (edge t₀)) :
    HasPhysicalPath col x y S s₀ t₀ := by
  have hsc := IsChainOf.colour hS hs
  have htc := IsChainOf.colour hS ht
  obtain ⟨p, hp, hsupp⟩ := MultipolePaths.chain_path_between col x y
    (Negator.isOfDegree le_rfl) hcol hxy hS ⟨⟨edge s₀, hsc⟩, ds⟩
      ⟨⟨edge t₀, htc⟩, dt⟩ hs ht (by
        intro h
        exact hst (edge_injective (congrArg (fun e => e.1.1) h)))
  exact ⟨hsc, htc, ds, dt, p, hp, hsupp⟩


theorem firstPath_physical {x y a b c d : Fin 3} (hxy : x ≠ y)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d) :
    HasPhysicalPath (w3Colouring a b c d) x y {e | e.1.2 ∈ firstPath a c} .a .c := by
  apply hasPhysicalPath_of_chain (w3Colouring_isColouring _ _ _ _ h) hxy
    (firstPath_isChain hxy ha hb hc hd h) .a .c
  · by_cases hac : a = c <;> simp [firstPath, edge, hac]
  · by_cases hac : a = c <;> simp [firstPath, edge, hac]
  · decide
  · rfl
  · rfl


theorem secondPath_physical {x y a b c d : Fin 3} (hxy : x ≠ y)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d) :
    HasPhysicalPath (w3Colouring a b c d) x y {e | e.1.2 ∈ secondPath a c} .b .d := by
  apply hasPhysicalPath_of_chain (w3Colouring_isColouring _ _ _ _ h) hxy
    (secondPath_isChain hxy ha hb hc hd h) .b .d
  · by_cases hac : a = c <;> simp [secondPath, edge, hac]
  · by_cases hac : a = c <;> simp [secondPath, edge, hac]
  · decide
  · rfl
  · rfl



end KempeClawFreeProofs.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CubicNegators.Three
export KempeClawFreeProofs.Three (pathRule_iff pairAdj_iff isChain_of_list firstPath_isChain secondPath_isChain hasPhysicalPath_of_chain firstPath_physical secondPath_physical)
end KempeClawFree.CubicNegators.Three
