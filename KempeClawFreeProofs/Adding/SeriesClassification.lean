import KempeClawFree.DigonSeries
import KempeClawFreeProofs.Adding.SeriesPairs

/-! # Exhaustive Component Classification for a Prescribed Serial Lift -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  SimpleGraph
open scoped Classical

private theorem chains_eq_of_common {G : Multipole} {l : ℕ} {c : G.Edge → Fin l}
    {a b : Fin l} {S T : Set G.Edge} (hS : IsChain c a b S) (hT : IsChain c a b T)
    {e : G.Edge} (heS : e ∈ S) (heT : e ∈ T) : S = T := by
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨t, ht, rfl⟩ := hT
  ext f
  exact ⟨fun hf => heT.trans (heS.symm.trans hf),
    fun hf => heS.trans (heT.symm.trans hf)⟩

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ}

def digonIndex : (SeriesExpansion F n).Edge → Option (Digon F n)
  | ⟨_, .inl _⟩ => none
  | ⟨e, .inr (i, _)⟩ => some ⟨e, i⟩

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (digonIndex)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem isParallel_of_base_outside {c : F.Edge → Fin 3} {a b : Fin 3}
    (x : (SeriesExpansion F n).Edge) (hx : ¬ (c x.1 = a ∨ c x.1 = b))
    (hx' : seriesLift c x = a ∨ seriesLift c x = b) : IsParallel x := by
  rcases x with ⟨e, i | ⟨i, t⟩⟩
  · exact (hx hx').elim
  · trivial

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (isParallel_of_base_outside)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  SimpleGraph
open scoped Classical
namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem parallelPair_injective : Function.Injective W.parallelPair := by
  intro d d' h
  have hm : (W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 false)).val ∈
      W.parallelPair d' := h ▸ (show _ ∈ W.parallelPair d from ⟨false, rfl⟩)
  obtain ⟨t, ht⟩ := hm
  have he := W.iso.edgeEquiv.injective (Subtype.ext ht)
  exact (Option.some.inj (congrArg SeriesExpansion.digonIndex he)).symm

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (parallelPair_injective)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

include W in
/--
Proves part of Lemma 4.13 (`lem:digon`) of the paper.
Every chain of the lift for two of the first three colors is either the lift of one chain of `F` or
exactly the two edges of a unique digon over an edge of the third color.
-/
theorem chain_classification (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) {S : Set F'.Edge}
    (hS : IsChain (D.lift hk c) (a.castLE hk) (b.castLE hk) S) :
    (∃ Y : Set F.Edge, IsChain c a b Y ∧ S = D.liftChain hk c a b Y) ∨
      ∃! d : SeriesExpansion.Digon F n,
        ¬ (c d.1 = a ∨ c d.1 = b) ∧ S = W.parallelPair d := by
  obtain ⟨e₀, he₀, hSeq⟩ := hS
  have heS : e₀ ∈ S := by rw [hSeq]; exact .refl _
  have hS : IsChain (D.lift hk c) (a.castLE hk) (b.castLE hk) S := ⟨e₀, he₀, hSeq⟩
  have hae := D.not_isAdded_of_mem_pair hk c he₀
  let e' : D.retained.Edge := ⟨e₀, hae⟩
  let x := W.iso.edgeEquiv.symm e'
  have hxe : (W.iso.edgeEquiv x).val = e₀ := congrArg Subtype.val
    (W.iso.edgeEquiv.apply_symm_apply e')
  have hxcol : SeriesExpansion.seriesLift c x = a ∨ SeriesExpansion.seriesLift c x = b := by
    have hcol := he₀
    rw [← hxe, W.lift_eq_seriesLift] at hcol
    exact hcol.imp (fun h => Fin.castLE_injective hk h) (fun h => Fin.castLE_injective hk h)
  by_cases hx : c x.1 = a ∨ c x.1 = b
  · let Y : Set F.Edge := {e | (twoColourGraph c a b).Reachable x.1 e}
    have hY : IsChain c a b Y := ⟨x.1, hx, rfl⟩
    have heY : e₀ ∈ D.liftChain hk c a b Y := by
      rw [← hxe, W.mem_liftChain_image]
      exact ⟨.refl _, hxcol⟩
    exact Or.inl ⟨Y, hY, chains_eq_of_common hS (W.isChain_liftChain hk hab hY) heS heY⟩
  · obtain ⟨d, t, hxd⟩ := SeriesExpansion.exists_parallel_of_isParallel
      (SeriesExpansion.isParallel_of_base_outside x hx hxcol)
    have hxd₁ : x.1 = d.1 := congrArg Sigma.fst hxd
    have hd : ¬ (c d.1 = a ∨ c d.1 = b) := hxd₁ ▸ hx
    have hed : e₀ ∈ W.parallelPair d := ⟨t, by rw [← hxd]; exact hxe⟩
    have hEq := chains_eq_of_common hS (W.isChain_parallelPair hk hab d hd) heS hed
    refine Or.inr ⟨d, ⟨hd, hEq⟩, ?_⟩
    rintro d' ⟨hd', hEq'⟩
    exact W.parallelPair_injective (hEq'.symm.trans hEq)

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (chain_classification)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

