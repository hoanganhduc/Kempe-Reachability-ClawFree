import KempeClawFreeProofs.Protected.DirectPathModel

/-! # A Fixed Ordering of the Pair Complementary to a Three-Color Value -/

namespace KempeClawFreeProofs.Protected.Palette

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Protected.ChainTools KempeClawFreeProofs.Protected.DirectPaths

theorem mem_pair_iff (h x : Fin 3) : (x = pairLeft h ∨ x = pairRight h) ↔ x ≠ h := by
  revert h x
  decide

theorem related_point (h x y : Fin 3) (he : x = h ↔ y = h) :
    y = x ∨ (x = pairLeft h ∧ y = pairRight h) ∨ (x = pairRight h ∧ y = pairLeft h) := by
  revert h x y
  decide

theorem related_of_same_omitted {F : Multipole} (h : Fin 3) (c d : F.Edge → Fin 3)
    (he : ∀ e, c e = h ↔ d e = h) : PRelated (pairLeft h) (pairRight h) c d :=
  fun e => related_point h (c e) (d e) (he e)

theorem same_omitted_of_related {F : Multipole} {h a b : Fin 3} {c d : F.Edge → Fin 3}
    (ha : a ≠ h) (hb : b ≠ h) (hrel : PRelated a b c d) (e : F.Edge) :
    c e = h ↔ d e = h := by
  rcases hrel e with he | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [he]
  · rw [hc, hd]
    exact iff_of_false ha hb
  · rw [hc, hd]
    exact iff_of_false hb ha

theorem related_permute {F : Multipole} (σ : Equiv.Perm (Fin 3)) (h : Fin 3)
    (c d : F.Edge → Fin 3) (hrel : PRelated (pairLeft h) (pairRight h) c d) :
    PRelated (pairLeft (σ h)) (pairRight (σ h)) (σ ∘ c) (σ ∘ d) := by
  apply related_of_same_omitted
  intro e
  simp only [Function.comp_apply, σ.injective.eq_iff]
  exact same_omitted_of_related (pair_avoid h).1 (pair_avoid h).2 hrel e

theorem difference_permute {F : Multipole} (σ : Equiv.Perm (Fin 3)) (c d : F.Edge → Fin 3) :
    difference (σ ∘ c) (σ ∘ d) = difference c d := by
  ext e
  exact not_congr σ.injective.eq_iff

theorem twoColour_permute {F : Multipole} (σ : Equiv.Perm (Fin 3)) (h : Fin 3)
    (c : F.Edge → Fin 3) :
    twoColourGraph (σ ∘ c) (pairLeft (σ h)) (pairRight (σ h)) =
      twoColourGraph c (pairLeft h) (pairRight h) := by
  ext e f
  simp only [twoColour_adj, Function.comp_apply, mem_pair_iff, σ.injective.ne_iff]

theorem chain_permute {F : Multipole} (σ : Equiv.Perm (Fin 3)) (h : Fin 3)
    (c d : F.Edge → Fin 3)
    (hchain : IsChain c (pairLeft h) (pairRight h) (difference c d)) :
    IsChain (σ ∘ c) (pairLeft (σ h)) (pairRight (σ h)) (difference (σ ∘ c) (σ ∘ d)) := by
  obtain ⟨e, he, hset⟩ := hchain
  refine ⟨e, ?_, ?_⟩
  · change σ (c e) = pairLeft (σ h) ∨ σ (c e) = pairRight (σ h)
    rw [mem_pair_iff]
    exact σ.injective.ne ((mem_pair_iff h (c e)).1 he)
  · have hsets := congrArg
      (fun H : SimpleGraph F.Edge => {e' | H.Reachable e e'})
      (twoColour_permute (F := F) σ h c)
    exact (difference_permute (F := F) σ c d).trans (hset.trans hsets.symm)

end KempeClawFreeProofs.Protected.Palette
