import KempeClawFree.MultipoleKempe
import KempeClawFreeProofs.Cut

/-!
# The Support of a Two-Color Change

Two proper colorings related by a color pair differ on a closed set.
Connectivity of this set is still needed to obtain one move.
-/

namespace KempeClawFreeProofs.Protected.ChainTools

open KempeClawFree.Multipoles KempeClawFree.KempeChanges
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Cut

variable {F : Multipole} {k : ℕ}

export KempeClawFree.MultipoleKempe.Protected.ChainTools (difference)

theorem difference_colours {c d : F.Edge → Fin k} {a b : Fin k}
    (h : PRelated a b c d) {e : F.Edge} (he : e ∈ difference c d) :
    c e = a ∨ c e = b := by
  rcases h e with hs | ⟨hc, _⟩ | ⟨hc, _⟩
  · exact (he hs.symm).elim
  · exact Or.inl hc
  · exact Or.inr hc


theorem difference_closed {c d : F.Edge → Fin k} {a b : Fin k}
    (hc : F.IsColouring k c) (hd : F.IsColouring k d) (h : PRelated a b c d) :
    IsClosed (shareGraph F) c a b (difference c d) := by
  have hcp := (isColouring_iff_isProper c).1 hc
  have hdp := (isColouring_iff_isProper d).1 hd
  refine ⟨fun e he => difference_colours h he, ?_⟩
  intro e he f hef
  by_contra hnot
  have hsame : c f = d f := by
    exact not_not.mp hnot
  rcases h e with hs | ⟨hea, hdb⟩ | ⟨heb, hda⟩
  · exact he hs.symm
  · rcases hef.2.2 with hfa | hfb
    · exact hcp e f hef.1 (hea.trans hfa.symm)
    · exact hdp e f hef.1 (hdb.trans (hfb.symm.trans hsame))
  · rcases hef.2.2 with hfa | hfb
    · exact hdp e f hef.1 (hda.trans (hfa.symm.trans hsame))
    · exact hcp e f hef.1 (heb.trans hfb.symm)


theorem difference_swap {c d : F.Edge → Fin k} {a b : Fin k}
    (h : PRelated a b c d) : d = swapOn c a b (difference c d) := by
  classical
  funext e
  by_cases he : c e = d e
  · rw [swapOn_of_notMem (show e ∉ difference c d from fun h => h he)]
    exact he.symm
  · rw [swapOn_of_mem (show e ∈ difference c d from he)]
    rcases h e with hs | ⟨hea, hdb⟩ | ⟨heb, hda⟩
    · exact (he hs.symm).elim
    · rw [hea, hdb, Equiv.swap_apply_left]
    · rw [heb, hda, Equiv.swap_apply_right]


theorem isMove_of_connected_difference {c d : F.Edge → Fin k} {a b : Fin k}
    (hab : a ≠ b) (hc : F.IsColouring k c) (hd : F.IsColouring k d)
    (h : PRelated a b c d) {seed : F.Edge} (hs : seed ∈ difference c d)
    (hconn : ∀ e ∈ difference c d, (twoColourGraph c a b).Reachable seed e) :
    IsMove c d :=
  ⟨a, b, difference c d, hab,
    isChain_of_isClosed (difference_closed hc hd h) hs hconn, difference_swap h⟩


end KempeClawFreeProofs.Protected.ChainTools

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.MultipoleKempe.Protected.ChainTools
export KempeClawFreeProofs.Protected.ChainTools (difference_colours difference_closed difference_swap isMove_of_connected_difference)
end KempeClawFree.MultipoleKempe.Protected.ChainTools
