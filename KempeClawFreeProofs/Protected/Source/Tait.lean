import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.TaitShape

/-! # Protection-Preserving Tait Preprocessing of Loopless Multigraph Sources -/

namespace KempeClawFreeProofs.Protected.Source.Tait

/--
Proves part of Proposition 2.8 (`prop:tait-source`) of the paper: everything except the linear
running time. The preprocessing supplies a Tait coloring, preserves reachability and protection,
and multiplies the number of vertices by at most ten.
-/
theorem preprocess (X : Graph) (hloop : X.Loopless) (hconn : X.Connected)
    (hprotected : X.Protected) :
    ∃ (Y : Graph) (R : Reduction X Y) (_τ : Y.TaitColouring),
      Y.Loopless ∧ Y.Connected ∧ Y.Protected ∧ Nat.card Y.V ≤ 10 * Nat.card X.V ∧
        ∀ x y, X.Reachable x y ↔ Y.Reachable (R.up x) (R.up y) := by
  let P := pairing X hloop
  refine ⟨tGraph X P, reduction X P hloop, suppliedTait X P hloop,
    loopless_tGraph X P hloop, connected_tGraph X P hconn,
    protected_tGraph X P hprotected, card_vertex_le X P, ?_⟩
  exact (reduction X P hloop).reachable_iff

end KempeClawFreeProofs.Protected.Source.Tait
