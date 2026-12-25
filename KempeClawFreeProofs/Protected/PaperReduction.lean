import KempeClawFreeProofs.Protected.Source.PreparedSource
import KempeClawFreeProofs.Protected.Final

/-!
# The Reduction from an Ordinary Simple Source

The graph and the encoder compose the preparation of the source (`Source.PreparedSource`) with the
construction of `Protected.Final`. Protection and a Tait coloring are proved for the prepared source
and are not assumptions on `X`. The definitions are noncomputable.
-/

namespace KempeClawFreeProofs.Protected.PaperReduction

open KempeClawFree.ConstraintLogic KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges
  KempeClawFree.ClawFree

variable (X : ConstraintGraph) (hX : X.IsCubicAndOr) {k : ℕ} (hk : 3 ≤ k)

noncomputable def input : Network.Input :=
  ⟨Source.PreparedSource.graph X hX, Source.PreparedSource.loopless X hX,
    Source.PreparedSource.isProtected X hX⟩

abbrev Vertex : Type := Final.Vertex (input X hX) hk

noncomputable def graph : SimpleGraph (Vertex X hX hk) :=
  Final.graph (input X hX) hk

noncomputable def encode (x : X.LegalConfiguration) : EdgeColouring (graph X hX hk) k :=
  Final.encode (input X hX) hk (Source.PreparedSource.tait X hX)
    (Source.PreparedSource.encode X hX x)

theorem reachable_iff (x y : X.LegalConfiguration) :
    X.Reachable x y ↔
      EdgeKempeEquivalent (graph X hX hk) (encode X hX hk x) (encode X hX hk y) :=
  (Source.PreparedSource.reachable_iff X hX x y).trans
    (Final.reachable_iff (input X hX) hk (Source.PreparedSource.tait X hX) _ _)

theorem connected : (graph X hX hk).Connected :=
  Final.connected (input X hX) hk (Source.PreparedSource.connected X hX)

theorem degree (v : Vertex X hX hk) :
    Nat.card ((graph X hX hk).neighborSet v) = k :=
  Final.degree (input X hX) hk v

theorem order_bound :
    Nat.card (Vertex X hX hk) ≤
      130 * (2 * k - 1) * (120 * k - 247) * Nat.card X.V := by
  calc Nat.card (Vertex X hX hk)
      ≤ (2 * k - 1) * (120 * k - 247) *
          Nat.card (Source.PreparedSource.graph X hX).V :=
        Final.order_bound (input X hX) hk
    _ ≤ (2 * k - 1) * (120 * k - 247) * (130 * Nat.card X.V) :=
        Nat.mul_le_mul_left _ (Source.PreparedSource.card_vertex_le X hX)
    _ = 130 * (2 * k - 1) * (120 * k - 247) * Nat.card X.V := by ring

theorem line_connected : (graph X hX hk).lineGraph.Connected := by
  have hc := connected X hX hk
  obtain ⟨v⟩ := hc.nonempty
  have hpos : 0 < Nat.card ((graph X hX hk).neighborSet v) := by
    rw [degree]
    omega
  obtain ⟨⟨w, hw⟩, _⟩ := Nat.card_pos_iff.mp hpos
  apply KempeClawFreeProofs.LineGraph.connected (graph X hX hk) hc
  exact ⟨s(v, w), ((graph X hX hk).mem_edgeSet).mpr
    (((graph X hX hk).mem_neighborSet v w).mp hw)⟩

theorem line_clawFree : IsClawFree (graph X hX hk).lineGraph :=
  KempeClawFreeProofs.LineGraph.clawFree (graph X hX hk)

theorem line_degree (e : (graph X hX hk).edgeSet) :
    Nat.card ((graph X hX hk).lineGraph.neighborSet e) = 2 * k - 2 :=
  KempeClawFreeProofs.LineGraph.regular (graph X hX hk) k (by omega) (degree X hX hk) e

theorem line_reachable_iff (x y : X.LegalConfiguration) :
    X.Reachable x y ↔
      KempeEquivalent (graph X hX hk).lineGraph (encode X hX hk x) (encode X hX hk y) :=
  (reachable_iff X hX hk x y).trans
    (KempeClawFreeProofs.LineGraph.transfer (graph X hX hk) k _ _).symm

include hX hk in
/--
Proves part of Corollary 5.8 (`cor:edge-equivalence`) of the paper.
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
The ordinary-source edge-coloring form, with the graph independent of the endpoints.
-/
theorem edgeKempeReduction :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (enc : X.LegalConfiguration → EdgeColouring G k),
      G.Connected ∧ (∀ v, Nat.card (G.neighborSet v) = k) ∧
      Nat.card V ≤ 130 * (2 * k - 1) * (120 * k - 247) * Nat.card X.V ∧
      ∀ x y, X.Reachable x y ↔ EdgeKempeEquivalent G (enc x) (enc y) :=
  ⟨Vertex X hX hk, inferInstance, graph X hX hk, encode X hX hk,
    connected X hX hk, degree X hX hk, order_bound X hX hk, reachable_iff X hX hk⟩

include hX hk in
/--
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
The line-graph form; the order bound concerns the underlying regular graph `G`.
-/
theorem lineGraphReduction :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (enc : X.LegalConfiguration → G.lineGraph.Coloring (Fin k)),
      G.Connected ∧ (∀ v, Nat.card (G.neighborSet v) = k) ∧
      Nat.card V ≤ 130 * (2 * k - 1) * (120 * k - 247) * Nat.card X.V ∧
      G.lineGraph.Connected ∧ IsClawFree G.lineGraph ∧
      (∀ e, Nat.card (G.lineGraph.neighborSet e) = 2 * k - 2) ∧
      ∀ x y, X.Reachable x y ↔ KempeEquivalent G.lineGraph (enc x) (enc y) :=
  ⟨Vertex X hX hk, inferInstance, graph X hX hk, encode X hX hk,
    connected X hX hk, degree X hX hk, order_bound X hX hk,
    line_connected X hX hk, line_clawFree X hX hk, line_degree X hX hk,
    line_reachable_iff X hX hk⟩

end KempeClawFreeProofs.Protected.PaperReduction
