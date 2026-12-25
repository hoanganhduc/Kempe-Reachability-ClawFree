import KempeClawFree.ProtectedReduction
import KempeClawFreeProofs.Protected.AddingInterface
import KempeClawFreeProofs.Protected.Adding
import KempeClawFreeProofs.Protected.Simulation
import KempeClawFreeProofs.Protected.ClosureInterface

/-!
# The Reduction from a Protected Source

This module applies `ClosureInterface` to the network of a protected source. The colorings `hat`
encode the legal configurations, `Simulation.simulation_reachable` gives the moves, and the
projection of a coloring gives the reverse direction. The bound on the order is in terms of the
protected source.
-/

namespace KempeClawFreeProofs.Protected.Final

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges KempeClawFree.ClawFree
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe KempeClawFreeProofs.Protected.Network

variable {k : ℕ} (I : Input) (hk : 3 ≤ k) (τ : I.X.TaitColouring)

noncomputable def simulation :
    ClosureInterface.Simulation (I.network hk) k I.X.LegalConfiguration I.X.Reachable where
  encode := Adding.hat I hk τ
  proper := Adding.hat_isColouring I hk τ
  forward := by
    intro x y h
    exact Adding.lift_reachable I hk τ x y
      (Simulation.simulation_reachable I (le_refl 3) τ x y h)
  reflect := by
    intro x y h
    have hr := Projection.reachable_project_chain hk I
      (Adding.hat I hk τ x) (Adding.hat I hk τ y) h
      (Adding.hat_isColouring I hk τ x) (Adding.hat_isColouring I hk τ y)
    have hx : (⟨Projection.project hk I (Adding.hat I hk τ x),
        Projection.project_isLegal hk I _ (Adding.hat_isColouring I hk τ x)⟩ :
        I.X.LegalConfiguration) = x := Subtype.ext (Adding.project_hat I hk τ x)
    have hy : (⟨Projection.project hk I (Adding.hat I hk τ y),
        Projection.project_isLegal hk I _ (Adding.hat_isColouring I hk τ y)⟩ :
        I.X.LegalConfiguration) = y := Subtype.ext (Adding.project_hat I hk τ y)
    simpa only [hx, hy] using hr

abbrev Vertex : Type := KempeClawFreeProofs.Blocks.Vertex (KempeClawFreeProofs.Closure.double (I.network hk)) k

noncomputable def graph : SimpleGraph (Vertex I hk) :=
  KempeClawFree.ProtectedReduction.graph I hk
    (ClosureInterface.numbering (I.network hk) k (I.network_isOfDegree hk))

noncomputable def encode (x : I.X.LegalConfiguration) : EdgeColouring (graph I hk) k :=
  (simulation I hk τ).closedEncoding (I.network hk) k (I.network_isOfDegree hk) x

theorem reachable_iff (x y : I.X.LegalConfiguration) :
    I.X.Reachable x y ↔ EdgeKempeEquivalent (graph I hk) (encode I hk τ x) (encode I hk τ y) :=
  (simulation I hk τ).reachable_iff (I.network hk) k (I.network_isOfDegree hk) x y

theorem connected (hconn : I.X.Connected) : (graph I hk).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  exact ClosureInterface.graph_connected (I.network hk) k (I.network_isOfDegree hk)
    (by omega) (I.network_connected hk hconn)
    ⟨_, I.isDangling_gateDanglingEdge hk v⟩

theorem degree (v : Vertex I hk) : Nat.card ((graph I hk).neighborSet v) = k :=
  ClosureInterface.graph_degree (I.network hk) k (I.network_isOfDegree hk) v

theorem order_bound :
    Nat.card (Vertex I hk) ≤ (2 * k - 1) * (120 * k - 247) * Nat.card I.X.V := by
  rw [ClosureInterface.graph_order]
  calc 2 * (2 * k - 1) * Nat.card (I.network hk).Vertex
      = (2 * k - 1) * (2 * Nat.card (I.network hk).Vertex) := by ring
    _ ≤ (2 * k - 1) * ((120 * k - 247) * Nat.card I.X.V) :=
      Nat.mul_le_mul_left _ (I.card_vertex_mul_two_le hk)
    _ = (2 * k - 1) * (120 * k - 247) * Nat.card I.X.V := by ring

include hk τ in
/-- The edge-coloring reduction, with the protected multigraph input explicit. -/
theorem edgeKempeReduction (hconn : I.X.Connected) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (enc : I.X.LegalConfiguration → EdgeColouring G k),
      G.Connected ∧ (∀ v, Nat.card (G.neighborSet v) = k) ∧
      Nat.card V ≤ (2 * k - 1) * (120 * k - 247) * Nat.card I.X.V ∧
      ∀ x y, I.X.Reachable x y ↔ EdgeKempeEquivalent G (enc x) (enc y) :=
  ⟨Vertex I hk, inferInstance, graph I hk, encode I hk τ,
    connected I hk hconn, degree I hk, order_bound I hk, reachable_iff I hk τ⟩

include hk τ in
/-- The reduction in its form for line graphs. -/
theorem lineGraphReduction (hconn : I.X.Connected) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (enc : I.X.LegalConfiguration → G.lineGraph.Coloring (Fin k)),
      G.Connected ∧ (∀ v, Nat.card (G.neighborSet v) = k) ∧
      Nat.card V ≤ (2 * k - 1) * (120 * k - 247) * Nat.card I.X.V ∧
      G.lineGraph.Connected ∧ IsClawFree G.lineGraph ∧
      (∀ e, Nat.card (G.lineGraph.neighborSet e) = 2 * k - 2) ∧
      ∀ x y, I.X.Reachable x y ↔ KempeEquivalent G.lineGraph (enc x) (enc y) := by
  obtain ⟨v⟩ := hconn.nonempty
  have hd : ∃ e, (I.network hk).IsDangling e := ⟨_, I.isDangling_gateDanglingEdge hk v⟩
  refine ⟨Vertex I hk, inferInstance, graph I hk, encode I hk τ,
    connected I hk hconn, degree I hk, order_bound I hk, ?_, ?_, ?_, ?_⟩
  · exact ClosureInterface.line_connected (I.network hk) k (I.network_isOfDegree hk)
      (by omega) (I.network_connected hk hconn) hd
  · exact ClosureInterface.line_clawFree (I.network hk) k (I.network_isOfDegree hk)
  · exact ClosureInterface.line_degree (I.network hk) k (I.network_isOfDegree hk) (by omega)
  · exact (simulation I hk τ).line_reachable_iff (I.network hk) k (I.network_isOfDegree hk)

end KempeClawFreeProofs.Protected.Final

namespace KempeClawFreeProofs.Protected.Final

open KempeClawFree.EdgeKempeChanges KempeClawFreeProofs.Protected.Network

/-- The graph of this module is by definition the one of `KempeClawFree.ProtectedReduction`. -/
theorem graph_eq_recipe (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    graph I hk = KempeClawFree.ProtectedReduction.graph I hk
      (ClosureInterface.numbering (I.network hk) k (I.network_isOfDegree hk)) := rfl

/-- Every color of the encoder of this module is the one that
`KempeClawFree.ProtectedReduction.rawEncode` prescribes. -/
theorem encode_eq_recipe (I : Input) {k : ℕ} (hk : 3 ≤ k) (τ : I.X.TaitColouring)
    (x : I.X.LegalConfiguration) (e : (graph I hk).edgeSet) :
    encode I hk τ x e = KempeClawFree.ProtectedReduction.rawEncode I hk
      (ClosureInterface.numbering (I.network hk) k (I.network_isOfDegree hk)) τ x e := by
  change KempeClawFreeProofs.Blocks.liftSym _
    (KempeClawFreeProofs.Closure.diag (I.network hk) (Adding.hat I hk τ x)) e.val = _
  rw [AddingInterface.hat_eq_rawHat]
  rfl

/--
The exact order follows from doubling and the complete bipartite vertex blocks.
-/
theorem order_exact (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (KempeClawFree.ProtectedReduction.Vertex I hk) =
      2 * (2 * k - 1) * Nat.card (I.network hk).Vertex :=
  ClosureInterface.graph_order (I.network hk) k

/--
Proves Theorem 5.6 (`thm:equivalence`) of the paper for one numbering of the edges at every
vertex, together with Lemma 5.5 (`lem:connected`) and the second bound of Proposition 5.7
(`prop:size`). The statement names the graph and the encoder of the construction.
-/
theorem protected_reduction (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (hconn : I.X.Connected) :
    ∃ (num : KempeClawFree.ProtectedReduction.Numbering I hk)
      (enc : I.X.LegalConfiguration → EdgeColouring
        (KempeClawFree.ProtectedReduction.graph I hk num) k),
      (∀ x e, enc x e = KempeClawFree.ProtectedReduction.rawEncode I hk num τ x e) ∧
      (KempeClawFree.ProtectedReduction.graph I hk num).Connected ∧
      (∀ v, Nat.card ((KempeClawFree.ProtectedReduction.graph I hk num).neighborSet v) = k) ∧
      Nat.card (KempeClawFree.ProtectedReduction.Vertex I hk) ≤
        (2 * k - 1) * (120 * k - 247) * Nat.card I.X.V ∧
      ∀ x y, I.X.Reachable x y ↔ EdgeKempeEquivalent
        (KempeClawFree.ProtectedReduction.graph I hk num) (enc x) (enc y) :=
  ⟨ClosureInterface.numbering (I.network hk) k (I.network_isOfDegree hk),
    encode I hk τ, encode_eq_recipe I hk τ, connected I hk hconn,
    degree I hk, order_bound I hk, reachable_iff I hk τ⟩

end KempeClawFreeProofs.Protected.Final
