import KempeClawFreeProofs.Executable.Target.Reduction

namespace KempeClawFreeProofs.Executable.Target.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges KempeClawFree.ClawFree

variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k)

theorem encode_agreement (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (e : Fin (Compiler.graph I V E hk).n) :
    (Compiler.encode I V E hk τ x.val).get e = encodedColouring I V E hk τ x e :=
  Backend.encode_agreement (Compiler.network I V E hk) (by omega) (network_degree I V E hk)
    (simulation I V E hk τ) x (Compiler.networkColours I V E hk τ x.val)
    (network_colours I V E hk τ x) e

theorem proper (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (Compiler.graph I V E hk).Proper (Compiler.encode I V E hk τ x.val) := by
  intro u v huv
  rw [encode_agreement, encode_agreement]
  exact (encodedColouring I V E hk τ x).valid huv

theorem colouring_eq (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (Compiler.graph I V E hk).coloring (Compiler.encode I V E hk τ x.val) (proper I V E hk τ x) =
      encodedColouring I V E hk τ x := by
  exact Backend.coloring_eq_of_agreement _ _ _ _ (encode_agreement I V E hk τ x)

theorem reachable_iff (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration) :
    I.X.Reachable x y ↔ KempeEquivalent (Compiler.graph I V E hk).graph
      ((Compiler.graph I V E hk).coloring (Compiler.encode I V E hk τ x.val) (proper I V E hk τ x))
      ((Compiler.graph I V E hk).coloring (Compiler.encode I V E hk τ y.val) (proper I V E hk τ y)) := by
  rw [colouring_eq, colouring_eq]
  exact reachable_iff_semantic I V E hk τ x y

theorem regular_connected (hc : I.X.Connected) : (Compiler.regular I V E hk).graph.Connected :=
  (regularIso I V E hk).connected_iff.mpr
    (ClosureInterface.graph_connected (F I V E hk) k (numbering I V E hk) (by omega)
      (network_connected I V E hk hc) (network_dangling I V E hk hc))

theorem regular_degree (v : Fin (Compiler.regular I V E hk).n) :
    Nat.card ((Compiler.regular I V E hk).graph.neighborSet v) = k :=
  (Nat.card_congr ((regularIso I V E hk).mapNeighborSet v)).trans
    (ClosureInterface.graph_degree (F I V E hk) k (network_degree I V E hk) (numbering I V E hk) _)

theorem connected (hc : I.X.Connected) : (Compiler.graph I V E hk).graph.Connected :=
  (lineIso I V E hk).connected_iff.mpr
    (ClosureInterface.line_connected (F I V E hk) k (network_degree I V E hk)
      (numbering I V E hk) (by omega)
      (network_connected I V E hk hc) (network_dangling I V E hk hc))

theorem degree (v : Fin (Compiler.graph I V E hk).n) :
    Nat.card ((Compiler.graph I V E hk).graph.neighborSet v) = 2*k-2 :=
  (Nat.card_congr ((lineIso I V E hk).mapNeighborSet v)).trans
    (ClosureInterface.line_degree (F I V E hk) k (network_degree I V E hk)
      (numbering I V E hk) (by omega) _)

theorem clawFree : IsClawFree (Compiler.graph I V E hk).graph := by
  intro h
  exact ClosureInterface.line_clawFree (F I V E hk) k (numbering I V E hk)
    (h.trans (lineIso I V E hk).isIndContained)

theorem simple : (Compiler.graph I V E hk).Simple :=
  LineGraph.simple (Compiler.regular I V E hk) (regular_simple I V E hk)

theorem network_order : (Compiler.network I V E hk).n = Nat.card (I.network hk).Vertex := by
  calc _ = Nat.card (Fin (Compiler.network I V E hk).n) := (Nat.card_fin _).symm
    _ = _ := Nat.card_congr (networkIso I V E hk).vertexEquiv

theorem regular_order : (Compiler.regular I V E hk).n =
    2 * (2*k-1) * (Compiler.network I V E hk).n := by
  change (2 * (Compiler.network I V E hk).n) * (k + (k-1)) = _
  have h : k + (k-1) = 2*k-1 := by omega
  rw [h]
  ring

end KempeClawFreeProofs.Executable.Target.Reduction
