import KempeClawFreeProofs.Protected.Final
import KempeClawFreeProofs.Executable.Target.ClosureInterface

namespace KempeClawFreeProofs.Executable.Target.Final

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges KempeClawFree.ClawFree
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFreeProofs.Protected

variable (I : Input) {k : Nat} (hk : 3 ≤ k)
  (num : KempeClawFree.ProtectedReduction.Numbering I hk) (τ : I.X.TaitColouring)

noncomputable def simulation :
    ClosureInterface.Simulation (I.network hk) k I.X.LegalConfiguration I.X.Reachable where
  encode := Adding.hat I hk τ
  proper := Adding.hat_isColouring I hk τ
  forward := (KempeClawFreeProofs.Protected.Final.simulation I hk τ).forward
  reflect := (KempeClawFreeProofs.Protected.Final.simulation I hk τ).reflect

noncomputable def encode (x : I.X.LegalConfiguration) :
    EdgeColouring (KempeClawFree.ProtectedReduction.graph I hk num) k :=
  (simulation I hk τ).closedEncoding (I.network hk) k num x

theorem encode_eq_recipe (x : I.X.LegalConfiguration)
    (e : (KempeClawFree.ProtectedReduction.graph I hk num).edgeSet) :
    encode I hk num τ x e = KempeClawFree.ProtectedReduction.rawEncode I hk num τ x e := by
  change KempeClawFreeProofs.Blocks.liftSym _
    (KempeClawFreeProofs.Closure.diag (I.network hk) (Adding.hat I hk τ x)) e.val = _
  rw [AddingInterface.hat_eq_rawHat]
  rfl

theorem reachable_iff (x y : I.X.LegalConfiguration) :
    I.X.Reachable x y ↔ EdgeKempeEquivalent (KempeClawFree.ProtectedReduction.graph I hk num)
      (encode I hk num τ x) (encode I hk num τ y) :=
  (simulation I hk τ).reachable_iff (I.network hk) k (I.network_isOfDegree hk) num x y

theorem line_reachable_iff (x y : I.X.LegalConfiguration) :
    I.X.Reachable x y ↔ KempeEquivalent (KempeClawFree.ProtectedReduction.graph I hk num).lineGraph
      (encode I hk num τ x) (encode I hk num τ y) :=
  (simulation I hk τ).line_reachable_iff (I.network hk) k (I.network_isOfDegree hk) num x y

theorem connected (hconn : I.X.Connected) :
    (KempeClawFree.ProtectedReduction.graph I hk num).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  exact ClosureInterface.graph_connected (I.network hk) k num (by omega)
    (I.network_connected hk hconn) ⟨_, I.isDangling_gateDanglingEdge hk v⟩

theorem degree (v : KempeClawFree.ProtectedReduction.Vertex I hk) :
    Nat.card ((KempeClawFree.ProtectedReduction.graph I hk num).neighborSet v) = k :=
  ClosureInterface.graph_degree (I.network hk) k (I.network_isOfDegree hk) num v

theorem line_connected (hconn : I.X.Connected) :
    (KempeClawFree.ProtectedReduction.graph I hk num).lineGraph.Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  exact ClosureInterface.line_connected (I.network hk) k (I.network_isOfDegree hk) num
    (by omega) (I.network_connected hk hconn) ⟨_, I.isDangling_gateDanglingEdge hk v⟩

theorem line_clawFree : IsClawFree (KempeClawFree.ProtectedReduction.graph I hk num).lineGraph :=
  ClosureInterface.line_clawFree (I.network hk) k num

theorem line_degree (e : (KempeClawFree.ProtectedReduction.graph I hk num).edgeSet) :
    Nat.card ((KempeClawFree.ProtectedReduction.graph I hk num).lineGraph.neighborSet e) = 2*k-2 :=
  ClosureInterface.line_degree (I.network hk) k (I.network_isOfDegree hk) num (by omega) e

end KempeClawFreeProofs.Executable.Target.Final
