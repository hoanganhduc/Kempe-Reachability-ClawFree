import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Target.Final
import KempeClawFreeProofs.Executable.Target.Backend
import KempeClawFreeProofs.Executable.Target.BlocksIso
import KempeClawFreeProofs.Executable.Target.Doubling
import KempeClawFreeProofs.Executable.Target.LineGraph
import KempeClawFreeProofs.Protected.PaperReduction
import KempeClawFreeProofs.CoreContracts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace KempeClawFreeProofs.Executable.Target.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges

variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k)

abbrev F := multipole (Compiler.network I V E hk)

noncomputable def networkIso : Iso (F I V E hk) (I.network hk) :=
  (Network.view I V E hk).iso

theorem network_degree : (F I V E hk).IsOfDegree k :=
  Transport.degree (networkIso I V E hk) (I.network_isOfDegree hk)

theorem network_connected (hc : I.X.Connected) :
    KempeClawFreeProofs.Multipole.Connected (F I V E hk) :=
  Transport.connected (networkIso I V E hk) (I.network_connected hk hc)

theorem network_dangling (hc : I.X.Connected) : ∃ e, (F I V E hk).IsDangling e := by
  obtain ⟨v⟩ := hc.nonempty
  exact Transport.dangling (networkIso I V E hk) ⟨_, I.isDangling_gateDanglingEdge hk v⟩

noncomputable def simulation (τ : I.X.TaitColouring) :
    ClosureInterface.Simulation (F I V E hk) k I.X.LegalConfiguration I.X.Reachable :=
  Transport.simulation (networkIso I V E hk) (Final.simulation I hk τ)

theorem network_colours (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (Compiler.networkColours I V E hk τ x.val).get = (simulation I V E hk τ).encode x := by
  funext e
  rw [Compiler.networkColours_get, ← KempeClawFreeProofs.Protected.AddingInterface.hat_eq_rawHat]
  rfl

noncomputable def closedIso : Iso (graphMultipole (Compiler.closed I V E hk))
    (KempeClawFreeProofs.Closure.double (F I V E hk)) :=
  Backend.closedIso (Compiler.network I V E hk)

theorem closed_degree : (graphMultipole (Compiler.closed I V E hk)).IsOfDegree k :=
  Backend.closed_degree (Compiler.network I V E hk) (network_degree I V E hk)

noncomputable def closedNumbering := Backend.closedNumbering (Compiler.network I V E hk) (network_degree I V E hk)

noncomputable def numbering := Backend.numbering (Compiler.network I V E hk) (network_degree I V E hk)

noncomputable def semanticGraph := Backend.semanticGraph (Compiler.network I V E hk) (network_degree I V E hk)

noncomputable def regularIso : (Compiler.regular I V E hk).graph ≃g semanticGraph I V E hk :=
  Backend.regularIso (Compiler.network I V E hk) (by omega) (network_degree I V E hk)

theorem regular_simple : (Compiler.regular I V E hk).Simple :=
  Blocks.simple (Compiler.closed I V E hk) (by omega) (closed_degree I V E hk)

noncomputable def lineIso : (Compiler.graph I V E hk).graph ≃g (semanticGraph I V E hk).lineGraph :=
  Backend.lineIso (Compiler.network I V E hk) (by omega) (network_degree I V E hk)

noncomputable def semanticEncoding (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    EdgeColouring (semanticGraph I V E hk) k :=
  Backend.semanticEncoding (Compiler.network I V E hk) (network_degree I V E hk)
    (simulation I V E hk τ) x

noncomputable def encodedColouring (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (Compiler.graph I V E hk).graph.Coloring (Fin k) :=
  Backend.encodedColouring (Compiler.network I V E hk) (by omega) (network_degree I V E hk)
    (simulation I V E hk τ) x

theorem reachable_iff_semantic (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration) :
    I.X.Reachable x y ↔ KempeEquivalent (Compiler.graph I V E hk).graph
      (encodedColouring I V E hk τ x) (encodedColouring I V E hk τ y) :=
  ((simulation I V E hk τ).line_reachable_iff (F I V E hk) k
    (network_degree I V E hk) (numbering I V E hk) x y).trans
    (LineGraph.pullback_reachable_iff (lineIso I V E hk)
      (semanticEncoding I V E hk τ x) (semanticEncoding I V E hk τ y)).symm

end KempeClawFreeProofs.Executable.Target.Reduction
