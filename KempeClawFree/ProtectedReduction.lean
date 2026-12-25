import KempeClawFree.AddedColours
import KempeClawFree.MultipoleClosure
import KempeClawFree.RegularBlocks
import KempeClawFree.EdgeKempeChanges

/-!
# Reduction from a Protected Source

The final graph replaces every vertex of the doubled network by a complete bipartite block. A
numbering of the incident edges is fixed once for the whole construction. The encoder takes the
coloring `AddedColours.rawHat` on both copies of the network and extends it to the blocks. The main
statement and its proof are `KempeClawFreeProofs.Protected.Final.protected_reduction`.
-/

namespace KempeClawFree.ProtectedReduction

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.MultipoleClosure KempeClawFree.RegularBlocks

abbrev Vertex (I : Input) {k : ℕ} (hk : 3 ≤ k) : Type :=
  Blocks.Vertex (Closure.double (I.network hk)) k

abbrev Numbering (I : Input) {k : ℕ} (hk : 3 ≤ k) : Type :=
  (v : (Closure.double (I.network hk)).Vertex) →
    Fin k ≃ {e // (Closure.double (I.network hk)).Incident v e}

noncomputable def graph (I : Input) {k : ℕ} (hk : 3 ≤ k) (num : Numbering I hk) :
    SimpleGraph (Vertex I hk) :=
  Blocks.blocks (Closure.double (I.network hk)) num

noncomputable def rawEncode (I : Input) {k : ℕ} (hk : 3 ≤ k) (num : Numbering I hk)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) : (graph I hk num).edgeSet → Fin k :=
  fun e => Blocks.liftSym num (Closure.diag (I.network hk) (AddedColours.rawHat I hk τ x)) e.val

end KempeClawFree.ProtectedReduction
