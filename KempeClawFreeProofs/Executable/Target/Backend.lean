import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Target.BlocksIso
import KempeClawFreeProofs.Executable.Target.Doubling
import KempeClawFreeProofs.Executable.Target.LineGraph

namespace KempeClawFreeProofs.Executable.Target.Backend

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole
open KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges

theorem graph_n (F : MultipoleData) (k : Nat) (hk : 0 < k) :
    (targetGraph F k hk).n = (blocks (double F) k hk).m := rfl

theorem coloring_eq_of_agreement (G : GraphData) {k : Nat} (c : Vector (Fin k) G.n)
    (hc : G.Proper c) (C : G.graph.Coloring (Fin k)) (h : ∀ e, c.get e = C e) :
    G.coloring c hc = C :=
  DFunLike.ext _ _ h

variable (F : MultipoleData) {k : Nat} (hk : 0 < k) (hF : (multipole F).IsOfDegree k)

noncomputable def closedIso := Doubling.iso F

include hF in
theorem closed_degree : (graphMultipole (double F)).IsOfDegree k :=
  Transport.degree (closedIso F) (KempeClawFreeProofs.Closure.isOfDegree_double _ hF)

noncomputable def closedNumbering := Incidence.numbering (double F) (closed_degree F hF)

noncomputable def numbering := BlocksIso.numbering (closedIso F) (closedNumbering F hF)

noncomputable def semanticGraph := ClosureInterface.graph (multipole F) k (numbering F hF)

noncomputable def regularIso : (blocks (double F) k hk).graph ≃g semanticGraph F hF :=
  (Blocks.graphIso (double F) hk (closed_degree F hF)).trans
    (BlocksIso.graphIso (closedIso F) (closedNumbering F hF))

include hF in
theorem regular_simple : (blocks (double F) k hk).Simple :=
  Blocks.simple (double F) hk (closed_degree F hF)

noncomputable def lineIso : (targetGraph F k hk).graph ≃g (semanticGraph F hF).lineGraph :=
  (LineGraph.iso (blocks (double F) k hk) (regular_simple F hk hF)).trans (regularIso F hk hF).lineGraph

variable {State : Type} {Reach : State → State → Prop}
  (S : ClosureInterface.Simulation (multipole F) k State Reach)

noncomputable def semanticEncoding (x : State) : EdgeColouring (semanticGraph F hF) k :=
  S.closedEncoding (multipole F) k (numbering F hF) x

noncomputable def encodedColouring (x : State) : (targetGraph F k hk).graph.Coloring (Fin k) :=
  LineGraph.pullback (lineIso F hk hF) (semanticEncoding F hF S x)

theorem reachable_iff (x y : State) :
    Reach x y ↔ KempeEquivalent (targetGraph F k hk).graph
      (encodedColouring F hk hF S x) (encodedColouring F hk hF S y) :=
  (S.line_reachable_iff (multipole F) k hF (numbering F hF) x y).trans
    (LineGraph.pullback_reachable_iff (lineIso F hk hF)
      (semanticEncoding F hF S x) (semanticEncoding F hF S y)).symm

theorem lineIso_apply (e : Fin (targetGraph F k hk).n) :
    lineIso F hk hF e =
      (BlocksIso.graphIso (closedIso F) (closedNumbering F hF)).mapEdgeSet
        (Blocks.edgeEquiv (double F) hk (closed_degree F hF) e) := by
  apply Subtype.ext
  rfl

theorem encode_agreement (x : State) (c : Vector (Fin k) F.m) (hc : c.get = S.encode x)
    (e : Fin (targetGraph F k hk).n) :
    (targetEncode F k hk c).get e = encodedColouring F hk hF S x e := by
  change (blockColours (double F) k hk (doubleColours F c)).get e = _
  erw [Blocks.colours_get _ _ (closed_degree F hF)]
  have hd : (doubleColours F c).get = (closedIso F).restrict
      (KempeClawFreeProofs.Closure.diag (multipole F) (S.encode x)) := by
    funext f
    rw [Doubling.colours_get, hc]
    rfl
  rw [hd]
  change _ = KempeClawFree.RegularBlocks.Blocks.liftSym (numbering F hF)
    (KempeClawFreeProofs.Closure.diag (multipole F) (S.encode x)) (lineIso F hk hF e).val
  erw [lineIso_apply]
  exact BlocksIso.liftSym_eq (closedIso F) (closedNumbering F hF) _ _

end KempeClawFreeProofs.Executable.Target.Backend
