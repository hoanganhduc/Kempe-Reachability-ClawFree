/- `initialConfig_eq'`, `targetConfig_eq'`, `numbered_initial_legal` and `numbered_target_legal` adapt
theorems of cslib-frontier by Xuyang Peng. They were changed to fit the definitions of this project.
Apache-2.0. See NOTICE.md. -/
import KempeComplexity.Hardness.NCL

/-!
# The instances of the TQBF → NCL reduction of cslib-frontier

For a formula `x`, `QBF.Reduction.toConfig x` is the graph `graphData x` with the initial and
target configurations `Numbered.initial x` and `Numbered.target x`. This file records what the
hardness proof needs about them:

* edge `4` (the output memory of the output latch) exists, and the two configurations differ on
  it: the memory is clear at the start and set at the target (`numbered_initial_output`,
  `numbered_target_output`);
* both configurations are legal (`numbered_initial_legal`, `numbered_target_legal`);
* the formula is true exactly when the target is reachable (`mem_iff_reachable`), and exactly when
  edge `4` can be reversed (`mem_iff_canReverse`);
* the numbered graph has good port data (`numbered_good`).

All statements are about the numbered graph `Numbered.graph x`, of which `graphData x` is the
serialization. The legality proofs repeat those of cslib-frontier (`Numbered.initial_legal` is
private there).
-/

namespace KempeComplexity.Hardness

open Cslib.Complexity Cslib.Complexity.NCL Cslib.Complexity.NCL.QBF

variable (x : PrenexCNF)

theorem four_lt' : 4 < Numbered.width x := by
  have := (Numbered.output x).isLt
  rw [Numbered.output_val] at this
  exact this

theorem initialConfig_eq' :
    Numbered.initialConfig x = (Expanded.initial x).orient ∘ (Expanded.diagram x).numEquiv.symm :=
  funext fun i => Diagram.get_bits (Expanded.diagram x) (Expanded.initial x).orient i

theorem targetConfig_eq' :
    Numbered.targetConfig x = (Expanded.target x).orient ∘ (Expanded.diagram x).numEquiv.symm :=
  funext fun i => Diagram.get_bits (Expanded.diagram x) (Expanded.target x).orient i

theorem numbered_initial_legal : (Numbered.graph x).Legal (Numbered.initialConfig x) := by
  rw [initialConfig_eq']
  exact (Diagram.finiteSimulation Prim.interp (Expanded.diagram x)).legal_enc (Expanded.initial x).legal

theorem numbered_target_legal : (Numbered.graph x).Legal (Numbered.targetConfig x) := by
  rw [targetConfig_eq']
  exact (Diagram.finiteSimulation Prim.interp (Expanded.diagram x)).legal_enc (Expanded.target x).legal

/-- The orientation of the output memory in the configurations of the closed circuit. -/
theorem circuit_output (recorded : Bool) (qs : List Quantifier) (ms : List (List Bool)) :
    (Circuit.configuration recorded qs ms).orient (Circuit.output qs ms) = recorded := by
  show ((OutputLatch.canonical recorded true false).comp (Initial.body qs ms)).orient
    (Diagram.compLeft _ _ (OutputLatch.latchOcc.emb Latch.mem)) = recorded
  rw [← Function.comp_apply (f := ((OutputLatch.canonical recorded true false).comp
    (Initial.body qs ms)).orient), Diagram.Realization.comp_orient_compLeft]
  exact OutputLatch.canonical_mem recorded true false

theorem numbered_initial_output : Numbered.initialConfig x (Numbered.output x) = false := by
  have h := congrFun (initialConfig_eq' x) (Numbered.output x)
  refine h.trans ?_
  show (Expanded.initial x).orient ((Expanded.diagram x).numEquiv.symm
    ((Expanded.diagram x).numEquiv (Expanded.output x))) = false
  rw [Equiv.symm_apply_apply]
  show (Expanded.openSim x).enc (Reduction.initial x).orient
    ((Expanded.openSim x).ι (Reduction.output x)) = false
  rw [Diagram.OpenSim.enc_ι]
  exact circuit_output false _ _

theorem numbered_target_output : Numbered.targetConfig x (Numbered.output x) = true := by
  have h := congrFun (targetConfig_eq' x) (Numbered.output x)
  refine h.trans ?_
  show (Expanded.target x).orient ((Expanded.diagram x).numEquiv.symm
    ((Expanded.diagram x).numEquiv (Expanded.output x))) = true
  rw [Equiv.symm_apply_apply]
  show (Expanded.openSim x).enc (Reduction.target x).orient
    ((Expanded.openSim x).ι (Reduction.output x)) = true
  rw [Diagram.OpenSim.enc_ι]
  exact circuit_output true _ _

theorem output_eq' : Numbered.output x = ⟨4, four_lt' x⟩ := Fin.ext (Numbered.output_val x)

/-- **The formula is true exactly when the target is reachable.** -/
theorem mem_iff_reachable : x ∈ TQBFCNF ↔
    (Numbered.graph x).Reachable (Numbered.initialConfig x) (Numbered.targetConfig x) := by
  rw [← Numbered.reachable_iff_mem_TQBFCNF, and_iff_right (numbered_initial_legal x)]

/-- **The formula is true exactly when the output memory can be reversed.** -/
theorem mem_iff_canReverse : x ∈ TQBFCNF ↔
    (Numbered.graph x).CanReverse (Numbered.initialConfig x) (Numbered.output x) := by
  rw [← Numbered.canReverse_iff_mem_TQBFCNF, and_iff_right (numbered_initial_legal x)]

/-- **The port data of the numbered graph are good.** -/
theorem numbered_good : Good (rawPorts (Numbered.graph x)) (Numbered.width x) :=
  good_of _ (Numbered.isAndOr x) (Numbered.wellFormed x) (Numbered.loopFree x)

theorem numbered_minInflow (v : Fin (Numbered.vertexCount x)) : (Numbered.graph x v).minInflow = 2 :=
  minInflow_of_isAndOr (Numbered.isAndOr x v)

end KempeComplexity.Hardness
