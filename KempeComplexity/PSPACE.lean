/- `computableInPolySpace_searchB`, `computableInPolySpace_decideB` and `kempeReachability_mem_PSPACE` adapt
theorems of cslib-frontier by Xuyang Peng. They were changed to fit the definitions of this project.
Apache-2.0. See NOTICE.md. -/
import KempeComplexity.Decide
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Tactic.PolyTime

/-!
# Kempe Reachability is in `PSPACE`

`prop:membership` of the paper (Bonamy et al.): for every fixed `k`, `KempeReachability k` is in
`PSPACE` with the code `encInstance`. The checks of `decideB` run in polynomial time, and its
search runs in polynomial space by Savitch's theorem in cslib-frontier
(`Turing.MultiTapeTM.ComputableInPolySpace.reach`).
-/

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

namespace KempeComplexity

variable (k : ℕ)

theorem computableInPolyTime_validEdgesB :
    ComputableInPolyTime (fun x : Instance => validEdgesB x.1 x.2.1) encInstance encBool := by
  polytime [encInstance, validEdgesB]

theorem computableInPolyTime_colorsB :
    ComputableInPolyTime (fun q : ℕ × List ℕ => colorsB k q.1 q.2)
      (encProd encUnary (encList encUnary)) encBool := by
  polytime [colorsB]

theorem computableInPolyTime_properB :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × List ℕ => properB q.1 q.2)
      (encProd (encList (encProd encUnary encUnary)) (encList encUnary)) encBool := by
  polytime [properB]

theorem computableInPolyTime_rowOf :
    ComputableInPolyTime (rowOf k) encUnary (encList encBool) := by
  polytime [rowOf]

theorem computableInPolyTime_wordOf :
    ComputableInPolyTime (wordOf k) (encList encUnary) encBits := by
  have h := computableInPolyTime_rowOf k
  have h' : ComputableInPolyTime (wordOf k) (encList encUnary) (encList encBool) := by
    polytime [wordOf]
  exact (bits_encList_polyTime encBool).2.comp h'

theorem computableInPolyTime_colorsOf :
    ComputableInPolyTime (fun q : List Bool × ℕ => colorsOf k q.2 q.1)
      (encProd encBits encUnary) (encList encUnary) := by
  polytime [colorsOf]

theorem computableInPolyTime_closedStepB :
    ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × (List ℕ × List ℕ) =>
        closedStepB k q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encUnary (encList (encProd encUnary encUnary)))
        (encProd (encList encUnary) (encList encUnary))) encBool := by
  polytime [closedStepB]


theorem computableInPolyTime_validWordB :
    ComputableInPolyTime (fun q : List Bool × ℕ => validWordB k q.2 q.1)
      (encProd encBits encUnary) encBool := by
  have := computableInPolyTime_colorsOf k
  have := computableInPolyTime_wordOf k
  have := computableInPolyTime_colorsB k
  polytime [validWordB]

theorem computableInPolyTime_stepB :
    ComputableInPolyTime (fun q : (List Bool × List Bool) × Instance => stepB k q.2 q.1.1 q.1.2)
      (encProd (encProd encBits encBits) encInstance) encBool := by
  have := computableInPolyTime_validWordB k
  have := computableInPolyTime_colorsOf k
  have := computableInPolyTime_properB
  have := computableInPolyTime_closedStepB k
  polytime [stepB, encInstance]

theorem computableInPolyTime_guardB : ComputableInPolyTime (guardB k) encInstance encBool := by
  have := computableInPolyTime_validEdgesB
  have := computableInPolyTime_colorsB k
  have := computableInPolyTime_properB
  polytime [guardB, encInstance]

theorem computableInPolyTime_width :
    ComputableInPolyTime (fun x : Instance => x.1 * k) encInstance encUnary := by
  polytime [encInstance]

theorem computableInPolyTime_start :
    ComputableInPolyTime (fun x : Instance => fit (x.1 * k) (wordOf k x.2.2.1)) encInstance
      encBits := by
  have := computableInPolyTime_wordOf k
  have := computableInPolyTime_width k
  polytime [fit, encInstance]

theorem computableInPolyTime_target :
    ComputableInPolyTime (fun x : Instance => fit (x.1 * k) (wordOf k x.2.2.2)) encInstance
      encBits := by
  have := computableInPolyTime_wordOf k
  have := computableInPolyTime_width k
  polytime [fit, encInstance]

/-- Savitch's search of the decider runs in polynomial space. -/
theorem computableInPolySpace_searchB : ComputableInPolySpace (searchB k) encInstance encBool :=
  ComputableInPolySpace.reach (edge := stepB k)
    (.of_polyTime (computableInPolyTime_width k)) (.of_polyTime (computableInPolyTime_width k))
    (.of_polyTime (computableInPolyTime_start k)) (.of_polyTime (computableInPolyTime_target k))
    (.of_polyTime (computableInPolyTime_stepB k)) fun _ => ⟨length_fit _ _, length_fit _ _⟩

theorem computableInPolySpace_decideB : ComputableInPolySpace (decideB k) encInstance encBool := by
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact (ComputableInPolySpace.of_polyTime hand).comp
    ((ComputableInPolySpace.of_polyTime (computableInPolyTime_guardB k)).prod
      (computableInPolySpace_searchB k))

/-- **`prop:membership`**: for every `k`, Kempe Reachability with `k` colors is in `PSPACE`. -/
theorem kempeReachability_mem_PSPACE : KempeReachability k ∈ PSPACE encInstance :=
  ⟨decideB k, computableInPolySpace_decideB k, fun x => (decideB_eq_true_iff k x).symm⟩

end KempeComplexity
