import KempeComplexity.PSPACE
import KempeComplexity.LineGraph
import KempeClawFreeProofs.LineGraph
import KempeClawFreeProofs.Executable.Target.LineGraph
import CslibFrontier.Computability.Complexity.Classes.Space.Closure

/-!
# Edge-Kempe Reachability is in `PSPACE`

The paper reduces edge-Kempe changes on `G` to Kempe changes on the line graph `L(G)`
(`lem:transfer`). This file turns that into a polynomial-time reduction `toLine` from
`EdgeKempeReachability k` to `KempeReachability k`: the line graph of the listed edges, with the
same lists of colors, so that the color of the edge at position `i` becomes the color of vertex
`i` of the line graph. An instance whose edges are not simple goes to a fixed non-member.

The correctness uses `KempeClawFreeProofs.LineGraph.transfer` (the proof of `lem:transfer`), the
transport of Kempe equivalence along graph isomorphisms
(`KempeClawFreeProofs.Executable.Target.LineGraph.pullback_reachable_iff`), and the isomorphism
`lineIso`. Membership then follows from `kempeReachability_mem_PSPACE`, since `PSPACE` is closed
under polynomial-time reductions.
-/

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM SimpleGraph
open KempeClawFree.KempeChanges KempeClawFree.EdgeKempeChanges
open KempeClawFreeProofs.Executable.Target.LineGraph (pullback pullback_apply pullback_inverse
  pullback_reachable_iff)

namespace KempeComplexity

/-! ## Simple edges -/

/-- Two listed pairs are the same unordered pair. -/
def sameEdgeB (e f : ℕ × ℕ) : Bool :=
  (e.1 == f.1 && e.2 == f.2) || (e.1 == f.2 && e.2 == f.1)

/-- Check of `SimpleEdges`: valid edges, and no unordered pair listed at two positions. -/
def simpleEdgesB (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  validEdgesB n es && (List.range es.length).all fun i => (List.range es.length).all fun j =>
    i == j || !sameEdgeB (es.getD i (0, 0)) (es.getD j (0, 0))

theorem sameEdgeB_eq_true_iff (e f : ℕ × ℕ) :
    sameEdgeB e f = true ↔ s(e.1, e.2) = s(f.1, f.2) := by
  rcases e with ⟨a, b⟩
  rcases f with ⟨c, d⟩
  simp [sameEdgeB]

theorem simpleEdgesB_eq_true_iff {n : ℕ} {es : List (ℕ × ℕ)} :
    simpleEdgesB n es = true ↔ SimpleEdges n es := by
  unfold simpleEdgesB SimpleEdges
  rw [Bool.and_eq_true, validEdgesB_eq_true_iff, List.nodup_iff_injective_getElem]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, sameEdgeB_eq_true_iff]
  constructor
  · intro hall i j hij
    apply Fin.ext
    have hi : (i : ℕ) < es.length := by simpa using i.isLt
    have hj : (j : ℕ) < es.length := by simpa using j.isLt
    have hij' : s(es[(i : ℕ)].1, es[(i : ℕ)].2) = s(es[(j : ℕ)].1, es[(j : ℕ)].2) := by
      simpa using hij
    rcases hall i hi j hj with h | h
    · exact h
    · exfalso
      apply h
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact hij'
  · intro hinj i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      intro hsame
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hsame
      have := @hinj ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using hsame)
      exact hij (by simpa using congrArg Fin.val this)

/-! ## The reduction -/

/-- The reduction to `KempeReachability`: the line graph of the listed edges, with the same
lists of colors; an instance without simple edges goes to `(0, [], [0], [])`, which is not a
member (its first list has one color for no vertex). -/
def toLine (x : Instance) : Instance :=
  if simpleEdgesB x.1 x.2.1 then (x.2.1.length, lineEdges x.1 x.2.1, x.2.2.1, x.2.2.2)
  else (0, [], [0], [])

/-- **The reduction is correct.** -/
theorem toLine_mem_iff (k : ℕ) (x : Instance) :
    toLine x ∈ KempeReachability k ↔ x ∈ EdgeKempeReachability k := by
  obtain ⟨n, es, s, t⟩ := x
  unfold toLine
  split_ifs with hb
  · have h := simpleEdgesB_eq_true_iff.1 hb
    simp only [KempeReachability, EdgeKempeReachability, Set.mem_ofPred_eq]
    set ι := lineIso h
    have hι : ∀ i : Fin es.length,
        (((ι i : (graphOf n es).edgeSet) : Sym2 (Fin n))).map Fin.val =
          s((es.getD i (0, 0)).1, (es.getD i (0, 0)).2) := fun i => by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact map_val_edgeOf h i
    have hedge : ∀ (e : (graphOf n es).edgeSet) (i : ℕ) (hi : i < es.length),
        (e : Sym2 (Fin n)).map Fin.val = s((es.getD i (0, 0)).1, (es.getD i (0, 0)).2) →
          e = ι ⟨i, hi⟩ := fun e i hi he =>
      Subtype.ext (Sym2.map.injective Fin.val_injective (he.trans (hι ⟨i, hi⟩).symm))
    constructor
    · rintro ⟨-, hsl, htl, c, d, hc, hd, hcd⟩
      refine ⟨h, hsl, htl, pullback ι.symm c, pullback ι.symm d, ?_, ?_⟩
      · intro e i hi he
        rw [hedge e i hi he, pullback_apply, pullback_apply]
        exact ⟨by simpa using hc ⟨i, hi⟩, by simpa using hd ⟨i, hi⟩⟩
      · rw [← KempeClawFreeProofs.LineGraph.transfer, ← pullback_reachable_iff ι]
        have hc' : pullback ι (pullback ι.symm c) = c := by
          simpa using pullback_inverse ι.symm c
        have hd' : pullback ι (pullback ι.symm d) = d := by
          simpa using pullback_inverse ι.symm d
        rw [hc', hd']
        exact hcd
    · rintro ⟨-, hsl, htl, φ, ψ, hφψ, hkempe⟩
      refine ⟨validEdges_lineEdges n es, hsl, htl, pullback ι φ, pullback ι ψ, ?_, ?_, ?_⟩
      · intro v
        rw [pullback_apply]
        exact (hφψ (ι v) v v.isLt (hι v)).1
      · intro v
        rw [pullback_apply]
        exact (hφψ (ι v) v v.isLt (hι v)).2
      · rw [pullback_reachable_iff ι, KempeClawFreeProofs.LineGraph.transfer]
        exact hkempe
  · have h : ¬ SimpleEdges n es := fun h' => hb (simpleEdgesB_eq_true_iff.2 h')
    simp only [KempeReachability, EdgeKempeReachability, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hl, -⟩
      simp at hl
    · rintro ⟨h', -⟩
      exact absurd h' h

/-! ## The reduction runs in polynomial time -/

theorem pairs_eq_zipIdx (xs : List ℕ) :
    pairs xs = xs.zipIdx.flatMap (fun p => (xs.drop (p.2 + 1)).map (fun y => (p.1, y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pairs, ih, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
    simp

theorem computableInPolyTime_pairs :
    ComputableInPolyTime pairs (encList encUnary) (encList (encProd encUnary encUnary)) := by
  rw [show pairs = fun xs : List ℕ =>
      xs.zipIdx.flatMap (fun p => (xs.drop (p.2 + 1)).map (fun y => (p.1, y))) from
    funext pairs_eq_zipIdx]
  polytime

theorem computableInPolyTime_incident :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ => incident q.1 q.2)
      (encProd (encList (encProd encUnary encUnary)) encUnary) (encList encUnary) := by
  unfold incident
  polytime

theorem computableInPolyTime_lineEdges :
    ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => lineEdges q.1 q.2)
      (encProd encUnary (encList (encProd encUnary encUnary)))
      (encList (encProd encUnary encUnary)) := by
  have := computableInPolyTime_pairs
  have := computableInPolyTime_incident
  unfold lineEdges
  polytime

theorem computableInPolyTime_simpleEdgesB :
    ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => simpleEdgesB q.1 q.2)
      (encProd encUnary (encList (encProd encUnary encUnary))) encBool := by
  have := computableInPolyTime_validEdgesB
  polytime [simpleEdgesB, sameEdgeB, validEdgesB]

theorem computableInPolyTime_toLine : ComputableInPolyTime toLine encInstance encInstance := by
  have := computableInPolyTime_lineEdges
  have := computableInPolyTime_simpleEdgesB
  polytime [toLine, encInstance]

/-! ## Membership -/

/-- Edge-Kempe Reachability with `k` colors reduces in polynomial time to Kempe Reachability with
`k` colors. -/
theorem edgeKempeReachability_polyTimeReducible (k : ℕ) :
    PolyTimeReducible encInstance encInstance (EdgeKempeReachability k) (KempeReachability k) :=
  ⟨toLine, computableInPolyTime_toLine, fun x => (toLine_mem_iff k x).symm⟩

/-- **For every `k`, Edge-Kempe Reachability with `k` colors is in `PSPACE`.** -/
theorem edgeKempeReachability_mem_PSPACE (k : ℕ) :
    EdgeKempeReachability k ∈ PSPACE encInstance :=
  (edgeKempeReachability_polyTimeReducible k).mem_PSPACE (kempeReachability_mem_PSPACE k)

end KempeComplexity
