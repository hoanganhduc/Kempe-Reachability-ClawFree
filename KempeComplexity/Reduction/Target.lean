/- `idxOf_map_of_injective` adapts a theorem of cslib-frontier by Samuel Schlesinger and Jonathan Katz. It was
changed to fit the definitions of this project. Apache-2.0. See NOTICE.md. -/
import KempeComplexity.Edge
import KempeClawFreeProofs.Executable.Target.Incidence

/-!
# The target side of the reduction on flat data

From a multipole table `F`, the executable target builds the closed graph `double F`, the
regular graph `blocks (double F) k`, its line graph `targetGraph F k`, and the colors
`targetEncode F k c` of the line graph (`KempeClawFree.Executable.Target`). This file computes the same
data on flat lists of numbers:

* `fDouble`, `fBlocks`, `fRegular` and `fTarget` for the graphs,
* `fDoubleColours`, `fBlockColours` and `fTargetColours` for the colors,

proves that they agree with the executable functions (`flatG_double`, `flatG_blocks`,
`flatG_targetGraph`, `vals_targetEncode`, …), and that they run in polynomial time.
The line-graph step reuses `lineEdges` (`KempeComplexity.LineGraph`); `flatG_lineGraph` proves that
it agrees with the executable `lineGraph`.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target

/-! ## Flat data -/

/-- Graph data as its vertex count and its list of edges. -/
def flatG (G : GraphData) : ℕ × List (ℕ × ℕ) :=
  (G.n, (List.finRange G.m).map fun e => ((G.ends.get e).1.val, (G.ends.get e).2.val))

/-- Multipole data as its vertex count and, for each edge, its first end, its second end (`0` for
a dangling edge) and whether it has a second end. -/
def flatM (F : MultipoleData) : ℕ × List (ℕ × ℕ × Bool) :=
  (F.n, (List.finRange F.m).map fun e =>
    ((F.ends.get e).1.val, ((F.ends.get e).2.map Fin.val).getD 0, (F.ends.get e).2.isSome))

/-- The values of a vector of colors. -/
def vals {k n : ℕ} (c : Vector (Fin k) n) : List ℕ := (List.finRange n).map fun i => (c.get i).val

/-- Codes of flat graphs, flat multipoles and color lists: every number in unary. -/
abbrev encFG : ℕ × List (ℕ × ℕ) ↪ List Bool := encProd encUnary (encList (encProd encUnary encUnary))
abbrev encFM : ℕ × List (ℕ × ℕ × Bool) ↪ List Bool :=
  encProd encUnary (encList (encProd encUnary (encProd encUnary encBool)))
abbrev encCs : List ℕ ↪ List Bool := encList encUnary

/-! ## List lemmas -/

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)

theorem idxOf_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b = a
    · subst h
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h, ih]

theorem getD_map_finRange {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.finRange n).map f).getD i.val d = f i := by
  simp

theorem finRange_map_listVector {α β : Type} (L : List α) {n : ℕ} (h : n = L.length)
    (φ : α → β) :
    (List.finRange n).map (fun e => φ ((listVector L).get (Fin.cast h e))) = L.map φ :=
  List.ext_getElem (by simp [h]) (fun i h₁ h₂ => by simp)

theorem length_vals {k n : ℕ} (c : Vector (Fin k) n) : (vals c).length = n := by simp [vals]

theorem getD_vals {k n : ℕ} (c : Vector (Fin k) n) (i : Fin n) : (vals c).getD i.val 0 = (c.get i).val :=
  getD_map_finRange _ i 0

theorem flatG_graphOfList (n : ℕ) (L : List (Fin n × Fin n)) :
    flatG (graphOfList n L) = (n, L.map fun p => (p.1.val, p.2.val)) := by
  simp only [flatG]
  congr 1
  exact List.ext_getElem (by simp [graphOfList]) (fun i h₁ h₂ => by simp; exact ⟨rfl, rfl⟩)

theorem getD_flatG (G : GraphData) (e : Fin G.m) :
    (flatG G).2.getD e.val (0, 0) = ((G.ends.get e).1.val, (G.ends.get e).2.val) :=
  getD_map_finRange _ e _

theorem length_flatG (G : GraphData) : (flatG G).2.length = G.m := by simp [flatG]

@[simp] theorem flatG_fst (G : GraphData) : (flatG G).1 = G.n := rfl

/-! ## Incidence -/

theorem incidence_map (G : GraphData) (v : Fin G.n) :
    ((incidence G).get v).map Fin.val = incident (flatG G).2 v.val := by
  rw [KempeClawFreeProofs.Executable.Target.Incidence.get_eq_filter]
  simp only [incident, flatG, List.length_map, List.length_finRange]
  rw [← map_val_finRange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  rw [Bool.eq_iff_iff]
  simp [KempeClawFreeProofs.Executable.Target.Incidence.Incident, Fin.ext_iff]

theorem idxOf_incidence (G : GraphData) (v : Fin G.n) (e : Fin G.m) :
    ((incidence G).get v).idxOf e = (incident (flatG G).2 v.val).idxOf e.val := by
  rw [← incidence_map, idxOf_map_of_injective Fin.val_injective]

theorem length_incidence (G : GraphData) (v : Fin G.n) :
    ((incidence G).get v).length = (incident (flatG G).2 v.val).length := by
  rw [← incidence_map, List.length_map]

/-! ## Doubling -/

/-- Doubling on flat data (`double`): an edge with two ends gets a copy in each half; a dangling
edge joins its end in the first half to the copy of that end in the second half. -/
def fDouble (F : ℕ × List (ℕ × ℕ × Bool)) : ℕ × List (ℕ × ℕ) :=
  (2 * F.1, F.2.flatMap fun t =>
    if t.2.2 then [(t.1, t.2.1), (F.1 + t.1, F.1 + t.2.1)] else [(t.1, F.1 + t.1)])

theorem flatG_double (F : MultipoleData) : flatG (double F) = fDouble (flatM F) := by
  rw [double, flatG_graphOfList]
  simp only [fDouble, flatM, doubleTags, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  congr 1
  funext e
  cases h : (F.ends.get e).2 with
  | none => simp [h, doubleEnds, copyVertex]
  | some v => simp [h, doubleEnds, copyVertex]

/-- The colors of the doubled edges (`doubleColours`). -/
def fDoubleColours (F : ℕ × List (ℕ × ℕ × Bool)) (c : List ℕ) : List ℕ :=
  (List.range F.2.length).flatMap fun e =>
    if (F.2.getD e (0, 0, false)).2.2 then [c.getD e 0, c.getD e 0] else [c.getD e 0]

theorem vals_ofFn {k n : ℕ} (f : Fin n → Fin k) :
    vals (Vector.ofFn f) = (List.finRange n).map (fun i => (f i).val) := by
  simp [vals]

theorem vals_doubleColours (F : MultipoleData) {k : ℕ} (c : Vector (Fin k) F.m) :
    vals (doubleColours F c) = fDoubleColours (flatM F) (vals c) := by
  simp only [doubleColours, vals_ofFn]
  rw [finRange_map_listVector (doubleTags F) _ (fun t => (c.get t.2).val)]
  simp only [fDoubleColours, flatM, List.length_map, List.length_finRange, doubleTags,
    List.map_flatMap]
  rw [← map_val_finRange, List.flatMap_map]
  congr 1
  funext e
  rw [getD_vals c e]
  cases h : (F.ends.get e).2 with
  | none => simp [h]
  | some v => simp [h]

/-! ## Regular blocks -/

/-- The regular graph on flat data (`blocks`): vertex `v` becomes a block of `k + (k - 1)`
vertices, the first `k` of them joined to the last `k - 1`, and an edge `e = uv` joins the left
vertices of `u` and `v` at the positions of `e` (modulo `k`) in their incidence lists. -/
def fBlocks (k : ℕ) (G : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (G.1 * (k + (k - 1)),
    (List.range G.1).flatMap (fun v => (List.range k).flatMap fun i =>
      (List.range (k - 1)).map fun j => (v * (k + (k - 1)) + i, v * (k + (k - 1)) + (k + j))) ++
    (List.range G.2.length).map fun e =>
      ((G.2.getD e (0, 0)).1 * (k + (k - 1)) + (incident G.2 (G.2.getD e (0, 0)).1).idxOf e % k,
       (G.2.getD e (0, 0)).2 * (k + (k - 1)) + (incident G.2 (G.2.getD e (0, 0)).2).idxOf e % k))

theorem flatG_blocks (G : GraphData) (k : ℕ) (hk : 0 < k) :
    flatG (blocks G k hk) = fBlocks k (flatG G) := by
  rw [blocks, flatG_graphOfList]
  simp only [fBlocks, blockTags, List.map_append, List.map_map, List.map_flatMap, length_flatG,
    flatG_fst]
  congr 1
  congr 1
  · rw [← map_val_finRange G.n, List.flatMap_map]
    congr 1
    funext v
    rw [← map_val_finRange k, List.flatMap_map]
    congr 1
    funext i
    rw [← map_val_finRange (k - 1), List.map_map]
    rfl
  · rw [← map_val_finRange G.m, List.map_map]
    congr 1
    funext e
    simp only [Function.comp_apply, blockEnds, getD_flatG, rank, leftVertex, blockVertex,
      idxOf_incidence]
    rfl

/-- The colors of the regular graph (`blockColours`). -/
def fBlockColours (k : ℕ) (G : ℕ × List (ℕ × ℕ)) (c : List ℕ) : List ℕ :=
  (List.range G.1).flatMap (fun v => (List.range k).flatMap fun i =>
    (List.range (k - 1)).map fun j =>
      if (i + j + 1) % k < (incident G.2 v).length then
        c.getD ((incident G.2 v).getD ((i + j + 1) % k) 0) 0
      else 0) ++ c

theorem vals_blockColours (G : GraphData) (k : ℕ) (hk : 0 < k) (c : Vector (Fin k) G.m) :
    vals (blockColours G k hk c) = fBlockColours k (flatG G) (vals c) := by
  simp only [blockColours, vals_ofFn]
  rw [finRange_map_listVector (blockTags G k) _
    (fun t => (blockColour G k hk (incidence G) c t).val)]
  simp only [fBlockColours, blockTags, List.map_append, List.map_flatMap, List.map_map, flatG_fst]
  congr 1
  · rw [← map_val_finRange G.n, List.flatMap_map]
    congr 1
    funext v
    rw [← map_val_finRange k, List.flatMap_map]
    congr 1
    funext i
    rw [← map_val_finRange (k - 1), List.map_map]
    congr 1
    funext j
    simp only [blockColour, Function.comp_apply]
    rw [← length_incidence]
    split_ifs with hq
    · rw [List.getElem?_eq_getElem hq]
      have hb : (incident (flatG G).2 v.val).getD ((i.val + j.val + 1) % k) 0 =
          (((incidence G).get v)[(i.val + j.val + 1) % k]'hq).val := by
        rw [← incidence_map]
        simp [hq]
      simp only [hb, getD_vals]
    · rw [List.getElem?_eq_none (by omega)]

/-! ## The target graph and its colors -/

/-- The regular graph of a flat multipole. -/
def fRegular (k : ℕ) (F : ℕ × List (ℕ × ℕ × Bool)) : ℕ × List (ℕ × ℕ) := fBlocks k (fDouble F)

/-- The target graph of a flat multipole: the line graph of `fRegular k F`. -/
def fTarget (k : ℕ) (F : ℕ × List (ℕ × ℕ × Bool)) : ℕ × List (ℕ × ℕ) :=
  ((fRegular k F).2.length, lineEdges (fRegular k F).1 (fRegular k F).2)

/-- The colors of the target graph, one for each edge of the regular graph. -/
def fTargetColours (k : ℕ) (F : ℕ × List (ℕ × ℕ × Bool)) (c : List ℕ) : List ℕ :=
  fBlockColours k (fDouble F) (fDoubleColours F c)

theorem pairs_map {m : ℕ} (l : List (Fin m)) :
    (KempeClawFree.Executable.Target.pairs l).map (fun p => (p.1.val, p.2.val)) =
      KempeComplexity.pairs (l.map Fin.val) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [KempeClawFree.Executable.Target.pairs, KempeComplexity.pairs, ih, Function.comp_def]

theorem flatG_lineGraph (G : GraphData) :
    flatG (lineGraph G) = ((flatG G).2.length, lineEdges (flatG G).1 (flatG G).2) := by
  rw [show lineGraph G = graphOfList G.m ((List.finRange G.n).flatMap fun v =>
      KempeClawFree.Executable.Target.pairs ((incidence G).get v)) from rfl,
    flatG_graphOfList, List.map_flatMap]
  simp only [pairs_map, incidence_map]
  rw [length_flatG, flatG_fst, lineEdges, ← map_val_finRange G.n, List.flatMap_map]

theorem flatG_regular (F : MultipoleData) (k : ℕ) (hk : 0 < k) :
    flatG (blocks (double F) k hk) = fRegular k (flatM F) := by
  rw [flatG_blocks, flatG_double, fRegular]

theorem flatG_targetGraph (F : MultipoleData) (k : ℕ) (hk : 0 < k) :
    flatG (targetGraph F k hk) = fTarget k (flatM F) := by
  rw [targetGraph, flatG_lineGraph, flatG_regular F k hk, fTarget]

theorem vals_targetEncode (F : MultipoleData) (k : ℕ) (hk : 0 < k) (c : Vector (Fin k) F.m) :
    vals (targetEncode F k hk c) = fTargetColours k (flatM F) (vals c) := by
  have h : vals (targetEncode F k hk c) =
      vals (blockColours (double F) k hk (doubleColours F c)) := rfl
  rw [h, vals_blockColours, vals_doubleColours, flatG_double, fTargetColours]

/-! ## Polynomial time -/

theorem computableInPolyTime_fDouble : ComputableInPolyTime fDouble encFM encFG := by
  unfold fDouble
  polytime

theorem computableInPolyTime_fDoubleColours :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ × Bool)) × List ℕ => fDoubleColours p.1 p.2)
      (encProd encFM encCs) encCs := by
  unfold fDoubleColours
  polytime

theorem computableInPolyTime_fBlocks (k : ℕ) : ComputableInPolyTime (fBlocks k) encFG encFG := by
  have := computableInPolyTime_incident
  unfold fBlocks
  polytime

theorem computableInPolyTime_fBlockColours (k : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => fBlockColours k p.1 p.2)
      (encProd encFG encCs) encCs := by
  have := computableInPolyTime_incident
  unfold fBlockColours
  polytime

theorem computableInPolyTime_fRegular (k : ℕ) : ComputableInPolyTime (fRegular k) encFM encFG := by
  have := computableInPolyTime_fDouble
  have := computableInPolyTime_fBlocks k
  unfold fRegular
  polytime

theorem computableInPolyTime_fTarget (k : ℕ) : ComputableInPolyTime (fTarget k) encFM encFG := by
  have := computableInPolyTime_fRegular k
  have := computableInPolyTime_lineEdges
  unfold fTarget
  polytime

theorem computableInPolyTime_fTargetColours (k : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ × Bool)) × List ℕ => fTargetColours k p.1 p.2)
      (encProd encFM encCs) encCs := by
  have := computableInPolyTime_fDouble
  have := computableInPolyTime_fDoubleColours
  have := computableInPolyTime_fBlockColours k
  unfold fTargetColours
  polytime

end KempeComplexity.Reduction
