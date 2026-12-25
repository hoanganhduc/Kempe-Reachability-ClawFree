import KempeComplexity.Reduction.SourceTime
import KempeComplexity.Edge
import KempeClawFreeProofs.Executable.Source.PreparedCanonical

/-!
# The whole reduction on flat data

This file composes the flat steps of the reduction of *Kempe Reachability with `k ≥ 3` Colors Is
`PSPACE`-Complete on Claw-Free Graphs*, from a flat slotted source with two orientations to an
instance of Kempe Reachability with `k` colors:

* the OR step and the Tait step (`fPS`, `fPT`, `fPX`): the prepared source, its Tait coloring and
  the lifted orientations;
* the gadget network (`fNet`) and its colors;
* the target graph, the line graph of the regular graph `fRegular k (fNet …)`, and its colors
  (`fCol`).

`fReduceWith` returns the line graph with the two color lists, and `fReduceEdgeWith` returns the
regular graph with the same two lists, one color per edge. Both run in polynomial time.
-/

open Turing.MultiTapeTM Cslib.Encoding
open KempeClawFreeProofs.Executable.Target.LineGraph (pullback pullback_apply pullback_inverse)

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target

/-! ## The flat reduction -/

/-- The prepared source: the OR step, then the Tait step. -/
def fPS (O : ORTables) (S : FlatS) : FlatS := fTait (fOR O S)

/-- The Tait coloring of the prepared source. -/
def fPT (O : ORTables) (S : FlatS) : List ℕ := fTaitColours (fOR O S)

/-- An orientation lifted to the prepared source. -/
def fPX (O : ORTables) (q : FlatS × List Bool) : List Bool := fTaitX (fOR O q.1) (fORx O q.1 q.2)

/-- The gadget network of the prepared source. -/
def fNet (k : ℕ) (T : Tables) (O : ORTables) (S : FlatS) : ℕ × List (ℕ × ℕ × Bool) :=
  fNetwork k T (fPS O S)

/-- The colors of the target graph for an orientation of the source, one for each edge of the
regular graph. -/
def fCol (k : ℕ) (T T3 : Tables) (C : ColourTables) (O : ORTables) (q : FlatS × List Bool) :
    List ℕ :=
  fTargetColours k (fNet k T O q.1) (fNetworkColours k T T3 C (fPS O q.1) (fPT O q.1) (fPX O q))

/-- **The flat reduction to Kempe Reachability**: the target graph with the colors of two
orientations. -/
def fReduceWith (k : ℕ) (T T3 : Tables) (C : ColourTables) (O : ORTables)
    (q : FlatS × List Bool × List Bool) : Instance :=
  ((fTarget k (fNet k T O q.1)).1, (fTarget k (fNet k T O q.1)).2,
    fCol k T T3 C O (q.1, q.2.1), fCol k T T3 C O (q.1, q.2.2))

/-- **The flat reduction to Edge-Kempe Reachability**: the regular graph with the same colors,
one for each edge. -/
def fReduceEdgeWith (k : ℕ) (T T3 : Tables) (C : ColourTables) (O : ORTables)
    (q : FlatS × List Bool × List Bool) : Instance :=
  ((fRegular k (fNet k T O q.1)).1, (fRegular k (fNet k T O q.1)).2,
    fCol k T T3 C O (q.1, q.2.1), fCol k T T3 C O (q.1, q.2.2))

/-- The reductions with the tables of `k` colors. -/
noncomputable def fReduce (k : ℕ) (hk : 3 ≤ k) : FlatS × List Bool × List Bool → Instance :=
  fReduceWith k (tables hk) (tables (le_refl 3)) (colourTables hk) orTables

noncomputable def fReduceEdge (k : ℕ) (hk : 3 ≤ k) : FlatS × List Bool × List Bool → Instance :=
  fReduceEdgeWith k (tables hk) (tables (le_refl 3)) (colourTables hk) orTables

/-! ## Polynomial time -/

/-- Codes of a flat source with one or two orientations. -/
abbrev encSX : FlatS × List Bool ↪ List Bool := encProd encFS (encList encBool)
abbrev encSXY : FlatS × List Bool × List Bool ↪ List Bool :=
  encProd encFS (encProd (encList encBool) (encList encBool))

theorem computableInPolyTime_fPS (O : ORTables) : ComputableInPolyTime (fPS O) encFS encFS :=
  computableInPolyTime_fTait.comp (computableInPolyTime_fOR O)

theorem computableInPolyTime_fPT (O : ORTables) : ComputableInPolyTime (fPT O) encFS encCs :=
  computableInPolyTime_fTaitColours.comp (computableInPolyTime_fOR O)

theorem computableInPolyTime_fPX (O : ORTables) :
    ComputableInPolyTime (fPX O) encSX (encList encBool) :=
  computableInPolyTime_fTaitX.comp
    (((computableInPolyTime_fOR O).comp (ComputableInPolyTime.fst encFS (encList encBool))).prod
      (computableInPolyTime_fORx O))

theorem computableInPolyTime_fNet (k : ℕ) (T : Tables) (O : ORTables) :
    ComputableInPolyTime (fNet k T O) encFS encFM :=
  (computableInPolyTime_fNetwork k T).comp (computableInPolyTime_fPS O)

/-- `fTargetColours` and `fNetworkColours` on one argument. -/
def fTargetColoursT (k : ℕ) (p : (ℕ × List (ℕ × ℕ × Bool)) × List ℕ) : List ℕ :=
  fTargetColours k p.1 p.2

def fNetworkColoursT (k : ℕ) (T T3 : Tables) (C : ColourTables) (q : FlatS × List ℕ × List Bool) :
    List ℕ :=
  fNetworkColours k T T3 C q.1 q.2.1 q.2.2

theorem fCol_eq (k : ℕ) (T T3 : Tables) (C : ColourTables) (O : ORTables) :
    fCol k T T3 C O = fun q => fTargetColoursT k
      (fNet k T O q.1, fNetworkColoursT k T T3 C (fPS O q.1, fPT O q.1, fPX O q)) := rfl

theorem computableInPolyTime_fCol (k : ℕ) (T T3 : Tables) (C : ColourTables) (O : ORTables) :
    ComputableInPolyTime (fCol k T T3 C O) encSX encCs := by
  have h1 := computableInPolyTime_fNet k T O
  have h2 : ComputableInPolyTime (fNetworkColoursT k T T3 C) encSTX encCs :=
    computableInPolyTime_fNetworkColours k T T3 C
  have h3 := computableInPolyTime_fPS O
  have h4 := computableInPolyTime_fPT O
  have h5 := computableInPolyTime_fPX O
  have h6 : ComputableInPolyTime (fTargetColoursT k) (encProd encFM encCs) encCs :=
    computableInPolyTime_fTargetColours k
  rw [fCol_eq]
  polytime

/-- **The flat reduction to Kempe Reachability runs in polynomial time.** -/
theorem computableInPolyTime_fReduceWith (k : ℕ) (T T3 : Tables) (C : ColourTables)
    (O : ORTables) : ComputableInPolyTime (fReduceWith k T T3 C O) encSXY encInstance := by
  have hT : ComputableInPolyTime (fun S => fTarget k (fNet k T O S)) encFS encFG :=
    (computableInPolyTime_fTarget k).comp (computableInPolyTime_fNet k T O)
  have hC := computableInPolyTime_fCol k T T3 C O
  polytime [fReduceWith, encInstance]

/-- **The flat reduction to Edge-Kempe Reachability runs in polynomial time.** -/
theorem computableInPolyTime_fReduceEdgeWith (k : ℕ) (T T3 : Tables) (C : ColourTables)
    (O : ORTables) : ComputableInPolyTime (fReduceEdgeWith k T T3 C O) encSXY encInstance := by
  have hT : ComputableInPolyTime (fun S => fRegular k (fNet k T O S)) encFS encFG :=
    (computableInPolyTime_fRegular k).comp (computableInPolyTime_fNet k T O)
  have hC := computableInPolyTime_fCol k T T3 C O
  polytime [fReduceEdgeWith, encInstance]

theorem computableInPolyTime_fReduce (k : ℕ) (hk : 3 ≤ k) :
    ComputableInPolyTime (fReduce k hk) encSXY encInstance :=
  computableInPolyTime_fReduceWith k _ _ _ _

theorem computableInPolyTime_fReduceEdge (k : ℕ) (hk : 3 ≤ k) :
    ComputableInPolyTime (fReduceEdge k hk) encSXY encInstance :=
  computableInPolyTime_fReduceEdgeWith k _ _ _ _

/-! ## From executable graph data to instances -/

/-- The graph of the flattened edge list of graph data is the graph of the data. -/
theorem graphOf_flatG (G : GraphData) : graphOf G.n (flatG G).2 = G.graph := by
  ext u v
  simp only [graphOf, GraphData.graph, flatG, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨huv, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨huv, e, Or.inl (Prod.ext (Fin.ext (congrArg Prod.fst he))
        (Fin.ext (congrArg Prod.snd he)))⟩
    · exact ⟨huv, e, Or.inr (Prod.ext (Fin.ext (congrArg Prod.fst he))
        (Fin.ext (congrArg Prod.snd he)))⟩
  · rintro ⟨huv, e, he | he⟩
    · exact ⟨huv, Or.inl ⟨e, by rw [he]⟩⟩
    · exact ⟨huv, Or.inr ⟨e, by rw [he]⟩⟩

theorem validEdges_flatG (G : GraphData) (hl : ∀ e, (G.ends.get e).1 ≠ (G.ends.get e).2) :
    ValidEdges G.n (flatG G).2 := by
  intro p hp
  simp only [flatG, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨e, rfl⟩ := hp
  exact ⟨(G.ends.get e).1.isLt, (G.ends.get e).2.isLt, fun h => hl e (Fin.ext h)⟩

theorem getD_vals' {k n : ℕ} (c : Vector (Fin k) n) (v : Fin n) : (vals c).getD v.val 0 = (c.get v).val :=
  getD_map_finRange _ v 0

/-- **An instance from graph data with two proper colorings is a yes-instance exactly when the
colorings are Kempe equivalent.** -/
theorem mem_kempeReachability_iff {k : ℕ} (G : GraphData)
    (hl : ∀ e, (G.ends.get e).1 ≠ (G.ends.get e).2) (c d : G.Assignment k)
    (hc : G.Proper c) (hd : G.Proper d) :
    (G.n, (flatG G).2, vals c, vals d) ∈ KempeReachability k ↔
      KempeClawFree.KempeChanges.KempeEquivalent G.graph (G.coloring c hc) (G.coloring d hd) := by
  show (ValidEdges G.n (flatG G).2 ∧ (vals c).length = G.n ∧ (vals d).length = G.n ∧
      ∃ c' d' : (graphOf G.n (flatG G).2).Coloring (Fin k),
        (∀ v, (c' v : ℕ) = (vals c).getD v 0) ∧ (∀ v, (d' v : ℕ) = (vals d).getD v 0) ∧
        KempeClawFree.KempeChanges.KempeEquivalent (graphOf G.n (flatG G).2) c' d') ↔ _
  rw [graphOf_flatG]
  constructor
  · rintro ⟨-, -, -, c', d', hc', hd', h⟩
    have e1 : c' = G.coloring c hc := by
      ext v
      exact (hc' v).trans (getD_vals' c v)
    have e2 : d' = G.coloring d hd := by
      ext v
      exact (hd' v).trans (getD_vals' d v)
    rw [← e1, ← e2]
    exact h
  · intro h
    exact ⟨validEdges_flatG G hl, length_vals c, length_vals d, G.coloring c hc, G.coloring d hd,
      fun v => (getD_vals' c v).symm, fun v => (getD_vals' d v).symm, h⟩

/-- An instance from graph data with two proper colorings is well formed. -/
theorem mem_vertexInstance {k : ℕ} (G : GraphData)
    (hl : ∀ e, (G.ends.get e).1 ≠ (G.ends.get e).2) (c d : G.Assignment k)
    (hc : G.Proper c) (hd : G.Proper d) :
    (G.n, (flatG G).2, vals c, vals d) ∈ VertexInstance k := by
  show ValidEdges G.n (flatG G).2 ∧ (vals c).length = G.n ∧ (vals d).length = G.n ∧
      (∃ c' : (graphOf G.n (flatG G).2).Coloring (Fin k), ∀ v, (c' v : ℕ) = (vals c).getD v 0) ∧
      ∃ d' : (graphOf G.n (flatG G).2).Coloring (Fin k), ∀ v, (d' v : ℕ) = (vals d).getD v 0
  rw [graphOf_flatG]
  exact ⟨validEdges_flatG G hl, length_vals c, length_vals d,
    ⟨G.coloring c hc, fun v => (getD_vals' c v).symm⟩,
    ⟨G.coloring d hd, fun v => (getD_vals' d v).symm⟩⟩

/-! ## The flat reduction agrees with the executable reduction -/

section Agreement

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless) {k : ℕ} (hk : 3 ≤ k)

/-- The prepared source of `X`. -/
local notation "PS" => (KempeClawFreeProofs.Executable.SourcePrepared.compile X hX hloop)
local notation "hv" => KempeClawFreeProofs.Executable.SourcePrepared.valid X hX hloop
local notation "hl" => KempeClawFreeProofs.Executable.SourcePrepared.loopless X hX hloop
local notation "hp" => KempeClawFreeProofs.Executable.SourcePrepared.isProtected X hX hloop

/-- The target graph of `X`. -/
abbrev targetOf : GraphData := KempeClawFreeProofs.Executable.Target.Prepared.graph (PS).source hv hl hp hk

/-- The coloring of the target graph for an orientation of `X`. -/
abbrev encodeOf (x : Vector Bool X.m) : (targetOf X hX hloop hk).Assignment k :=
  KempeClawFreeProofs.Executable.Target.Prepared.encode (PS).source hv hl hp hk (PS).tait
    (KempeClawFreeProofs.Executable.SourcePrepared.encode X hX hloop x)

theorem flatS_prepared : flatS (PS).source = fPS orTables (flatS X) := by
  show flatS (KempeClawFreeProofs.Executable.SourceTait.data
    (KempeClawFreeProofs.Executable.SourcePrepared.orData X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_valid X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_loopless X hX hloop)) = _
  rw [flatS_taitData, flatS_orData]
  rfl

theorem vals_prepared_tait : vals (PS).tait = fPT orTables (flatS X) := by
  show vals (KempeClawFreeProofs.Executable.SourceTait.compile
    (KempeClawFreeProofs.Executable.SourcePrepared.orData X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_valid X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_loopless X hX hloop)).tait = _
  rw [vals_taitColours, flatS_orData]
  rfl

theorem bools_prepared_encode (x : Vector Bool X.m) :
    bools (KempeClawFreeProofs.Executable.SourcePrepared.encode X hX hloop x) =
      fPX orTables (flatS X, bools x) := by
  show bools (KempeClawFreeProofs.Executable.SourceTait.encode
    (KempeClawFreeProofs.Executable.SourcePrepared.orData X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_valid X hX)
    (KempeClawFreeProofs.Executable.SourcePrepared.or_loopless X hX hloop)
    (KempeClawFree.Executable.SourceOR.encodeWith (X.view hX) x.get
      (KempeClawFree.Executable.SourceOR.canonicalInterior (X.view hX) x.get))) = _
  rw [bools_taitEncode, bools_orEncode, flatS_orData]
  rfl

theorem flatM_prepared : flatM (KempeClawFreeProofs.Executable.Target.Prepared.network (PS).source hv hl hp hk) =
    fNet k (tables hk) orTables (flatS X) := by
  rw [flatM_prepared_network, flatS_prepared]
  rfl

theorem flatG_targetOf : flatG (targetOf X hX hloop hk) = fTarget k (fNet k (tables hk) orTables (flatS X)) := by
  show flatG (targetGraph (KempeClawFreeProofs.Executable.Target.Prepared.network (PS).source hv hl hp hk)
    k (by omega)) = _
  rw [flatG_targetGraph, flatM_prepared]

theorem vals_encodeOf (x : Vector Bool X.m) :
    vals (encodeOf X hX hloop hk x) =
      fCol k (tables hk) (tables (le_refl 3)) (colourTables hk) orTables (flatS X, bools x) := by
  show vals (targetEncode (KempeClawFreeProofs.Executable.Target.Prepared.network (PS).source hv hl hp hk)
    k (by omega) (KempeClawFree.Executable.Target.Prepared.networkColours (PS).source hv hl hp hk (PS).tait
      (KempeClawFreeProofs.Executable.SourcePrepared.encode X hX hloop x))) = _
  rw [vals_targetEncode, vals_prepared_networkColours, flatM_prepared, flatS_prepared,
    vals_prepared_tait, bools_prepared_encode]
  rfl

/-- **The flat reduction agrees with the executable reduction**: its output is the target graph of
`X` with the colorings of the two orientations. -/
theorem fReduce_eq (x y : Vector Bool X.m) :
    fReduce k hk (flatS X, bools x, bools y) =
      ((targetOf X hX hloop hk).n, (flatG (targetOf X hX hloop hk)).2,
        vals (encodeOf X hX hloop hk x), vals (encodeOf X hX hloop hk y)) := by
  rw [vals_encodeOf, vals_encodeOf, ← flatG_fst, flatG_targetOf]
  rfl

end Agreement

/-! ## Correctness and the classes of the outputs -/

/-- Flattened simple graph data has simple edges. -/
theorem simpleEdges_flatG (G : GraphData) (hs : G.Simple) : SimpleEdges G.n (flatG G).2 := by
  refine ⟨validEdges_flatG G hs.1, ?_⟩
  simp only [flatG, List.map_map]
  refine List.Nodup.map (fun e f h => hs.2 ?_) (List.nodup_finRange G.m)
  simp only [Function.comp_apply] at h
  have h' : Sym2.map Fin.val (G.edgeSymm e) = Sym2.map Fin.val (G.edgeSymm f) := by
    simp only [KempeClawFree.Executable.GraphData.edgeSymm, Sym2.map_mk]
    exact h
  exact Sym2.map.injective Fin.val_injective h'

theorem graphOf_iso_of_eq {n m : ℕ} {es fs : List (ℕ × ℕ)} (h : (n, es) = (m, fs)) :
    Nonempty (graphOf n es ≃g graphOf m fs) := by
  cases h
  exact ⟨SimpleGraph.Iso.refl⟩

/-- A well-formed vertex instance of the line graph of simple edges comes from a well-formed edge
instance (the first half of `toLine_mem_iff`, for well-formedness). -/
theorem mem_edgeInstance_of_toLine {k n : ℕ} {es : List (ℕ × ℕ)} {s t : List ℕ}
    (h : SimpleEdges n es) (hx : (es.length, lineEdges n es, s, t) ∈ VertexInstance k) :
    (n, es, s, t) ∈ EdgeInstance k := by
  obtain ⟨-, hsl, htl, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hx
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
  refine ⟨h, hsl, htl, ⟨pullback ι.symm c, fun e i hi he => ?_⟩,
    ⟨pullback ι.symm d, fun e i hi he => ?_⟩⟩
  · rw [hedge e i hi he, pullback_apply]
    simpa using hc ⟨i, hi⟩
  · rw [hedge e i hi he, pullback_apply]
    simpa using hd ⟨i, hi⟩

section Correctness

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless) {k : ℕ} (hk : 3 ≤ k)

local notation "PS" => (KempeClawFreeProofs.Executable.SourcePrepared.compile X hX hloop)
local notation "hv" => KempeClawFreeProofs.Executable.SourcePrepared.valid X hX hloop
local notation "hl" => KempeClawFreeProofs.Executable.SourcePrepared.loopless X hX hloop
local notation "hp" => KempeClawFreeProofs.Executable.SourcePrepared.isProtected X hX hloop

theorem tait_get : (PS).tait.get = (KempeClawFreeProofs.Executable.SourcePrepared.tait X hX hloop).colour :=
  funext (KempeClawFreeProofs.Executable.SourcePrepared.tait_vector X hX hloop)

theorem encodeOf_proper (x : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get) :
    (targetOf X hX hloop hk).Proper (encodeOf X hX hloop hk x) :=
  KempeClawFreeProofs.Executable.Target.Prepared.proper (PS).source hv hl hp hk
    (KempeClawFreeProofs.Executable.SourcePrepared.tait X hX hloop) (PS).tait (tait_get X hX hloop) _
    (KempeClawFreeProofs.Executable.SourcePrepared.encode_legal X hX hloop x hx)

theorem targetOf_loopless (e : Fin (targetOf X hX hloop hk).m) :
    ((targetOf X hX hloop hk).ends.get e).1 ≠ ((targetOf X hX hloop hk).ends.get e).2 :=
  (KempeClawFreeProofs.Executable.Target.Prepared.simple (PS).source hv hl hp hk).1 e

include hloop in
/-- **The flat reduction is correct**: `y` is reachable from `x` in the source exactly when the
output is a yes-instance of Kempe Reachability with `k` colors. -/
theorem reachable_iff_mem (x y : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get)
    (hy : (X.graph hX).IsLegal y.get) :
    (X.graph hX).Reachable ⟨x.get, hx⟩ ⟨y.get, hy⟩ ↔
      fReduce k hk (flatS X, bools x, bools y) ∈ KempeReachability k := by
  rw [KempeClawFreeProofs.Executable.SourcePrepared.vectors_reachable_iff X hX hloop x y hx hy,
    KempeClawFreeProofs.Executable.Target.Prepared.reachable_iff (PS).source hv hl hp hk
      (KempeClawFreeProofs.Executable.SourcePrepared.tait X hX hloop) (PS).tait (tait_get X hX hloop) _ _
      (KempeClawFreeProofs.Executable.SourcePrepared.encode_legal X hX hloop x hx)
      (KempeClawFreeProofs.Executable.SourcePrepared.encode_legal X hX hloop y hy),
    fReduce_eq X hX hloop hk x y]
  exact (mem_kempeReachability_iff _ (targetOf_loopless X hX hloop hk) _ _
    (encodeOf_proper X hX hloop hk x hx) (encodeOf_proper X hX hloop hk y hy)).symm

include hloop in
/-- The outputs on legal orientations are well-formed instances. -/
theorem fReduce_mem_vertexInstance (x y : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get)
    (hy : (X.graph hX).IsLegal y.get) :
    fReduce k hk (flatS X, bools x, bools y) ∈ VertexInstance k := by
  rw [fReduce_eq X hX hloop hk x y]
  exact mem_vertexInstance _ (targetOf_loopless X hX hloop hk) _ _
    (encodeOf_proper X hX hloop hk x hx) (encodeOf_proper X hX hloop hk y hy)

/-- The regular graph of `X`. -/
abbrev regularOf : GraphData := KempeClawFreeProofs.Executable.Target.Prepared.regular (PS).source hv hl hp hk

theorem flatG_regularOf :
    flatG (regularOf X hX hloop hk) = fRegular k (fNet k (tables hk) orTables (flatS X)) := by
  show flatG (blocks (double (KempeClawFreeProofs.Executable.Target.Prepared.network (PS).source hv hl hp hk))
    k (by omega)) = _
  rw [flatG_regular, flatM_prepared]

theorem simpleEdges_regularOf :
    SimpleEdges (regularOf X hX hloop hk).n (flatG (regularOf X hX hloop hk)).2 :=
  simpleEdges_flatG _ (KempeClawFreeProofs.Executable.Target.Prepared.regular_simple (PS).source hv hl hp hk)

/-- The target graph is the line graph of the flattened regular graph. -/
theorem fTarget_eq : fTarget k (fNet k (tables hk) orTables (flatS X)) =
    ((flatG (regularOf X hX hloop hk)).2.length,
      lineEdges (regularOf X hX hloop hk).n (flatG (regularOf X hX hloop hk)).2) := by
  rw [← flatG_fst (regularOf X hX hloop hk), flatG_regularOf]
  rfl

/-- The target graph as a pair: the line graph of the flattened regular graph. -/
theorem targetOf_pair :
    ((targetOf X hX hloop hk).n, (flatG (targetOf X hX hloop hk)).2) =
      ((flatG (regularOf X hX hloop hk)).2.length,
        lineEdges (regularOf X hX hloop hk).n (flatG (regularOf X hX hloop hk)).2) := by
  rw [← flatG_fst (targetOf X hX hloop hk), Prod.mk.eta, flatG_targetOf, fTarget_eq]

include hloop in
/-- **For a connected source, the outputs are line graphs of connected `k`-regular graphs.** -/
theorem fReduce_mem_lineGraphClass (hc : (X.graph hX).Connected) (x y : Vector Bool X.m) :
    fReduce k hk (flatS X, bools x, bools y) ∈ LineGraphClass k := by
  have hconn := KempeClawFreeProofs.Executable.Target.Prepared.regular_connected (PS).source hv hl hp hk
    (KempeClawFreeProofs.Executable.SourcePrepared.connected X hX hloop hc)
  have hdeg := KempeClawFreeProofs.Executable.Target.Prepared.regular_degree (PS).source hv hl hp hk
  obtain ⟨ι⟩ := graphOf_iso_of_eq (targetOf_pair X hX hloop hk)
  have ι₂ := lineIso (simpleEdges_regularOf X hX hloop hk)
  rw [graphOf_flatG] at ι₂
  rw [fReduce_eq X hX hloop hk x y]
  exact ⟨Fin (regularOf X hX hloop hk).n, inferInstance, (regularOf X hX hloop hk).graph, hconn, hdeg,
    ⟨ι.trans ι₂⟩⟩

include hloop in
/-- **For a connected source, the outputs are connected, `(2k - 2)`-regular and claw-free.** -/
theorem fReduce_mem_clawFreeClass (hc : (X.graph hX).Connected) (x y : Vector Bool X.m) :
    fReduce k hk (flatS X, bools x, bools y) ∈ ClawFreeClass (2 * k - 2) := by
  rw [fReduce_eq X hX hloop hk x y]
  show (graphOf (targetOf X hX hloop hk).n (flatG (targetOf X hX hloop hk)).2).Connected ∧
    (∀ v, Nat.card ((graphOf (targetOf X hX hloop hk).n
      (flatG (targetOf X hX hloop hk)).2).neighborSet v) = 2 * k - 2) ∧
    KempeClawFree.ClawFree.IsClawFree
      (graphOf (targetOf X hX hloop hk).n (flatG (targetOf X hX hloop hk)).2)
  rw [graphOf_flatG]
  exact ⟨KempeClawFreeProofs.Executable.Target.Prepared.connected (PS).source hv hl hp hk
      (KempeClawFreeProofs.Executable.SourcePrepared.connected X hX hloop hc),
    KempeClawFreeProofs.Executable.Target.Prepared.degree (PS).source hv hl hp hk,
    KempeClawFreeProofs.Executable.Target.Prepared.clawFree (PS).source hv hl hp hk⟩

/-! ### The edge version -/

theorem fReduceEdge_eq (x y : Vector Bool X.m) :
    fReduceEdge k hk (flatS X, bools x, bools y) =
      ((regularOf X hX hloop hk).n, (flatG (regularOf X hX hloop hk)).2,
        vals (encodeOf X hX hloop hk x), vals (encodeOf X hX hloop hk y)) := by
  rw [vals_encodeOf, vals_encodeOf, ← flatG_fst (regularOf X hX hloop hk), flatG_regularOf]
  rfl

include hX hloop in
/-- The vertex output is the line graph of the edge output (`toLine`). -/
theorem toLine_fReduceEdge (x y : Vector Bool X.m) :
    toLine (fReduceEdge k hk (flatS X, bools x, bools y)) = fReduce k hk (flatS X, bools x, bools y) := by
  have hs := simpleEdges_regularOf X hX hloop hk
  have h := targetOf_pair X hX hloop hk
  rw [fReduceEdge_eq X hX hloop hk x y, fReduce_eq X hX hloop hk x y]
  unfold toLine
  simp only [show simpleEdgesB _ _ = true from simpleEdgesB_eq_true_iff.2 hs, ite_true]
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1.symm, h.2.symm, trivial⟩

include hloop in
/-- **The edge reduction is correct.** -/
theorem reachable_iff_mem_edge (x y : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get)
    (hy : (X.graph hX).IsLegal y.get) :
    (X.graph hX).Reachable ⟨x.get, hx⟩ ⟨y.get, hy⟩ ↔
      fReduceEdge k hk (flatS X, bools x, bools y) ∈ EdgeKempeReachability k := by
  rw [reachable_iff_mem X hX hloop hk x y hx hy, ← toLine_fReduceEdge X hX hloop hk x y]
  exact toLine_mem_iff k _

include hloop in
/-- The edge outputs on legal orientations are well-formed instances. -/
theorem fReduceEdge_mem_edgeInstance (x y : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get)
    (hy : (X.graph hX).IsLegal y.get) :
    fReduceEdge k hk (flatS X, bools x, bools y) ∈ EdgeInstance k := by
  have hs := simpleEdges_regularOf X hX hloop hk
  have h := fReduce_mem_vertexInstance X hX hloop hk x y hx hy
  rw [← toLine_fReduceEdge X hX hloop hk x y, fReduceEdge_eq X hX hloop hk x y] at h
  unfold toLine at h
  simp only [show simpleEdgesB _ _ = true from simpleEdgesB_eq_true_iff.2 hs, ite_true] at h
  rw [fReduceEdge_eq X hX hloop hk x y]
  exact mem_edgeInstance_of_toLine hs h

include hloop in
/-- **For a connected source, the edge outputs are connected and `k`-regular.** -/
theorem fReduceEdge_mem_regularClass (hc : (X.graph hX).Connected) (x y : Vector Bool X.m) :
    fReduceEdge k hk (flatS X, bools x, bools y) ∈ RegularClass k := by
  rw [fReduceEdge_eq X hX hloop hk x y]
  show (graphOf (regularOf X hX hloop hk).n (flatG (regularOf X hX hloop hk)).2).Connected ∧
    ∀ v, Nat.card ((graphOf (regularOf X hX hloop hk).n
      (flatG (regularOf X hX hloop hk)).2).neighborSet v) = k
  rw [graphOf_flatG]
  exact ⟨KempeClawFreeProofs.Executable.Target.Prepared.regular_connected (PS).source hv hl hp hk
      (KempeClawFreeProofs.Executable.SourcePrepared.connected X hX hloop hc),
    KempeClawFreeProofs.Executable.Target.Prepared.regular_degree (PS).source hv hl hp hk⟩

end Correctness

end KempeComplexity.Reduction
