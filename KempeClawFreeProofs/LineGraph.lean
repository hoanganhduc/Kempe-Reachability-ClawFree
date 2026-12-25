import KempeClawFree.KempeChanges
import KempeClawFree.EdgeKempeChanges
import KempeClawFree.ClawFree

/-!
# Line Graphs and Kempe Changes

The two-color components of a graph are the Kempe chains of its line graph, so edge-Kempe changes
on a graph are Kempe changes on its line graph. A line graph is claw-free, is `(2k-2)`-regular when
the graph is `k`-regular, and is connected when the graph is connected and has an edge.
-/

namespace KempeClawFreeProofs.LineGraph

open SimpleGraph KempeClawFree.KempeChanges KempeClawFree.EdgeKempeChanges KempeClawFree.ClawFree

section Helpers

variable {V : Type*} {G : SimpleGraph V}

/-! ### Ends of Edges -/

/-- Every edge has an end. -/
theorem exists_mem (e : G.edgeSet) : ∃ u, u ∈ (e : Sym2 V) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | mk x y => exact ⟨x, Sym2.mem_mk_left x y⟩

/-- Every edge is `s(u, v)` for some ends `u` and `v`. -/
theorem exists_ends (e : G.edgeSet) : ∃ u v, (e : Sym2 V) = s(u, v) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | mk x y => exact ⟨x, y, rfl⟩

/-- An edge with end `u` is `s(u, w)` for its other end `w`, a neighbor of `u`. -/
theorem exists_other {e : G.edgeSet} {u : V} (hu : u ∈ (e : Sym2 V)) :
    ∃ w, w ≠ u ∧ (e : Sym2 V) = s(u, w) ∧ G.Adj u w := by
  refine ⟨Sym2.Mem.other hu, Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e.2) hu,
    (Sym2.other_spec hu).symm, ?_⟩
  rw [← G.mem_edgeSet, Sym2.other_spec hu]
  exact e.2

/-- Two edges with a common end are joined in the line graph. -/
theorem lineGraph_reachable_of_mem {e f : G.edgeSet} {u : V}
    (he : u ∈ (e : Sym2 V)) (hf : u ∈ (f : Sym2 V)) : G.lineGraph.Reachable e f := by
  by_cases hef : e = f
  · subst hef
    exact Reachable.refl e
  · exact (lineGraph_adj_iff_exists.mpr ⟨hef, u, he, hf⟩).reachable

/-! ### Two-Color Components and Kempe Chains -/

section Chains

variable {k : ℕ} (c : EdgeColouring G k) (a b : Fin k)

/-- Adjacency in the two-color edge subgraph, by definition. -/
theorem twoColourEdges_adj {u w : V} :
    (twoColourEdges G c a b).Adj u w ↔
      ∃ h : G.Adj u w, c ⟨s(u, w), h⟩ = a ∨ c ⟨s(u, w), h⟩ = b :=
  Iff.rfl

/-- Adjacency in the two-color subgraph of the line graph, by definition. -/
theorem twoColourSubgraph_lineGraph_adj {e f : G.edgeSet} :
    (twoColourSubgraph G.lineGraph c a b).Adj e f ↔
      G.lineGraph.Adj e f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b) :=
  Iff.rfl

/-- An edge of color `a` or `b` joins its ends in the two-color edge subgraph. -/
theorem twoColourEdges_reachable_of_mem {e : G.edgeSet} (he : c e = a ∨ c e = b) {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) :
    (twoColourEdges G c a b).Reachable x y := by
  by_cases hxy : x = y
  · subst hxy
    exact Reachable.refl x
  · have hexy : (e : Sym2 V) = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
    have hadj : G.Adj x y := (mem_edgeSet G).mp (by rw [← hexy]; exact e.2)
    refine Adj.reachable ((twoColourEdges_adj c a b).mpr ⟨hadj, ?_⟩)
    have hee : (⟨s(x, y), hadj⟩ : G.edgeSet) = e := Subtype.ext hexy.symm
    rw [hee]
    exact he

/-- Two edges of color `a` or `b` with a common end are joined in the two-color subgraph of
the line graph. -/
theorem twoColourSubgraph_lineGraph_reachable_of_mem {e f : G.edgeSet}
    (he : c e = a ∨ c e = b) (hf : c f = a ∨ c f = b) {u : V}
    (hue : u ∈ (e : Sym2 V)) (huf : u ∈ (f : Sym2 V)) :
    (twoColourSubgraph G.lineGraph c a b).Reachable e f := by
  by_cases hef : e = f
  · subst hef
    exact Reachable.refl e
  · exact Adj.reachable ((twoColourSubgraph_lineGraph_adj c a b).mpr
      ⟨lineGraph_adj_iff_exists.mpr ⟨hef, u, hue, huf⟩, he, hf⟩)

/-- Along a walk of the two-color edge subgraph from `y` to `x`, an edge at `y` and an edge at
`x`, both of color `a` or `b`, are joined in the two-color subgraph of the line graph. -/
theorem lineGraph_reachable_of_reachable {y x : V}
    (hyx : (twoColourEdges G c a b).Reachable y x) {e₀ : G.edgeSet}
    (h₀ : c e₀ = a ∨ c e₀ = b) (hy : y ∈ (e₀ : Sym2 V)) :
    ∀ e : G.edgeSet, (c e = a ∨ c e = b) → x ∈ (e : Sym2 V) →
      (twoColourSubgraph G.lineGraph c a b).Reachable e₀ e := by
  rw [reachable_iff_reflTransGen] at hyx
  induction hyx with
  | refl => exact fun e he hx => twoColourSubgraph_lineGraph_reachable_of_mem c a b h₀ he hy hx
  | @tail z w _ hadj ih =>
    intro e he hw
    obtain ⟨hzw, hg⟩ := (twoColourEdges_adj c a b).mp hadj
    exact (ih ⟨s(z, w), hzw⟩ hg (Sym2.mem_mk_left z w)).trans
      (twoColourSubgraph_lineGraph_reachable_of_mem c a b hg he (Sym2.mem_mk_right z w) hw)

/-- Along a walk of the two-color subgraph of the line graph from an edge of color `a` or `b`,
the last edge has color `a` or `b`, and any end of the first edge is joined to any end of the
last edge in the two-color edge subgraph. -/
theorem reachable_of_lineGraph_reachable {e₀ e : G.edgeSet}
    (h : (twoColourSubgraph G.lineGraph c a b).Reachable e₀ e) (h₀ : c e₀ = a ∨ c e₀ = b) :
    (c e = a ∨ c e = b) ∧ ∀ y ∈ (e₀ : Sym2 V), ∀ x ∈ (e : Sym2 V),
      (twoColourEdges G c a b).Reachable y x := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨h₀, fun y hy x hx => twoColourEdges_reachable_of_mem c a b h₀ hy hx⟩
  | @tail f g _ hadj ih =>
    obtain ⟨hfg, -, hg⟩ := (twoColourSubgraph_lineGraph_adj c a b).mp hadj
    obtain ⟨-, z, hzf, hzg⟩ := lineGraph_adj_iff_exists.mp hfg
    exact ⟨hg, fun y hy x hx =>
      (ih.2 y hy z hzf).trans (twoColourEdges_reachable_of_mem c a b hg hzg hx)⟩

/-- The Kempe chain of `e₀` in the line graph is the set of edges of color `a` or `b` joined
to `e₀` through the two-color edge subgraph. -/
theorem chain_eq {e₀ : G.edgeSet} (h₀ : c e₀ = a ∨ c e₀ = b) :
    {e | (c e = a ∨ c e = b) ∧
        ∃ x ∈ (e : Sym2 V), ∃ y ∈ (e₀ : Sym2 V), (twoColourEdges G c a b).Reachable y x} =
      {e | (twoColourSubgraph G.lineGraph c a b).Reachable e₀ e} := by
  ext e
  constructor
  · rintro ⟨he, x, hx, y, hy, hyx⟩
    exact lineGraph_reachable_of_reachable c a b hyx h₀ hy e he hx
  · intro h
    obtain ⟨he, hall⟩ := reachable_of_lineGraph_reachable c a b h h₀
    obtain ⟨x, hx⟩ := exists_mem e
    obtain ⟨y, hy⟩ := exists_mem e₀
    exact ⟨he, x, hx, y, hy, hall y hy x hx⟩

end Chains

/-! ### The Neighbors of an Edge in the Line Graph -/

/-- The neighbors of the edge `s(u, v)` in the line graph are the other edges at `u` and the
other edges at `v`. -/
theorem card_neighborSet_lineGraph {u v : V} (huv : G.Adj u v)
    (hu : (G.neighborSet u).Finite) (hv : (G.neighborSet v).Finite) :
    Nat.card (G.lineGraph.neighborSet ⟨s(u, v), huv⟩) + 2 =
      Nat.card (G.neighborSet u) + Nat.card (G.neighborSet v) := by
  set x : G.edgeSet := ⟨s(u, v), huv⟩ with hxdef
  have hne : u ≠ v := huv.ne
  let A := G.neighborSet u \ {v}
  let B := G.neighborSet v \ {u}
  let toL : A ⊕ B → G.lineGraph.neighborSet x := fun
    | .inl c => ⟨⟨s(u, c), c.2.1⟩, by
        refine lineGraph_adj_iff_exists.mpr ⟨fun h => ?_, u, Sym2.mem_mk_left _ _,
          Sym2.mem_mk_left _ _⟩
        have h' : s(u, v) = s(u, c.1) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp h' with ⟨-, h''⟩ | ⟨-, h''⟩
        · exact c.2.2 h''.symm
        · exact hne h''.symm⟩
    | .inr c => ⟨⟨s(v, c), c.2.1⟩, by
        refine lineGraph_adj_iff_exists.mpr ⟨fun h => ?_, v, Sym2.mem_mk_right _ _,
          Sym2.mem_mk_left _ _⟩
        have h' : s(u, v) = s(v, c.1) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp h' with ⟨h'', -⟩ | ⟨h'', -⟩
        · exact hne h''
        · exact c.2.2 h''.symm⟩
  have hbij : Function.Bijective toL := by
    constructor
    · rintro (c | c) (d | d) h <;>
        have h' := congrArg (fun y : G.lineGraph.neighborSet x => (y.1 : Sym2 V)) h <;>
        simp only [toL] at h'
      · exact congrArg Sum.inl (Subtype.ext ((Sym2.congr_right).mp h'))
      · rcases Sym2.eq_iff.mp h' with ⟨h'', -⟩ | ⟨-, h''⟩
        · exact absurd h'' hne
        · exact absurd h'' c.2.2
      · rcases Sym2.eq_iff.mp h' with ⟨h'', -⟩ | ⟨-, h''⟩
        · exact absurd h''.symm hne
        · exact absurd h'' c.2.2
      · exact congrArg Sum.inr (Subtype.ext ((Sym2.congr_right).mp h'))
    · rintro ⟨y, hy⟩
      obtain ⟨hxy, w, hwx, hwy⟩ := lineGraph_adj_iff_exists.mp hy
      obtain ⟨c, hcw, hyc, hwc⟩ := exists_other hwy
      simp only [hxdef, Sym2.mem_iff] at hwx
      rcases hwx with rfl | rfl
      · refine ⟨.inl ⟨c, hwc, fun hcv => hxy ?_⟩, Subtype.ext (Subtype.ext hyc.symm)⟩
        exact Subtype.ext (by rw [hyc, Set.mem_singleton_iff.mp hcv])
      · refine ⟨.inr ⟨c, hwc, fun hcu => hxy ?_⟩, Subtype.ext (Subtype.ext hyc.symm)⟩
        exact Subtype.ext (by rw [hyc, Set.mem_singleton_iff.mp hcu, Sym2.eq_swap])
  have : Finite A := (hu.subset Set.sdiff_subset).to_subtype
  have : Finite B := (hv.subset Set.sdiff_subset).to_subtype
  rw [← Nat.card_congr (Equiv.ofBijective toL hbij), Nat.card_sum,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  show (G.neighborSet u \ {v}).ncard + (G.neighborSet v \ {u}).ncard + 2 = _
  rw [Set.ncard_sdiff_singleton_of_mem (s := G.neighborSet u) huv,
    Set.ncard_sdiff_singleton_of_mem (s := G.neighborSet v) huv.symm]
  have hpu : 0 < (G.neighborSet u).ncard := (Set.ncard_pos hu).mpr ⟨v, huv⟩
  have hpv : 0 < (G.neighborSet v).ncard := (Set.ncard_pos hv).mpr ⟨u, huv.symm⟩
  omega

end Helpers

/-! ### The Statements -/

set_option linter.unusedVariables false in
/--
Proves part of Lemma 2.3 (`lem:transfer`) of the paper.
The components of the two-color edge subgraph of `G` are the Kempe chains of `L(G)`.
The hypothesis `a ≠ b` of the statement is not needed.
-/
theorem chain_transfer {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : EdgeColouring G k)
    (a b : Fin k) (hab : a ≠ b) (S : Set G.edgeSet) :
    IsEdgeKempeChain G c a b S ↔ IsKempeChain G.lineGraph c a b S := by
  unfold IsEdgeKempeChain IsKempeChain
  refine exists_congr fun e₀ => and_congr_right fun h₀ => ?_
  rw [chain_eq c a b h₀]

/--
Proves part of Lemma 2.3 (`lem:transfer`) of the paper.
One edge-Kempe change on `G` is one Kempe change on `L(G)`, and conversely.
-/
theorem change_transfer {V : Type*} (G : SimpleGraph V) (k : ℕ) (c d : EdgeColouring G k) :
    IsEdgeKempeChange G c d ↔ IsKempeChange G.lineGraph c d := by
  unfold IsEdgeKempeChange IsKempeChange
  refine exists_congr fun a => exists_congr fun b => exists_congr fun S =>
    and_congr_right fun hab => and_congr (chain_transfer G k c a b hab S) Iff.rfl

/--
Proves part of Lemma 2.3 (`lem:transfer`) of the paper.
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
Kempe reachability on `L(G)` is edge-Kempe reachability on `G`.
-/
theorem transfer {V : Type*} (G : SimpleGraph V) (k : ℕ) (c d : G.lineGraph.Coloring (Fin k)) :
    KempeEquivalent G.lineGraph c d ↔ EdgeKempeEquivalent G c d := by
  have h : IsKempeChange G.lineGraph = IsEdgeKempeChange (k := k) G :=
    funext fun c => funext fun d => propext (change_transfer G k c d).symm
  unfold KempeEquivalent EdgeKempeEquivalent
  rw [h]

/--
Proves part of Lemma 2.4 (`lem:line-graphs`) of the paper.
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
Among any three edges that meet an edge, two share an end, so no line graph contains an induced
claw.
-/
theorem clawFree {V : Type*} (G : SimpleGraph V) : IsClawFree G.lineGraph := by
  rintro ⟨f⟩
  obtain ⟨u, v, huv⟩ := exists_ends (f (Sum.inl 0))
  have hend : ∀ i : Fin 3, u ∈ (f (Sum.inr i) : Sym2 V) ∨ v ∈ (f (Sum.inr i) : Sym2 V) := by
    intro i
    have hadj : G.lineGraph.Adj (f (Sum.inl 0)) (f (Sum.inr i)) := f.map_adj_iff.mpr (by simp)
    obtain ⟨-, w, hw₀, hwi⟩ := lineGraph_adj_iff_exists.mp hadj
    rw [huv, Sym2.mem_iff] at hw₀
    rcases hw₀ with rfl | rfl
    · exact Or.inl hwi
    · exact Or.inr hwi
  have hmeet : ∀ i j : Fin 3, i ≠ j → ∀ w, w ∈ (f (Sum.inr i) : Sym2 V) →
      w ∈ (f (Sum.inr j) : Sym2 V) → False := by
    intro i j hij w hwi hwj
    have hne : f (Sum.inr i) ≠ f (Sum.inr j) := f.injective.ne (by simpa using hij)
    have hadj : G.lineGraph.Adj (f (Sum.inr i)) (f (Sum.inr j)) :=
      lineGraph_adj_iff_exists.mpr ⟨hne, w, hwi, hwj⟩
    simpa using f.map_adj_iff.mp hadj
  rcases hend 0 with h0 | h0 <;> rcases hend 1 with h1 | h1 <;> rcases hend 2 with h2 | h2
  · exact hmeet 0 1 (by decide) u h0 h1
  · exact hmeet 0 1 (by decide) u h0 h1
  · exact hmeet 0 2 (by decide) u h0 h2
  · exact hmeet 1 2 (by decide) v h1 h2
  · exact hmeet 1 2 (by decide) u h1 h2
  · exact hmeet 0 2 (by decide) v h0 h2
  · exact hmeet 0 1 (by decide) v h0 h1
  · exact hmeet 0 1 (by decide) v h0 h1

/--
Proves part of Lemma 2.4 (`lem:line-graphs`) of the paper.
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
The line graph of a `k`-regular graph, `k ≥ 1`, is `(2k-2)`-regular: an edge `uv` meets the
`k - 1` other edges at `u` and the `k - 1` other edges at `v`.
-/
theorem regular {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ v, Nat.card (G.neighborSet v) = k) :
    ∀ e, Nat.card (G.lineGraph.neighborSet e) = 2 * k - 2 := by
  have hfin : ∀ v, (G.neighborSet v).Finite := fun v =>
    Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by rw [h v]; omega))
  rintro ⟨z, hz⟩
  induction z using Sym2.ind with
  | mk u v =>
    have huv : G.Adj u v := (mem_edgeSet G).mp hz
    have hcard := card_neighborSet_lineGraph huv (hfin u) (hfin v)
    rw [h u, h v] at hcard
    omega

/--
Proves part of Lemma 2.4 (`lem:line-graphs`) of the paper.
Proves part of Corollary 5.9 (`cor:source-equivalence`) of the paper.
The line graph of a connected graph with an edge is connected: the edges of a walk between an
end of one edge and an end of another form a walk of the line graph.
-/
theorem connected {V : Type*} (G : SimpleGraph V) (h : G.Connected) (he : G.edgeSet.Nonempty) :
    G.lineGraph.Connected := by
  have key : ∀ (e : G.edgeSet) (u w : V), u ∈ (e : Sym2 V) → G.Reachable u w →
      ∀ f : G.edgeSet, w ∈ (f : Sym2 V) → G.lineGraph.Reachable e f := by
    intro e u w hu huw
    rw [reachable_iff_reflTransGen] at huw
    induction huw with
    | refl => exact fun f hf => lineGraph_reachable_of_mem hu hf
    | @tail w' w _ hadj ih =>
      intro f hf
      exact (ih ⟨s(w', w), hadj⟩ (Sym2.mem_mk_left w' w)).trans
        (lineGraph_reachable_of_mem (Sym2.mem_mk_right w' w) hf)
  have : Nonempty G.edgeSet := he.to_subtype
  refine ⟨fun e f => ?_⟩
  obtain ⟨u, hu⟩ := exists_mem e
  obtain ⟨w, hw⟩ := exists_mem f
  exact key e u w hu (h.preconnected u w) f hw

end KempeClawFreeProofs.LineGraph
