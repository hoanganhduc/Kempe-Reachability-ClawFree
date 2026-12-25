import KempeClawFree.RegularBlocks
import Mathlib.Data.Set.Card
import KempeClawFreeProofs.Parity
import KempeClawFree.EdgeKempeChanges
import KempeClawFreeProofs.Multipole
import Mathlib.Data.Nat.ModEq

/-!
# Removing Parallel Edges: The Graph `B(G)`

Let `G` be a loopless `k`-regular multigraph, and fix at every vertex `g` a numbering
`e_0(g), …, e_{k-1}(g)` of the `k` edges at `g`. The graph `B(G)` of `sec:blocks` replaces every
vertex `g` by a copy `Q_g` of the complete bipartite graph `K_{k,k-1}`, with the vertices
`a^g_0, …, a^g_{k-1}` in one part and `b^g_1, …, b^g_{k-1}` in the other, and joins, for every edge
`e` of `G` with the ends `g` and `g'`, the vertex `a^g_i` with `e = e_i(g)` to the vertex
`a^{g'}_{i'}` with `e = e_{i'}(g')`. This new edge is the *link edge* of `e`.

## The Model

A loopless `k`-regular multigraph is a multipole of degree `k` without dangling edges
(`IsRegular`), and a numbering is a family of equivalences `num g : Fin k ≃ {e // G.Incident g e}`.
The vertices of `B(G)` are the pairs `(g, x)` with `x : Fin k ⊕ Fin (k - 1)`: the vertex
`(g, inl i)` is `a^g_i`, and `(g, inr j)` is `b^g_{j+1}`. Two vertices `a^g_i` and `a^{g'}_{i'}` of
distinct copies are adjacent exactly when `e_i(g) = e_{i'}(g')`, so parallel edges of `G` have
distinct link edges. The copy `Q_g` with its `k` link edges is the multipole `blockMultipole k`,
which is `K_{k,k-1}` with one dangling edge at every vertex `a_i`.

## Results

* `lem:blocks`(a): every vertex of `B(G)` has exactly `k` neighbors (`card_neighborSet`), `B(G)`
  has `(2k-1)|V(G)|` vertices (`card_vertex`), and `B(G)` is connected if `G` is connected
  (`connected`). The graph `B(G)` is simple by its type.
* `lem:blocks`(b): a proper `k`-edge-coloring `ψ` of `B(G)` pulls back to a coloring of every
  copy with its link edges (`isColouring_pullback`); by the Parity Lemma, the `k` link edges at
  a vertex have distinct colors (`outerEdge_injective`), so the coloring `ψ_G` of `G` that gives
  every edge the color of its link edge is a coloring (`isColouring_readG`). An edge-Kempe
  change of `B(G)` with the pair `{a, b}` reads on `G` as a P-related pair (`pRelated_readG`).
* `lem:blocks`(c), except the lifting of edge-Kempe changes: for a coloring `φ` of `G`, the
  coloring `\overline{φ}` of `B(G)` is proper (`lift`) and reads back as `φ` (`readG_lift`).
-/

namespace KempeClawFreeProofs.Blocks

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges KempeClawFreeProofs.Multipole SimpleGraph

variable {k : ℕ} {G : Multipole}

/-! ## Loopless Regular Multigraphs -/

/- `G` is a loopless `k`-regular multigraph: a multipole of degree `k` without dangling edges. -/
export KempeClawFree.RegularBlocks.Blocks (IsRegular)

namespace IsRegular
export KempeClawFree.RegularBlocks.Blocks.IsRegular (exists_ends)
end IsRegular

export KempeClawFree.RegularBlocks.Blocks (defaultNum)

export KempeClawFree.RegularBlocks.Blocks (underlying)

export KempeClawFree.RegularBlocks.Blocks (otherEnd)

export KempeClawFree.RegularBlocks.Blocks (otherEnd_of_eq)

export KempeClawFree.RegularBlocks.Blocks (otherEnd_of_ne)

export KempeClawFree.RegularBlocks.Blocks (otherEnd_spec)

theorem eq_or_eq_of_incident {g g' g'' : G.Vertex} {e : G.Edge} (h : G.Incident g e)
    (h' : G.Incident g' e) (h'' : G.Incident g'' e) : g = g' ∨ g = g'' ∨ g' = g'' := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rcases h'' with h'' | h''
  · exact Or.inl (h.symm.trans h')
  · exact Or.inl (h.symm.trans h')
  · exact Or.inr (Or.inl (h.symm.trans h''))
  · exact Or.inr (Or.inr (Option.some.inj (h'.symm.trans h'')))
  · exact Or.inr (Or.inr (h'.symm.trans h''))
  · exact Or.inr (Or.inl (Option.some.inj (h.symm.trans h'')))
  · exact Or.inl (Option.some.inj (h.symm.trans h'))
  · exact Or.inl (Option.some.inj (h.symm.trans h'))

/-! ## The Graph `B(G)` -/

/- The vertices of `B(G)`: `(g, inl i)` is `a^g_i`, and `(g, inr j)` is `b^g_{j+1}`. -/
export KempeClawFree.RegularBlocks.Blocks (Vertex)

variable (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e})

/- Adjacency in `B(G)`: `a^g_i` and `b^g_j` in every copy, and the link edges
`a^g_i a^{g'}_{i'}` for `g ≠ g'` and `e_i(g) = e_{i'}(g')`. -/
export KempeClawFree.RegularBlocks.Blocks (Adj)

export KempeClawFree.RegularBlocks.Blocks (blocks)

theorem adj_inl_inl {g g' : G.Vertex} {i i' : Fin k} :
    (blocks G num).Adj (g, .inl i) (g', .inl i') ↔ g ≠ g' ∧ (num g i).1 = (num g' i').1 :=
  Iff.rfl

theorem adj_inl_inr {g g' : G.Vertex} {i : Fin k} {j : Fin (k - 1)} :
    (blocks G num).Adj (g, .inl i) (g', .inr j) ↔ g = g' :=
  Iff.rfl

theorem adj_inr_inl {g g' : G.Vertex} {i : Fin k} {j : Fin (k - 1)} :
    (blocks G num).Adj (g, .inr j) (g', .inl i) ↔ g = g' :=
  Iff.rfl

theorem not_adj_inr_inr {g g' : G.Vertex} {j j' : Fin (k - 1)} :
    ¬ (blocks G num).Adj (g, .inr j) (g', .inr j') :=
  fun h => h

/-- Every vertex `a^g_i` is incident with at most one link edge. -/
theorem eq_of_adj_inl {g g' g'' : G.Vertex} {i i' i'' : Fin k}
    (h : (blocks G num).Adj (g, .inl i) (g', .inl i'))
    (h' : (blocks G num).Adj (g, .inl i) (g'', .inl i'')) :
    ((g', .inl i') : Vertex G k) = (g'', .inl i'') := by
  obtain ⟨hne, he⟩ := h
  obtain ⟨hne', he'⟩ := h'
  have hinc : G.Incident g' (num g i).1 := by rw [he]; exact (num g' i').2
  have hinc' : G.Incident g'' (num g i).1 := by rw [he']; exact (num g'' i'').2
  rcases eq_or_eq_of_incident (num g i).2 hinc hinc' with h | h | h
  · exact absurd h hne
  · exact absurd h hne'
  · subst h
    rw [(num g').injective (Subtype.ext (he.symm.trans he'))]

/- The index `i'` of the edge `e_i(g)` at its other end `g'`, so that `e_{i'}(g') = e_i(g)`. -/
export KempeClawFree.RegularBlocks.Blocks (otherIdx)

export KempeClawFree.RegularBlocks.Blocks (num_otherIdx)

export KempeClawFree.RegularBlocks.Blocks (outer)

export KempeClawFree.RegularBlocks.Blocks (adj_outer)

theorem eq_outer (hG : IsRegular G k) {g g' : G.Vertex} {i i' : Fin k}
    (h : (blocks G num).Adj (g, .inl i) (g', .inl i')) :
    ((g', .inl i') : Vertex G k) = outer num hG g i :=
  eq_of_adj_inl num h (adj_outer num hG g i)

/- The link edge of `e_i(g)`, as an edge of `B(G)`. -/
export KempeClawFree.RegularBlocks.Blocks (outerEdge)

theorem outerEdge_eq (hG : IsRegular G k) {g g' : G.Vertex} {i i' : Fin k}
    (h : (blocks G num).Adj (g, .inl i) (g', .inl i')) :
    outerEdge num hG g' i' = outerEdge num hG g i := by
  apply Subtype.ext
  show s((g', .inl i'), outer num hG g' i') = s((g, .inl i), outer num hG g i)
  rw [← eq_outer num hG h, ← eq_outer num hG h.symm, Sym2.eq_swap]

/-! ## `lem:blocks`(a): Degrees, Order and Connectedness -/

theorem neighborSet_inl (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) :
    (blocks G num).neighborSet (g, .inl i) =
      insert (outer num hG g i) (Set.range (fun j : Fin (k - 1) => ((g, .inr j) : Vertex G k))) := by
  ext ⟨g', i' | j'⟩
  · rw [mem_neighborSet, Set.mem_insert_iff]
    constructor
    · exact fun h => Or.inl (eq_outer num hG h)
    · rintro (h | ⟨j, hj⟩)
      · rw [h]
        exact adj_outer num hG g i
      · exact absurd (Prod.mk.inj hj).2 Sum.inr_ne_inl
  · rw [mem_neighborSet, Set.mem_insert_iff, adj_inl_inr]
    constructor
    · exact fun h => Or.inr ⟨j', by rw [h]⟩
    · rintro (h | ⟨j, hj⟩)
      · unfold outer at h
        exact absurd (Prod.mk.inj h).2 Sum.inr_ne_inl
      · exact (Prod.mk.inj hj).1

theorem neighborSet_inr (g : G.Vertex) (j : Fin (k - 1)) :
    (blocks G num).neighborSet (g, .inr j) =
      Set.range (fun i : Fin k => ((g, .inl i) : Vertex G k)) := by
  ext ⟨g', i' | j'⟩
  · rw [mem_neighborSet, adj_inr_inl]
    constructor
    · exact fun h => ⟨i', by rw [h]⟩
    · rintro ⟨i, hi⟩
      exact (Prod.mk.inj hi).1
  · rw [mem_neighborSet]
    constructor
    · exact fun h => (not_adj_inr_inr num h).elim
    · rintro ⟨i, hi⟩
      exact absurd (Prod.mk.inj hi).2 Sum.inl_ne_inr

/-- `lem:blocks`(a): every vertex of `B(G)` has exactly `k` neighbors. -/
theorem card_neighborSet (hG : IsRegular G k) (x : Vertex G k) :
    Nat.card ((blocks G num).neighborSet x) = k := by
  rcases x with ⟨g, i | j⟩
  · have hnot : outer num hG g i ∉
        Set.range (fun j : Fin (k - 1) => ((g, .inr j) : Vertex G k)) := by
      rintro ⟨j, hj⟩
      unfold outer at hj
      exact absurd (Prod.mk.inj hj).2 Sum.inr_ne_inl
    have hinj : Function.Injective (fun j : Fin (k - 1) => ((g, .inr j) : Vertex G k)) :=
      fun j j' h => Sum.inr_injective (Prod.mk.inj h).2
    rw [Nat.card_coe_set_eq, neighborSet_inl num hG, Set.ncard_insert_of_notMem hnot,
      Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := i.pos
    omega
  · have hinj : Function.Injective (fun i : Fin k => ((g, .inl i) : Vertex G k)) :=
      fun i i' h => Sum.inl_injective (Prod.mk.inj h).2
    rw [Nat.card_coe_set_eq, neighborSet_inr num, Set.ncard_range_of_injective hinj,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/- `B(G)` has `(2k-1)|V(G)|` vertices. -/
theorem card_vertex : Nat.card (Vertex G k) = (2 * k - 1) * Nat.card G.Vertex := by
  rw [Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin k),
    Nat.card_eq_fintype_card (α := Fin (k - 1)), Fintype.card_fin, Fintype.card_fin, mul_comm]
  congr 1
  omega

/-- Any two vertices of a copy `Q_g` are joined by a path. -/
theorem reachable_same (g : G.Vertex) (x y : Fin k ⊕ Fin (k - 1)) :
    (blocks G num).Reachable (g, x) (g, y) := by
  rcases x with i | j <;> rcases y with i' | j'
  · by_cases h : i = i'
    · rw [h]
    · have hk : 0 < k - 1 := by
        have := i.2
        have := i'.2
        have : i.val ≠ i'.val := fun h' => h (Fin.ext h')
        omega
      exact ((adj_inl_inr num).2 rfl :
          (blocks G num).Adj (g, .inl i) (g, .inr ⟨0, hk⟩)).reachable.trans
        ((adj_inr_inl num).2 rfl : (blocks G num).Adj (g, .inr ⟨0, hk⟩) (g, .inl i')).reachable
  · exact ((adj_inl_inr num).2 rfl : (blocks G num).Adj (g, .inl i) (g, .inr j')).reachable
  · exact ((adj_inr_inl num).2 rfl : (blocks G num).Adj (g, .inr j) (g, .inl i')).reachable
  · have hk : 0 < k := lt_of_lt_of_le j.pos (Nat.sub_le k 1)
    exact ((adj_inr_inl num).2 rfl :
        (blocks G num).Adj (g, .inr j) (g, .inl ⟨0, hk⟩)).reachable.trans
      ((adj_inl_inr num).2 rfl : (blocks G num).Adj (g, .inl ⟨0, hk⟩) (g, .inr j')).reachable

/-- The link edge of an edge `gg'` of `G` joins the copies `Q_g` and `Q_{g'}`. -/
theorem reachable_of_adj {g g' : G.Vertex} (h : (underlying G).Adj g g')
    (x y : Fin k ⊕ Fin (k - 1)) : (blocks G num).Reachable (g, x) (g', y) := by
  obtain ⟨hne, e, he, he'⟩ := h
  have hadj : (blocks G num).Adj (g, .inl ((num g).symm ⟨e, he⟩))
      (g', .inl ((num g').symm ⟨e, he'⟩)) := by
    refine (adj_inl_inl num).2 ⟨hne, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (reachable_same num g x _).trans (hadj.reachable.trans (reachable_same num g' _ y))

/-- `lem:blocks`(a): `B(G)` is connected if `G` is connected, for `k ≥ 1`. -/
theorem connected (hk : 1 ≤ k) (h : (underlying G).Connected) : (blocks G num).Connected := by
  have key : ∀ g g', (underlying G).Reachable g g' →
      ∀ x y, (blocks G num).Reachable (g, x) (g', y) := by
    intro g g' hgg'
    rw [reachable_iff_reflTransGen] at hgg'
    induction hgg' with
    | refl => exact fun x y => reachable_same num g x y
    | @tail g₁ g₂ _ hadj ih => exact fun x y => (ih x x).trans (reachable_of_adj num hadj x y)
  obtain ⟨g₀⟩ := h.nonempty
  have : Nonempty (Vertex G k) := ⟨(g₀, .inl ⟨0, hk⟩)⟩
  exact ⟨fun x y => key x.1 y.1 (h.preconnected x.1 y.1) x.2 y.2⟩

/-! ## The Copy `Q_g` with Its Link Edges as a Multipole -/

/- The vertices of the copy: `inl i` is `a_i`, and `inr j` is `b_{j+1}`. -/
export KempeClawFree.RegularBlocks.Blocks (BlockVertex)

export KempeClawFree.RegularBlocks.Blocks (BlockEdge)

export KempeClawFree.RegularBlocks.Blocks (blockMultipole)

theorem incident_inl_iff (v : BlockVertex k) (i : Fin k) (j : Fin (k - 1)) :
    (blockMultipole k).Incident v (.inl (i, j)) ↔ v = .inl i ∨ v = .inr j :=
  or_congr eq_comm (Option.some_inj.trans eq_comm)

theorem incident_inr_iff (v : BlockVertex k) (i : Fin k) :
    (blockMultipole k).Incident v (.inr i) ↔ v = .inl i :=
  ⟨fun h => h.elim Eq.symm (fun h => (Option.some_ne_none v h.symm).elim), fun h => Or.inl h.symm⟩

theorem setOf_incident_inl (i : Fin k) :
    {e : BlockEdge k | (blockMultipole k).Incident (.inl i) e} =
      insert (.inr i) (Set.range (fun j : Fin (k - 1) => ((.inl (i, j)) : BlockEdge k))) := by
  ext e
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
  rcases e with ⟨i', j⟩ | i'
  · rw [incident_inl_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨j, by rw [Sum.inl.inj h]⟩
      · exact absurd h Sum.inl_ne_inr
    · rintro (h | ⟨y, hy⟩)
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inl (by rw [(Prod.mk.inj (Sum.inl.inj hy)).1])
  · rw [incident_inr_iff]
    constructor
    · exact fun h => Or.inl (by rw [Sum.inl.inj h])
    · rintro (h | ⟨y, hy⟩)
      · exact congrArg Sum.inl (Sum.inr.inj h).symm
      · exact absurd hy Sum.inl_ne_inr

theorem setOf_incident_inr (j : Fin (k - 1)) :
    {e : BlockEdge k | (blockMultipole k).Incident (.inr j) e} =
      Set.range (fun i : Fin k => ((.inl (i, j)) : BlockEdge k)) := by
  ext e
  rw [Set.mem_ofPred_eq, Set.mem_range]
  rcases e with ⟨i', j'⟩ | i'
  · rw [incident_inl_iff]
    constructor
    · rintro (h | h)
      · exact absurd h Sum.inr_ne_inl
      · exact ⟨i', by rw [Sum.inr.inj h]⟩
    · rintro ⟨y, hy⟩
      exact Or.inr (by rw [(Prod.mk.inj (Sum.inl.inj hy)).2])
  · rw [incident_inr_iff]
    constructor
    · exact fun h => absurd h Sum.inr_ne_inl
    · rintro ⟨y, hy⟩
      exact absurd hy Sum.inl_ne_inr

/-- The copy with its link edges is a multipole of degree `k`. -/
theorem blockMultipole_isOfDegree (k : ℕ) : (blockMultipole k).IsOfDegree k := by
  refine ⟨fun e v h => ?_, fun v => ?_⟩
  · rcases e with ⟨i, j⟩ | i
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact absurd (h₁.trans (Option.some.inj h₂).symm) Sum.inl_ne_inr
    · exact Option.some_ne_none v (Prod.mk.inj h).2.symm
  · rcases v with i | j
    · have hnot : ((.inr i) : BlockEdge k) ∉
          Set.range (fun j : Fin (k - 1) => ((.inl (i, j)) : BlockEdge k)) := by
        rintro ⟨j, hj⟩
        exact absurd hj Sum.inl_ne_inr
      have hinj : Function.Injective (fun j : Fin (k - 1) => ((.inl (i, j)) : BlockEdge k)) :=
        fun j j' h => (Prod.mk.inj (Sum.inl.inj h)).2
      show Nat.card ↥{e : BlockEdge k | (blockMultipole k).Incident (.inl i) e} = k
      rw [Nat.card_coe_set_eq, setOf_incident_inl, Set.ncard_insert_of_notMem hnot,
        Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
      have := i.pos
      omega
    · have hinj : Function.Injective (fun i : Fin k => ((.inl (i, j)) : BlockEdge k)) :=
        fun i i' h => (Prod.mk.inj (Sum.inl.inj h)).1
      show Nat.card ↥{e : BlockEdge k | (blockMultipole k).Incident (.inr j) e} = k
      rw [Nat.card_coe_set_eq, setOf_incident_inr, Set.ncard_range_of_injective hinj,
        Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The copy with its link edges has `2k - 1` internal vertices. -/
theorem blockMultipole_card_vertex (k : ℕ) : Nat.card (blockMultipole k).Vertex = 2 * k - 1 := by
  show Nat.card (Fin k ⊕ Fin (k - 1)) = 2 * k - 1
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-! ## `lem:blocks`(b): Reading a Coloring of `G` Off a Coloring of `B(G)` -/

/- The edges of the copy `Q_g` with its link edges, as edges of `B(G)`. -/
export KempeClawFree.RegularBlocks.Blocks (blockEdge)

theorem blockEdge_inl (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) (j : Fin (k - 1)) :
    (blockEdge num hG g (.inl (i, j)) : Sym2 (Vertex G k)) = s((g, .inl i), (g, .inr j)) :=
  rfl

theorem blockEdge_inr (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) :
    (blockEdge num hG g (.inr i) : Sym2 (Vertex G k)) = s((g, .inl i), outer num hG g i) :=
  rfl

theorem blockEdge_injective (hG : IsRegular G k) (g : G.Vertex) :
    Function.Injective (blockEdge num hG g) := by
  rintro (⟨i, j⟩ | i) (⟨i', j'⟩ | i') h
  · have h' := congrArg Subtype.val h
    rw [blockEdge_inl, blockEdge_inl, Sym2.eq_iff] at h'
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · rw [Sum.inl.inj (Prod.mk.inj h₁).2, Sum.inr.inj (Prod.mk.inj h₂).2]
    · exact absurd (Prod.mk.inj h₁).2 Sum.inl_ne_inr
  · have h' := congrArg Subtype.val h
    rw [blockEdge_inl, blockEdge_inr, Sym2.eq_iff] at h'
    unfold outer at h'
    rcases h' with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · exact absurd (Prod.mk.inj h₂).2 Sum.inr_ne_inl
    · exact absurd (Prod.mk.inj h₂).2 Sum.inr_ne_inl
  · have h' := congrArg Subtype.val h
    rw [blockEdge_inr, blockEdge_inl, Sym2.eq_iff] at h'
    unfold outer at h'
    rcases h' with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact absurd (Prod.mk.inj h₂).2 Sum.inl_ne_inr
    · exact absurd (Prod.mk.inj h₁).2 Sum.inl_ne_inr
  · have h' := congrArg Subtype.val h
    rw [blockEdge_inr, blockEdge_inr, Sym2.eq_iff] at h'
    rcases h' with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · rw [Sum.inl.inj (Prod.mk.inj h₁).2]
    · unfold outer at h₁
      exact absurd (Prod.mk.inj h₁).1.symm (otherEnd_spec hG g _).1

/-- An edge of the copy at the vertex `v` is an edge of `B(G)` at `(g, v)`. -/
theorem mem_blockEdge (hG : IsRegular G k) (g : G.Vertex) {v : BlockVertex k} {e : BlockEdge k}
    (h : (blockMultipole k).Incident v e) : (g, v) ∈ (blockEdge num hG g e : Sym2 (Vertex G k)) := by
  rcases e with ⟨i, j⟩ | i
  · rw [blockEdge_inl]
    rcases (incident_inl_iff v i j).1 h with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  · rw [blockEdge_inr, (incident_inr_iff v i).1 h]
    exact Sym2.mem_mk_left _ _

/- The coloring of the copy `Q_g` with its link edges read off a proper `k`-edge-coloring
`ψ` of `B(G)`. -/
export KempeClawFree.RegularBlocks.Blocks (pullback)

theorem isColouring_pullback (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k)
    (g : G.Vertex) : (blockMultipole k).IsColouring k (pullback num hG ψ g) := by
  intro v e f he hf hef
  apply ψ.valid
  rw [lineGraph_adj_iff_exists]
  exact ⟨fun h => hef (blockEdge_injective num hG g h), (g, v), mem_blockEdge num hG g he,
    mem_blockEdge num hG g hf⟩

/-- `lem:blocks`(b): by the Parity Lemma, the `k` link edges at `g` have distinct colors. Every
color occurs on an odd number of the `k` dangling edges of the copy, since the copy has `2k - 1`
internal vertices, so the colors of the link edges cover `Fin k`. -/
theorem outerEdge_injective (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k)
    (g : G.Vertex) : Function.Injective (fun i => ψ (outerEdge num hG g i)) := by
  rw [Finite.injective_iff_surjective]
  intro h
  have hpar := KempeClawFreeProofs.Parity.parity (blockMultipole k) k (blockMultipole_isOfDegree k)
    (pullback num hG ψ g) (isColouring_pullback num hG ψ g) h
  rw [blockMultipole_card_vertex] at hpar
  have hne : Nat.card {e // (blockMultipole k).IsDangling e ∧ pullback num hG ψ g e = h} ≠ 0 := by
    intro h0
    rw [h0] at hpar
    have := h.pos
    omega
  obtain ⟨⟨e, hde, hce⟩⟩ := (Nat.card_ne_zero.1 hne).1
  rcases e with ⟨i, j⟩ | i
  · exact absurd hde (Option.some_ne_none _)
  · exact ⟨i, hce⟩

/- The coloring `ψ_G` of `G` read off a proper `k`-edge-coloring `ψ` of `B(G)`: every edge
gets the color of its link edge. -/
export KempeClawFree.RegularBlocks.Blocks (readG)

theorem readG_eq (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k) {g : G.Vertex}
    {e : G.Edge} (he : G.Incident g e) :
    readG G num hG ψ e = ψ (outerEdge num hG g ((num g).symm ⟨e, he⟩)) := by
  unfold readG
  by_cases h : (G.ends e).1 = g
  · subst h
    rfl
  · congr 1
    apply outerEdge_eq num hG
    refine (adj_inl_inl num).2 ⟨fun h' => h h'.symm, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `lem:blocks`(b): `ψ_G` is a proper `k`-edge-coloring of `G`. -/
theorem isColouring_readG (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k) :
    G.IsColouring k (readG G num hG ψ) := by
  intro g e f he hf hef h
  rw [readG_eq num hG ψ he, readG_eq num hG ψ hf] at h
  exact hef (congrArg Subtype.val ((num g).symm.injective (outerEdge_injective num hG ψ g h)))

/-- If `ψ'` exchanges `a` and `b` on a set of edges of `B(G)`, then `ψ_G` and `ψ'_G` are
P-related for `{a, b}`. -/
theorem pRelated_readG_of_swapOn (hG : IsRegular G k) (ψ ψ' : EdgeColouring (blocks G num) k)
    {a b : Fin k} {S : Set (blocks G num).edgeSet}
    (h : ⇑ψ' = swapOn (blocks G num) (⇑ψ) a b S) :
    PRelated a b (readG G num hG ψ) (readG G num hG ψ') := by
  intro e
  unfold readG
  rw [h]
  unfold swapOn
  split_ifs with hS
  · rw [Equiv.swap_apply_def]
    split_ifs with ha hb
    · exact Or.inr (Or.inl ⟨ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨hb, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- `lem:blocks`(b): if `ψ'` is obtained from `ψ` by an edge-Kempe change, with the pair `{a, b}`,
then `ψ_G` and `ψ'_G` are P-related for `{a, b}`; the reverse implication of `thm:equivalence`
needs only this. -/
theorem pRelated_readG (hG : IsRegular G k) {ψ ψ' : EdgeColouring (blocks G num) k}
    (h : IsEdgeKempeChange (blocks G num) ψ ψ') :
    ∃ a b : Fin k, a ≠ b ∧ PRelated a b (readG G num hG ψ) (readG G num hG ψ') := by
  obtain ⟨a, b, S, hab, -, hψ'⟩ := h
  exact ⟨a, b, hab, pRelated_readG_of_swapOn num hG ψ ψ' hψ'⟩

/-! ## `lem:blocks`(c): Lifting a Coloring of `G` -/

/- The residue of `i + j + 1` modulo `k`: the edge `a^g_i b^g_{j+1}` receives the color of
`e_m(g)` for this residue `m`. -/
export KempeClawFree.RegularBlocks.Blocks (residue)

theorem residue_inj_left {i i' : Fin k} {j : Fin (k - 1)} (h : residue i j = residue i' j) :
    i = i' := by
  have h' : i.val + (j.val + 1) ≡ i'.val + (j.val + 1) [MOD k] := congrArg Fin.val h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ h') i.2 i'.2)

theorem residue_inj_right {i : Fin k} {j j' : Fin (k - 1)} (h : residue i j = residue i j') :
    j = j' := by
  have h' : i.val + (j.val + 1) ≡ i.val + (j'.val + 1) [MOD k] := congrArg Fin.val h
  have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ h')
    (by have := j.2; omega) (by have := j'.2; omega)
  exact Fin.ext (by omega)

theorem residue_ne (i : Fin k) (j : Fin (k - 1)) : residue i j ≠ i := by
  intro h
  have h₀ : (i.val + (j.val + 1)) % k = i.val := congrArg Fin.val h
  have h' : i.val + (j.val + 1) ≡ i.val + 0 [MOD k] := by
    show (i.val + (j.val + 1)) % k = (i.val + 0) % k
    rw [h₀]
    exact (Nat.mod_eq_of_lt i.2).symm
  have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ h') (by have := j.2; omega) i.pos
  omega

export KempeClawFree.RegularBlocks.Blocks (liftPair)

export KempeClawFree.RegularBlocks.Blocks (liftPair_symm)

export KempeClawFree.RegularBlocks.Blocks (liftSym)

theorem liftPair_ne {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) {v x y : Vertex G k}
    (hx : (blocks G num).Adj v x) (hy : (blocks G num).Adj v y) (hxy : x ≠ y) :
    liftPair num φ v x ≠ liftPair num φ v y := by
  have hinj : ∀ g : G.Vertex, ∀ m m' : Fin k, φ (num g m).1 = φ (num g m').1 → m = m' := by
    intro g m m' h
    by_contra hne
    exact hφ g _ _ (num g m).2 (num g m').2
      (fun h' => hne ((num g).injective (Subtype.ext h'))) h
  rcases v with ⟨g, i | j⟩ <;> rcases x with ⟨gx, ix | jx⟩ <;> rcases y with ⟨gy, iy | jy⟩
  · exact absurd (eq_of_adj_inl num hx hy) hxy
  · obtain rfl : g = gy := hy
    simp only [liftPair]
    rw [ite_eq_left hx.2]
    intro h
    exact residue_ne i jy (hinj g _ _ h).symm
  · obtain rfl : g = gx := hx
    simp only [liftPair]
    rw [ite_eq_left hy.2]
    intro h
    exact residue_ne i jx (hinj g _ _ h)
  · obtain rfl : g = gx := hx
    obtain rfl : g = gy := hy
    simp only [liftPair]
    intro h
    exact hxy (by rw [residue_inj_right (hinj g _ _ h)])
  · obtain rfl : g = gx := hx
    obtain rfl : g = gy := hy
    simp only [liftPair]
    intro h
    exact hxy (by rw [residue_inj_left (hinj g _ _ h)])
  · exact hy.elim
  · exact hx.elim
  · exact hx.elim

/-- `lem:blocks`(c): the proper `k`-edge-coloring `\overline{φ}` of `B(G)` lifted from a
coloring `φ` of `G`. -/
noncomputable def lift (G : Multipole) (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e})
    {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) : EdgeColouring (blocks G num) k :=
  Coloring.mk (fun e => liftSym num φ e.1) (by
    intro e₁ e₂ h
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 h
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hv₂
    have hadjx : (blocks G num).Adj v x := by rw [← mem_edgeSet, ← hx]; exact e₁.2
    have hadjy : (blocks G num).Adj v y := by rw [← mem_edgeSet, ← hy]; exact e₂.2
    have hxy : x ≠ y := fun hxy => hne (Subtype.ext (by rw [hx, hy, hxy]))
    show liftSym num φ e₁.1 ≠ liftSym num φ e₂.1
    rw [hx, hy]
    simp only [liftSym, Sym2.lift_mk]
    exact liftPair_ne num hφ hadjx hadjy hxy)

theorem lift_apply {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) (e : (blocks G num).edgeSet) :
    lift G num hφ e = liftSym num φ e.1 :=
  rfl

/-- `lem:blocks`(c): `\overline{φ}_G = φ`. -/
theorem readG_lift (hG : IsRegular G k) {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) :
    readG G num hG (lift G num hφ) = φ := by
  funext e
  unfold readG
  rw [lift_apply]
  unfold outerEdge outer
  simp only [liftSym, Sym2.lift_mk, liftPair]
  rw [ite_eq_left (num_otherIdx num hG _ _).symm, Equiv.apply_symm_apply]

end KempeClawFreeProofs.Blocks
