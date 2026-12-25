import KempeComplexity.Defs

/-!
# The line graph of a list of edges

For a list `es` of edges on the vertices `0, …, n - 1`, `lineEdges n es` lists the edges of the
line graph: the pairs `(i, j)` with `i < j` of positions of `es` whose edges share an end. This is
the line-graph step of the reduction; `KempeComplexity.Reduction.flatG_lineGraph` proves that it
agrees with the executable `lineGraph` of `KempeClawFree`.

When the listed edges are simple, the graph of this list is isomorphic to the line graph of
`graphOf n es`, with position `i` mapped to the edge `es[i]` (`lineIso`).
-/

open SimpleGraph

namespace KempeComplexity

/-- The positions of the listed edges with an end at `v`, in increasing order. -/
def incident (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (List.range es.length).filter fun i => (es.getD i (0, 0)).1 == v || (es.getD i (0, 0)).2 == v

/-- All pairs of entries of a list, the first entry before the second. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

/-- The edges of the line graph of a list of edges. -/
def lineEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => pairs (incident es v)

theorem mem_incident {es : List (ℕ × ℕ)} {v i : ℕ} :
    i ∈ incident es v ↔ i < es.length ∧ ((es.getD i (0, 0)).1 = v ∨ (es.getD i (0, 0)).2 = v) := by
  simp [incident]

theorem pairwise_incident (es : List (ℕ × ℕ)) (v : ℕ) : (incident es v).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

theorem mem_pairs_of_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) {x y : ℕ} :
    (x, y) ∈ pairs l ↔ x ∈ l ∧ y ∈ l ∧ x < y := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq, ih hl.2, List.mem_cons]
    constructor
    · rintro (⟨y', hy', rfl, rfl⟩ | ⟨hx, hy, hxy⟩)
      · exact ⟨Or.inl rfl, Or.inr hy', hl.1 _ hy'⟩
      · exact ⟨Or.inr hx, Or.inr hy, hxy⟩
    · rintro ⟨hx | hx, hy | hy, hxy⟩
      · omega
      · exact Or.inl ⟨y, hy, hx.symm, rfl⟩
      · have := hl.1 x hx
        omega
      · exact Or.inr ⟨hx, hy, hxy⟩

theorem mem_lineEdges {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} :
    (x, y) ∈ lineEdges n es ↔ ∃ v < n, x ∈ incident es v ∧ y ∈ incident es v ∧ x < y := by
  simp only [lineEdges, List.mem_flatMap, List.mem_range,
    mem_pairs_of_pairwise (pairwise_incident es _)]

/-- The listed edges of the line graph are valid. -/
theorem validEdges_lineEdges (n : ℕ) (es : List (ℕ × ℕ)) :
    ValidEdges es.length (lineEdges n es) := by
  rintro ⟨x, y⟩ h
  obtain ⟨v, -, hx, hy, hxy⟩ := mem_lineEdges.1 h
  exact ⟨(mem_incident.1 hx).1, (mem_incident.1 hy).1, Nat.ne_of_lt hxy⟩

section Simple

variable {n : ℕ} {es : List (ℕ × ℕ)} (h : SimpleEdges n es)
include h

/-- The edge of the graph at position `i` of the list. -/
def edgeOf (i : Fin es.length) : (graphOf n es).edgeSet :=
  ⟨s(⟨es[i].1, (h.1 _ (List.getElem_mem _)).1⟩, ⟨es[i].2, (h.1 _ (List.getElem_mem _)).2.1⟩), by
    rw [mem_edgeSet]
    exact ⟨fun he => (h.1 _ (List.getElem_mem _)).2.2 (congrArg Fin.val he),
      Or.inl (List.getElem_mem _)⟩⟩

theorem map_val_edgeOf (i : Fin es.length) :
    ((edgeOf h i : Sym2 (Fin n))).map Fin.val = s(es[i].1, es[i].2) := by
  simp [edgeOf]

theorem edgeOf_injective : Function.Injective (edgeOf h) := by
  intro i j hij
  have h1 := congrArg (fun e : (graphOf n es).edgeSet => (e : Sym2 (Fin n)).map Fin.val) hij
  simp only [map_val_edgeOf] at h1
  have hnd := h.2
  rw [List.nodup_iff_injective_getElem] at hnd
  apply Fin.ext
  have := @hnd ⟨i, by simp⟩ ⟨j, by simp⟩ (by simpa using h1)
  simpa using congrArg Fin.val this

theorem edgeOf_surjective : Function.Surjective (edgeOf h) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | mk u v =>
    rw [mem_edgeSet] at he
    rcases he.2 with hm | hm
    · obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 hm
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      simp [edgeOf, Fin.getElem_fin, hei]
    · obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 hm
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      simp only [edgeOf, Fin.getElem_fin, hei, Fin.eta]
      exact Sym2.eq_swap

/-- The positions of the listed edges are the edges of the graph. -/
noncomputable def edgeEquiv : Fin es.length ≃ (graphOf n es).edgeSet :=
  Equiv.ofBijective (edgeOf h) ⟨edgeOf_injective h, edgeOf_surjective h⟩

@[simp] theorem edgeEquiv_apply (i : Fin es.length) : edgeEquiv h i = edgeOf h i := rfl

/-- The graph of `lineEdges n es` is the line graph of `graphOf n es`. -/
noncomputable def lineIso : graphOf es.length (lineEdges n es) ≃g (graphOf n es).lineGraph where
  toEquiv := edgeEquiv h
  map_rel_iff' := by
    intro i j
    -- the ends of the edge at a position, as natural numbers
    have hend : ∀ (p : Fin es.length) (v : Fin n),
        v ∈ (edgeOf h p : Sym2 (Fin n)) ↔ ((es.getD p (0, 0)).1 = v ∨ (es.getD p (0, 0)).2 = v) := by
      intro p v
      rw [List.getD_eq_getElem _ _ p.isLt]
      simp only [edgeOf, Sym2.mem_iff, Fin.ext_iff, Fin.getElem_fin]
      exact or_congr eq_comm eq_comm
    rw [lineGraph_adj_iff_exists]
    change _ ↔ (i ≠ j ∧ ((i.val, j.val) ∈ lineEdges n es ∨ (j.val, i.val) ∈ lineEdges n es))
    simp only [edgeEquiv_apply, mem_lineEdges, mem_incident]
    constructor
    · rintro ⟨hne, v, hvi, hvj⟩
      have hij : i ≠ j := fun e => hne (congrArg _ e)
      refine ⟨hij, ?_⟩
      rw [hend] at hvi hvj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact Or.inl ⟨v, v.isLt, ⟨i.isLt, hvi⟩, ⟨j.isLt, hvj⟩, hlt⟩
      · exact Or.inr ⟨v, v.isLt, ⟨j.isLt, hvj⟩, ⟨i.isLt, hvi⟩, hlt⟩
    · rintro ⟨hij, ⟨v, hv, ⟨-, hvi⟩, ⟨-, hvj⟩, -⟩ | ⟨v, hv, ⟨-, hvj⟩, ⟨-, hvi⟩, -⟩⟩
      · exact ⟨fun e => hij (edgeOf_injective h e), ⟨v, hv⟩, (hend i ⟨v, hv⟩).2 hvi,
          (hend j ⟨v, hv⟩).2 hvj⟩
      · exact ⟨fun e => hij (edgeOf_injective h e), ⟨v, hv⟩, (hend i ⟨v, hv⟩).2 hvi,
          (hend j ⟨v, hv⟩).2 hvj⟩

end Simple

end KempeComplexity
