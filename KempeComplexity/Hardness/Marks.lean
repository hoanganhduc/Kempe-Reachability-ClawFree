import KempeComplexity.Hardness.Ports

/-!
# Marking a connected component

`marks P seed` marks the vertices of the connected component of `seed`, by `n` rounds of
"mark the neighbors of the marked vertices", where `n` is the number of vertices. After `r`
rounds a vertex is marked exactly when a walk of length at most `r` joins it to `seed`
(`getD_iterate_markStep`); a shortest walk has length less than `n`, so after `n` rounds the marks
are the whole component (`marks_closed`).
-/

namespace KempeComplexity.Hardness

section Defs

variable (P : PortData)

/-- The neighbors of `v`: the other ends of its ports. -/
def nbrs (v : ℕ) : List ℕ := (P.getD v []).map fun p => holder P p.1 (!p.2.1)

/-- One round of marking (it keeps the length of the list of marks). -/
def markStep (M : List Bool) : List Bool :=
  (List.range M.length).map fun v => M.getD v false || (nbrs P v).any fun u => M.getD u false

/-- The initial marks: only `seed`. -/
def marks0 (seed : ℕ) : List Bool := (List.range P.length).map fun v => v == seed

/-- The marks after `n` rounds, `n` the number of vertices. -/
def marks (seed : ℕ) : List Bool :=
  (List.range P.length).foldl (fun M _ => markStep P M) (marks0 P seed)

/-- The adjacency of the port data: `u` is the other end of a port of `v`. -/
def Nb (v u : ℕ) : Prop := ∃ p ∈ P.getD v [], holder P p.1 (!p.2.1) = u

/-- The graph of the port data, on the vertices `0, …, n - 1`. -/
def portGraph : SimpleGraph (Fin P.length) := SimpleGraph.fromRel fun v u => Nb P v.val u.val

end Defs

variable {P : PortData} {m : ℕ}

theorem mem_nbrs {v u : ℕ} : u ∈ nbrs P v ↔ Nb P v u := by
  simp [nbrs, Nb, List.mem_map]

theorem Nb.lt (hG : Good P m) {v u : ℕ} (hv : v < P.length) (h : Nb P v u) : u < P.length := by
  obtain ⟨p, hp, rfl⟩ := h
  exact (holder_spec hG (hG.bound _ (getD_mem hv) p hp) _).1

theorem Nb.symm (hG : Good P m) {v u : ℕ} (hv : v < P.length) (h : Nb P v u) : Nb P u v := by
  obtain ⟨p, hp, rfl⟩ := h
  have he : p.1 < m := hG.bound _ (getD_mem hv) p hp
  obtain ⟨hu, hh⟩ := holder_spec hG he (!p.2.1)
  obtain ⟨q, hq, hqe, hqb⟩ := (holds_iff _ p.1 (!p.2.1)).1 hh
  refine ⟨q, hq, ?_⟩
  rw [hqe, hqb, Bool.not_not]
  exact holder_of_mem hG hv hp

theorem Nb.ne (hG : Good P m) {v u : ℕ} (hv : v < P.length) (h : Nb P v u) : v ≠ u := by
  obtain ⟨p, hp, rfl⟩ := h
  exact (holder_not_ne hG hv hp).symm

theorem portGraph_adj (hG : Good P m) {v u : Fin P.length} :
    (portGraph P).Adj v u ↔ Nb P v.val u.val := by
  simp only [portGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm hG u.isLt
  · intro h
    exact ⟨fun hvu => Nb.ne hG v.isLt h (congrArg Fin.val hvu), Or.inl h⟩

theorem length_markStep (M : List Bool) : (markStep P M).length = M.length := by
  simp [markStep]

theorem length_iterate_markStep (r : ℕ) (seed : ℕ) :
    ((markStep P)^[r] (marks0 P seed)).length = P.length := by
  induction r with
  | zero => simp [marks0]
  | succ r ih => rw [Function.iterate_succ_apply', length_markStep, ih]

theorem getD_markStep (M : List Bool) {v : ℕ} (hv : v < M.length) :
    (markStep P M).getD v false = (M.getD v false || (nbrs P v).any fun u => M.getD u false) := by
  rw [markStep, List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

theorem lt_of_getD {M : List Bool} {v : ℕ} (h : M.getD v false = true) : v < M.length := by
  by_contra hv
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact Bool.false_ne_true h

/-- **After `r` rounds a vertex is marked exactly when a walk of length at most `r` joins it to
`seed`.** -/
theorem getD_iterate_markStep (hG : Good P m) (s : Fin P.length) (r : ℕ) (v : Fin P.length) :
    ((markStep P)^[r] (marks0 P s.val)).getD v.val false = true ↔
      ∃ w : (portGraph P).Walk v s, w.length ≤ r := by
  induction r generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id, marks0]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, beq_iff_eq, Nat.le_zero]
    constructor
    · intro h
      have : v = s := Fin.ext h
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨w, hw⟩
      exact congrArg Fin.val (SimpleGraph.Walk.eq_of_length_eq_zero hw)
  | succ r ih =>
    rw [Function.iterate_succ_apply', getD_markStep _ (by rw [length_iterate_markStep]; exact v.isLt),
      Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (h | ⟨u, hu, hm⟩)
      · obtain ⟨w, hw⟩ := (ih v).1 h
        exact ⟨w, by omega⟩
      · have hNb := mem_nbrs.1 hu
        have hul : u < P.length := hNb.lt hG v.isLt
        obtain ⟨w, hw⟩ := (ih ⟨u, hul⟩).1 hm
        refine ⟨SimpleGraph.Walk.cons ((portGraph_adj hG).2 hNb) w, ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        omega
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact Or.inl ((ih _).2 ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩)
      | cons h w =>
        rw [SimpleGraph.Walk.length_cons] at hw
        refine Or.inr ⟨_, mem_nbrs.2 ((portGraph_adj hG).1 h), (ih _).2 ⟨w, by omega⟩⟩

theorem foldl_range_const {α : Type} (f : α → α) (a : α) (n : ℕ) :
    (List.range n).foldl (fun x _ => f x) a = f^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']

theorem marks_eq (seed : ℕ) : marks P seed = (markStep P)^[P.length] (marks0 P seed) :=
  foldl_range_const _ _ _

theorem length_marks (seed : ℕ) : (marks P seed).length = P.length := by
  rw [marks_eq, length_iterate_markStep]

/-- A vertex is marked exactly when it is joined to `seed` by a walk. -/
theorem marks_iff (hG : Good P m) (s v : Fin P.length) :
    (marks P s.val).getD v.val false = true ↔ (portGraph P).Reachable v s := by
  rw [marks_eq, getD_iterate_markStep hG s]
  constructor
  · rintro ⟨w, -⟩
    exact ⟨w⟩
  · rintro ⟨w⟩
    classical
    exact ⟨w.toPath.1, by
      have := w.toPath.2.length_lt
      simp only [Fintype.card_fin] at this
      omega⟩

theorem marks_seed (hG : Good P m) (s : Fin P.length) : (marks P s.val).getD s.val false = true :=
  (marks_iff hG s s).2 (SimpleGraph.Reachable.refl _)

/-- **The marks are closed under adjacency.** -/
theorem marks_closed (hG : Good P m) (s : Fin P.length) {v u : ℕ}
    (hv : (marks P s.val).getD v false = true) (h : Nb P v u) :
    (marks P s.val).getD u false = true := by
  have hvl : v < P.length := by have := lt_of_getD hv; rwa [length_marks] at this
  have hul : u < P.length := h.lt hG hvl
  have hr := (marks_iff hG s ⟨v, hvl⟩).1 hv
  refine (marks_iff hG s ⟨u, hul⟩).2 ?_
  exact ((portGraph_adj hG).2 (h.symm hG hvl) : (portGraph P).Adj ⟨u, hul⟩ ⟨v, hvl⟩).reachable.trans hr

end KempeComplexity.Hardness
