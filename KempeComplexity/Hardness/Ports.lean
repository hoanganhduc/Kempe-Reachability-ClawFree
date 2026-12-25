import KempeComplexity.Reduction.Whole
import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness

/-!
# Port data of an AND/OR constraint graph

This file prepares the conversion of an AND/OR constraint graph of cslib-frontier
(`Cslib.Complexity.NCL.AndOrGraph`) into a `KempeClawFree.Executable.SlottedSourceData`. The graph
is read as *port data*: for each vertex, the list of its ports, each as an edge, a direction and a
weight.

* `holder P e b`: the vertex holding the port `(e, b)`;
* `slotPorts P v`: the ports of `v` in slot order, the weight-two port first at an AND vertex,
  as in `KempeClawFree.ProtectedSource.slotWeight`;
* `Good P m`: the conditions that a valid, loop-free AND/OR graph with `m` edges satisfies.
-/

namespace KempeComplexity.Hardness

/-- Port data: for each vertex, its ports as `(edge, direction, weight)`. -/
abbrev PortData := List (List (ℕ × Bool × ℕ))

section Defs

variable (P : PortData)

/-- Whether vertex `v` holds the port `(e, b)`. -/
def holds (v e : ℕ) (b : Bool) : Bool := (P.getD v []).any fun p => p.1 == e && p.2.1 == b

/-- The vertex holding the port `(e, b)`; `0` if there is none. -/
def holder (e : ℕ) (b : Bool) : ℕ := ((List.range P.length).find? fun v => holds P v e b).getD 0

/-- Whether `v` is an OR vertex: all its ports have weight two. -/
def isOrV (v : ℕ) : Bool := (P.getD v []).all fun p => p.2.2 == 2

/-- The ports of `v` in slot order: at an AND vertex, the weight-two port first. -/
def slotPorts (v : ℕ) : List (ℕ × Bool × ℕ) :=
  if isOrV P v then P.getD v []
  else (P.getD v []).filter (fun p => p.2.2 == 2) ++ (P.getD v []).filter (fun p => p.2.2 != 2)

/-- The slot of the port `(e, b)` at `v`. -/
def slotOf (v e : ℕ) (b : Bool) : ℕ := ((slotPorts P v).map fun p => (p.1, p.2.1)).idxOf (e, b)

/-- The weight of edge `e`, read at its `false` end. -/
def wtE (e : ℕ) : ℕ :=
  ((slotPorts P (holder P e false)).getD (slotOf P (holder P e false) e false) (0, false, 0)).2.2

end Defs

/-- The conditions satisfied by the port data of a valid, loop-free AND/OR graph with `m` edges. -/
structure Good (P : PortData) (m : ℕ) : Prop where
  /-- Three ports: all of weight two (OR), or one of weight two and two of weight one (AND). -/
  shape : ∀ ps ∈ P, ps.length = 3 ∧ ((ps.all fun p => p.2.2 == 2) = true ∨
    ((ps.filter fun p => p.2.2 == 2).length = 1 ∧ ∀ p ∈ ps, p.2.2 = 1 ∨ p.2.2 = 2))
  /-- Every port names one of the `m` edges. -/
  bound : ∀ ps ∈ P, ∀ p ∈ ps, p.1 < m
  /-- Every edge has exactly one port of each direction. -/
  unique : ∀ e < m, ∀ b : Bool, (P.flatten.filter fun p => p.1 == e && p.2.1 == b).length = 1
  /-- The two ports of an edge have the same weight. -/
  weight : ∀ p ∈ P.flatten, ∀ q ∈ P.flatten, p.1 = q.1 → p.2.2 = q.2.2
  /-- No vertex holds two ports of one edge (no loops). -/
  nodup : ∀ ps ∈ P, (ps.map (·.1)).Nodup

section Lemmas

variable {P : PortData} {m : ℕ}

theorem holds_iff (v e : ℕ) (b : Bool) :
    holds P v e b = true ↔ ∃ p ∈ P.getD v [], p.1 = e ∧ p.2.1 = b := by
  simp [holds, List.any_eq_true]

theorem getD_mem {v : ℕ} (hv : v < P.length) : P.getD v [] ∈ P := by
  rw [List.getD_eq_getElem _ _ hv]
  exact List.getElem_mem hv

theorem count_flatten (e : ℕ) (b : Bool) :
    (P.flatten.filter fun p => p.1 == e && p.2.1 == b).length =
      (P.map fun ps => (ps.filter fun p => p.1 == e && p.2.1 == b).length).sum := by
  induction P with
  | nil => simp
  | cons ps P ih =>
    rw [List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]

/-- A port of a vertex names an edge below `m`. -/
theorem lt_of_holds (hG : Good P m) {v e : ℕ} {b : Bool} (hv : v < P.length)
    (h : holds P v e b = true) : e < m := by
  obtain ⟨p, hp, rfl, -⟩ := (holds_iff v e b).1 h
  exact hG.bound _ (getD_mem hv) p hp

theorem exists_holds (hG : Good P m) {e : ℕ} (he : e < m) (b : Bool) :
    ∃ v < P.length, holds P v e b = true := by
  have h1 := hG.unique e he b
  have hx : ∃ p, p ∈ P.flatten.filter fun p => p.1 == e && p.2.1 == b :=
    List.exists_mem_of_length_pos (by omega)
  obtain ⟨p, hp⟩ := hx
  rw [List.mem_filter, List.mem_flatten] at hp
  obtain ⟨⟨ps, hps, hpp⟩, hpe⟩ := hp
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hps
  refine ⟨v, hv, (holds_iff v e b).2 ⟨p, ?_, ?_⟩⟩
  · rw [List.getD_eq_getElem _ _ hv]
    exact hpp
  · simpa using hpe

theorem holds_unique (hG : Good P m) {v w e : ℕ} {b : Bool} (hv : v < P.length)
    (hw : w < P.length) (h1 : holds P v e b = true) (h2 : holds P w e b = true) : v = w := by
  by_contra hne
  have he := lt_of_holds hG hv h1
  have hc := hG.unique e he b
  rw [count_flatten] at hc
  have hpos : ∀ u (hu : u < P.length), holds P u e b = true →
      0 < ((P[u]).filter fun p => p.1 == e && p.2.1 == b).length := by
    intro u hu h
    obtain ⟨p, hp, hpe, hpb⟩ := (holds_iff u e b).1 h
    rw [List.getD_eq_getElem _ _ hu] at hp
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hp, by simp [hpe, hpb]⟩)
  have hsum : ∀ (Q : PortData) (u w : ℕ) (hu : u < Q.length) (hw : w < Q.length), u ≠ w →
      ((Q[u]).filter fun p => p.1 == e && p.2.1 == b).length +
        ((Q[w]).filter fun p => p.1 == e && p.2.1 == b).length ≤
      (Q.map fun ps => (ps.filter fun p => p.1 == e && p.2.1 == b).length).sum := by
    intro Q
    induction Q with
    | nil => intro u w hu; simp at hu
    | cons ps Q ih =>
      intro u w hu hw huw
      rcases u with _ | u <;> rcases w with _ | w
      · exact absurd rfl huw
      · have := List.le_sum_of_mem (List.getElem_mem (l := Q.map fun ps =>
          (ps.filter fun p => p.1 == e && p.2.1 == b).length) (by simpa using hw))
        simp only [List.getElem_map] at this
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
        omega
      · have := List.le_sum_of_mem (List.getElem_mem (l := Q.map fun ps =>
          (ps.filter fun p => p.1 == e && p.2.1 == b).length) (by simpa using hu))
        simp only [List.getElem_map] at this
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
        omega
      · have := ih u w (by simpa using hu) (by simpa using hw) (fun h => huw (by rw [h]))
        simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
        omega
  have := hsum P v w hv hw hne
  have := hpos v hv h1
  have := hpos w hw h2
  omega

theorem holder_spec (hG : Good P m) {e : ℕ} (he : e < m) (b : Bool) :
    holder P e b < P.length ∧ holds P (holder P e b) e b = true := by
  obtain ⟨v, hv, h⟩ := exists_holds hG he b
  have hs : ((List.range P.length).find? fun v => holds P v e b).isSome := by
    rw [List.find?_isSome]
    exact ⟨v, List.mem_range.2 hv, h⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.find?_some hu
  have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hu)
  simp only [holder, hu, Option.getD_some]
  exact ⟨h2, h1⟩

theorem holder_eq (hG : Good P m) {v e : ℕ} {b : Bool} (hv : v < P.length)
    (h : holds P v e b = true) : holder P e b = v :=
  holds_unique hG (holder_spec hG (lt_of_holds hG hv h) b).1 hv
    (holder_spec hG (lt_of_holds hG hv h) b).2 h

theorem holder_of_mem (hG : Good P m) {v : ℕ} (hv : v < P.length) {p : ℕ × Bool × ℕ}
    (hp : p ∈ P.getD v []) : holder P p.1 p.2.1 = v :=
  holder_eq hG hv ((holds_iff v p.1 p.2.1).2 ⟨p, hp, rfl, rfl⟩)

/-- The two ends of an edge are different vertices. -/
theorem holder_ne (hG : Good P m) {e : ℕ} (he : e < m) : holder P e false ≠ holder P e true := by
  intro h
  obtain ⟨hv, h1⟩ := holder_spec hG he false
  obtain ⟨-, h2⟩ := holder_spec hG he true
  rw [← h] at h2
  obtain ⟨p, hp, hpe, hpb⟩ := (holds_iff _ e false).1 h1
  obtain ⟨q, hq, hqe, hqb⟩ := (holds_iff _ e true).1 h2
  have := List.inj_on_of_nodup_map (hG.nodup _ (getD_mem hv)) hp hq (hpe.trans hqe.symm)
  rw [this] at hpb
  rw [hpb] at hqb
  exact Bool.false_ne_true hqb

/-- The ends of a port's edge: the port's own vertex and another one. -/
theorem holder_not_ne (hG : Good P m) {v : ℕ} (hv : v < P.length) {p : ℕ × Bool × ℕ}
    (hp : p ∈ P.getD v []) : holder P p.1 (!p.2.1) ≠ v := by
  have he : p.1 < m := hG.bound _ (getD_mem hv) p hp
  intro h
  have h0 := holder_of_mem hG hv hp
  rcases hb : p.2.1 with _ | _ <;> rw [hb] at h h0
  · exact holder_ne hG he (h0.trans h.symm)
  · exact holder_ne hG he (h.trans h0.symm)

theorem slotPorts_perm (v : ℕ) : (slotPorts P v).Perm (P.getD v []) := by
  unfold slotPorts
  split_ifs
  · exact List.Perm.refl _
  · exact List.filter_append_perm _ _

theorem length_slotPorts (hG : Good P m) {v : ℕ} (hv : v < P.length) :
    (slotPorts P v).length = 3 := by
  rw [(slotPorts_perm v).length_eq]
  exact (hG.shape _ (getD_mem hv)).1

theorem mem_slotPorts {v : ℕ} {p : ℕ × Bool × ℕ} : p ∈ slotPorts P v ↔ p ∈ P.getD v [] :=
  (slotPorts_perm v).mem_iff

theorem nodup_slotPorts (hG : Good P m) {v : ℕ} (hv : v < P.length) :
    ((slotPorts P v).map fun p => (p.1, p.2.1)).Nodup := by
  have h : ((slotPorts P v).map (·.1)).Nodup :=
    ((slotPorts_perm v).map _).nodup_iff.2 (hG.nodup _ (getD_mem hv))
  have h' : (((slotPorts P v).map fun p => (p.1, p.2.1)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact h
  exact h'.of_map _

theorem slotOf_lt (hG : Good P m) {v e : ℕ} {b : Bool} (hv : v < P.length)
    (h : holds P v e b = true) : slotOf P v e b < 3 := by
  obtain ⟨p, hp, hpe, hpb⟩ := (holds_iff v e b).1 h
  have hmem : (e, b) ∈ (slotPorts P v).map fun p => (p.1, p.2.1) :=
    List.mem_map.2 ⟨p, mem_slotPorts.2 hp, by rw [hpe, hpb]⟩
  have := List.idxOf_lt_length_of_mem hmem
  rw [List.length_map, length_slotPorts hG hv] at this
  exact this

theorem slotPorts_slotOf (hG : Good P m) {v e : ℕ} {b : Bool} (hv : v < P.length)
    (h : holds P v e b = true) :
    ((slotPorts P v)[slotOf P v e b]'(by rw [length_slotPorts hG hv]; exact slotOf_lt hG hv h)).1 = e ∧
      ((slotPorts P v)[slotOf P v e b]'(by rw [length_slotPorts hG hv]; exact slotOf_lt hG hv h)).2.1 = b := by
  obtain ⟨p, hp, hpe, hpb⟩ := (holds_iff v e b).1 h
  have hmem : (e, b) ∈ (slotPorts P v).map fun p => (p.1, p.2.1) :=
    List.mem_map.2 ⟨p, mem_slotPorts.2 hp, by rw [hpe, hpb]⟩
  have hl := List.idxOf_lt_length_of_mem hmem
  have := List.getElem_idxOf hl
  simp only [List.getElem_map] at this
  exact Prod.mk.inj this

theorem slotOf_getElem (hG : Good P m) {v j : ℕ} (hv : v < P.length) (hj : j < 3) :
    slotOf P v ((slotPorts P v)[j]'(by rw [length_slotPorts hG hv]; exact hj)).1
      ((slotPorts P v)[j]'(by rw [length_slotPorts hG hv]; exact hj)).2.1 = j := by
  have hj' : j < ((slotPorts P v).map fun p => (p.1, p.2.1)).length := by
    rw [List.length_map, length_slotPorts hG hv]
    exact hj
  have := (nodup_slotPorts hG hv).idxOf_getElem j hj'
  simp only [List.getElem_map] at this
  exact this

/-- The kind of a vertex. -/
def kindV (P : PortData) (v : ℕ) : KempeClawFree.ConstraintLogic.VertexType :=
  if isOrV P v then .or else .and

/-- The weight of the port at slot `j` is `KempeClawFree.ProtectedSource.slotWeight`. -/
theorem weight_slotPorts (hG : Good P m) {v j : ℕ} (hv : v < P.length) (hj : j < 3) :
    ((slotPorts P v)[j]'(by rw [length_slotPorts hG hv]; exact hj)).2.2 =
      KempeClawFree.ProtectedSource.slotWeight (kindV P v) ⟨j, hj⟩ := by
  have hsh := hG.shape _ (getD_mem hv)
  by_cases ho : isOrV P v = true
  · have hall : ∀ p ∈ P.getD v [], p.2.2 = 2 := by
      intro p hp
      have := List.all_eq_true.1 ho p hp
      simpa using this
    simp only [kindV, ho, ite_true, KempeClawFree.ProtectedSource.slotWeight]
    exact hall _ (mem_slotPorts.1 (List.getElem_mem _))
  · have hand : (P.getD v [] |>.filter fun p => p.2.2 == 2).length = 1 ∧
        ∀ p ∈ P.getD v [], p.2.2 = 1 ∨ p.2.2 = 2 := by
      rcases hsh.2 with h | h
      · exact absurd h ho
      · exact h
    have hf : ∀ p ∈ (P.getD v []).filter (fun p => p.2.2 != 2), p.2.2 = 1 := by
      intro p hp
      rw [List.mem_filter] at hp
      rcases hand.2 p hp.1 with h | h
      · exact h
      · simp [h] at hp
    have hsp : slotPorts P v = (P.getD v []).filter (fun p => p.2.2 == 2) ++
        (P.getD v []).filter (fun p => p.2.2 != 2) := by
      simp only [slotPorts, ho, Bool.false_eq_true, ite_false]
    have h2 : ∀ p ∈ (P.getD v []).filter (fun p => p.2.2 == 2), p.2.2 = 2 := by
      intro p hp
      simpa using (List.mem_filter.1 hp).2
    simp only [kindV, ho, Bool.false_eq_true, ite_false]
    have hlen := hand.1
    simp only [hsp]
    rcases j with _ | _ | _ | j
    · rw [List.getElem_append_left (by omega)]
      exact h2 _ (List.getElem_mem _)
    · rw [List.getElem_append_right (by omega)]
      exact hf _ (List.getElem_mem _)
    · rw [List.getElem_append_right (by omega)]
      exact hf _ (List.getElem_mem _)
    · omega

/-- The weight read by `wtE` is the weight of every port of the edge. -/
theorem wtE_eq (hG : Good P m) {e : ℕ} (he : e < m) {p : ℕ × Bool × ℕ} (hp : p ∈ P.flatten)
    (hpe : p.1 = e) : wtE P e = p.2.2 := by
  obtain ⟨hv, h⟩ := holder_spec hG he false
  have hsl := slotOf_lt hG hv h
  have hq := slotPorts_slotOf hG hv h
  unfold wtE
  rw [List.getD_eq_getElem _ _ (by rw [length_slotPorts hG hv]; exact hsl)]
  refine hG.weight _ ?_ _ hp (hq.1.trans hpe.symm)
  rw [List.mem_flatten]
  exact ⟨_, getD_mem hv, mem_slotPorts.1 (List.getElem_mem _)⟩

end Lemmas

end KempeComplexity.Hardness
