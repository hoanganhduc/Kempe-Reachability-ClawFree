import KempeComplexity.Hardness.Convert

/-!
# Legality and reachability on the component

For an AND/OR constraint graph `G` of cslib-frontier with port data `rawPorts G`, this file
compares configurations of `G` with configurations of the slotted source `srcOf` of the component
of a vertex:

* `projX t`: the orientation `t` of `G`, read on the edges of the component;
* `legal_projX_iff`: `projX t` is legal exactly when `t` satisfies every vertex of the component;
* `reachable_projX`: reachability in `G` projects to reachability in the component;
* `exists_reachable_lift`: reachability in the component lifts to `G`, the other edges fixed.
-/

namespace KempeComplexity.Hardness

open Cslib.Complexity.NCL KempeComplexity.Reduction KempeClawFree.Executable KempeClawFree.ProtectedSource

/-- The port data of a constraint graph on `0, …, n - 1` with edges `0, …, m - 1`. -/
def rawPorts {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) : PortData :=
  (List.finRange n).map fun v => (G v).ports.map fun q => (q.port.edge.val, q.port.dir, q.weight)

theorem length_rawPorts {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) :
    (rawPorts G).length = n := by simp [rawPorts]

theorem getD_rawPorts {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) (v : Fin n) :
    (rawPorts G).getD v.val [] =
      (G v).ports.map fun q => (q.port.edge.val, q.port.dir, q.weight) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_rawPorts]; exact v.isLt)]
  simp [rawPorts]

/-- The slot-weight form of the legality of a local state. -/
theorem isLegalState_iff (k : KempeClawFree.ConstraintLogic.VertexType) (β : Slot → Bool) :
    IsLegalState k β ↔ 2 ≤ (if β 0 then slotWeight k 0 else 0) + (if β 1 then slotWeight k 1 else 0) +
      (if β 2 then slotWeight k 2 else 0) := by
  rcases h0 : β 0 <;> rcases h1 : β 1 <;> rcases h2 : β 2 <;> cases k <;>
    simp [IsLegalState, slotWeight, h0, h1, h2]

/-- A vertex constraint depends only on the edges of its ports. -/
theorem sat_congr {E : Type} (v : Vertex E) {s t : E → Bool}
    (h : ∀ q ∈ v.ports, s q.port.edge = t q.port.edge) : v.Sat s ↔ v.Sat t := by
  unfold Vertex.Sat Vertex.inflow
  have : v.ports.map (fun p => if p.port.In s then p.weight else 0) =
      v.ports.map (fun p => if p.port.In t then p.weight else 0) := by
    apply List.map_congr_left
    intro q hq
    have hiff : q.port.In s ↔ q.port.In t := by simp only [Port.In, h q hq]
    by_cases hs : q.port.In s
    · rw [ite_eq_left hs, ite_eq_left (hiff.1 hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun ht => hs (hiff.2 ht))]
  rw [this]

theorem sum_three {α : Type} (l : List α) (hl : l.length = 3) (f : α → ℕ) :
    (l.map f).sum = f (l[0]'(by omega)) + f (l[1]'(by omega)) + f (l[2]'(by omega)) := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
  simp [Nat.add_assoc]

section Component

variable {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) (hG : Good (rawPorts G) m)
  (sd : Fin (rawPorts G).length)

theorem esLt (k : Fin (srcOf hG sd).m) : (fEs (rawPorts G) m sd.val).getD k.val 0 < m := by
  have hk : k.val < (fEs (rawPorts G) m sd.val).length := by rw [← srcOf_m hG sd]; exact k.isLt
  rw [List.getD_eq_getElem _ _ hk]
  exact (mem_fEs.1 (List.getElem_mem hk)).1

/-- **An orientation of `G`, read on the edges of the component.** -/
def projX (t : Fin m → Bool) : Vector Bool (srcOf hG sd).m :=
  Vector.ofFn fun k => t ⟨(fEs (rawPorts G) m sd.val).getD k.val 0, esLt G hG sd k⟩

theorem projX_get (t : Fin m → Bool) (k : Fin (srcOf hG sd).m) :
    (projX G hG sd t).get k = t ⟨(fEs (rawPorts G) m sd.val).getD k.val 0, esLt G hG sd k⟩ :=
  vector_get_ofFn _ _

/-- The number of a marked vertex of `G` is less than `n`. -/
theorem vs_lt {v : ℕ} (hv : v ∈ fVs (rawPorts G) sd.val) : v < n := by
  have := (mem_fVs.1 hv).1
  rwa [length_rawPorts] at this

variable (hmin : ∀ v, (G v).minInflow = 2)
include hmin

/-- At a marked vertex, `projX t` is locally legal (`IsLegalState`) exactly when `t` satisfies the
constraint of `G`. -/
theorem legalState_projX (t : Fin m → Bool) (i : Fin (srcOf hG sd).n) (w : Fin n)
    (hw : w.val = (fVs (rawPorts G) sd.val).getD i.val 0) :
    IsLegalState ((srcOf hG sd).kind.get i)
        (((srcOf hG sd).graph (srcOf_valid hG sd)).localState (projX G hG sd t).get i) ↔
      (G w).Sat t := by
  have hi : i.val < (fVs (rawPorts G) sd.val).length := i.isLt
  have hv : w.val ∈ fVs (rawPorts G) sd.val := by
    rw [hw, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hvl := (mem_fVs.1 hv).1
  set tN : ℕ → Bool := fun e => if h : e < m then t ⟨e, h⟩ else false with htN
  have hlen := length_slotPorts hG hvl
  have hstate : ∀ j : Slot, ((srcOf hG sd).graph (srcOf_valid hG sd)).localState
      (projX G hG sd t).get i j =
        decide (tN ((slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt)).1 =
          ((slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt)).2.1) := by
    intro j
    obtain ⟨h3, h4⟩ := srcOf_incidenceInv hG sd (i, j)
    simp only at h3 h4
    rw [← hw, List.getD_eq_getElem _ _ (by rw [hlen]; exact j.isLt)] at h3 h4
    have hpm : (slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt) ∈
        (rawPorts G).getD w.val [] := mem_slotPorts.1 (List.getElem_mem _)
    have hpe := port_mem_fEs hG sd hv hpm
    have hpm' : ((slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt)).1 < m :=
      (mem_fEs.1 hpe).1
    simp only [Graph.localState, Graph.edgeAt, Graph.endAt]
    change decide ((projX G hG sd t).get ((srcOf hG sd).incidenceInv (i, j)).1 =
      ((srcOf hG sd).incidenceInv (i, j)).2) = _
    rw [projX_get, h4]
    congr 2
    have hk : (fEs (rawPorts G) m sd.val).getD ((srcOf hG sd).incidenceInv (i, j)).1.val 0 =
        ((slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt)).1 := by
      rw [h3, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hpe), List.getElem_idxOf]
    simp only [htN, hpm', dite_true]
    congr 1
    exact Fin.ext hk
  have hsum : (G w).inflow t = ((slotPorts (rawPorts G) w.val).map fun p =>
      if tN p.1 = p.2.1 then p.2.2 else 0).sum := by
    rw [((slotPorts_perm w.val).map _).sum_eq, getD_rawPorts G w, List.map_map]
    unfold Vertex.inflow
    congr 1
    apply List.map_congr_left
    intro q hq
    have hiff : (tN q.port.edge.val = q.port.dir) ↔ q.port.In t := by
      simp only [htN, q.port.edge.isLt, dite_true, Fin.eta, Port.In]
    simp only [Function.comp_apply]
    by_cases hs : q.port.In t
    · rw [ite_eq_left hs, ite_eq_left (hiff.2 hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (hiff.1 h))]
  rw [srcOf_kind, ← hw, isLegalState_iff, Vertex.Sat, hmin, hsum, sum_three _ hlen]
  simp only [hstate]
  have hw' : ∀ j : Slot, ((slotPorts (rawPorts G) w.val)[j.val]'(by rw [hlen]; exact j.isLt)).2.2 =
      slotWeight (kindV (rawPorts G) w.val) j := fun j => weight_slotPorts hG hvl j.isLt
  have h0 := hw' 0
  have h1 := hw' 1
  have h2 := hw' 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, decide_eq_true_eq, ← h0, ← h1, ← h2]

/-- **Legality of `projX t` is the constraint of `G` at the marked vertices.** -/
theorem legal_projX_iff (t : Fin m → Bool) :
    ((srcOf hG sd).graph (srcOf_valid hG sd)).IsLegal (projX G hG sd t).get ↔
      ∀ v : Fin n, v.val ∈ fVs (rawPorts G) sd.val → (G v).Sat t := by
  constructor
  · intro h v hv
    refine (legalState_projX G hG sd hmin t (vIdx hG sd hv) v ?_).1 (h (vIdx hG sd hv))
    simp only [vIdx]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]
  · intro h i
    have hi : i.val < (fVs (rawPorts G) sd.val).length := i.isLt
    have hmem : (fVs (rawPorts G) sd.val).getD i.val 0 ∈ fVs (rawPorts G) sd.val := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    exact (legalState_projX G hG sd hmin t i ⟨_, vs_lt G sd hmem⟩ rfl).2 (h _ hmem)

theorem legal_projX {t : Fin m → Bool} (ht : G.Legal t) :
    ((srcOf hG sd).graph (srcOf_valid hG sd)).IsLegal (projX G hG sd t).get :=
  (legal_projX_iff G hG sd hmin t).2 fun v _ => ht v

/-- The legal configuration of the component given by a legal configuration of `G`. -/
def projC {t : Fin m → Bool} (ht : G.Legal t) :
    ((srcOf hG sd).graph (srcOf_valid hG sd)).LegalConfiguration :=
  ⟨(projX G hG sd t).get, legal_projX G hG sd hmin ht⟩

omit hmin in
/-- The position of an edge in the list of the edges of the component is less than their number. -/
theorem eIdx_lt {e : ℕ} (he : e ∈ fEs (rawPorts G) m sd.val) :
    (fEs (rawPorts G) m sd.val).idxOf e < (srcOf hG sd).m := by
  rw [srcOf_m]; exact List.idxOf_lt_length_of_mem he

omit hmin in
theorem getD_eIdx {e : ℕ} (he : e ∈ fEs (rawPorts G) m sd.val) :
    (fEs (rawPorts G) m sd.val).getD ((fEs (rawPorts G) m sd.val).idxOf e) 0 = e := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem he), List.getElem_idxOf]

omit hmin in
theorem getD_ne_of_ne {k k' : ℕ} (hk : k < (fEs (rawPorts G) m sd.val).length)
    (hk' : k' < (fEs (rawPorts G) m sd.val).length) (h : k ≠ k') :
    (fEs (rawPorts G) m sd.val).getD k 0 ≠ (fEs (rawPorts G) m sd.val).getD k' 0 := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  intro he
  exact h (((nodup_fEs sd.val).getElem_inj_iff).1 he)

omit hmin in
/-- Reversing an edge of the component reverses its number in `projX`. -/
theorem projX_reverse_of_mem (t : Fin m → Bool) {e : Fin m}
    (he : e.val ∈ fEs (rawPorts G) m sd.val) (k : Fin (srcOf hG sd).m) :
    (projX G hG sd (reverse t e)).get k =
      if k.val = (fEs (rawPorts G) m sd.val).idxOf e.val then !(projX G hG sd t).get k
      else (projX G hG sd t).get k := by
  have hk : k.val < (fEs (rawPorts G) m sd.val).length := by rw [← srcOf_m hG sd]; exact k.isLt
  rw [projX_get, projX_get]
  split_ifs with h
  · have : (⟨(fEs (rawPorts G) m sd.val).getD k.val 0, esLt G hG sd k⟩ : Fin m) = e := by
      apply Fin.ext
      simp only
      rw [h, getD_eIdx G sd he]
    rw [this, reverse_self]
  · apply reverse_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only at this
    exact getD_ne_of_ne G sd hk (List.idxOf_lt_length_of_mem he) h
      (this.trans (getD_eIdx G sd he).symm)

omit hmin in
/-- Reversing an edge outside the component does not change `projX`. -/
theorem projX_reverse_of_not_mem (t : Fin m → Bool) {e : Fin m}
    (he : e.val ∉ fEs (rawPorts G) m sd.val) : projX G hG sd (reverse t e) = projX G hG sd t := by
  apply Vector.ext
  intro k hk
  have := projX_get G hG sd (reverse t e) ⟨k, hk⟩
  rw [show (projX G hG sd (reverse t e))[k] = (projX G hG sd (reverse t e)).get ⟨k, hk⟩ from rfl,
    show (projX G hG sd t)[k] = (projX G hG sd t).get ⟨k, hk⟩ from rfl, projX_get, projX_get]
  apply reverse_of_ne
  intro heq
  apply he
  rw [← heq]
  simp only
  have hk' : k < (fEs (rawPorts G) m sd.val).length := by rw [← srcOf_m hG sd]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  exact List.getElem_mem _

/-- **Reachability in `G` projects to reachability in the component.** -/
theorem reachable_projX {t u : Fin m → Bool} (ht : G.Legal t) (h : G.Reachable t u) :
    ((srcOf hG sd).graph (srcOf_valid hG sd)).Reachable (projC G hG sd hmin ht)
      (projC G hG sd hmin (h.legal ht)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c h₁ h₂ ih =>
    obtain ⟨hb, hc, e, rfl⟩ := h₂
    by_cases he : e.val ∈ fEs (rawPorts G) m sd.val
    · refine ih.tail ⟨⟨_, eIdx_lt G hG sd he⟩, ?_, ?_⟩
      · show (projX G hG sd (reverse b e)).get _ = !(projX G hG sd b).get _
        rw [projX_reverse_of_mem G hG sd b he, ite_eq_left rfl]
      · intro f hf
        show (projX G hG sd (reverse b e)).get f = (projX G hG sd b).get f
        rw [projX_reverse_of_mem G hG sd b he, ite_eq_right]
        intro hfe
        exact hf (Fin.ext hfe)
    · have : projC G hG sd hmin (ConstraintGraph.Reachable.legal
            (Relation.ReflTransGen.tail h₁ ⟨hb, hc, e, rfl⟩) ht) =
          projC G hG sd hmin (ConstraintGraph.Reachable.legal h₁ ht) :=
        Subtype.ext (by
          show (projX G hG sd (reverse b e)).get = (projX G hG sd b).get
          rw [projX_reverse_of_not_mem G hG sd b he])
      rw [this]
      exact ih

/-- **Reachability in the component lifts to `G`**, the edges outside the component fixed. -/
theorem exists_reachable_lift {t : Fin m → Bool} (ht : G.Legal t)
    {y : ((srcOf hG sd).graph (srcOf_valid hG sd)).LegalConfiguration}
    (h : ((srcOf hG sd).graph (srcOf_valid hG sd)).Reachable (projC G hG sd hmin ht) y) :
    ∃ u, G.Reachable t u ∧ (projX G hG sd u).get = y.1 := by
  induction h with
  | refl => exact ⟨t, Relation.ReflTransGen.refl, rfl⟩
  | @tail b c h₁ h₂ ih =>
    obtain ⟨u, hu, hub⟩ := ih
    obtain ⟨k, hk1, hk2⟩ := h₂
    have hk : k.val < (fEs (rawPorts G) m sd.val).length := by rw [← srcOf_m hG sd]; exact k.isLt
    set e : Fin m := ⟨(fEs (rawPorts G) m sd.val).getD k.val 0, esLt G hG sd k⟩ with he_def
    have hem : e.val ∈ fEs (rawPorts G) m sd.val := by
      simp only [he_def]
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    have hidx : (fEs (rawPorts G) m sd.val).idxOf e.val = k.val := by
      simp only [he_def]
      rw [List.getD_eq_getElem _ _ hk]
      exact (nodup_fEs sd.val).idxOf_getElem _ hk
    have heq : (projX G hG sd (reverse u e)).get = c.1 := by
      funext f
      rw [projX_reverse_of_mem G hG sd u hem, hidx, hub]
      split_ifs with hf
      · rw [show f = k from Fin.ext hf, hk1]
      · rw [hk2 f (fun hfk => hf (congrArg Fin.val hfk))]
    have hul := ConstraintGraph.Reachable.legal hu ht
    refine ⟨reverse u e, hu.tail ⟨hul, ?_, e, rfl⟩, heq⟩
    intro v
    by_cases hv : v.val ∈ fVs (rawPorts G) sd.val
    · exact (legal_projX_iff G hG sd hmin (reverse u e)).1 (by rw [heq]; exact c.2) v hv
    · refine (sat_congr (G v) fun q hq => ?_).2 (hul v)
      apply reverse_of_ne
      intro hqe
      apply hv
      have hpm : (q.port.edge.val, q.port.dir, q.weight) ∈ (rawPorts G).getD v.val [] := by
        rw [getD_rawPorts]
        exact List.mem_map_of_mem hq
      have hvl : v.val < (rawPorts G).length := by rw [length_rawPorts]; exact v.isLt
      have hown := holder_of_mem hG hvl hpm
      simp only at hown
      rw [← hown, hqe]
      exact holder_mem_fVs hG sd hem _

end Component

end KempeComplexity.Hardness
