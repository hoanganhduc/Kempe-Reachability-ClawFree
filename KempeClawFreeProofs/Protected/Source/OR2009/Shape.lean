import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.OR2009.Graph

/-! # Shape and Size of the Simultaneous Protected Replacement -/

namespace KempeClawFreeProofs.Protected.Source.OR2009

open KempeClawFree.ConstraintLogic

noncomputable section
variable (X : Graph)

def origin : NewVertex X → X.V
  | .inl v => v.1
  | .inr (v, _) => v.1

@[simp] theorem origin_oldInc (v : X.V) (j : KempeClawFreeProofs.Source.Slot) :
    origin X (oldInc X v j).1 = v := by
  unfold oldInc
  split <;> rfl

@[simp] theorem endV_old (e : X.E) (d : Bool) :
    (graph X).endV (.inl e) d = (oldInc X (X.endV e d) (X.endSlot e d)).1 := rfl

@[simp] theorem endV_internal (v : OrVertex X) (e : InternalEdge) (d : Bool) :
    (graph X).endV (.inr (v, e)) d = .inr (v, (inc (.inr (e, d))).1) := rfl

/-- The expanded graph is loopless if `X` is. -/
theorem loopless_graph (hX : X.Loopless) : (graph X).Loopless := by
  rintro (e | ⟨v, e⟩) he
  · have hh := congrArg (origin X) he
    simp only [endV_old, origin_oldInc] at hh
    exact hX e hh
  · have hh : (inc (.inr (e, false))).1 = (inc (.inr (e, true))).1 :=
      congrArg Prod.snd (Sum.inr.inj he)
    have hlocal : ∀ e : InternalEdge,
        (inc (.inr (e, false))).1 ≠ (inc (.inr (e, true))).1 := by decide
    exact hlocal e hh

private theorem edge_reachable (G : Graph) (e : G.E) :
    G.underlying.Reachable (G.endV e false) (G.endV e true) := by
  by_cases he : G.endV e false = G.endV e true
  · rw [he]
  · exact SimpleGraph.Adj.reachable ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩

private theorem cell_root_reachable (v : OrVertex X) (q : Vertex) :
    (graph X).underlying.Reachable (.inr (v, aL)) (.inr (v, q)) := by
  have h9 := edge_reachable (graph X) (.inr (v, 9))
  have h2 := edge_reachable (graph X) (.inr (v, 2))
  have h0 := edge_reachable (graph X) (.inr (v, 0))
  have h1 := edge_reachable (graph X) (.inr (v, 1))
  have h3 := edge_reachable (graph X) (.inr (v, 3))
  have h4 := edge_reachable (graph X) (.inr (v, 4))
  have h7 := edge_reachable (graph X) (.inr (v, 7))
  have h10 := edge_reachable (graph X) (.inr (v, 10))
  have h16 := edge_reachable (graph X) (.inr (v, 16))
  have h11 := edge_reachable (graph X) (.inr (v, 11))
  have h12 := edge_reachable (graph X) (.inr (v, 12))
  have h13 := edge_reachable (graph X) (.inr (v, 13))
  have htL : (graph X).underlying.Reachable (.inr (v, aL)) (.inr (v, tL)) :=
    h9.trans h2.symm
  have htM := htL.trans h0
  have htR := htM.trans h1
  have hbR := htR.trans h3
  have hl := h16.symm
  have ht := hl.trans h11.symm
  fin_cases q
  · exact htL
  · exact htM
  · exact htR
  · exact h9
  · exact hbR
  · exact htL.trans h4
  · exact htR.trans h7
  · exact SimpleGraph.Reachable.refl _
  · exact hbR.trans h10.symm
  · exact ht
  · exact hl
  · exact ht.trans h12
  · exact ht.trans h13.symm

theorem cell_reachable (v : OrVertex X) (q r : Vertex) :
    (graph X).underlying.Reachable (.inr (v, q)) (.inr (v, r)) :=
  (cell_root_reachable X v q).symm.trans (cell_root_reachable X v r)

def representative (v : X.V) : NewVertex X :=
  if h : X.vertexType v = .and then .inl ⟨v, h⟩
  else .inr (⟨v, by cases hv : X.vertexType v <;> simp_all⟩, aL)

private theorem representative_inc (v : X.V) (j : KempeClawFreeProofs.Source.Slot) :
    (graph X).underlying.Reachable (representative X v) (oldInc X v j).1 := by
  unfold representative oldInc
  split
  · exact SimpleGraph.Reachable.refl _
  · exact cell_reachable X _ _ _

private theorem representative_origin (v : NewVertex X) :
    (graph X).underlying.Reachable (representative X (origin X v)) v := by
  rcases v with v | ⟨v, q⟩
  · change (graph X).underlying.Reachable (representative X v.1) (.inl v)
    rw [representative, dite_eq_left v.2]
  · have hv : X.vertexType v.1 ≠ .and := by rw [v.2]; decide
    change (graph X).underlying.Reachable (representative X v.1) (.inr (v, q))
    rw [representative, dite_eq_right hv]
    exact cell_reachable X v _ q

/-- The expanded graph is connected if `X` is. -/
theorem connected_graph (hX : X.Connected) : (graph X).Connected := by
  have hconn : X.underlying.Connected := hX
  obtain ⟨v0⟩ := hconn.nonempty
  have he : ∀ e : X.E, (graph X).underlying.Reachable
      (representative X (X.endV e false)) (representative X (X.endV e true)) := by
    intro e
    exact (representative_inc X _ _).trans
      ((edge_reachable (graph X) (.inl e)).trans (representative_inc X _ _).symm)
  have ha : ∀ v w, X.underlying.Adj v w → (graph X).underlying.Reachable
      (representative X v) (representative X w) := by
    rintro v w ⟨_, e, hh | hh⟩
    · simpa only [hh.1, hh.2] using he e
    · simpa only [hh.1, hh.2] using (he e).symm
  have hr : ∀ v, (graph X).underlying.Reachable (representative X v0) (representative X v) := by
    intro v
    have hh := (SimpleGraph.reachable_iff_reflTransGen v0 v).mp (hconn v0 v)
    induction hh with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hstep ih => exact ih.trans (ha _ _ hstep)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  exact ⟨representative X v0, fun v => (hr (origin X v)).trans (representative_origin X v)⟩

def partitionEquiv : X.V ≃ AndVertex X ⊕ OrVertex X where
  toFun v := if h : X.vertexType v = .and then .inl ⟨v, h⟩
    else .inr ⟨v, by cases hv : X.vertexType v <;> simp_all⟩
  invFun v := v.elim Subtype.val Subtype.val
  left_inv v := by dsimp; split <;> rfl
  right_inv v := by
    rcases v with v | v
    · simp [v.2]
    · have hv : X.vertexType v.1 ≠ .and := by rw [v.2]; decide
      simp [hv]

theorem card_partition : Nat.card (AndVertex X) + Nat.card (OrVertex X) = Nat.card X.V := by
  have h := Nat.card_congr (partitionEquiv X)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using h.symm

/-- The expanded graph has one vertex for every AND vertex of `X` and thirteen for every OR
vertex. -/
theorem card_vertex : Nat.card (graph X).V =
    Nat.card (AndVertex X) + 13 * Nat.card (OrVertex X) := by
  simp only [Nat.card_eq_fintype_card]
  simp [NewVertex, Fintype.card_sum, Fintype.card_prod, Vertex, Nat.mul_comm]

/-- The expanded graph has at most thirteen times as many vertices as `X`. -/
theorem card_vertex_le : Nat.card (graph X).V ≤ 13 * Nat.card X.V := by
  rw [card_vertex, ← card_partition]
  omega

theorem card_vertex_of_all_and (h : ∀ v, X.vertexType v = .and) :
    Nat.card (graph X).V = Nat.card X.V := by
  let : IsEmpty (OrVertex X) := ⟨fun v => by
    have hv := v.2
    rw [h v.1] at hv
    cases hv⟩
  have hz : Nat.card (OrVertex X) = 0 := by simp
  have hp := card_partition X
  rw [card_vertex, hz]
  omega

theorem card_vertex_of_all_or (h : ∀ v, X.vertexType v = .or) :
    Nat.card (graph X).V = 13 * Nat.card X.V := by
  let : IsEmpty (AndVertex X) := ⟨fun v => by
    have hv := v.2
    rw [h v.1] at hv
    cases hv⟩
  have hz : Nat.card (AndVertex X) = 0 := by simp
  have hp := card_partition X
  rw [card_vertex, hz]
  omega

end
end KempeClawFreeProofs.Protected.Source.OR2009
