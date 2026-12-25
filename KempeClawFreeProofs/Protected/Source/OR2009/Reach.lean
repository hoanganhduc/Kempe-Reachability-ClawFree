import KempeClawFreeProofs.Protected.Source.OR2009.Normalization
import KempeClawFreeProofs.Protected.Source.OR2009.Shape

/-! # Endpoint Reachability with Independent Intermediate Choices -/

namespace KempeClawFreeProofs.Protected.Source.OR2009

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot IsLegalState)

noncomputable section
variable (X : Graph)

theorem InteriorStep.symm {x y : Interior} (h : InteriorStep x y) : InteriorStep y x := by
  obtain ⟨e, he, hf⟩ := h
  refine ⟨e, ?_, fun f hfe => (hf f hfe).symm⟩
  rw [he, Bool.not_not]

theorem IntermediateReachable.symm {β : Boundary} {x y : Interior}
    (h : IntermediateReachable β x y) : IntermediateReachable β y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, InteriorStep.symm hstep.2.2⟩).trans ih

private theorem update_step (x : X.LegalConfiguration) (z : IntermediateChoice X x)
    (v : OrVertex X) (a c : {i : Interior // IntermediateLegal (X.localState x.1 v.1) i})
    (h : InteriorStep a.1 c.1) :
    (graph X).IsLegalReversal (upWith X x (Function.update z v a))
      (upWith X x (Function.update z v c)) := by
  obtain ⟨e, he, hf⟩ := complete_step h
  refine ⟨.inr (v, e), ?_, ?_⟩
  · simpa only [upWith, assemble, Function.update_self] using he
  · rintro (f | ⟨w, f⟩) hfe
    · rfl
    · by_cases hw : w = v
      · subst w
        have hff : f ≠ e := fun h => hfe (by rw [h])
        simpa only [upWith, assemble, Function.update_self] using hf f hff
      · simp only [upWith, assemble, Function.update_of_ne hw]

private theorem update_path (x : X.LegalConfiguration) (z : IntermediateChoice X x)
    (v : OrVertex X) (c : Interior) (hc : IntermediateLegal (X.localState x.1 v.1) c)
    (h : IntermediateReachable (X.localState x.1 v.1) (z v).1 c) :
    (graph X).Reachable (upWith X x z) (upWith X x (Function.update z v ⟨c, hc⟩)) := by
  induction h with
  | refl =>
    have hh : Function.update z v ⟨(z v).1, hc⟩ = z := by
      funext w
      by_cases hw : w = v
      · subst w; simp
      · simp [Function.update_of_ne hw]
    rw [hh]
    exact Relation.ReflTransGen.refl
  | @tail a c hpath hstep ih =>
    exact (ih hstep.1).tail (update_step X x z v ⟨a, hstep.1⟩ ⟨c, hc⟩ hstep.2.2)

/-- All legal intermediate choices with one fixed old orientation are connected
when the converter retains its prescribed orientation. -/
theorem choices_reachable (x : X.LegalConfiguration) (z w : IntermediateChoice X x) :
    (graph X).Reachable (upWith X x z) (upWith X x w) := by
  classical
  have hcell : ∀ (z : IntermediateChoice X x) v,
      (graph X).Reachable (upWith X x z) (upWith X x (Function.update z v (w v))) := by
    intro z v
    exact update_path X x z v (w v).1 (w v).2
      ((normalize _ _ (z v).2).trans (IntermediateReachable.symm (normalize _ _ (w v).2)))
  have aux : ∀ s : Finset (OrVertex X), ∀ z : IntermediateChoice X x,
      (∀ v, v ∉ s → z v = w v) →
      (graph X).Reachable (upWith X x z) (upWith X x w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have he : z = w := funext fun v => hz v (Finset.notMem_empty v)
      rw [he]
      exact Relation.ReflTransGen.refl
    | @insert v s hvs ih =>
      intro z hz
      apply (hcell z v).trans
      apply ih
      intro u hus
      by_cases huv : u = v
      · subst u; simp
      · rw [Function.update_of_ne huv]
        exact hz u (by simp [huv, hus])
  exact aux Finset.univ z (by simp)

private theorem old_state_fixed {x y : X.LegalConfiguration} {e : X.E}
    (hf : ∀ f, f ≠ e → y.1 f = x.1 f) (v : X.V) (j : Slot)
    (hj : X.edgeAt v j ≠ e) : X.localState y.1 v j = X.localState x.1 v j := by
  simp only [Graph.localState, hf _ hj]

/-- The intersection of the two boundary patterns at a single old move is
nonzero. Looplessness ensures that one old edge occupies at most one slot. -/
theorem common_boundary_legal (hloop : X.Loopless) {x y : X.LegalConfiguration}
    (hxy : X.IsLegalReversal x y) (v : OrVertex X) :
    IsLegalState .or (fun j => X.localState x.1 v.1 j && X.localState y.1 v.1 j) := by
  obtain ⟨e, _, hf⟩ := hxy
  have hx : ∃ j, X.localState x.1 v.1 j = true := by
    have hh := x.2 v.1
    rw [v.2] at hh
    rcases hh with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hy : ∃ j, X.localState y.1 v.1 j = true := by
    have hh := y.2 v.1
    rw [v.2] at hh
    rcases hh with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hi : ∃ j, X.localState x.1 v.1 j = true ∧ X.localState y.1 v.1 j = true := by
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk⟩ := hy
    by_cases hj' : X.localState y.1 v.1 j = true
    · exact ⟨j, hj, hj'⟩
    by_cases hk' : X.localState x.1 v.1 k = true
    · exact ⟨k, hk', hk⟩
    have heqj : X.edgeAt v.1 j = e := by
      by_contra hh
      exact hj' ((old_state_fixed X hf v.1 j hh).trans hj)
    have heqk : X.edgeAt v.1 k = e := by
      by_contra hh
      exact hk' ((old_state_fixed X hf v.1 k hh).symm.trans hk)
    have hjk := X.edgeAt_injective hloop v.1 (heqj.trans heqk.symm)
    subst k
    exact (hk' hj).elim
  obtain ⟨j, hxj, hyj⟩ := hi
  fin_cases j <;> simp_all [IsLegalState]

private def commonInterior (x y : X.LegalConfiguration) (v : OrVertex X) : Interior :=
  canonical (fun j => X.localState x.1 v.1 j && X.localState y.1 v.1 j)

private theorem commonInterior_legal_left (hloop : X.Loopless)
    {x y : X.LegalConfiguration} (hxy : X.IsLegalReversal x y) (v : OrVertex X) :
    IntermediateLegal (X.localState x.1 v.1) (commonInterior X x y v) :=
  intermediate_mono (fun _ h => (Bool.and_eq_true_iff.mp h).1)
    (canonical_legal _ (common_boundary_legal X hloop hxy v))

private theorem commonInterior_legal_right (hloop : X.Loopless)
    {x y : X.LegalConfiguration} (hxy : X.IsLegalReversal x y) (v : OrVertex X) :
    IntermediateLegal (X.localState y.1 v.1) (commonInterior X x y v) :=
  intermediate_mono (fun _ h => (Bool.and_eq_true_iff.mp h).2)
    (canonical_legal _ (common_boundary_legal X hloop hxy v))

private theorem shared_interior_reversal {x y : X.LegalConfiguration}
    (hxy : X.IsLegalReversal x y) (z : IntermediateChoice X x) (w : IntermediateChoice X y)
    (hzw : ∀ v, (z v).1 = (w v).1) :
    (graph X).IsLegalReversal (upWith X x z) (upWith X y w) := by
  obtain ⟨e, he, hf⟩ := hxy
  refine ⟨.inl e, he, ?_⟩
  rintro (f | ⟨v, f⟩) hfe
  · exact hf f (fun h => hfe (by rw [h]))
  · change complete (w v).1 f = complete (z v).1 f
    rw [hzw v]

theorem forward_with (hloop : X.Loopless) {x y : X.LegalConfiguration}
    (hxy : X.IsLegalReversal x y) (z : IntermediateChoice X x) (w : IntermediateChoice X y) :
    (graph X).Reachable (upWith X x z) (upWith X y w) := by
  let a : IntermediateChoice X x := fun v =>
    ⟨commonInterior X x y v, commonInterior_legal_left X hloop hxy v⟩
  let c : IntermediateChoice X y := fun v =>
    ⟨commonInterior X x y v, commonInterior_legal_right X hloop hxy v⟩
  exact Relation.ReflTransGen.trans (choices_reachable X x z a)
    (Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (shared_interior_reversal X hxy a c (fun _ => rfl)))
      (choices_reachable X y c w))

theorem backward {x y : (graph X).LegalConfiguration}
    (h : (graph X).IsLegalReversal x y) : X.Reachable (down X x) (down X y) := by
  obtain ⟨e | ⟨v, e⟩, he, hf⟩ := h
  · apply Relation.ReflTransGen.single
    refine ⟨e, he, fun f hfe => ?_⟩
    exact hf (.inl f) (fun h => hfe (Sum.inl.inj h))
  · have hh : down X x = down X y := by
      apply Subtype.ext
      funext f
      exact (hf (.inl f) (by simp)).symm
    rw [hh]
    exact Relation.ReflTransGen.refl

def reduction (hloop : X.Loopless) : Reduction X (graph X) where
  up := up X
  down := down X
  forward h := forward_with X hloop h _ _
  backward := backward X
  recover x := by rw [down_up]; exact Relation.ReflTransGen.refl

theorem reachable_iff (hloop : X.Loopless) (x y : X.LegalConfiguration) :
    X.Reachable x y ↔ (graph X).Reachable (up X x) (up X y) :=
  (reduction X hloop).reachable_iff x y

/-- The two endpoints may use arbitrary independent legal intermediate choices;
both are subsequently completed by the same fixed converter orientation. -/
theorem reachable_iff_with (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (z : IntermediateChoice X x) (w : IntermediateChoice X y) :
    X.Reachable x y ↔ (graph X).Reachable (upWith X x z) (upWith X y w) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.trans (choices_reachable X x z (canonicalChoice X x))
      (Relation.ReflTransGen.trans ((reduction X hloop).reachable_up h)
        (choices_reachable X y (canonicalChoice X y) w))
  · intro h
    have hh := (reduction X hloop).reachable_down h
    simpa only [reduction, down_upWith] using hh


/--
Independent legal endpoint choices use the same fixed converter orientation.
-/
theorem endpoint_completion (hloop : X.Loopless)
    (x y : X.LegalConfiguration) (z : IntermediateChoice X x) (w : IntermediateChoice X y) :
    ∃ (hx : (graph X).IsLegal (assemble X x.1 (fun v => complete (z v).1)))
      (hy : (graph X).IsLegal (assemble X y.1 (fun v => complete (w v).1))),
      X.Reachable x y ↔ (graph X).Reachable
        ⟨assemble X x.1 (fun v => complete (z v).1), hx⟩
        ⟨assemble X y.1 (fun v => complete (w v).1), hy⟩ :=
  ⟨(upWith X x z).2, (upWith X y w).2, reachable_iff_with X hloop x y z w⟩


/--
Every legal expanded reversal projects to equality or one legal reversal, without converter restrictions.
-/
theorem projection_step (x y : (graph X).LegalConfiguration)
    (h : (graph X).IsLegalReversal x y) :
    ∃ (hx : X.IsLegal (oldOrientation X x.1)) (hy : X.IsLegal (oldOrientation X y.1)),
      (⟨oldOrientation X x.1, hx⟩ : X.LegalConfiguration) = ⟨oldOrientation X y.1, hy⟩ ∨
      X.IsLegalReversal ⟨oldOrientation X x.1, hx⟩ ⟨oldOrientation X y.1, hy⟩ := by
  refine ⟨(down X x).2, (down X y).2, ?_⟩
  change down X x = down X y ∨ X.IsLegalReversal (down X x) (down X y)
  obtain ⟨e | ⟨v, e⟩, he, hf⟩ := h
  · right
    exact ⟨e, he, fun f hfe => hf (.inl f) (fun h => hfe (Sum.inl.inj h))⟩
  · left
    apply Subtype.ext
    funext f
    exact (hf (.inl f) (by simp)).symm

end
end KempeClawFreeProofs.Protected.Source.OR2009

namespace KempeClawFree.SourcePreprocessing.OR2009
namespace InteriorStep
export KempeClawFreeProofs.Protected.Source.OR2009.InteriorStep (symm)
end InteriorStep
namespace IntermediateReachable
export KempeClawFreeProofs.Protected.Source.OR2009.IntermediateReachable (symm)
end IntermediateReachable
end KempeClawFree.SourcePreprocessing.OR2009
