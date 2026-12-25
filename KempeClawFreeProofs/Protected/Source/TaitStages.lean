import KempeClawFreeProofs.Protected.Source.TaitReach

/-! # The Two Intermediate Orientations of a Reversed Three-Edge Path -/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : Graph) (P : PortPairing X)

noncomputable def erasedState (x : X.Orientation) (e : X.E) (v : X.V) : State :=
  fun j => if X.edgeAt v j = e then false else X.localState x v j

theorem erasedState_legal (hloop : X.Loopless) (x y : X.LegalConfiguration) (e : X.E)
    (hflip : y.1 e = !(x.1 e)) (hfix : ∀ f, f ≠ e → y.1 f = x.1 f) (v : X.V) :
    IsLegalState (X.vertexType v) (erasedState X x.1 e v) := by
  classical
  by_cases hex : ∃ j, X.edgeAt v j = e ∧ X.localState x.1 v j = true
  · obtain ⟨j₀, hj₀, hx₀⟩ := hex
    have hs : erasedState X x.1 e v = X.localState y.1 v := by
      funext j
      by_cases hj : X.edgeAt v j = e
      · have hjeq : j = j₀ := X.edgeAt_injective hloop v (hj.trans hj₀.symm)
        subst j
        have hxin := (X.localState_eq_true_iff x.1 v j₀).1 hx₀
        rw [hj₀] at hxin
        have hyfalse : X.localState y.1 v j₀ = false := by
          apply Bool.eq_false_iff.mpr
          intro hy
          have hyin := (X.localState_eq_true_iff y.1 v j₀).1 hy
          rw [hj₀, hflip, hxin] at hyin
          exact Bool.not_ne_self _ hyin
        simp [erasedState, hj₀, hyfalse]
      · have hxy := (X.localState_eq_iff y.1 x.1 v j).2 (hfix _ hj)
        simp [erasedState, hj, hxy]
    rw [hs]
    exact y.2 v
  · have hs : erasedState X x.1 e v = X.localState x.1 v := by
      funext j
      by_cases hj : X.edgeAt v j = e
      · have hxfalse : X.localState x.1 v j = false :=
          Bool.eq_false_iff.mpr (fun h => hex ⟨j, hj, h⟩)
        simp [erasedState, hj, hxfalse]
      · simp [erasedState, hj]
    rw [hs]
    exact x.2 v

/-- The active outer path edges point away from both old vertices. The middle
edge has the indicated orientation. All other edges have their canonical state. -/
noncomputable def bridge (x : X.Orientation) (e : MismatchEdge X) (b : Bool) :
    (tGraph X P).Orientation
  | .inl f => if f = e.1 then true else x f
  | .inr (.inl (f, s)) => if f = e then if s then false else b else x f.1
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (_, i))) => qUp i

theorem localState_bridge_old (x : X.Orientation) (e : MismatchEdge X) (b : Bool) (v : X.V) :
    (tGraph X P).localState (bridge X P x e b) (oldV X P v) = erasedState X x e.1 v := by
  funext j
  simp only [Graph.localState, t_edgeAt_old, t_endAt_old]
  by_cases he : X.edgeAt v j = e.1
  · have hm : Mismatch X (X.edgeAt v j) := he.symm ▸ e.2
    cases hb : X.endAt v j <;>
      simp [oldSlotEdge, e.2, hb, bridge, oldE, pathE, erasedState, he]
  · by_cases hm : Mismatch X (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
      simp [oldSlotEdge, hm, hb, bridge, oldE, pathE, erasedState, he, Subtype.ext_iff,
        Graph.localState]

theorem bridge_isLegal (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) (b : Bool) :
    (tGraph X P).IsLegal (bridge X P x.1 e b) := by
  intro v
  rcases v with v | (⟨f, s⟩ | ⟨c, q⟩)
  · change IsLegalState (X.vertexType v)
      ((tGraph X P).localState (bridge X P x.1 e b) (oldV X P v))
    rw [localState_bridge_old]
    exact erasedState_legal X hloop x y e.1 hflip hfix v
  · change IsLegalState .or ((tGraph X P).localState (bridge X P x.1 e b) (newV X P (f, s)))
    rw [localState_new]
    by_cases hfe : f = e
    · subst f
      cases s <;> simp [IsLegalState, newState, bridge]
    · have hfval : f.1 ≠ e.1 := fun h => hfe (Subtype.ext h)
      cases s <;> cases hx : x.1 f.1 <;>
        simp [IsLegalState, newState, bridge, hfe, hfval, hx]
  · change IsLegalState .and ((tGraph X P).localState (bridge X P x.1 e b) (coreV X P c q))
    rw [localState_core]
    cases q <;> simp [IsLegalState, coreState, bridge, qUp]

noncomputable def bridgeConfiguration (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) (b : Bool) : (tGraph X P).LegalConfiguration :=
  ⟨bridge X P x.1 e b, bridge_isLegal X P hloop x y e hflip hfix b⟩

theorem first_step (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) (hx : x.1 e.1 = false) :
    (tGraph X P).IsLegalReversal (upConfiguration X P x)
      (bridgeConfiguration X P hloop x y e hflip hfix false) := by
  refine ⟨oldE X P e.1, ?_, ?_⟩
  · simp [upConfiguration, bridgeConfiguration, up, bridge, oldE, hx]
  · intro f hf
    rcases f with f | (⟨f, s⟩ | (g | ⟨c, i⟩))
    · have hfe : f ≠ e.1 := fun h => hf (congrArg Sum.inl h)
      simp [upConfiguration, bridgeConfiguration, up, bridge, hfe]
    · by_cases hfe : f = e <;> cases s <;>
        simp [upConfiguration, bridgeConfiguration, up, bridge, hfe, hx]
    · rfl
    · rfl

theorem middle_step (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) :
    (tGraph X P).IsLegalReversal
      (bridgeConfiguration X P hloop x y e hflip hfix false)
      (bridgeConfiguration X P hloop x y e hflip hfix true) := by
  refine ⟨pathE X P e false, ?_, ?_⟩
  · simp [bridgeConfiguration, bridge, pathE]
  · intro f hf
    rcases f with f | (⟨f, s⟩ | (g | ⟨c, i⟩))
    · rfl
    · by_cases hfe : f = e
      · subst f
        cases s
        · exact (hf rfl).elim
        · rfl
      · simp [bridgeConfiguration, bridge, hfe]
    · rfl
    · rfl

theorem last_step (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) (hx : x.1 e.1 = false) :
    (tGraph X P).IsLegalReversal
      (bridgeConfiguration X P hloop x y e hflip hfix true) (upConfiguration X P y) := by
  have hy : y.1 e.1 = true := by simp [hx] at hflip; exact hflip
  refine ⟨pathE X P e true, ?_, ?_⟩
  · simp [upConfiguration, bridgeConfiguration, up, bridge, pathE, hy]
  · intro f hf
    rcases f with f | (⟨f, s⟩ | (g | ⟨c, i⟩))
    · by_cases hfe : f = e.1
      · simp [upConfiguration, bridgeConfiguration, up, bridge, hfe, hy]
      · simp [upConfiguration, bridgeConfiguration, up, bridge, hfe, hfix f hfe]
    · by_cases hfe : f = e
      · subst f
        cases s
        · simp [upConfiguration, bridgeConfiguration, up, bridge, hy]
        · exact (hf rfl).elim
      · have hfval : f.1 ≠ e.1 := fun h => hfe (Subtype.ext h)
        simp [upConfiguration, bridgeConfiguration, up, bridge, hfe, hfix _ hfval]
    · rfl
    · rfl

theorem up_reversal_mismatch_zero (hloop : X.Loopless) (x y : X.LegalConfiguration)
    (e : MismatchEdge X) (hflip : y.1 e.1 = !(x.1 e.1))
    (hfix : ∀ f, f ≠ e.1 → y.1 f = x.1 f) (hx : x.1 e.1 = false) :
    (tGraph X P).Reachable (upConfiguration X P x) (upConfiguration X P y) :=
  ((Relation.ReflTransGen.single (first_step X P hloop x y e hflip hfix hx)).tail
    (middle_step X P hloop x y e hflip hfix)).tail (last_step X P hloop x y e hflip hfix hx)

theorem up_reversal (hloop : X.Loopless) {x y : X.LegalConfiguration}
    (hxy : X.IsLegalReversal x y) :
    (tGraph X P).Reachable (upConfiguration X P x) (upConfiguration X P y) := by
  obtain ⟨e, he, hrest⟩ := hxy
  by_cases hm : Mismatch X e
  · by_cases hx : x.1 e = false
    · exact up_reversal_mismatch_zero X P hloop x y ⟨e, hm⟩ he hrest hx
    · have hy : y.1 e = false := by cases h : x.1 e <;> simp_all
      have he' : x.1 e = !(y.1 e) := by rw [he, Bool.not_not]
      exact Graph.Reachable.symm (tGraph X P)
        (up_reversal_mismatch_zero X P hloop y x ⟨e, hm⟩ he'
          (fun f hf => (hrest f hf).symm) hy)
  · exact Relation.ReflTransGen.single (up_reversal_matched X P he hrest hm)

/-- The Tait construction preserves reachability in both directions. -/
noncomputable def reduction (hloop : X.Loopless) : Reduction X (tGraph X P) where
  up := upConfiguration X P
  down := downConfiguration X P
  forward := up_reversal X P hloop
  backward := down_reversal X P
  recover x := by rw [down_upConfiguration]; exact Relation.ReflTransGen.refl

theorem reachable_iff (hloop : X.Loopless) (x y : X.LegalConfiguration) :
    X.Reachable x y ↔ (tGraph X P).Reachable (upConfiguration X P x) (upConfiguration X P y) :=
  (reduction X P hloop).reachable_iff x y

end KempeClawFreeProofs.Protected.Source.Tait
