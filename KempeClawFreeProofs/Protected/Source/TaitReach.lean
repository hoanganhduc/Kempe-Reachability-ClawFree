import KempeClawFreeProofs.Protected.Source.TaitStates
import KempeClawFreeProofs.Protected.Source.Reduction

/-! # Canonical Orientations and Source Moves in the Tait Preprocessing -/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : Graph) (P : PortPairing X)

def up (x : X.Orientation) : (tGraph X P).Orientation
  | .inl e => x e
  | .inr (.inl (e, _)) => x e.1
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (_, i))) => qUp i

theorem localState_up_old (x : X.Orientation) (v : X.V) :
    (tGraph X P).localState (up X P x) (oldV X P v) = X.localState x v := by
  funext j
  simp only [Graph.localState, t_edgeAt_old, t_endAt_old]
  by_cases h : Mismatch X (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [oldSlotEdge, up, h, hb, oldE, pathE]

theorem up_isLegal (x : X.Orientation) (hx : X.IsLegal x) :
    (tGraph X P).IsLegal (up X P x) := by
  intro v
  rcases v with v | (⟨e, b⟩ | ⟨c, q⟩)
  · change IsLegalState (X.vertexType v)
      ((tGraph X P).localState (up X P x) (oldV X P v))
    rw [localState_up_old]
    exact hx v
  · change IsLegalState .or ((tGraph X P).localState (up X P x) (newV X P (e, b)))
    rw [localState_new]
    cases b <;> cases h : x e.1 <;> simp [IsLegalState, newState, up, h]
  · change IsLegalState .and ((tGraph X P).localState (up X P x) (coreV X P c q))
    rw [localState_core]
    cases q <;> simp [IsLegalState, coreState, up, qUp]

noncomputable def upConfiguration (x : X.LegalConfiguration) : (tGraph X P).LegalConfiguration :=
  ⟨up X P x.1, up_isLegal X P x.1 x.2⟩

noncomputable def downConfiguration (y : (tGraph X P).LegalConfiguration) : X.LegalConfiguration :=
  ⟨down X P y.1, down_isLegal X P y.1 y.2⟩

@[simp] theorem down_up (x : X.Orientation) : down X P (up X P x) = x := rfl

@[simp] theorem down_upConfiguration (x : X.LegalConfiguration) :
    downConfiguration X P (upConfiguration X P x) = x := Subtype.ext rfl

theorem down_reversal {x y : (tGraph X P).LegalConfiguration}
    (hxy : (tGraph X P).IsLegalReversal x y) :
    X.Reachable (downConfiguration X P x) (downConfiguration X P y) := by
  obtain ⟨f, hf, hrest⟩ := hxy
  rcases f with e | f
  · apply Relation.ReflTransGen.single
    refine ⟨e, hf, ?_⟩
    intro g hge
    exact hrest (.inl g) (fun h => hge (Sum.inl.inj h))
  · have heq : downConfiguration X P x = downConfiguration X P y := by
      apply Subtype.ext
      funext e
      exact (hrest (.inl e) (by simp)).symm
    rw [heq]
    exact Relation.ReflTransGen.refl

theorem up_reversal_matched {x y : X.LegalConfiguration} {e : X.E}
    (he : y.1 e = !(x.1 e)) (hrest : ∀ f, f ≠ e → y.1 f = x.1 f)
    (hm : ¬Mismatch X e) :
    (tGraph X P).IsLegalReversal (upConfiguration X P x) (upConfiguration X P y) := by
  refine ⟨oldE X P e, he, ?_⟩
  intro f hf
  rcases f with f | (⟨f, b⟩ | (g | ⟨c, i⟩))
  · exact hrest f (fun h => hf (congrArg Sum.inl h))
  · have hfe : f.1 ≠ e := by
      intro h
      exact hm (h ▸ f.2)
    exact hrest f.1 hfe
  · rfl
  · rfl

end KempeClawFreeProofs.Protected.Source.Tait
