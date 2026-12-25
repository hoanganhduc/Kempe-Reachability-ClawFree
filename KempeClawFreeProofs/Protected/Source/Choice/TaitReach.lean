import KempeClawFreeProofs.Protected.Source.Choice.TaitStates
import KempeClawFreeProofs.Protected.Source.Reduction

/-!
# Canonical Orientations and Source Moves in the Tait Preprocessing

As in `Protected/Source/TaitReach.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Protected.Source.Tait (QVertex qPort qInc qUp qNbr q_core)

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour) (P : PortPairing X χ)

def up (x : X.Orientation) : (tGraph X χ P).Orientation
  | .inl e => x e
  | .inr (.inl (e, _)) => x e.1
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (_, i))) => qUp i

theorem localState_up_old (x : X.Orientation) (v : X.V) :
    (tGraph X χ P).localState (up X χ P x) (oldV X χ P v) = X.localState x v := by
  funext j
  simp only [Graph.localState, t_edgeAt_old, t_endAt_old]
  by_cases h : Mismatch X χ (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [oldSlotEdge, up, h, hb, oldE, pathE]

theorem up_isLegal (x : X.Orientation) (hx : X.IsLegal x) :
    (tGraph X χ P).IsLegal (up X χ P x) := by
  intro v
  rcases v with v | (⟨e, b⟩ | ⟨c, q⟩)
  · change IsLegalState (X.vertexType v)
      ((tGraph X χ P).localState (up X χ P x) (oldV X χ P v))
    rw [localState_up_old]
    exact hx v
  · change IsLegalState .or ((tGraph X χ P).localState (up X χ P x) (newV X χ P (e, b)))
    rw [localState_new]
    cases b <;> cases h : x e.1 <;> simp [IsLegalState, newState, up, h]
  · change IsLegalState .and ((tGraph X χ P).localState (up X χ P x) (coreV X χ P c q))
    rw [localState_core]
    cases q <;> simp [IsLegalState, coreState, up, qUp]

noncomputable def upConfiguration (x : X.LegalConfiguration) : (tGraph X χ P).LegalConfiguration :=
  ⟨up X χ P x.1, up_isLegal X χ P x.1 x.2⟩

noncomputable def downConfiguration (y : (tGraph X χ P).LegalConfiguration) : X.LegalConfiguration :=
  ⟨down X χ P y.1, down_isLegal X χ P y.1 y.2⟩

@[simp] theorem down_up (x : X.Orientation) : down X χ P (up X χ P x) = x := rfl

@[simp] theorem down_upConfiguration (x : X.LegalConfiguration) :
    downConfiguration X χ P (upConfiguration X χ P x) = x := Subtype.ext rfl

theorem down_reversal {x y : (tGraph X χ P).LegalConfiguration}
    (hxy : (tGraph X χ P).IsLegalReversal x y) :
    X.Reachable (downConfiguration X χ P x) (downConfiguration X χ P y) := by
  obtain ⟨f, hf, hrest⟩ := hxy
  rcases f with e | f
  · apply Relation.ReflTransGen.single
    refine ⟨e, hf, ?_⟩
    intro g hge
    exact hrest (.inl g) (fun h => hge (Sum.inl.inj h))
  · have heq : downConfiguration X χ P x = downConfiguration X χ P y := by
      apply Subtype.ext
      funext e
      exact (hrest (.inl e) (by simp)).symm
    rw [heq]
    exact Relation.ReflTransGen.refl

theorem up_reversal_matched {x y : X.LegalConfiguration} {e : X.E}
    (he : y.1 e = !(x.1 e)) (hrest : ∀ f, f ≠ e → y.1 f = x.1 f)
    (hm : ¬Mismatch X χ e) :
    (tGraph X χ P).IsLegalReversal (upConfiguration X χ P x) (upConfiguration X χ P y) := by
  refine ⟨oldE X χ P e, he, ?_⟩
  intro f hf
  rcases f with f | (⟨f, b⟩ | (g | ⟨c, i⟩))
  · exact hrest f (fun h => hf (congrArg Sum.inl h))
  · have hfe : f.1 ≠ e := by
      intro h
      exact hm (h ▸ f.2)
    exact hrest f.1 hfe
  · rfl
  · rfl

end KempeClawFreeProofs.Protected.Source.TaitChoice
