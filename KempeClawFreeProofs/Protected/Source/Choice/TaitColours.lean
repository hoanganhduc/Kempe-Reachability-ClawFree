import KempeClawFree.SourceChoices
import KempeClawFreeProofs.Protected.Source.TaitColours

/-!
# Incidence Colors for a Given Coloring of the Light Edges

As in `Protected/Source/TaitColours.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice
open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State Colour slotWeight third)
open KempeClawFreeProofs.Protected.Source.Tait (LightEdge lightGraph weight_one_iff even_card_vertex)
variable (X : Graph) (χ : (lightGraph X).Coloring Colour)

export KempeClawFree.SourceChoices.Tait (lightAt)

theorem lightAt_eq {v w : X.V} {j l : Slot} (h : X.edgeAt v j = X.edgeAt w l) :
    lightAt X χ v j = lightAt X χ w l := by
  unfold lightAt
  simp only [h]

theorem lightAt_ne (hloop : X.Loopless) (v : X.V) (hv : X.vertexType v = .and) :
    lightAt X χ v 1 ≠ lightAt X χ v 2 := by
  have h1 : X.weight (X.edgeAt v 1) = 1 := by simp [hv, slotWeight]
  have h2 : X.weight (X.edgeAt v 2) = 1 := by simp [hv, slotWeight]
  simp only [lightAt, dite_eq_left h1, dite_eq_left h2]
  apply χ.valid
  refine ⟨?_, X.endAt v 1, X.endAt v 2, ?_⟩
  · intro h
    have he := congrArg Subtype.val h
    exact (by decide : (1 : Slot) ≠ 2) (X.edgeAt_injective hloop v he)
  · simp

export KempeClawFree.SourceChoices.Tait (colourAt)

theorem colourAt_injective (hloop : X.Loopless) (v : X.V) :
    Function.Injective (colourAt X χ v) := by
  cases hv : X.vertexType v
  · apply KempeClawFreeProofs.Source.slot_injective_of_ne
    · simpa [colourAt, hv] using KempeClawFreeProofs.Source.third_ne_left (lightAt X χ v 1) (lightAt X χ v 2)
    · simpa [colourAt, hv] using KempeClawFreeProofs.Source.third_ne_right (lightAt X χ v 1) (lightAt X χ v 2)
    · simpa [colourAt, hv] using lightAt_ne X χ hloop v hv
  · intro j l h
    simpa only [colourAt, hv] using h

noncomputable def colourEquiv (hloop : X.Loopless) (v : X.V) : Slot ≃ Colour :=
  Equiv.ofBijective (colourAt X χ v)
    ((colourAt_injective X χ hloop v).bijective_of_nat_card_le (by simp))

theorem colourAt_light {v : X.V} {j : Slot} (h : X.weight (X.edgeAt v j) = 1) :
    colourAt X χ v j = lightAt X χ v j := by
  rw [X.weight_edgeAt] at h
  obtain ⟨hv, hj⟩ := (weight_one_iff _ _).1 h
  fin_cases j
  · exact (hj rfl).elim
  · simp [colourAt, hv]
  · simp [colourAt, hv]

export KempeClawFree.SourceChoices.Tait (incColour)

export KempeClawFree.SourceChoices.Tait (Mismatch)

noncomputable instance (e : X.E) : Decidable (Mismatch X χ e) :=
  inferInstanceAs (Decidable (incColour X χ (e, false) ≠ incColour X χ (e, true)))

theorem mismatch_heavy {e : X.E} (he : Mismatch X χ e) : X.weight e = 2 := by
  have hw : X.weight e = 1 ∨ X.weight e = 2 :=
    KempeClawFreeProofs.Source.slotWeight_eq_one_or_two _ _
  rcases hw with hw | hw
  · exfalso
    apply he
    unfold incColour
    rw [colourAt_light X χ (by simpa using hw), colourAt_light X χ (by simpa using hw)]
    exact lightAt_eq X χ (by simp)
  · exact hw

export KempeClawFree.SourceChoices.Tait (MismatchEdge)
export KempeClawFree.SourceChoices.Tait (Port)

noncomputable instance : Fintype (MismatchEdge X χ) := Fintype.ofFinite _
noncomputable instance : DecidableEq (MismatchEdge X χ) := Classical.decEq _

export KempeClawFree.SourceChoices.Tait (portColour)

theorem incColour_flip {e : X.E} (he : ¬Mismatch X χ e) (b : Bool) :
    incColour X χ (e, !b) = incColour X χ (e, b) := by
  have h : incColour X χ (e, false) = incColour X χ (e, true) := Classical.not_not.mp he
  cases b
  · exact h.symm
  · exact h

theorem even_card_vertex : Even (Nat.card X.V) := by
  have h := X.two_mul_card_edge
  rw [even_iff_two_dvd]
  omega

end KempeClawFreeProofs.Protected.Source.TaitChoice
