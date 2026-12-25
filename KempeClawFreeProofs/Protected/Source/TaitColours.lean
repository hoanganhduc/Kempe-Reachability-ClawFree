import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.Reach
import KempeClawFreeProofs.Source.Colour

/-!
# Incidence Colors for a Loopless Multigraph Source

Distinct edges keep distinct names throughout the light-edge graph, also when they are parallel.
-/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State Colour slotWeight third)

variable (X : Graph)

export KempeClawFree.SourcePreprocessing.Tait (LightEdge)

noncomputable instance : Fintype (LightEdge X) := Fintype.ofFinite _
noncomputable instance : DecidableEq (LightEdge X) := Classical.decEq _

export KempeClawFree.SourcePreprocessing.Tait (lightGraph)

export KempeClawFree.SourcePreprocessing.Tait (otherLight)

theorem weight_one_iff (K : VertexType) (j : Slot) :
    slotWeight K j = 1 ↔ K = .and ∧ j ≠ 0 := by
  cases K <;> fin_cases j <;> simp [slotWeight]

theorem light_slot (e : LightEdge X) (b : Bool) :
    X.vertexType (X.endV e.1 b) = .and ∧ X.endSlot e.1 b ≠ 0 := by
  apply (weight_one_iff _ _).1
  rw [← X.weight_end, e.2]

theorem eq_otherLight {j l : Slot} (hj : j ≠ 0) (hl : l ≠ 0) (hne : l ≠ j) :
    l = otherLight j := by
  fin_cases j <;> fin_cases l <;> simp_all [otherLight]

theorem lightGraph_degree_le [DecidableRel (lightGraph X).Adj] (e : LightEdge X) :
    (lightGraph X).degree e ≤ 2 := by
  classical
  let S : Finset X.E :=
    {X.edgeAt (X.endV e.1 false) (otherLight (X.endSlot e.1 false)),
      X.edgeAt (X.endV e.1 true) (otherLight (X.endSlot e.1 true))}
  have key : ∀ f ∈ (lightGraph X).neighborFinset e, f.1 ∈ S := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨hne, b, c, hv⟩ := hf
    have hj := (light_slot X e b).2
    have hl := (light_slot X f c).2
    have hslots : X.endSlot f.1 c ≠ X.endSlot e.1 b := by
      intro hs
      exact hne (Subtype.ext (X.end_inj hv hs.symm).1)
    have hs := eq_otherLight hj hl hslots
    have hed : f.1 = X.edgeAt (X.endV e.1 b) (otherLight (X.endSlot e.1 b)) := by
      rw [← hs, hv, X.edgeAt_endSlot]
    rw [hed]
    cases b <;> simp [S]
  calc (lightGraph X).degree e = ((lightGraph X).neighborFinset e).card :=
      ((lightGraph X).card_neighborFinset_eq_degree e).symm
    _ ≤ S.card := Finset.card_le_card_of_injOn Subtype.val
      (fun f hf => Finset.mem_coe.mpr (key f (Finset.mem_coe.mp hf)))
      Subtype.val_injective.injOn
    _ ≤ 2 := Finset.card_le_two

export KempeClawFree.SourcePreprocessing.Tait (lightColouring)

export KempeClawFree.SourcePreprocessing.Tait (lightAt)

theorem lightAt_eq {v w : X.V} {j l : Slot} (h : X.edgeAt v j = X.edgeAt w l) :
    lightAt X v j = lightAt X w l := by
  unfold lightAt
  simp only [h]

theorem lightAt_ne (hloop : X.Loopless) (v : X.V) (hv : X.vertexType v = .and) :
    lightAt X v 1 ≠ lightAt X v 2 := by
  have h1 : X.weight (X.edgeAt v 1) = 1 := by simp [hv, slotWeight]
  have h2 : X.weight (X.edgeAt v 2) = 1 := by simp [hv, slotWeight]
  simp only [lightAt, dite_eq_left h1, dite_eq_left h2]
  apply (lightColouring X).valid
  refine ⟨?_, X.endAt v 1, X.endAt v 2, ?_⟩
  · intro h
    have he := congrArg Subtype.val h
    exact (by decide : (1 : Slot) ≠ 2) (X.edgeAt_injective hloop v he)
  · simp

export KempeClawFree.SourcePreprocessing.Tait (colourAt)

theorem colourAt_injective (hloop : X.Loopless) (v : X.V) :
    Function.Injective (colourAt X v) := by
  cases hv : X.vertexType v
  · apply KempeClawFreeProofs.Source.slot_injective_of_ne
    · simpa [colourAt, hv] using KempeClawFreeProofs.Source.third_ne_left (lightAt X v 1) (lightAt X v 2)
    · simpa [colourAt, hv] using KempeClawFreeProofs.Source.third_ne_right (lightAt X v 1) (lightAt X v 2)
    · simpa [colourAt, hv] using lightAt_ne X hloop v hv
  · intro j l h
    simpa only [colourAt, hv] using h

noncomputable def colourEquiv (hloop : X.Loopless) (v : X.V) : Slot ≃ Colour :=
  Equiv.ofBijective (colourAt X v)
    ((colourAt_injective X hloop v).bijective_of_nat_card_le (by simp))

theorem colourAt_light {v : X.V} {j : Slot} (h : X.weight (X.edgeAt v j) = 1) :
    colourAt X v j = lightAt X v j := by
  rw [X.weight_edgeAt] at h
  obtain ⟨hv, hj⟩ := (weight_one_iff _ _).1 h
  fin_cases j
  · exact (hj rfl).elim
  · simp [colourAt, hv]
  · simp [colourAt, hv]

export KempeClawFree.SourcePreprocessing.Tait (incColour)

export KempeClawFree.SourcePreprocessing.Tait (Mismatch)

noncomputable instance (e : X.E) : Decidable (Mismatch X e) :=
  inferInstanceAs (Decidable (incColour X (e, false) ≠ incColour X (e, true)))

theorem mismatch_heavy {e : X.E} (he : Mismatch X e) : X.weight e = 2 := by
  have hw : X.weight e = 1 ∨ X.weight e = 2 :=
    KempeClawFreeProofs.Source.slotWeight_eq_one_or_two _ _
  rcases hw with hw | hw
  · exfalso
    apply he
    unfold incColour
    rw [colourAt_light X (by simpa using hw), colourAt_light X (by simpa using hw)]
    exact lightAt_eq X (by simp)
  · exact hw

export KempeClawFree.SourcePreprocessing.Tait (MismatchEdge)
export KempeClawFree.SourcePreprocessing.Tait (Port)

noncomputable instance : Fintype (MismatchEdge X) := Fintype.ofFinite _
noncomputable instance : DecidableEq (MismatchEdge X) := Classical.decEq _

export KempeClawFree.SourcePreprocessing.Tait (portColour)

theorem incColour_flip {e : X.E} (he : ¬Mismatch X e) (b : Bool) :
    incColour X (e, !b) = incColour X (e, b) := by
  have h : incColour X (e, false) = incColour X (e, true) := Classical.not_not.mp he
  cases b
  · exact h.symm
  · exact h

theorem even_card_vertex : Even (Nat.card X.V) := by
  have h := X.two_mul_card_edge
  rw [even_iff_two_dvd]
  omega

end KempeClawFreeProofs.Protected.Source.Tait
