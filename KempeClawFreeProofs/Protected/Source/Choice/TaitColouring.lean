import KempeClawFreeProofs.Protected.Source.Choice.TaitGraph

/-!
# The Supplied Proper Tait Coloring of the Preprocessing Graph

As in `Protected/Source/TaitColouring.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Protected.Source.Tait (QVertex qPort qInc qUp qNbr q_core)

open KempeClawFreeProofs.Source (Slot Colour third)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour) (P : PortPairing X χ)

noncomputable def oldSlotEdge (v : X.V) (j : Slot) : TEdge X χ P :=
  if h : Mismatch X χ (X.edgeAt v j) then
    if X.endAt v j then pathE X χ P ⟨X.edgeAt v j, h⟩ true else oldE X χ P (X.edgeAt v j)
  else oldE X χ P (X.edgeAt v j)

@[simp] theorem t_edgeAt_old (v : X.V) (j : Slot) :
    (tGraph X χ P).edgeAt (oldV X χ P v) j = oldSlotEdge X χ P v j := by
  change (tIncInv X χ P (.inl v, j)).1 = _
  by_cases h : Mismatch X χ (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [tIncInv, oldSlotEdge, h, hb]

@[simp] theorem t_endAt_old (v : X.V) (j : Slot) :
    (tGraph X χ P).endAt (oldV X χ P v) j = X.endAt v j := by
  change (tIncInv X χ P (.inl v, j)).2 = _
  by_cases h : Mismatch X χ (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [tIncInv, h, hb]

theorem incColour_at (v : X.V) (j : Slot) :
    incColour X χ (X.edgeAt v j, X.endAt v j) = colourAt X χ v j := by
  simp [incColour]

noncomputable def coreColour (c : P.Core) (i : Fin 5) : Colour :=
  match i with
  | 0 | 2 => PortPairing.colour X χ P c + 1
  | 1 | 3 => PortPairing.colour X χ P c + 2
  | 4 => PortPairing.colour X χ P c

noncomputable def edgeColour : TEdge X χ P → Colour
  | .inl e => incColour X χ (e, false)
  | .inr (.inl (e, false)) => third (incColour X χ (e.1, false)) (incColour X χ (e.1, true))
  | .inr (.inl (e, true)) => incColour X χ (e.1, true)
  | .inr (.inr (.inl g)) => portColour X χ g
  | .inr (.inr (.inr (c, i))) => coreColour X χ P c i

theorem old_slot_colour (v : X.V) (j : Slot) :
    edgeColour X χ P ((tGraph X χ P).edgeAt (oldV X χ P v) j) = colourAt X χ v j := by
  have hc := incColour_at X χ v j
  rw [t_edgeAt_old]
  by_cases h : Mismatch X χ (X.edgeAt v j)
  · cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, oldE, edgeColour] using hc
    · simpa [oldSlotEdge, h, hb, pathE, edgeColour] using hc
  · have he : incColour X χ (X.edgeAt v j, false) = incColour X χ (X.edgeAt v j, true) :=
      Classical.not_not.mp h
    cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, oldE, edgeColour] using hc
    · have h' := he.trans (by simpa [hb] using hc)
      simpa [oldSlotEdge, h, oldE, edgeColour] using h'

noncomputable def newColour (g : Port X χ) : Slot → Colour
  | 0 => incColour X χ (g.1.1, g.2)
  | 1 => third (incColour X χ (g.1.1, false)) (incColour X χ (g.1.1, true))
  | 2 => incColour X χ (g.1.1, !g.2)

theorem new_slot_colour (g : Port X χ) (j : Slot) :
    edgeColour X χ P ((tGraph X χ P).edgeAt (newV X χ P g) j) = newColour X χ g j := by
  rcases g with ⟨e, b⟩
  fin_cases j <;> cases b <;> rfl

theorem newColour_injective (g : Port X χ) : Function.Injective (newColour X χ g) := by
  rcases g with ⟨e, b⟩
  have he : incColour X χ (e.1, false) ≠ incColour X χ (e.1, true) := e.2
  cases b
  · apply KempeClawFreeProofs.Source.slot_injective_of_ne
    · exact (KempeClawFreeProofs.Source.third_ne_left _ _).symm
    · exact he
    · exact KempeClawFreeProofs.Source.third_ne_right _ _
  · apply KempeClawFreeProofs.Source.slot_injective_of_ne
    · exact (KempeClawFreeProofs.Source.third_ne_right _ _).symm
    · exact he.symm
    · exact KempeClawFreeProofs.Source.third_ne_left _ _

theorem core_slot_colour (c : P.Core) (q : QVertex) (j : Slot) :
    edgeColour X χ P ((tGraph X χ P).edgeAt (coreV X χ P c q) j) =
      PortPairing.colour X χ P c + j := by
  cases q <;> fin_cases j <;>
    simp [Graph.edgeAt, tIncidence, tIncInv, coreV, coreE, portE, edgeColour,
      coreColour, PortPairing.colour_pair]

/-- Every edge receives one color, and all three colors occur at each vertex. -/
noncomputable def suppliedTait (hloop : X.Loopless) : (tGraph X χ P).TaitColouring where
  colour := edgeColour X χ P
  proper v := by
    rcases v with v | (g | ⟨c, q⟩)
    · intro j l h
      apply colourAt_injective X χ hloop v
      simpa only [← old_slot_colour X χ P v j, ← old_slot_colour X χ P v l] using h
    · intro j l h
      apply newColour_injective X χ g
      simpa only [← new_slot_colour X χ P g j, ← new_slot_colour X χ P g l] using h
    · intro j l h
      have h' : PortPairing.colour X χ P c + j = PortPairing.colour X χ P c + l := by
        simpa only [← core_slot_colour X χ P c q j, ← core_slot_colour X χ P c q l] using h
      exact add_left_cancel h'

theorem loopless_tGraph (hloop : X.Loopless) : (tGraph X χ P).Loopless :=
  (tGraph X χ P).loopless_of_tait (suppliedTait X χ P hloop)

end KempeClawFreeProofs.Protected.Source.TaitChoice
