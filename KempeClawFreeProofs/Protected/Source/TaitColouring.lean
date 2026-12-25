import KempeClawFreeProofs.Protected.Source.TaitGraph

/-! # The Supplied Proper Tait Coloring of the Preprocessing Graph -/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFreeProofs.Source (Slot Colour third)

variable (X : Graph) (P : PortPairing X)

noncomputable def oldSlotEdge (v : X.V) (j : Slot) : TEdge X P :=
  if h : Mismatch X (X.edgeAt v j) then
    if X.endAt v j then pathE X P ⟨X.edgeAt v j, h⟩ true else oldE X P (X.edgeAt v j)
  else oldE X P (X.edgeAt v j)

@[simp] theorem t_edgeAt_old (v : X.V) (j : Slot) :
    (tGraph X P).edgeAt (oldV X P v) j = oldSlotEdge X P v j := by
  change (tIncInv X P (.inl v, j)).1 = _
  by_cases h : Mismatch X (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [tIncInv, oldSlotEdge, h, hb]

@[simp] theorem t_endAt_old (v : X.V) (j : Slot) :
    (tGraph X P).endAt (oldV X P v) j = X.endAt v j := by
  change (tIncInv X P (.inl v, j)).2 = _
  by_cases h : Mismatch X (X.edgeAt v j) <;> cases hb : X.endAt v j <;>
    simp [tIncInv, h, hb]

theorem incColour_at (v : X.V) (j : Slot) :
    incColour X (X.edgeAt v j, X.endAt v j) = colourAt X v j := by
  simp [incColour]

noncomputable def coreColour (c : P.Core) (i : Fin 5) : Colour :=
  match i with
  | 0 | 2 => PortPairing.colour X P c + 1
  | 1 | 3 => PortPairing.colour X P c + 2
  | 4 => PortPairing.colour X P c

noncomputable def edgeColour : TEdge X P → Colour
  | .inl e => incColour X (e, false)
  | .inr (.inl (e, false)) => third (incColour X (e.1, false)) (incColour X (e.1, true))
  | .inr (.inl (e, true)) => incColour X (e.1, true)
  | .inr (.inr (.inl g)) => portColour X g
  | .inr (.inr (.inr (c, i))) => coreColour X P c i

theorem old_slot_colour (v : X.V) (j : Slot) :
    edgeColour X P ((tGraph X P).edgeAt (oldV X P v) j) = colourAt X v j := by
  have hc := incColour_at X v j
  rw [t_edgeAt_old]
  by_cases h : Mismatch X (X.edgeAt v j)
  · cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, oldE, edgeColour] using hc
    · simpa [oldSlotEdge, h, hb, pathE, edgeColour] using hc
  · have he : incColour X (X.edgeAt v j, false) = incColour X (X.edgeAt v j, true) :=
      Classical.not_not.mp h
    cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, oldE, edgeColour] using hc
    · have h' := he.trans (by simpa [hb] using hc)
      simpa [oldSlotEdge, h, oldE, edgeColour] using h'

noncomputable def newColour (g : Port X) : Slot → Colour
  | 0 => incColour X (g.1.1, g.2)
  | 1 => third (incColour X (g.1.1, false)) (incColour X (g.1.1, true))
  | 2 => incColour X (g.1.1, !g.2)

theorem new_slot_colour (g : Port X) (j : Slot) :
    edgeColour X P ((tGraph X P).edgeAt (newV X P g) j) = newColour X g j := by
  rcases g with ⟨e, b⟩
  fin_cases j <;> cases b <;> rfl

theorem newColour_injective (g : Port X) : Function.Injective (newColour X g) := by
  rcases g with ⟨e, b⟩
  have he : incColour X (e.1, false) ≠ incColour X (e.1, true) := e.2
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
    edgeColour X P ((tGraph X P).edgeAt (coreV X P c q) j) =
      PortPairing.colour X P c + j := by
  cases q <;> fin_cases j <;>
    simp [Graph.edgeAt, tIncidence, tIncInv, coreV, coreE, portE, edgeColour,
      coreColour, PortPairing.colour_pair]

/-- Every edge receives one color, and all three colors occur at each vertex. -/
noncomputable def suppliedTait (hloop : X.Loopless) : (tGraph X P).TaitColouring where
  colour := edgeColour X P
  proper v := by
    rcases v with v | (g | ⟨c, q⟩)
    · intro j l h
      apply colourAt_injective X hloop v
      simpa only [← old_slot_colour X P v j, ← old_slot_colour X P v l] using h
    · intro j l h
      apply newColour_injective X g
      simpa only [← new_slot_colour X P g j, ← new_slot_colour X P g l] using h
    · intro j l h
      have h' : PortPairing.colour X P c + j = PortPairing.colour X P c + l := by
        simpa only [← core_slot_colour X P c q j, ← core_slot_colour X P c q l] using h
      exact add_left_cancel h'

theorem loopless_tGraph (hloop : X.Loopless) : (tGraph X P).Loopless :=
  (tGraph X P).loopless_of_tait (suppliedTait X P hloop)

end KempeClawFreeProofs.Protected.Source.Tait
