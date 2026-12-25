import KempeClawFree.SourcePreprocessing

/-!
# Source Preprocessing With Specified Choices

The Tait preparation uses a specified coloring of the light-edge graph.
This lets the executable construction and its mathematical model use the same choices.
-/

namespace KempeClawFree.SourceChoices.Tait
open KempeClawFree.ProtectedSource
open KempeClawFree.SourcePreprocessing.Tait (LightEdge lightGraph)
variable (X : Graph) (χ : (lightGraph X).Coloring Colour)

noncomputable def lightAt (v : X.V) (j : Slot) : Colour :=
  if h : X.weight (X.edgeAt v j) = 1 then χ ⟨X.edgeAt v j, h⟩ else 0

noncomputable def colourAt (v : X.V) : Slot → Colour :=
  match X.vertexType v with
  | .or => fun j => j
  | .and => fun j => match j with
    | 0 => third (lightAt X χ v 1) (lightAt X χ v 2)
    | 1 => lightAt X χ v 1
    | 2 => lightAt X χ v 2

noncomputable def incColour (p : X.E × Bool) : Colour :=
  colourAt X χ (X.endV p.1 p.2) (X.endSlot p.1 p.2)

noncomputable def Mismatch (e : X.E) : Prop :=
  incColour X χ (e, false) ≠ incColour X χ (e, true)

abbrev MismatchEdge := {e : X.E // Mismatch X χ e}
abbrev Port := MismatchEdge X χ × Bool

noncomputable def portColour (p : Port X χ) : Colour :=
  incColour X χ (p.1.1, !p.2)

noncomputable instance (e : X.E) : Decidable (Mismatch X χ e) := Classical.propDecidable _
noncomputable instance : Fintype (MismatchEdge X χ) := Fintype.ofFinite _
noncomputable instance : DecidableEq (MismatchEdge X χ) := Classical.decEq _

end KempeClawFree.SourceChoices.Tait
