import KempeClawFree.Executable
import KempeClawFreeProofs.Protected.Source.Choice.TaitColours

namespace KempeClawFreeProofs.Executable.SourceLight

open KempeClawFree.Executable
open KempeClawFree.Executable.SourceLight

open KempeClawFree.ProtectedSource
open KempeClawFree.SourcePreprocessing.Tait (LightEdge lightGraph)
open KempeClawFreeProofs.Protected.Source.Tait (light_slot eq_otherLight)

private theorem available_ne_left_all : ∀ a b : Option Colour, ∀ c,
    a = some c → available a b ≠ c := by decide

private theorem available_ne_right_all : ∀ a b : Option Colour, ∀ c,
    b = some c → available a b ≠ c := by decide

theorem thirdColor_ne_left (a b : Colour) : thirdColor a b ≠ a :=
  available_ne_left_all _ _ _ rfl

theorem thirdColor_ne_right (a b : Colour) : thirdColor a b ≠ b :=
  available_ne_right_all _ _ _ rfl

private theorem missing_unique : ∀ a b c d : Colour,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

theorem thirdColor_eq_third (a b : Colour) (hne : a ≠ b) : thirdColor a b = third a b :=
  missing_unique a b _ _ hne (thirdColor_ne_left a b) (thirdColor_ne_right a b)
    (KempeClawFreeProofs.Source.third_ne_left a b) (KempeClawFreeProofs.Source.third_ne_right a b)

variable (X : SlottedSourceData)

theorem greedy_ne_previous (e f : Fin X.m) (b : Bool)
    (hw : (X.weight.get e).val = 0) (hn : neighbour X e b = f) (hlt : f.val < e.val) :
    greedy X e ≠ greedy X f := by
  rw [greedy]
  simp only [hw, ↓reduceIte]
  cases b
  · simp only [hn, dite_eq_left hlt]
    exact available_ne_left_all _ _ _ rfl
  · simp only [hn, dite_eq_left hlt]
    exact available_ne_right_all _ _ _ rfl

variable (hX : X.Valid)

theorem neighbour_of_adjacent (e f : LightEdge (X.graph hX)) (hne : e ≠ f)
    (b c : Bool) (hv : (X.graph hX).endV e.1 b = (X.graph hX).endV f.1 c) :
    neighbour X e.1 b = f.1 := by
  let G := X.graph hX
  have hj := (light_slot G e b).2
  have hl := (light_slot G f c).2
  have hs : G.endSlot f.1 c ≠ G.endSlot e.1 b := by
    intro hs
    exact hne (Subtype.ext (G.end_inj hv hs.symm).1)
  have hslot := eq_otherLight hj hl hs
  change G.edgeAt (G.endV e.1 b) (otherSlot (G.endSlot e.1 b)) = f.1
  change G.endSlot f.1 c = otherSlot (G.endSlot e.1 b) at hslot
  rw [← hslot,hv,G.edgeAt_endSlot]

theorem light_weight_zero (e : LightEdge (X.graph hX)) : (X.weight.get e.1).val = 0 := by
  have he := e.2
  have hw := hX.2.2 (e.1,false)
  change (X.graph hX).weight e.1 = X.toSourceData.edgeWeight e.1 at hw
  rw [he] at hw
  unfold SourceData.edgeWeight at hw
  omega

def properColouring : (lightGraph (X.graph hX)).Coloring Colour :=
  SimpleGraph.Coloring.mk (fun e => greedy X e.1) (by
    rintro e f ⟨hne,b,c,hv⟩
    have hev : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne (α := Fin X.m) hev with hlt | hgt
    · exact (greedy_ne_previous X f.1 e.1 c (light_weight_zero X hX f)
        (neighbour_of_adjacent X hX f e hne.symm c b hv.symm) hlt).symm
    · exact greedy_ne_previous X e.1 f.1 b (light_weight_zero X hX e)
        (neighbour_of_adjacent X hX e f hne b c hv) hgt)

theorem lightAt_eq_greedy (v : Fin X.n) (j : Slot)
    (hw : (X.graph hX).weight ((X.graph hX).edgeAt v j) = 1) :
    KempeClawFree.SourceChoices.Tait.lightAt (X.graph hX) (properColouring X hX) v j =
      greedy X (X.incidenceInv (v,j)).1 := by
  simp only [KempeClawFree.SourceChoices.Tait.lightAt, dite_eq_left hw]
  rfl

theorem colourAt_eq (hloop : (X.graph hX).Loopless) (v : Fin X.n) (j : Slot) :
    colourAt X v j = KempeClawFree.SourceChoices.Tait.colourAt
      (X.graph hX) (properColouring X hX) v j := by
  let G := X.graph hX
  cases hv : X.kind.get v with
  | or => simp [colourAt, KempeClawFree.SourceChoices.Tait.colourAt, hv]
  | and =>
    have hv' : G.vertexType v = .and := hv
    have h1 : G.weight (G.edgeAt v 1) = 1 := by rw [G.weight_edgeAt,hv']; rfl
    have h2 : G.weight (G.edgeAt v 2) = 1 := by rw [G.weight_edgeAt,hv']; rfl
    have hne := KempeClawFreeProofs.Protected.Source.TaitChoice.lightAt_ne
      G (properColouring X hX) hloop v hv'
    rw [lightAt_eq_greedy X hX v 1 h1, lightAt_eq_greedy X hX v 2 h2] at hne
    fin_cases j
    · simpa [colourAt, KempeClawFree.SourceChoices.Tait.colourAt, SlottedSourceData.graph, hv,
        lightAt_eq_greedy X hX v 1 h1, lightAt_eq_greedy X hX v 2 h2] using
        thirdColor_eq_third _ _ hne
    · simp [colourAt, KempeClawFree.SourceChoices.Tait.colourAt, SlottedSourceData.graph, hv,
        lightAt_eq_greedy X hX v 1 h1]
    · simp [colourAt, KempeClawFree.SourceChoices.Tait.colourAt, SlottedSourceData.graph, hv,
        lightAt_eq_greedy X hX v 2 h2]

theorem incColour_eq (hloop : (X.graph hX).Loopless) (p : Fin X.m × Bool) :
    incColour X p = KempeClawFree.SourceChoices.Tait.incColour
      (X.graph hX) (properColouring X hX) p := by
  exact colourAt_eq X hX hloop (X.incidence p).1 (X.incidence p).2

theorem mismatch_iff (hloop : (X.graph hX).Loopless) (e : Fin X.m) :
    mismatch X e = true ↔ KempeClawFree.SourceChoices.Tait.Mismatch
      (X.graph hX) (properColouring X hX) e := by
  simp [mismatch, incColour_eq X hX hloop, KempeClawFree.SourceChoices.Tait.Mismatch]

end KempeClawFreeProofs.Executable.SourceLight

namespace KempeClawFree.Executable.SourceLight
export KempeClawFreeProofs.Executable.SourceLight (thirdColor_ne_left thirdColor_ne_right thirdColor_eq_third greedy_ne_previous neighbour_of_adjacent light_weight_zero properColouring lightAt_eq_greedy colourAt_eq incColour_eq mismatch_iff)
end KempeClawFree.Executable.SourceLight
