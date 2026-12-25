import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Source.LightColour
import KempeClawFreeProofs.Protected.Source.Choice.TaitPairing

namespace KempeClawFreeProofs.Executable.SourcePairing

open KempeClawFree.Executable
open KempeClawFree.Executable.SourcePairing

open KempeClawFree.ProtectedSource
open KempeClawFree.Executable.Target (Enumeration)

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)

abbrev Choice := KempeClawFreeProofs.Protected.Source.TaitChoice.Port
  (X.graph hX) (SourceLight.properColouring X hX)

def mismatchDec (e : Fin X.m) : Decidable (KempeClawFree.SourceChoices.Tait.Mismatch
    (X.graph hX) (SourceLight.properColouring X hX) e) :=
  decidable_of_iff (SourceLight.mismatch X e = true) (SourceLight.mismatch_iff X hX hloop e)

def ports : Enumeration (Choice X hX) :=
  (@Enumeration.subtype (Fin X.m) (Enumeration.fin X.m)
    (KempeClawFree.SourceChoices.Tait.Mismatch (X.graph hX) (SourceLight.properColouring X hX))
      (mismatchDec X hX hloop)).prod Enumeration.bool

def colour (p : Choice X hX) : Colour := SourceLight.portColour X (p.1.1,p.2)

include hloop in
theorem colour_eq (p : Choice X hX) : colour X hX p =
    KempeClawFree.SourceChoices.Tait.portColour (X.graph hX) (SourceLight.properColouring X hX) p :=
  SourceLight.incColour_eq X hX hloop (p.1.1,!p.2)

theorem fibre_even (c : Colour) :
    Even (fibre (ports X hX hloop) (colour X hX) c).values.length := by
  have he := KempeClawFreeProofs.Protected.Source.TaitChoice.free_parity
    (X.graph hX) (SourceLight.properColouring X hX) hloop c
  have hc := Nat.card_congr (fibre (ports X hX hloop) (colour X hX) c).equiv
  simp only [Nat.card_fin] at hc
  rw [hc]
  have hf : colour X hX = KempeClawFree.SourceChoices.Tait.portColour
      (X.graph hX) (SourceLight.properColouring X hX) := funext (colour_eq X hX hloop)
  simpa only [hf] using he

def pairing : KempeClawFreeProofs.Protected.Source.TaitChoice.PortPairing
    (X.graph hX) (SourceLight.properColouring X hX) where
  Core := Core (ports X hX hloop) (colour X hX)
  instFintype := (coreEnumeration (ports X hX hloop) (colour X hX)).fintype
  equiv := equiv (ports X hX hloop) (colour X hX) (fibre_even X hX hloop)
  same_colour c := by
    rw [← colour_eq X hX hloop, ← colour_eq X hX hloop]
    exact (inverse_colour _ _ _ c false).trans (inverse_colour _ _ _ c true).symm

end KempeClawFreeProofs.Executable.SourcePairing

namespace KempeClawFree.Executable.SourcePairing
export KempeClawFreeProofs.Executable.SourcePairing (Choice mismatchDec ports colour colour_eq fibre_even pairing)
end KempeClawFree.Executable.SourcePairing
