import KempeClawFreeProofs.Executable.Source.Prepared

namespace KempeClawFreeProofs.Executable.SourcePrepared

open KempeClawFree.Executable
open KempeClawFree.ProtectedSource
open KempeClawFreeProofs.Protected.Source

private theorem get_ofFn_function {α : Type} {n : Nat} (f : Fin n → α) :
    (Vector.ofFn f).get = f := funext (fun i => KempeClawFree.Executable.Target.vector_get_ofFn f i)

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)

theorem encodeWith_eq (x : X.toGraphData.Orientation) (hx : (X.graph hX).IsLegal x.get)
    (z : OR2009.IntermediateChoice (X.graph hX) ⟨x.get,hx⟩) :
    (encodeConfigurationWith X hX hloop ⟨x.get,hx⟩ z).1 =
      (encodeWith X hX hloop x (fun v => (z v).1)).get := by
  funext e
  change Fin (SourceTait.edges (orData X hX) (or_valid X hX)
    (or_loopless X hX hloop)).values.length at e
  simp only [encodeConfigurationWith,SourceView.encode,encodeWith,SourceTait.encode,
    SourceOR.encodeWith,get_ofFn_function,
    TaitChoice.upConfiguration]
  rfl

theorem encodeWith_legal (x : X.toGraphData.Orientation) (hx : (X.graph hX).IsLegal x.get)
    (z : OR2009.IntermediateChoice (X.graph hX) ⟨x.get,hx⟩) :
    ((compile X hX hloop).source.graph (valid X hX hloop)).IsLegal
      (encodeWith X hX hloop x (fun v => (z v).1)).get := by
  rw [← encodeWith_eq X hX hloop x hx z]
  exact (encodeConfigurationWith X hX hloop ⟨x.get,hx⟩ z).2

theorem vectors_reachable_iff_with (x y : X.toGraphData.Orientation)
    (hx : (X.graph hX).IsLegal x.get) (hy : (X.graph hX).IsLegal y.get)
    (z : OR2009.IntermediateChoice (X.graph hX) ⟨x.get,hx⟩)
    (w : OR2009.IntermediateChoice (X.graph hX) ⟨y.get,hy⟩) :
    (X.graph hX).Reachable ⟨x.get,hx⟩ ⟨y.get,hy⟩ ↔
      ((compile X hX hloop).source.graph (valid X hX hloop)).Reachable
        ⟨(encodeWith X hX hloop x (fun v => (z v).1)).get,encodeWith_legal X hX hloop x hx z⟩
        ⟨(encodeWith X hX hloop y (fun v => (w v).1)).get,encodeWith_legal X hX hloop y hy w⟩ := by
  have ex : encodeConfigurationWith X hX hloop ⟨x.get,hx⟩ z =
      ⟨(encodeWith X hX hloop x (fun v => (z v).1)).get,encodeWith_legal X hX hloop x hx z⟩ :=
    Subtype.ext (encodeWith_eq X hX hloop x hx z)
  have ey : encodeConfigurationWith X hX hloop ⟨y.get,hy⟩ w =
      ⟨(encodeWith X hX hloop y (fun v => (w v).1)).get,encodeWith_legal X hX hloop y hy w⟩ :=
    Subtype.ext (encodeWith_eq X hX hloop y hy w)
  simpa only [ex,ey] using reachable_iff_with X hX hloop ⟨x.get,hx⟩ ⟨y.get,hy⟩ z w

end KempeClawFreeProofs.Executable.SourcePrepared
