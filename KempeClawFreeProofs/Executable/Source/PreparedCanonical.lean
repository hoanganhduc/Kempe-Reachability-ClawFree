import KempeClawFreeProofs.Executable.Source.PreparedEndpoints

namespace KempeClawFreeProofs.Executable.SourcePrepared

open KempeClawFree.Executable
open KempeClawFree.ProtectedSource
open KempeClawFreeProofs.Protected.Source

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)

theorem encode_eq_with_canonical (x : X.toGraphData.Orientation)
    (hx : (X.graph hX).IsLegal x.get) :
    encode X hX hloop x = encodeWith X hX hloop x
      (fun v => (OR2009.canonicalChoice (X.graph hX) ⟨x.get,hx⟩ v).1) := by
  unfold encode
  congr 1

theorem encode_legal (x : X.toGraphData.Orientation) (hx : (X.graph hX).IsLegal x.get) :
    ((compile X hX hloop).source.graph (valid X hX hloop)).IsLegal (encode X hX hloop x).get := by
  rw [encode_eq_with_canonical X hX hloop x hx]
  exact encodeWith_legal X hX hloop x hx (OR2009.canonicalChoice (X.graph hX) ⟨x.get,hx⟩)

theorem vectors_reachable_iff (x y : X.toGraphData.Orientation)
    (hx : (X.graph hX).IsLegal x.get) (hy : (X.graph hX).IsLegal y.get) :
    (X.graph hX).Reachable ⟨x.get,hx⟩ ⟨y.get,hy⟩ ↔
      ((compile X hX hloop).source.graph (valid X hX hloop)).Reachable
        ⟨(encode X hX hloop x).get,encode_legal X hX hloop x hx⟩
        ⟨(encode X hX hloop y).get,encode_legal X hX hloop y hy⟩ := by
  simpa only [encode_eq_with_canonical X hX hloop x hx,
    encode_eq_with_canonical X hX hloop y hy] using
    vectors_reachable_iff_with X hX hloop x y hx hy
      (OR2009.canonicalChoice (X.graph hX) ⟨x.get,hx⟩)
      (OR2009.canonicalChoice (X.graph hX) ⟨y.get,hy⟩)

end KempeClawFreeProofs.Executable.SourcePrepared
