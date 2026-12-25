import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Source.View
import KempeClawFreeProofs.Protected.Source.OR2009

namespace KempeClawFreeProofs.Executable.SourceOR

open KempeClawFree.Executable
open KempeClawFree.Executable.SourceOR

open KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic
open KempeClawFree.SourcePreprocessing

variable {G : Graph} [DecidableEq G.V] [DecidableEq G.E] (D : SourceView G)

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem oldInc_eq (v : G.V) (j : Slot) :
    oldInc D v j = OR2009.oldInc G v j := by
  simp only [oldInc, OR2009.oldInc, D.kind_eq]

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem inc_eq (p : OR2009.NewEdge G × Bool) :
    inc D p = (OR2009.graph G).incidence p := by
  rcases p with ⟨e | ⟨v,e⟩, b⟩
  · simp only [inc, oldInc_eq, D.inc_eq]
    rfl
  · rfl

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem slotAt_eq (p : OR2009.NewVertex G × Slot) :
    slotAt D p = (OR2009.graph G).incidence.symm p := by
  rcases p with ⟨v | ⟨v,q⟩,j⟩
  · simp only [slotAt, D.slotAt_eq]
    rfl
  · simp only [slotAt, D.slotAt_eq]
    rfl

@[macro_inline] abbrev view : SourceView (OR2009.graph G) where
  vertices := vertices D
  edges := edges D
  kind := kind
  kind_eq _ := rfl
  inc := inc D
  inc_eq := inc_eq D
  slotAt := slotAt D
  slotAt_eq := slotAt_eq D

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem boundary_eq (x : G.Orientation) (v : G.V) :
    boundary D x v = G.localState x v := by
  funext j
  simp [boundary,D.slotAt_eq,Graph.localState,Graph.edgeAt,Graph.endAt]
  rfl

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem assemble_eq (x : G.Orientation) (z : OR2009.OrVertex G → OR2009.Interior) :
    assemble x z = OR2009.assemble G x (fun v => OR2009.complete (z v)) := rfl

omit [DecidableEq G.V] [DecidableEq G.E] in
theorem canonical_eq (x : G.Orientation) (v : OR2009.OrVertex G) :
    canonicalInterior D x v = OR2009.canonical (G.localState x v.1) := by
  rw [canonicalInterior,boundary_eq]


abbrev data : SlottedSourceData :=
  serializeSource (vertices D) (edges D) kind (inc D) (slotAt D)

theorem data_eq_view : data D = (view D).data := rfl

def encodeWith (x : G.Orientation) (z : OR2009.OrVertex G → OR2009.Interior) :
    (data D).toGraphData.Orientation :=
  Vector.ofFn fun e => assemble x z ((edges D).equiv e)

def encode (x : G.Orientation) : (data D).toGraphData.Orientation :=
  encodeWith D x (canonicalInterior D x)

end KempeClawFreeProofs.Executable.SourceOR

namespace KempeClawFree.Executable.SourceOR
export KempeClawFreeProofs.Executable.SourceOR (oldInc_eq inc_eq slotAt_eq view boundary_eq assemble_eq canonical_eq data data_eq_view encodeWith encode)
end KempeClawFree.Executable.SourceOR
