import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Source.ViewShape
import KempeClawFreeProofs.Executable.Source.OR
import KempeClawFreeProofs.Executable.Source.Tait

namespace KempeClawFreeProofs.Executable.SourcePrepared

open KempeClawFree.Executable
open KempeClawFree.ProtectedSource
open KempeClawFreeProofs.Protected.Source

variable (X : SlottedSourceData) (hX : X.Valid)

local instance vertexDec : DecidableEq (X.graph hX).V := inferInstanceAs (DecidableEq (Fin X.n))
local instance edgeDec : DecidableEq (X.graph hX).E := inferInstanceAs (DecidableEq (Fin X.m))

local instance orVertexDec : DecidableEq (OR2009.graph (X.graph hX)).V :=
  inferInstanceAs (DecidableEq (OR2009.NewVertex (X.graph hX)))
local instance orEdgeDec : DecidableEq (OR2009.graph (X.graph hX)).E :=
  inferInstanceAs (DecidableEq (OR2009.NewEdge (X.graph hX)))

abbrev orData : SlottedSourceData :=
  @SourceOR.data (X.graph hX) (vertexDec X hX) (edgeDec X hX) (X.view hX)

theorem or_valid : (orData X hX).Valid := (SourceOR.view (X.view hX)).valid

theorem or_loopless (hloop : (X.graph hX).Loopless) :
    ((orData X hX).graph (or_valid X hX)).Loopless :=
  (SourceOR.view (X.view hX)).loopless (OR2009.loopless_graph (X.graph hX) hloop)

abbrev compile (hloop : (X.graph hX).Loopless) : PreparedSourceData :=
  SourceTait.compile (orData X hX) (or_valid X hX) (or_loopless X hX hloop)

def encodeWith (hloop : (X.graph hX).Loopless) (x : X.toGraphData.Orientation)
    (z : OR2009.OrVertex (X.graph hX) → OR2009.Interior) :
    (compile X hX hloop).source.toGraphData.Orientation :=
  SourceTait.encode (orData X hX) (or_valid X hX) (or_loopless X hX hloop)
    (SourceOR.encodeWith (X.view hX) x.get z)

def encode (hloop : (X.graph hX).Loopless) (x : X.toGraphData.Orientation) :
    (compile X hX hloop).source.toGraphData.Orientation :=
  encodeWith X hX hloop x (KempeClawFree.Executable.SourceOR.canonicalInterior (X.view hX) x.get)


local notation "Y" => orData X hX
local notation "hy" => or_valid X hX
local notation "Yg" => SlottedSourceData.graph (orData X hX) (or_valid X hX)
local notation "χ" => SourceLight.properColouring Y hy
local notation "P" h => SourcePairing.pairing Y hy (or_loopless X hX h)
local notation "OV" => SourceOR.view (X.view hX)
local notation "TV" h => SourceTait.view Y hy (or_loopless X hX h)

variable (hloop : (X.graph hX).Loopless)

local instance finalVertexDec : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
  SourceTait.vertexDec Y hy (or_loopless X hX hloop)
local instance finalEdgeDec : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
  SourceTait.edgeDec Y hy (or_loopless X hX hloop)


theorem valid : (compile X hX hloop).source.Valid := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).valid

noncomputable def tait : ((compile X hX hloop).source.graph (valid X hX hloop)).TaitColouring := by
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).tait (TaitChoice.suppliedTait Yg χ (P hloop) (or_loopless X hX hloop))

theorem tait_vector (e : Fin (compile X hX hloop).source.m) :
    (compile X hX hloop).tait.get e = tait X hX hloop e := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (KempeClawFree.Executable.Target.vector_get_ofFn _ e).trans
    (SourceTait.edgeColour_eq Y hy (or_loopless X hX hloop) _)

theorem loopless : ((compile X hX hloop).source.graph (valid X hX hloop)).Loopless := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).loopless (TaitChoice.loopless_tGraph Yg χ (P hloop) (or_loopless X hX hloop))

theorem connected (hconn : (X.graph hX).Connected) :
    ((compile X hX hloop).source.graph (valid X hX hloop)).Connected := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).connected (TaitChoice.connected_tGraph Yg χ (P hloop)
    ((OV).connected (OR2009.connected_graph (X.graph hX) hconn)))

theorem isProtected : ((compile X hX hloop).source.graph (valid X hX hloop)).Protected := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).isProtected (TaitChoice.protected_tGraph Yg χ (P hloop)
    ((OV).isProtected (OR2009.protected_graph (X.graph hX))))

theorem card_vertex_le : (compile X hX hloop).source.n ≤ 130 * X.n := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  have ht := TaitChoice.card_vertex_le Yg χ (P hloop)
  have ho := OR2009.card_vertex_le (X.graph hX)
  have he := (TV hloop).card_vertex
  have heo := (OV).card_vertex
  change Nat.card (Fin (compile X hX hloop).source.n) = _ at he
  rw [Nat.card_fin] at he
  change Nat.card (Fin (Y).n) = _ at heo
  rw [Nat.card_fin] at heo
  change Nat.card _ ≤ 10 * Nat.card (Fin (Y).n) at ht
  rw [Nat.card_fin] at ht
  change Nat.card _ ≤ 13 * Nat.card (Fin X.n) at ho
  rw [Nat.card_fin] at ho
  omega

noncomputable def encodeConfigurationWith (x : (X.graph hX).LegalConfiguration)
    (z : OR2009.IntermediateChoice (X.graph hX) x) :
    ((compile X hX hloop).source.graph (valid X hX hloop)).LegalConfiguration := by
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (TV hloop).encode (TaitChoice.upConfiguration Yg χ (P hloop)
    ((OV).encode (OR2009.upWith (X.graph hX) x z)))

noncomputable def decodeConfiguration
    (x : ((compile X hX hloop).source.graph (valid X hX hloop)).LegalConfiguration) :
    (X.graph hX).LegalConfiguration := by
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  letI : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact OR2009.down (X.graph hX) ((OV).decode
    (TaitChoice.downConfiguration Yg χ (P hloop) ((TV hloop).decode x)))

theorem reachable_iff_with (x y : (X.graph hX).LegalConfiguration)
    (z : OR2009.IntermediateChoice (X.graph hX) x)
    (w : OR2009.IntermediateChoice (X.graph hX) y) :
    (X.graph hX).Reachable x y ↔
      ((compile X hX hloop).source.graph (valid X hX hloop)).Reachable
        (encodeConfigurationWith X hX hloop x z) (encodeConfigurationWith X hX hloop y w) := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (OR2009.reachable_iff_with (X.graph hX) hloop x y z w).trans
    (((OV).reachable_iff _ _).trans
      ((TaitChoice.reachable_iff Yg χ (P hloop) (or_loopless X hX hloop) _ _).trans
        ((TV hloop).reachable_iff _ _)))

theorem reflect_reachability
    {x y : ((compile X hX hloop).source.graph (valid X hX hloop)).LegalConfiguration}
    (h : ((compile X hX hloop).source.graph (valid X hX hloop)).Reachable x y) :
    (X.graph hX).Reachable (decodeConfiguration X hX hloop x) (decodeConfiguration X hX hloop y) := by
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).V :=
    SourceTait.vertexDec Y hy (or_loopless X hX hloop)
  let : DecidableEq (TaitChoice.tGraph Yg χ (P hloop)).E :=
    SourceTait.edgeDec Y hy (or_loopless X hX hloop)
  exact (OR2009.reduction (X.graph hX) hloop).reachable_down
    ((OV).reduction.reachable_down
      ((TaitChoice.reduction Yg χ (P hloop) (or_loopless X hX hloop)).reachable_down
        ((TV hloop).reduction.reachable_down h)))

end KempeClawFreeProofs.Executable.SourcePrepared
