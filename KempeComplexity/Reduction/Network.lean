import KempeComplexity.Reduction.Glue
import KempeClawFreeProofs.Executable.Target.Prepared

/-!
# The gadget network on flat data

For a prepared source (a `SlottedSourceData` with its validity, looplessness and protection),
the executable network (`KempeClawFree.Executable.Target.Prepared.network`) glues one gate gadget
and one triangle gadget per vertex and a wire of two or three negators per edge (`Network.view`).
This file computes the same table from flat data:

* `FlatS` and `flatS`: flat slotted source data;
* `Tables` and `tables hk`: the flat tables of the four gadgets and the positions of the edges at
  which they are glued, constants for a fixed number `k` of colors;
* `fComps`, `fPairs` and `fNetwork`: the components, the pairs and the glued table.

`flatM_network` proves that `fNetwork` agrees with the executable network.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.ProtectedGates.Gates (PairData input output triangle pendant)

/-! ## More enumerations -/

namespace Enum

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem sum_values (A : Enumeration α) (B : Enumeration β) :
    (A.sum B).values = A.values.map Sum.inl ++ B.values.map Sum.inr := by
  refine ofList_values _ ?_
  rw [List.nodup_append]
  refine ⟨A.nodup.map Sum.inl_injective, B.nodup.map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr hxy

theorem prod_values (A : Enumeration α) (B : Enumeration β) :
    (A.prod B).values = A.values.flatMap fun a => B.values.map fun b => (a, b) := by
  refine ofList_values _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => B.nodup.map fun b b' h => (Prod.mk.inj h).2, ?_⟩
  refine A.nodup.imp fun {a a'} haa => ?_
  intro x hx hy
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b', -, hb'⟩ := List.mem_map.mp hy
  exact haa (congrArg Prod.fst hb').symm

theorem bool_values : Enumeration.bool.values = [false, true] := by decide

theorem fin_values (n : ℕ) : (Enumeration.fin n).values = List.finRange n := rfl

theorem idxOf_finRange {n : ℕ} (z : Fin n) : (List.finRange n).idxOf z = z.val := by
  simp

end Enum

/-! ## Flat slotted sources -/

/-- Flat slotted source data: the vertex count, the edge ends, the kinds (`true` for OR), the
weights, the slots of the two ends of each edge, and for each vertex the edges at its three
slots. -/
abbrev FlatS := ℕ × List (ℕ × ℕ) × List Bool × List ℕ × List (ℕ × ℕ) × List (List (ℕ × Bool))

def FlatS.n (S : FlatS) : ℕ := S.1
def FlatS.ends (S : FlatS) : List (ℕ × ℕ) := S.2.1
def FlatS.kinds (S : FlatS) : List Bool := S.2.2.1
def FlatS.weights (S : FlatS) : List ℕ := S.2.2.2.1
def FlatS.slots (S : FlatS) : List (ℕ × ℕ) := S.2.2.2.2.1
def FlatS.slotAt (S : FlatS) : List (List (ℕ × Bool)) := S.2.2.2.2.2

/-- The flat data of a slotted source. -/
def flatS (X : SlottedSourceData) : FlatS :=
  (X.n, (List.finRange X.m).map (fun e => ((X.ends.get e).1.val, (X.ends.get e).2.val)),
    (List.finRange X.n).map (fun v => decide (X.kind.get v = .or)),
    (List.finRange X.m).map (fun e => (X.weight.get e).val),
    (List.finRange X.m).map (fun e => ((X.slots.get e).1.val, (X.slots.get e).2.val)),
    (List.finRange X.n).map (fun v => (List.finRange 3).map (fun j =>
      (((X.slotAt.get v).get j).1.val, ((X.slotAt.get v).get j).2))))

/-- The end of edge `f` on side `e`. -/
def fEndV (S : FlatS) (f : ℕ) (e : Bool) : ℕ :=
  if e then (S.ends.getD f (0, 0)).2 else (S.ends.getD f (0, 0)).1

/-- The slot of edge `f` at its end on side `e`. -/
def fEndSlot (S : FlatS) (f : ℕ) (e : Bool) : ℕ :=
  if e then (S.slots.getD f (0, 0)).2 else (S.slots.getD f (0, 0)).1

/-- The kind of vertex `v` (`true` for OR). -/
def fKind (S : FlatS) (v : ℕ) : Bool := S.kinds.getD v false

/-- `Protected.Gates.pBit`: the slot is an input of an AND vertex. -/
def fPBit (t : Bool) (j : ℕ) : Bool := !t && (j == 0 || j == 1)

/-- The number of negators on the wire of edge `f` (`wireLength`). -/
def fWl (S : FlatS) (f : ℕ) : ℕ :=
  if fPBit (fKind S (fEndV S f false)) (fEndSlot S f false) ==
      fPBit (fKind S (fEndV S f true)) (fEndSlot S f true) then 3 else 2

/-- The position of the first negator of the wire of edge `f` among the components. -/
def fWireOff (S : FlatS) (f : ℕ) : ℕ := 2 * S.n + ((List.range f).map (fWl S)).sum

/-! ## The gadget tables -/

/-- Flat gadget tables for a fixed number of colors: the four gadgets, and the positions of the
input, output and residual edges of a negator, of the slot edges of a gate (by slot, then side),
and of the pendant edges of a triangle (by slot, then index). -/
structure Tables where
  gAnd : ℕ × List (ℕ × ℕ × Bool)
  gOr : ℕ × List (ℕ × ℕ × Bool)
  tri : ℕ × List (ℕ × ℕ × Bool)
  neg : ℕ × List (ℕ × ℕ × Bool)
  inI : List ℕ
  outI : List ℕ
  resI : List ℕ
  slotAnd : List (List ℕ)
  slotOr : List (List ℕ)
  pendI : List (List ℕ)

section Tables

variable {k : ℕ} (hk : 3 ≤ k)

/-- The gadget tables computed by the executable gadgets. -/
noncomputable def tables : Tables where
  gAnd := flatM (Gadgets.gateView hk .and).data
  gOr := flatM (Gadgets.gateView hk .or).data
  tri := flatM (Gadgets.triangleView k).data
  neg := flatM (Gadgets.negatorView k).data
  inI := [false, true].map fun b => (Gadgets.negatorView k).edges.values.idxOf (input hk b)
  outI := [false, true].map fun b => (Gadgets.negatorView k).edges.values.idxOf (output hk b)
  resI := (List.finRange (k - 2)).map fun m =>
    (Gadgets.negatorView k).edges.values.idxOf (KempeClawFree.Negators.Negator.residual m)
  slotAnd := (List.finRange 3).map fun j => [false, true].map fun b =>
    (Gadgets.gateView hk .and).edges.values.idxOf (Gadgets.slot hk .and j b)
  slotOr := (List.finRange 3).map fun j => [false, true].map fun b =>
    (Gadgets.gateView hk .or).edges.values.idxOf (Gadgets.slot hk .or j b)
  pendI := (List.finRange 3).map fun j => (List.finRange (k - 2)).map fun m =>
    (Gadgets.triangleView k).edges.values.idxOf (pendant j m)

end Tables

/-! ## The flat network -/

/-- `0` for `false` and `1` for `true`. -/
def bi (b : Bool) : ℕ := if b then 1 else 0

/-- The components: a gate per vertex, a triangle per vertex, and the negators of the wires. -/
def fComps (T : Tables) (S : FlatS) : List (ℕ × List (ℕ × ℕ × Bool)) :=
  (List.range S.n).map (fun z => if fKind S z then T.gOr else T.gAnd) ++
    (List.range S.n).map (fun _ => T.tri) ++
    (List.range S.ends.length).flatMap fun f => List.replicate (fWl S f) T.neg

/-- The pairs of the network (`Network.pairEnum`), as positions of the dropped and the naming
edge. -/
def fPairs (k : ℕ) (T : Tables) (S : FlatS) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range S.ends.length).flatMap fun f =>
    ((List.range (fWl S f - 1)).flatMap fun i => [false, true].map fun b =>
      ((fWireOff S f + (i + 1), T.inI.getD (bi b) 0), (fWireOff S f + i, T.outI.getD (bi b) 0))) ++
    (([false, true].flatMap fun e => [false, true].map fun b =>
      ((fWireOff S f + (if e then fWl S f - 1 else 0),
          if e then T.outI.getD (bi b) 0 else T.inI.getD (bi b) 0),
        (fEndV S f e, ((if fKind S (fEndV S f e) then T.slotOr else T.slotAnd).getD
          (fEndSlot S f e) []).getD (bi b) 0))) ++
    ([false, true].flatMap fun e => (List.range (k - 2)).map fun m =>
      ((fWireOff S f + (if e then fWl S f - 1 else 0), T.resI.getD m 0),
        (S.n + fEndV S f e, (T.pendI.getD (fEndSlot S f e) []).getD m 0))))

/-- The flat network. -/
def fNetwork (k : ℕ) (T : Tables) (S : FlatS) : ℕ × List (ℕ × ℕ × Bool) :=
  fGlue (fComps T S) (fPairs k T S)

/-! ## Removing the cast in `Network.view` -/

theorem serialize_cast {F F' : Multipole} (h : F = F') (D : MultipoleView F)
    [i1 : DecidableEq F.Vertex] [i2 : DecidableEq F.Edge]
    [j1 : DecidableEq F'.Vertex] [j2 : DecidableEq F'.Edge] :
    @serializeMultipole _ _ j1 j2 (h ▸ D).vertices (h ▸ D).edges (h ▸ D).ends =
      @serializeMultipole _ _ i1 i2 D.vertices D.edges D.ends := by
  subst h
  congr

section Network

variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : ℕ} (hk : 3 ≤ k)

theorem flatM_network :
    flatM (Compiler.network I V E hk) =
      fGlue (flatComps (Network.components I V E) (Network.componentView I hk))
        (flatPairs (Network.components I V E) (Network.componentView I hk)
          (Network.pairView I E hk)) := by
  rw [← @flatM_glueView _ _ (Network.components I V E).fintype]
  unfold Compiler.network Network.view
  dsimp only
  rw [serialize_cast]
  rfl

end Network

/-! ## The network of any enumerated input -/

theorem fPBit_eq (t : KempeClawFree.ConstraintLogic.VertexType) (j : KempeClawFree.ProtectedSource.Slot) :
    fPBit (decide (t = .or)) j.val = KempeClawFree.ProtectedGates.Protected.Gates.pBit t j := by
  cases t <;> fin_cases j <;> rfl

section Generic

variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : ℕ} (hk : 3 ≤ k) (S : FlatS)

/-- The flat source `S` lists the input `I` in the orders of `V` and `E`. -/
structure Lists : Prop where
  n : S.n = V.values.length
  ends : S.ends = E.values.map fun f =>
    (V.values.idxOf (I.endV f false), V.values.idxOf (I.endV f true))
  kinds : S.kinds = V.values.map fun v => decide (I.X.vertexType v = .or)
  slots : S.slots = E.values.map fun f => ((I.endSlot f false).val, (I.endSlot f true).val)

variable {I V E S}

theorem Lists.fEndV (h : Lists I V E S) (f : I.X.E) (b : Bool) :
    fEndV S (E.values.idxOf f) b = V.values.idxOf (I.endV f b) := by
  rw [KempeComplexity.Reduction.fEndV, h.ends,
    List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt E f), List.getElem_map,
    Enum.getElem_idxOf]
  cases b <;> rfl

theorem Lists.fEndSlot (h : Lists I V E S) (f : I.X.E) (b : Bool) :
    fEndSlot S (E.values.idxOf f) b = (I.endSlot f b).val := by
  rw [KempeComplexity.Reduction.fEndSlot, h.slots,
    List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt E f), List.getElem_map,
    Enum.getElem_idxOf]
  cases b <;> rfl

omit [DecidableEq I.X.E] in
theorem Lists.fKind (h : Lists I V E S) (v : I.X.V) :
    fKind S (V.values.idxOf v) = decide (I.X.vertexType v = .or) := by
  rw [KempeComplexity.Reduction.fKind, h.kinds,
    List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt V v), List.getElem_map,
    Enum.getElem_idxOf]

theorem Lists.fWl (h : Lists I V E S) (f : I.X.E) :
    fWl S (E.values.idxOf f) = I.wireLength f := by
  simp only [KempeComplexity.Reduction.fWl, h.fEndV, h.fEndSlot, h.fKind, fPBit_eq]
  simp only [Input.wireLength, beq_iff_eq]

omit [DecidableEq I.X.E] in
theorem Lists.length_ends (h : Lists I V E S) : S.ends.length = E.values.length := by
  rw [h.ends, List.length_map]

variable (I V E)

theorem components_values :
    (Network.components I V E).values =
      V.values.map (fun z => Sum.inl (Sum.inl z)) ++ V.values.map (fun z => Sum.inl (Sum.inr z)) ++
        (E.values.flatMap fun f => (List.finRange (I.wireLength f)).map (Sigma.mk f)).map
          Sum.inr := by
  simp only [Network.components, Enum.sum_values, Enum.sigma_values, List.map_append,
    List.map_map, Function.comp_def]
  rfl

theorem idxOf_eq_of_getElem? {α : Type} {inst : BEq α} [@LawfulBEq α inst] {L : List α}
    (hL : L.Nodup) {c : ℕ} {x : α} (hx : L[c]? = some x) : @List.idxOf α inst x L = c := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact List.Nodup.idxOf_getElem hL c hc

/-- The number of negators on the wires of the edges before `f`. -/
noncomputable def wireOffset (f : I.X.E) : ℕ := ((E.values.take (E.values.idxOf f)).map I.wireLength).sum

omit [DecidableEq I.X.V] in
theorem flatMap_wires_getElem (f : I.X.E) (i : Fin (I.wireLength f)) :
    ∃ h, (E.values.flatMap fun f => (List.finRange (I.wireLength f)).map (Sigma.mk f))[
      wireOffset I E f + i.val]'h = ⟨f, i⟩ := by
  have hm : (⟨f, i⟩ : Σ f : I.X.E, Fin (I.wireLength f)) ∈
      E.values.flatMap fun f => (List.finRange (I.wireLength f)).map (Sigma.mk f) :=
    List.mem_flatMap.mpr ⟨f, E.complete f, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  have hi := Enum.idxOf_flatMap_sigma E.values E.nodup
    (fun f => List.finRange (I.wireLength f)) (E.complete f) (List.mem_finRange i)
  rw [Enum.idxOf_finRange] at hi
  simp only [List.length_finRange] at hi
  have hlt := List.idxOf_lt_length_of_mem hm
  refine ⟨by rw [wireOffset, ← hi]; exact hlt, ?_⟩
  have hg := List.getElem_idxOf hlt
  simp only [hi] at hg
  exact hg

theorem loc_gate (z : I.X.V) (x : (KempeClawFree.ProtectedGates.Protected.Gates.gate hk
    (I.X.vertexType z)).Edge) :
    loc (Network.components I V E) (Network.componentView I hk) ⟨Sum.inl (Sum.inl z), x⟩ =
      (V.values.idxOf z, (Gadgets.gateView hk (I.X.vertexType z)).edges.values.idxOf x) := by
  simp only [loc, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  apply idxOf_eq_of_getElem? (inst := instBEqOfDecidableEq) (Network.components I V E).nodup
  have hz := Enum.idxOf_lt V z
  rw [components_values, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_map,
    List.getElem?_eq_getElem hz, Enum.getElem_idxOf]
  rfl

theorem loc_tri (z : I.X.V) (x : (triangle k).Edge) :
    loc (Network.components I V E) (Network.componentView I hk) ⟨Sum.inl (Sum.inr z), x⟩ =
      (V.values.length + V.values.idxOf z, (Gadgets.triangleView k).edges.values.idxOf x) := by
  simp only [loc, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  apply idxOf_eq_of_getElem? (inst := instBEqOfDecidableEq) (Network.components I V E).nodup
  have hz := Enum.idxOf_lt V z
  rw [components_values, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp), List.getElem?_map]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hz, Enum.getElem_idxOf]
  rfl

theorem loc_wire (h : Lists I V E S) (f : I.X.E) (i : Fin (I.wireLength f))
    (x : (KempeClawFree.Negators.Negator.negator k).Edge) :
    loc (Network.components I V E) (Network.componentView I hk) ⟨Sum.inr ⟨f, i⟩, x⟩ =
      (fWireOff S (E.values.idxOf f) + i.val, (Gadgets.negatorView k).edges.values.idxOf x) := by
  obtain ⟨hb, hg⟩ := flatMap_wires_getElem I E f i
  have hw : fWireOff S (E.values.idxOf f) = 2 * V.values.length + wireOffset I E f := by
    simp only [fWireOff, h.n, wireOffset]
    congr 1
    have hlt := Enum.idxOf_lt E f
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro c h₁ h₂
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    have hc : c < E.values.length := by simp at h₁; omega
    rw [← h.fWl, Enum.idxOf_getElem E c hc]
  simp only [loc, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  rw [hw]
  apply idxOf_eq_of_getElem? (inst := instBEqOfDecidableEq) (Network.components I V E).nodup
  rw [components_values, List.getElem?_append_right (by simp; omega), List.getElem?_map]
  simp only [List.length_append, List.length_map]
  have he : 2 * V.values.length + wireOffset I E f + i.val - (V.values.length + V.values.length) =
      wireOffset I E f + i.val := by omega
  rw [he, List.getElem?_eq_getElem hb, hg]
  rfl

/-! ### Table lookups -/

theorem flatM_gate_cases (t : KempeClawFree.ConstraintLogic.VertexType)
    [i1 : DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t).Vertex]
    [i2 : DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t).Edge] :
    flatM (@MultipoleView.data _ i1 i2 (Gadgets.gateView hk t)) =
      if decide (t = .or) then (tables hk).gOr else (tables hk).gAnd := by
  cases t <;> simp only [decide_true, decide_false, reduceCtorEq, ite_true, ite_false,
    Bool.false_eq_true] <;> simp only [tables] <;> congr

theorem flatM_tri_any [i1 : DecidableEq (triangle k).Vertex] [i2 : DecidableEq (triangle k).Edge] :
    flatM (@MultipoleView.data _ i1 i2 (Gadgets.triangleView k)) = (tables hk).tri := by
  simp only [tables]
  congr

theorem flatM_neg_any [i1 : DecidableEq (KempeClawFree.Negators.Negator.negator k).Vertex]
    [i2 : DecidableEq (KempeClawFree.Negators.Negator.negator k).Edge] :
    flatM (@MultipoleView.data _ i1 i2 (Gadgets.negatorView k)) = (tables hk).neg := by
  simp only [tables]
  congr

theorem inI_eq (b : Bool) :
    (tables hk).inI.getD (bi b) 0 = (Gadgets.negatorView k).edges.values.idxOf (input hk b) := by
  cases b <;> rfl

theorem outI_eq (b : Bool) :
    (tables hk).outI.getD (bi b) 0 = (Gadgets.negatorView k).edges.values.idxOf (output hk b) := by
  cases b <;> rfl

theorem resI_eq (m : Fin (k - 2)) :
    (tables hk).resI.getD m.val 0 =
      (Gadgets.negatorView k).edges.values.idxOf (KempeClawFree.Negators.Negator.residual m) := by
  simp only [tables]
  rw [getD_map_finRange]

theorem slot_eq (t : KempeClawFree.ConstraintLogic.VertexType) (j : KempeClawFree.ProtectedSource.Slot)
    (b : Bool) :
    ((if decide (t = .or) then (tables hk).slotOr else (tables hk).slotAnd).getD j.val []).getD
        (bi b) 0 = (Gadgets.gateView hk t).edges.values.idxOf (Gadgets.slot hk t j b) := by
  cases t <;> simp only [decide_true, decide_false, reduceCtorEq, ite_true, ite_false,
    Bool.false_eq_true] <;> simp only [tables] <;> rw [getD_map_finRange] <;> cases b <;> rfl

theorem pend_eq (j : Fin 3) (m : Fin (k - 2)) :
    ((tables hk).pendI.getD j.val []).getD m.val 0 =
      (Gadgets.triangleView k).edges.values.idxOf (pendant j m) := by
  simp only [tables]
  rw [getD_map_finRange, getD_map_finRange]

/-! ### Components and pairs -/

theorem flatComps_network (h : Lists I V E S) :
    flatComps (Network.components I V E) (Network.componentView I hk) = fComps (tables hk) S := by
  simp only [flatComps, components_values, List.map_append, List.map_map, List.map_flatMap,
    fComps, h.n, h.length_ends]
  congr 1
  congr 1
  · conv_lhs => rw [← List.map_get_finRange V.values]
    rw [← map_val_finRange, List.map_map, List.map_map]
    congr 1
    funext c
    simp only [Function.comp_apply]
    rw [← Enum.idxOf_getElem V c c.isLt]
    simp only [List.get_eq_getElem]
    rw [h.fKind]
    exact flatM_gate_cases hk _
  · conv_lhs => rw [← List.map_get_finRange V.values]
    rw [← map_val_finRange, List.map_map, List.map_map]
    congr 1
  · conv_lhs => rw [← List.map_get_finRange E.values]
    rw [← map_val_finRange, List.flatMap_map, List.flatMap_map]
    congr 1
    funext c
    have hc := Enum.idxOf_getElem E c c.isLt
    simp only [List.get_eq_getElem] at hc ⊢
    conv_rhs => rw [← hc, h.fWl]
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact flatM_neg_any hk

omit [DecidableEq I.X.V] [DecidableEq I.X.E] in
theorem innerWireEnum_values (f : I.X.E) :
    (Network.innerWireEnum I f).values = List.finRange (I.wireLength f - 1) := rfl

theorem flatPairs_network (h : Lists I V E S) :
    flatPairs (Network.components I V E) (Network.componentView I hk) (Network.pairView I E hk) =
      fPairs k (tables hk) S := by
  simp only [flatPairs, Network.pairView, Network.pairEnum, Enum.sigma_values, Enum.sum_values,
    Enum.prod_values, Enum.bool_values, Enum.fin_values, innerWireEnum_values, List.map_flatMap,
    List.map_append, List.map_map, fPairs, h.length_ends]
  conv_lhs => rw [← List.map_get_finRange E.values]
  rw [← map_val_finRange E.values.length, List.flatMap_map, List.flatMap_map]
  congr 1
  funext c
  have hc := Enum.idxOf_getElem E c c.isLt
  simp only [List.get_eq_getElem] at hc ⊢
  conv_rhs => rw [← hc]
  generalize E.values[c.val] = f
  rw [h.fWl, ← map_val_finRange (I.wireLength f - 1), List.flatMap_map,
    ← map_val_finRange (k - 2)]
  congr 1
  · congr 1
    funext i
    congr 1
    funext b
    simp only [Function.comp_apply, Network.netDrop, Network.netName, Input.wire,
      loc_wire (h := h), inI_eq, outI_eq]
  · congr 1
    · congr 1
      funext e
      congr 1
      funext b
      simp only [Function.comp_apply, Network.netDrop, Network.netName, Input.wire, Input.gateIdx,
        loc_wire (h := h), loc_gate, h.fEndV, h.fKind, h.fEndSlot, slot_eq, inI_eq, outI_eq]
      cases e <;> rfl
    · congr 1
      funext e
      rw [List.map_map]
      congr 1
      funext m
      simp only [Function.comp_apply, Network.netDrop, Network.netName, Input.wire, Input.triIdx,
        loc_wire (h := h), loc_tri, h.fEndV, h.fEndSlot, h.n, resI_eq, pend_eq]
      cases e <;> rfl

/-- **The network agrees with `fNetwork`.** -/
theorem flatM_network_eq (h : Lists I V E S) :
    flatM (Compiler.network I V E hk) = fNetwork k (tables hk) S := by
  rw [flatM_network, flatComps_network (h := h), flatPairs_network (h := h), fNetwork]

end Generic

section Prepared

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)
  (hprotected : (X.graph hX).Protected) {k : ℕ} (hk : 3 ≤ k)

theorem lists_flatS :
    Lists (Prepared.input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m)
      (flatS X) where
  n := (List.length_finRange (n := X.n)).symm
  ends := by
    simp only [flatS, FlatS.ends, Enum.fin_values]
    apply List.map_congr_left
    intro f _
    exact Prod.ext (Enum.idxOf_finRange _).symm (Enum.idxOf_finRange _).symm
  kinds := rfl
  slots := rfl

/-- **The network of a prepared source agrees with `fNetwork`.** -/
theorem flatM_prepared_network :
    flatM (Prepared.network X hX hloop hprotected hk) = fNetwork k (tables hk) (flatS X) :=
  flatM_network_eq (Prepared.input X hX hloop hprotected) (Enumeration.fin X.n)
    (Enumeration.fin X.m) hk (lists_flatS X hX hloop hprotected)

end Prepared

end KempeComplexity.Reduction
