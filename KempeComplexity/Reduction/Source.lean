/- `idxOf_map_inj` adapts a theorem of cslib-frontier by Samuel Schlesinger and Jonathan Katz. It was changed
to fit the definitions of this project. Apache-2.0. See NOTICE.md. -/
import KempeComplexity.Reduction.Colours
import KempeClawFreeProofs.Executable.Source.Prepared

/-!
# The OR step of the source preparation on flat data

The executable source preparation (`KempeClawFreeProofs.Executable.SourcePrepared`) first replaces
every OR vertex of a slotted source by the 13-vertex gadget of Hearn and Demaine (`SourceOR.data`),
and orients the new edges canonically (`SourceOR.encode`). This file computes both on flat data:

* `flatS_serializeSource`: the flat data of any serialized source view;
* `ORTables` and `orTables`: the gadget tables;
* `fOR` and `fORx`: the flat OR step and the flat orientation.

`flatS_orData` and `bools_orEncode` prove agreement with the executable functions.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.ProtectedSource KempeClawFree.ConstraintLogic KempeClawFree.SourcePreprocessing

/-! ## Serialized sources -/

theorem flatS_serializeSource {V E : Type} {iV : DecidableEq V} {iE : DecidableEq E}
    (A : Enumeration V) (B : Enumeration E) (kind : V → VertexType) (inc : E × Bool → V × Slot)
    (slotAt : V × Slot → E × Bool) :
    flatS (@serializeSource V E iV iE A B kind inc slotAt) =
      (A.values.length,
        B.values.map (fun e => (A.values.idxOf (inc (e, false)).1, A.values.idxOf (inc (e, true)).1)),
        A.values.map (fun v => decide (kind v = .or)),
        B.values.map (fun e => (SourceView.bitWeight (kind (inc (e, false)).1) (inc (e, false)).2).val),
        B.values.map (fun e => ((inc (e, false)).2.val, (inc (e, true)).2.val)),
        A.values.map (fun v => (List.finRange 3).map (fun j =>
          (B.values.idxOf (slotAt (v, j)).1, (slotAt (v, j)).2)))) := by
  simp only [flatS, serializeSource]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    refine List.ext_getElem (by simp) (fun i h₁ h₂ => ?_) <;>
    simp [KempeClawFree.Executable.vector_get_ofFn, Enum.equiv_symm_val, Enum.equiv_apply]

/-! ## `idxOf` with any lawful `BEq` -/

theorem idxOf_map_inj {α β : Type} {iα : BEq α} [@LawfulBEq α iα] {iβ : BEq β} [@LawfulBEq β iβ]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    @List.idxOf β iβ (f a) (l.map f) = @List.idxOf α iα a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : (f b == f a) = (b == a) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hf.eq_iff]
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih, hb]

theorem idxOf_append_mem {α : Type} {inst : BEq α} [@LawfulBEq α inst] {l₁ l₂ : List α} {a : α}
    (h : a ∈ l₁) : @List.idxOf α inst a (l₁ ++ l₂) = @List.idxOf α inst a l₁ := by
  rw [List.idxOf_append]
  simp [h]

theorem idxOf_append_notMem {α : Type} {inst : BEq α} [@LawfulBEq α inst] {l₁ l₂ : List α} {a : α}
    (h : a ∉ l₁) : @List.idxOf α inst a (l₁ ++ l₂) = l₁.length + @List.idxOf α inst a l₂ := by
  rw [List.idxOf_append]
  simp [h, Nat.add_comm]

theorem idxOf_flatMap_pairs {α : Type} {m : ℕ} [DecidableEq α]
    {iP : BEq (α × Fin m)} [@LawfulBEq (α × Fin m) iP] (as : List α) (has : as.Nodup)
    {a : α} (ha : a ∈ as) (q : Fin m) :
    @List.idxOf (α × Fin m) iP (a, q) (as.flatMap fun x => (List.finRange m).map fun j => (x, j)) =
      as.idxOf a * m + q.val := by
  induction as with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at has
    rw [List.flatMap_cons]
    by_cases hx : x = a
    · subst hx
      rw [idxOf_append_mem (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩),
        idxOf_map_inj (fun i j h => (Prod.mk.inj h).2), List.idxOf_cons_self]
      simp
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
      rw [idxOf_append_notMem (fun h => by
          obtain ⟨j, -, hj⟩ := List.mem_map.mp h
          exact hx (congrArg Prod.fst hj)), ih has.2 ha', List.idxOf_cons]
      have : (x == a) = false := by simpa using hx
      rw [this]
      simp only [List.length_map, List.length_finRange, Bool.false_eq_true, ite_false]
      ring

theorem subtype_values_map_val {α : Type} (A : Enumeration α) (p : α → Prop) [DecidablePred p] :
    (A.subtype p).values.map Subtype.val = A.values.filter (fun a => decide (p a)) := by
  simp only [Enumeration.subtype, List.map_map, Function.comp_def]
  exact List.attach_map_subtype_val _

theorem idxOf_inst_eq {α : Type} {inst : BEq α} [@LawfulBEq α inst] [DecidableEq α] (a : α)
    (l : List α) : @List.idxOf α inst a l = @List.idxOf α instBEqOfDecidableEq a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : (@BEq.beq α inst b a) = (@BEq.beq α instBEqOfDecidableEq b a) := by
      rw [Bool.eq_iff_iff, @beq_iff_eq α inst, @beq_iff_eq α instBEqOfDecidableEq]
    simp only [List.idxOf_cons, ih, hb]

/-! ## The OR step -/

/-- Flat tables of the OR gadget: the ends of the three ports, the ends of the eighteen internal
edges, the incidence at every slot of the thirteen vertices (`true` for an internal edge, its
index and side; `false` for a port and its slot), the OR vertices, and the canonical internal
orientations for the three cases of `OR2009.canonical`. -/
structure ORTables where
  port : List (ℕ × ℕ)
  inc0 : List (ℕ × ℕ)
  inc1 : List (ℕ × ℕ)
  loc : List (List (Bool × ℕ × Bool))
  kindOr : List Bool
  canon : List (List Bool)

/-- `OR2009.localAt` as flat data. -/
def orLoc (q : OR2009.Vertex) (j : Slot) : Bool × ℕ × Bool :=
  match OR2009.localAt q j with
  | .inl s => (false, s.val, false)
  | .inr (e, d) => (true, e.val, d)

/-- The OR gadget tables. -/
def orTables : ORTables where
  port := (List.finRange 3).map fun j => ((OR2009.inc (.inl j)).1.val, (OR2009.inc (.inl j)).2.val)
  inc0 := (List.finRange 18).map fun e =>
    ((OR2009.inc (.inr (e, false))).1.val, (OR2009.inc (.inr (e, false))).2.val)
  inc1 := (List.finRange 18).map fun e =>
    ((OR2009.inc (.inr (e, true))).1.val, (OR2009.inc (.inr (e, true))).2.val)
  loc := (List.finRange 13).map fun q => (List.finRange 3).map fun j => orLoc q j
  kindOr := (List.finRange 13).map fun q => decide (OR2009.kind q = .or)
  canon := [80, 613, 1289].map fun c => (List.finRange 18).map fun e =>
    OR2009.complete (OR2009.bits c) e

/-- The AND vertices and the OR vertices, in increasing order. -/
def fAndL (S : FlatS) : List ℕ := (List.range S.n).filter fun v => !fKind S v
def fOrL (S : FlatS) : List ℕ := (List.range S.n).filter fun v => fKind S v

/-- The new vertex and slot of the incidence at slot `j` of old vertex `v` (`SourceOR.oldInc`). -/
def fOldInc (O : ORTables) (S : FlatS) (v j : ℕ) : ℕ × ℕ :=
  if fKind S v then
    ((fAndL S).length + 13 * (fOrL S).idxOf v + (O.port.getD j (0, 0)).1, (O.port.getD j (0, 0)).2)
  else ((fAndL S).idxOf v, j)

/-- The two incidences of every new edge: the old edges, then the internal edges of each OR
gadget. -/
def fORInc (O : ORTables) (S : FlatS) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((List.range S.ends.length).map fun e =>
    (fOldInc O S (fEndV S e false) (fEndSlot S e false),
      fOldInc O S (fEndV S e true) (fEndSlot S e true))) ++
  ((List.range (fOrL S).length).flatMap fun o => (List.range 18).map fun e =>
    (((fAndL S).length + 13 * o + (O.inc0.getD e (0, 0)).1, (O.inc0.getD e (0, 0)).2),
      ((fAndL S).length + 13 * o + (O.inc1.getD e (0, 0)).1, (O.inc1.getD e (0, 0)).2)))

/-- The kinds of the new vertices. -/
def fORKinds (O : ORTables) (S : FlatS) : List Bool :=
  (fAndL S).map (fun _ => false) ++ (List.range (fOrL S).length).flatMap fun _ => O.kindOr

/-- The edges at the slots of the new vertices. -/
def fORSlotAt (O : ORTables) (S : FlatS) : List (List (ℕ × Bool)) :=
  (fAndL S).map (fun v => (List.range 3).map fun j => fSlotAt S v j) ++
  ((List.range (fOrL S).length).flatMap fun o => (List.range 13).map fun q =>
    (List.range 3).map fun j =>
      if ((O.loc.getD q []).getD j (false, 0, false)).1 then
        (S.ends.length + 18 * o + ((O.loc.getD q []).getD j (false, 0, false)).2.1,
          ((O.loc.getD q []).getD j (false, 0, false)).2.2)
      else fSlotAt S ((fOrL S).getD o 0) ((O.loc.getD q []).getD j (false, 0, false)).2.1)

/-- The canonical orientation of the internal edges of the OR gadget of vertex `v`
(`OR2009.complete (OR2009.canonical β)`, with `β` the local state at `v`). -/
def fORRow (O : ORTables) (S : FlatS) (x : List Bool) (v : ℕ) : List Bool :=
  if fLocalBit S x v 2 then O.canon.getD 0 []
  else if fLocalBit S x v 0 then O.canon.getD 1 [] else O.canon.getD 2 []

/-- The flat orientation after the OR step (`SourceOR.encodeWith` with the canonical interiors):
the old edges keep their orientation, then the gadget edges of each OR vertex. -/
def fORx (O : ORTables) (S : FlatS) (x : List Bool) : List Bool :=
  x ++ (fOrL S).flatMap (fORRow O S x)

/-- The flat OR step (`SourceOR.data`). -/
def fOR (O : ORTables) (S : FlatS) : FlatS :=
  ((fAndL S).length + 13 * (fOrL S).length,
    (fORInc O S).map (fun p => (p.1.1, p.2.1)),
    fORKinds O S,
    (fORInc O S).map (fun p =>
      if (fORKinds O S).getD p.1.1 false then 1 else if p.1.2 = 0 then 1 else 0),
    (fORInc O S).map (fun p => (p.1.2, p.2.2)),
    fORSlotAt O S)

/-! ## Agreement of the OR step -/

theorem sum_values' {α β : Type} {iα : DecidableEq α} {iβ : DecidableEq β} (A : Enumeration α)
    (B : Enumeration β) :
    (@Enumeration.sum α β iα iβ A B).values = A.values.map Sum.inl ++ B.values.map Sum.inr :=
  @Enum.sum_values α β iα iβ A B

theorem prod_values' {α β : Type} {iα : DecidableEq α} {iβ : DecidableEq β} (A : Enumeration α)
    (B : Enumeration β) :
    (@Enumeration.prod α β iα iβ A B).values = A.values.flatMap fun a => B.values.map fun b => (a, b) :=
  @Enum.prod_values α β iα iβ A B

theorem subtype_values_map_val' {α : Type} (A : Enumeration α) (p : α → Prop)
    {ip : DecidablePred p} :
    (@Enumeration.subtype α A p ip).values.map Subtype.val =
      A.values.filter (fun a => @decide (p a) (ip a)) :=
  @subtype_values_map_val α A p ip

section ORAgreement

variable (X : SlottedSourceData) (hX : X.Valid)

theorem fKind_flatS' (v : Fin X.n) : fKind (flatS X) v.val = decide (X.kind.get v = .or) := by
  simp only [fKind, FlatS.kinds, flatS]
  rw [getD_map_finRange]

theorem fAndL_eq : fAndL (flatS X) =
    ((List.finRange X.n).filter fun v => decide (X.kind.get v = .and)).map Fin.val := by
  rw [fAndL, show (flatS X).n = X.n from rfl, ← map_val_finRange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp_apply, fKind_flatS']
  cases X.kind.get v <;> rfl

theorem fOrL_eq : fOrL (flatS X) =
    ((List.finRange X.n).filter fun v => decide (X.kind.get v = .or)).map Fin.val := by
  rw [fOrL, show (flatS X).n = X.n from rfl, ← map_val_finRange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp_apply, fKind_flatS']

variable {iV : DecidableEq (X.graph hX).V} {iE : DecidableEq (X.graph hX).E}

theorem andValues_map :
    (SourceOR.andVertices (X.view hX)).values.map (fun a => a.val.val) =
      fAndL (flatS X) := by
  rw [show (fun a : OR2009.AndVertex (X.graph hX) => a.val.val) = Fin.val ∘ Subtype.val from rfl,
    ← List.map_map, SourceOR.andVertices, subtype_values_map_val', fAndL_eq]
  congr 1

theorem orValues_map :
    (SourceOR.orVertices (X.view hX)).values.map (fun a => a.val.val) =
      fOrL (flatS X) := by
  rw [show (fun a : OR2009.OrVertex (X.graph hX) => a.val.val) = Fin.val ∘ Subtype.val from rfl,
    ← List.map_map, SourceOR.orVertices, subtype_values_map_val', fOrL_eq]
  congr 1

theorem idx_andV {inst : BEq (OR2009.AndVertex (X.graph hX))} [@LawfulBEq _ inst]
    (a : OR2009.AndVertex (X.graph hX)) :
    @List.idxOf _ inst a (SourceOR.andVertices (X.view hX)).values =
      (fAndL (flatS X)).idxOf a.val.val := by
  rw [← andValues_map X hX, idxOf_map_inj (fun a b h => Subtype.ext (Fin.ext h))]

theorem idx_orV {inst : BEq (OR2009.OrVertex (X.graph hX))} [@LawfulBEq _ inst]
    (a : OR2009.OrVertex (X.graph hX)) :
    @List.idxOf _ inst a (SourceOR.orVertices (X.view hX)).values =
      (fOrL (flatS X)).idxOf a.val.val := by
  rw [← orValues_map X hX, idxOf_map_inj (fun a b h => Subtype.ext (Fin.ext h))]

theorem idx_newV_and {inst : BEq (OR2009.NewVertex (X.graph hX))} [@LawfulBEq _ inst]
    (a : OR2009.AndVertex (X.graph hX)) :
    @List.idxOf _ inst (Sum.inl a) (@SourceOR.vertices _ iV (X.view hX)).values =
      (fAndL (flatS X)).idxOf a.val.val := by
  rw [SourceOR.vertices, sum_values',
    idxOf_append_mem (List.mem_map_of_mem ((SourceOR.andVertices (X.view hX)).complete a)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, idx_andV]

theorem idx_newV_or {inst : BEq (OR2009.NewVertex (X.graph hX))} [@LawfulBEq _ inst]
    (a : OR2009.OrVertex (X.graph hX)) (q : OR2009.Vertex) :
    @List.idxOf _ inst (Sum.inr (a, q)) (@SourceOR.vertices _ iV (X.view hX)).values =
      (fAndL (flatS X)).length + 13 * (fOrL (flatS X)).idxOf a.val.val + q.val := by
  rw [SourceOR.vertices, sum_values', idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := (inferInstance : BEq (OR2009.OrVertex (X.graph hX) × OR2009.Vertex)))
      Sum.inr_injective, prod_values', Enum.fin_values]
  rw [idxOf_flatMap_pairs (m := 13) _ (SourceOR.orVertices (X.view hX)).nodup
      ((SourceOR.orVertices (X.view hX)).complete a)]
  rw [idx_orV, List.length_map,
    ← List.length_map (f := fun a : OR2009.AndVertex (X.graph hX) => a.val.val), andValues_map]
  ring

theorem idxOf_finRange' {n : ℕ} {inst : BEq (Fin n)} [@LawfulBEq _ inst] (z : Fin n) :
    @List.idxOf _ inst z (List.finRange n) = z.val :=
  idxOf_eq_of_getElem? (List.nodup_finRange n) (by simp)

theorem idx_newE_old {inst : BEq (OR2009.NewEdge (X.graph hX))} [@LawfulBEq _ inst]
    (e : (X.graph hX).E) :
    @List.idxOf _ inst (Sum.inl e) (@SourceOR.edges _ iV iE (X.view hX)).values = e.val := by
  rw [SourceOR.edges, sum_values',
    idxOf_append_mem (List.mem_map_of_mem ((X.view hX).edges.complete e)),
    idxOf_map_inj (iα := (inferInstance : BEq (Fin X.m))) Sum.inl_injective]
  exact idxOf_finRange' e

theorem idx_newE_int {inst : BEq (OR2009.NewEdge (X.graph hX))} [@LawfulBEq _ inst]
    (a : OR2009.OrVertex (X.graph hX)) (e : OR2009.InternalEdge) :
    @List.idxOf _ inst (Sum.inr (a, e)) (@SourceOR.edges _ iV iE (X.view hX)).values =
      X.m + 18 * (fOrL (flatS X)).idxOf a.val.val + e.val := by
  rw [SourceOR.edges, sum_values', idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := (inferInstance : BEq (OR2009.OrVertex (X.graph hX) × OR2009.InternalEdge)))
      Sum.inr_injective, prod_values', Enum.fin_values,
    idxOf_flatMap_pairs (m := 18) _ (SourceOR.orVertices (X.view hX)).nodup
      ((SourceOR.orVertices (X.view hX)).complete a), idx_orV, List.length_map]
  simp only [SlottedSourceData.view, Enum.fin_values, List.length_finRange]
  ring

theorem flatMap_const_eq {α β γ : Type} (L : List γ) :
    ∀ (l : List α) (l' : List β), l.length = l'.length →
      l.flatMap (fun _ => L) = l'.flatMap (fun _ => L)
  | [], [], _ => rfl
  | _ :: l, _ :: l', h => by
    simp only [List.flatMap_cons]
    rw [flatMap_const_eq L l l' (by simpa using h)]

theorem length_andValues :
    (SourceOR.andVertices (X.view hX)).values.length = (fAndL (flatS X)).length := by
  rw [← andValues_map X hX, List.length_map]

theorem length_orValues :
    (SourceOR.orVertices (X.view hX)).values.length = (fOrL (flatS X)).length := by
  rw [← orValues_map X hX, List.length_map]

theorem fOrL_getD_idxOf (c : Fin (SourceOR.orVertices (X.view hX)).values.length) :
    (fOrL (flatS X)).idxOf ((SourceOR.orVertices (X.view hX)).values.get c).val.val = c.val := by
  rw [← idx_orV X hX (inst := instBEqOfDecidableEq)]
  exact Enum.idxOf_getElem _ c c.isLt

theorem fEndV_flatS' (f : Fin X.m) (b : Bool) :
    fEndV (flatS X) f.val b = ((X.graph hX).endV f b).val := by
  simp only [fEndV, FlatS.ends, flatS]
  rw [getD_map_finRange]
  cases b <;> rfl

theorem fEndSlot_flatS' (f : Fin X.m) (b : Bool) :
    fEndSlot (flatS X) f.val b = ((X.graph hX).endSlot f b).val := by
  simp only [fEndSlot, FlatS.slots, flatS]
  rw [getD_map_finRange]
  cases b <;> rfl

theorem fSlotAt_flatS (v : Fin X.n) (j : Slot) :
    fSlotAt (flatS X) v.val j.val = (((X.slotAt.get v).get j).1.val, ((X.slotAt.get v).get j).2) := by
  simp only [fSlotAt, FlatS.slotAt, flatS]
  rw [getD_map_finRange, getD_map_finRange]

theorem fOldInc_eq {inst : BEq (OR2009.NewVertex (X.graph hX))} [@LawfulBEq _ inst]
    (v : (X.graph hX).V) (j : Slot) :
    fOldInc orTables (flatS X) v.val j.val =
      (@List.idxOf _ inst (SourceOR.oldInc (X.view hX) v j).1 (@SourceOR.vertices _ iV (X.view hX)).values,
        (SourceOR.oldInc (X.view hX) v j).2.val) := by
  unfold fOldInc SourceOR.oldInc
  rw [fKind_flatS']
  cases hv : X.kind.get v with
  | and =>
    have h : (X.view hX).kind v = .and := hv
    simp only [h, ↓reduceDIte, decide_false, reduceCtorEq, Bool.false_eq_true, ite_false]
    rw [idx_newV_and]
  | or =>
    have h : ¬ (X.view hX).kind v = .and := by rw [show (X.view hX).kind v = .or from hv]; decide
    simp only [h, ↓reduceDIte, decide_true, ite_true]
    rw [idx_newV_or]
    simp only [orTables, getD_map_finRange]

theorem orInc_list {instV : BEq (OR2009.NewVertex (X.graph hX))} [@LawfulBEq _ instV] :
    (@SourceOR.edges _ iV iE (X.view hX)).values.map (fun e =>
      ((@List.idxOf _ instV (SourceOR.inc (X.view hX) (e, false)).1
          (@SourceOR.vertices _ iV (X.view hX)).values,
          (SourceOR.inc (X.view hX) (e, false)).2.val),
        (@List.idxOf _ instV (SourceOR.inc (X.view hX) (e, true)).1
          (@SourceOR.vertices _ iV (X.view hX)).values,
          (SourceOR.inc (X.view hX) (e, true)).2.val))) = fORInc orTables (flatS X) := by
  rw [SourceOR.edges, sum_values', List.map_append, List.map_map, List.map_map, fORInc]
  congr 1
  · simp only [SlottedSourceData.view, Enum.fin_values]
    rw [show (flatS X).ends.length = X.m by simp [flatS, FlatS.ends], ← map_val_finRange,
      List.map_map]
    congr 1
    funext e
    simp only [Function.comp_apply, fEndV_flatS' X hX, fEndSlot_flatS' X hX]
    rw [fOldInc_eq X hX (iV := iV) (inst := instV), fOldInc_eq X hX (iV := iV) (inst := instV)]
    rfl
  · rw [prod_values', Enum.fin_values, List.map_flatMap]
    conv_lhs => rw [← List.map_get_finRange (SourceOR.orVertices (X.view hX)).values]
    rw [← length_orValues X hX, ← map_val_finRange (SourceOR.orVertices (X.view hX)).values.length,
      List.flatMap_map, List.flatMap_map]
    congr 1
    funext c
    simp only [List.map_map]
    rw [← map_val_finRange 18, List.map_map]
    congr 1
    funext e
    simp only [Function.comp_apply, SourceOR.inc]
    rw [idx_newV_or, idx_newV_or, fOrL_getD_idxOf]
    simp only [orTables, getD_map_finRange]

theorem orKinds_eq :
    (@SourceOR.vertices _ iV (X.view hX)).values.map (fun u => decide (SourceOR.kind u = .or)) =
      fORKinds orTables (flatS X) := by
  rw [SourceOR.vertices, sum_values', prod_values', List.map_append, List.map_map, List.map_map,
    fORKinds, List.map_flatMap, ← andValues_map X hX, List.map_map, ← length_orValues X hX]
  congr 1
  show List.flatMap (fun _ => orTables.kindOr) (SourceOR.orVertices (X.view hX)).values = _
  exact flatMap_const_eq _ _ _ (by simp)

theorem getD_map_idxOf {α β : Type} [DecidableEq α] {inst : BEq α} [@LawfulBEq α inst]
    (A : Enumeration α) (f : α → β) (a : α) (d : β) :
    (A.values.map f).getD (@List.idxOf α inst a A.values) d = f a := by
  rw [idxOf_inst_eq, getD_values_map]

/-- **The flat OR step agrees with `SourceOR.data`.** -/
theorem flatS_orData : flatS (@SourceOR.data _ iV iE (X.view hX)) = fOR orTables (flatS X) := by
  have hinc := orInc_list X hX (iV := iV) (iE := iE) (instV := instBEqOfDecidableEq)
  rw [SourceOR.data, flatS_serializeSource]
  simp only [fOR]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> dsimp only
  · simp only [SourceOR.vertices, sum_values', prod_values', List.length_append, List.length_map,
      List.length_flatMap, Enum.fin_values, List.length_finRange, length_andValues X hX]
    rw [List.map_const', List.sum_replicate, length_orValues X hX, smul_eq_mul, Nat.mul_comm]
  · rw [← hinc, List.map_map]
    rfl
  · exact orKinds_eq X hX
  · rw [← hinc, List.map_map, ← orKinds_eq X hX (iV := iV)]
    congr 1
    funext e
    simp only [Function.comp_apply, getD_map_idxOf]
    rcases hk : SourceOR.kind (SourceOR.inc (X.view hX) (e, false)).1 with _ | _ <;>
      simp [SourceView.bitWeight]; split_ifs <;> simp_all
  · rw [← hinc, List.map_map]
    rfl
  · rw [SourceOR.vertices, sum_values', prod_values', List.map_append, List.map_map, List.map_map,
      fORSlotAt]
    congr 1
    · rw [← andValues_map X hX, List.map_map]
      congr 1
      funext a
      simp only [Function.comp_apply, SourceOR.slotAt]
      rw [← map_val_finRange 3, List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply]
      rw [idx_newE_old, fSlotAt_flatS]
      rfl
    · rw [List.map_flatMap]
      conv_lhs => rw [← List.map_get_finRange (SourceOR.orVertices (X.view hX)).values]
      rw [← length_orValues X hX,
        ← map_val_finRange (SourceOR.orVertices (X.view hX)).values.length, List.flatMap_map,
        List.flatMap_map]
      congr 1
      funext c
      have hc : (fOrL (flatS X)).getD c.val 0 =
          ((SourceOR.orVertices (X.view hX)).values.get c).val.val := by
        rw [← orValues_map X hX, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
        rfl
      simp only [Enum.fin_values, List.map_map]
      rw [← map_val_finRange 13, List.map_map]
      congr 1
      funext q
      simp only [Function.comp_apply]
      rw [← map_val_finRange 3, List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply, SourceOR.slotAt]
      have hl : (orTables.loc.getD q.val []).getD j.val (false, 0, false) = orLoc q j := by
        simp only [orTables, getD_map_finRange]
      rw [hl]
      cases h : OR2009.localAt q j with
      | inl s =>
        simp only [orLoc, h, Bool.false_eq_true, ite_false]
        rw [hc, fSlotAt_flatS, idx_newE_old]
        rfl
      | inr p =>
        obtain ⟨e, b⟩ := p
        simp only [orLoc, h, ite_true]
        rw [idx_newE_int, fOrL_getD_idxOf]
        simp [flatS, FlatS.ends]

theorem fLocalBit_flatS (x : Vector Bool X.m) (v : Fin X.n) (j : Slot) :
    fLocalBit (flatS X) (bools x) v.val j.val =
      SourceOR.boundary (X.view hX) x.get v j := by
  rw [fLocalBit, fSlotAt_flatS]
  simp only [bools, getD_map_finRange, SourceOR.boundary, beq_eq_decide]
  rfl

/-- **The flat orientation after the OR step agrees with `SourceOR.encode`.** -/
theorem bools_orEncode (x : Vector Bool X.m) :
    bools (@SourceOR.encodeWith _ iV iE (X.view hX) x.get
        (SourceOR.canonicalInterior (X.view hX) x.get)) =
      fORx orTables (flatS X) (bools x) := by
  have hb : bools (@SourceOR.encodeWith _ iV iE (X.view hX) x.get
      (SourceOR.canonicalInterior (X.view hX) x.get)) =
      (@SourceOR.edges _ iV iE (X.view hX)).values.map
        (SourceOR.assemble x.get (SourceOR.canonicalInterior (X.view hX) x.get)) :=
    List.ext_getElem (by simp [bools, SourceOR.encodeWith]; rfl) (fun i h₁ h₂ => by
      simp [bools, SourceOR.encodeWith, KempeClawFree.Executable.vector_get_ofFn]
      rfl)
  rw [hb, SourceOR.edges, sum_values', List.map_append, List.map_map, List.map_map, fORx]
  congr 1
  rw [prod_values', Enum.fin_values, List.map_flatMap, ← orValues_map X hX, List.flatMap_map]
  congr 1
  funext a
  have h2 := fLocalBit_flatS X hX x a.val 2
  have h0 := fLocalBit_flatS X hX x a.val 0
  simp only [Fin.val_two, Fin.val_zero] at h2 h0
  simp only [Function.comp_def, List.map_map, SourceOR.assemble, fORRow, h2, h0,
    SourceOR.canonicalInterior, OR2009.canonical]
  split_ifs <;> simp [orTables]

end ORAgreement

end KempeComplexity.Reduction
