import KempeComplexity.Reduction.Target

/-!
# Gluing on flat data

The executable tables of glued multipoles (`KempeClawFree.Executable.Target.glueView`) list the
vertices component by component, list the kept edges component by component, and give a kept edge
that names a pair the first end of the dropped edge of the pair as its second end. This file
computes the same table from flat data:

* `flatComps A D`: the flat tables of the components, in the order of `A`;
* `flatPairs A D P`: for each pair, the positions of its dropped edge and of the edge naming it;
* `fGlue cs ps`: the glued table, from these two lists alone.

`flatM_glueView` proves that `fGlue` agrees with the executable table, and `glueView_edges_val` with
`kept_loc` that `fKept` lists the positions of the kept edges in the order of that table. Positions
are pairs (position of the component, position of the edge among the edges of the component).
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.ProtectedGates.Gates (PairData)

/-! ## Enumerations -/

namespace Enum

variable {α : Type} [DecidableEq α]

theorem ofList_values {xs : List α} (h : ∀ x, x ∈ xs) (hn : xs.Nodup) :
    (Enumeration.ofList xs h).values = xs := List.Nodup.dedup hn

theorem idxOf_lt (A : Enumeration α) (a : α) : A.values.idxOf a < A.values.length :=
  List.idxOf_lt_length_iff.2 (A.complete a)

theorem getElem_idxOf (A : Enumeration α) (a : α) :
    A.values[A.values.idxOf a]'(idxOf_lt A a) = a :=
  List.getElem_idxOf (idxOf_lt A a)

theorem idxOf_getElem (A : Enumeration α) (i : ℕ) (h : i < A.values.length) :
    A.values.idxOf A.values[i] = i :=
  List.Nodup.idxOf_getElem A.nodup i h

theorem idxOf_injective (A : Enumeration α) : Function.Injective A.values.idxOf := by
  intro a b h
  rw [← getElem_idxOf A a, ← getElem_idxOf A b]
  simp only [h]

theorem equiv_apply (A : Enumeration α) (i : Fin A.values.length) : A.equiv i = A.values[i] := rfl

theorem equiv_symm_val (A : Enumeration α) (a : α) : (A.equiv.symm a).val = A.values.idxOf a :=
  rfl

theorem map_equiv (A : Enumeration α) {β : Type} (f : α → β) :
    (List.finRange A.values.length).map (fun i => f (A.equiv i)) = A.values.map f :=
  List.ext_getElem (by simp) (fun i h₁ h₂ => by simp [equiv_apply])

theorem nodup_flatMap_sigma {ι : Type} {β : ι → Type} (as : List ι) (has : as.Nodup)
    (L : ∀ i, List (β i)) (hL : ∀ i, (L i).Nodup) :
    (as.flatMap fun a => (L a).map (Sigma.mk a)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (hL a).map sigma_mk_injective, ?_⟩
  refine has.imp fun {a b} hab => ?_
  intro x hx hy
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨w, -, hw⟩ := List.mem_map.mp hy
  exact hab (congrArg Sigma.fst hw).symm

theorem sigma_values {β : α → Type} [∀ a, DecidableEq (β a)] (A : Enumeration α)
    (B : ∀ a, Enumeration (β a)) :
    (A.sigma B).values = A.values.flatMap fun a => (B a).values.map (Sigma.mk a) :=
  ofList_values _ (nodup_flatMap_sigma _ A.nodup _ fun a => (B a).nodup)

theorem idxOf_flatMap_sigma {ι : Type} {β : ι → Type} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (as : List ι) (has : as.Nodup) (L : ∀ i, List (β i)) {a : ι} (ha : a ∈ as) {b : β a}
    (hb : b ∈ L a) :
    (as.flatMap fun x => (L x).map (Sigma.mk x)).idxOf ⟨a, b⟩ =
      ((as.take (as.idxOf a)).map fun x => (L x).length).sum + (L a).idxOf b := by
  induction as with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at has
    rw [List.flatMap_cons]
    by_cases hx : x = a
    · subst hx
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩),
        idxOf_map_of_injective sigma_mk_injective]
      simp
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
      rw [List.idxOf_append_of_notMem (fun h => by
          obtain ⟨u, -, hu⟩ := List.mem_map.mp h
          exact hx (congrArg Sigma.fst hu)),
        ih has.2 ha', List.idxOf_cons_ne _ hx]
      simp [List.length_map, Nat.add_assoc]

end Enum

/-! ## Flat gluing -/

/-- The vertex offset of the component at position `c`. -/
def fOffset (cs : List (ℕ × List (ℕ × ℕ × Bool))) (c : ℕ) : ℕ := ((cs.take c).map Prod.fst).sum

/-- The positions of the kept edges: the edges that are not dropped by a pair, component by
component. -/
def fKept (cs : List (ℕ × List (ℕ × ℕ × Bool))) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  (List.range cs.length).flatMap fun c =>
    ((List.range (cs.getD c (0, [])).2.length).filter fun e =>
      !(ps.any fun p => p.1 == (c, e))).map fun e => (c, e)

/-- The ends of the kept edge at position `l`: its first end and, if it names a pair, the first
end of the dropped edge of the pair; otherwise its own second end. -/
def fEnd (cs : List (ℕ × List (ℕ × ℕ × Bool))) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) (l : ℕ × ℕ) :
    ℕ × ℕ × Bool :=
  let t := (cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)
  match ps.find? (fun p => p.2 == l) with
  | some p => (fOffset cs l.1 + t.1,
      fOffset cs p.1.1 + ((cs.getD p.1.1 (0, [])).2.getD p.1.2 (0, 0, false)).1, true)
  | none => (fOffset cs l.1 + t.1, if t.2.2 then fOffset cs l.1 + t.2.1 else 0, t.2.2)

/-- The glued table. -/
def fGlue (cs : List (ℕ × List (ℕ × ℕ × Bool))) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ℕ × List (ℕ × ℕ × Bool) :=
  ((cs.map Prod.fst).sum, (fKept cs ps).map (fEnd cs ps))

section Glue

variable {ι J : Type} [Fintype ι] [Fintype J] {F : ι → Multipole}
  [DecidableEq J] [DecidableEq ι] [∀ i, DecidableEq (F i).Vertex] [∀ i, DecidableEq (F i).Edge]

/-- The position of an edge of the family. -/
def loc (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (e : Edge F) : ℕ × ℕ :=
  (A.values.idxOf e.1, (D e.1).edges.values.idxOf e.2)

/-- The flat tables of the components. -/
def flatComps (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) :
    List (ℕ × List (ℕ × ℕ × Bool)) :=
  A.values.map fun i => flatM (D i).data

/-- The positions of the dropped edge and of the naming edge of every pair. -/
def flatPairs (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) {pd : PairData F J}
    (P : PairView pd) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  P.indices.values.map fun j => (loc A D (P.drop j), loc A D (P.name j))

omit [Fintype ι] [(i : ι) → DecidableEq (F i).Vertex] in
theorem loc_injective (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) :
    Function.Injective (loc A D) := by
  rintro ⟨a, e⟩ ⟨b, f⟩ h
  simp only [loc, Prod.mk.injEq] at h
  obtain rfl := Enum.idxOf_injective A h.1
  rw [Enum.idxOf_injective (D a).edges h.2]

/-- The flat table of any multipole view. -/
theorem flatM_data {G : Multipole} [DecidableEq G.Vertex] [DecidableEq G.Edge]
    (D : MultipoleView G) :
    flatM D.data = (D.vertices.values.length, D.edges.values.map fun r =>
      (D.vertices.values.idxOf (D.ends r).1, ((D.ends r).2.map D.vertices.values.idxOf).getD 0,
        (D.ends r).2.isSome)) := by
  simp only [flatM]
  congr 1
  rw [← Enum.map_equiv D.edges]
  congr 1
  funext e
  simp [KempeClawFree.Executable.vector_get_ofFn, Option.map_map, Function.comp_def,
    Enum.equiv_symm_val]

omit [Fintype ι] in
theorem getD_flatComps (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (a : ι) :
    (flatComps A D).getD (A.values.idxOf a) (0, []) = flatM (D a).data := by
  simp only [flatComps]
  rw [List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt A a), List.getElem_map]
  congr
  all_goals exact Enum.getElem_idxOf A a

omit [Fintype ι] in
theorem getD_getD_flatComps (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (a : ι)
    (x : (F a).Edge) :
    ((flatComps A D).getD (A.values.idxOf a) (0, [])).2.getD ((D a).edges.values.idxOf x)
        (0, 0, false) =
      ((D a).vertices.values.idxOf ((D a).ends x).1,
        (((D a).ends x).2.map (D a).vertices.values.idxOf).getD 0, ((D a).ends x).2.isSome) := by
  rw [getD_flatComps, flatM_data]
  simp only
  rw [List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt (D a).edges x), List.getElem_map]
  simp only [Enum.getElem_idxOf]

omit [Fintype ι] in
theorem getD_getD_flatComps_loc (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (e : Edge F) :
    ((flatComps A D).getD (loc A D e).1 (0, [])).2.getD (loc A D e).2 (0, 0, false) =
      ((D e.1).vertices.values.idxOf ((D e.1).ends e.2).1,
        (((D e.1).ends e.2).2.map (D e.1).vertices.values.idxOf).getD 0,
        ((D e.1).ends e.2).2.isSome) :=
  getD_getD_flatComps A D e.1 e.2

omit [Fintype ι] in
omit [DecidableEq ι] in
theorem fOffset_flatComps (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (c : ℕ) :
    fOffset (flatComps A D) c = ((A.values.take c).map fun x => (D x).vertices.values.length).sum := by
  simp only [fOffset, flatComps, List.map_take, List.map_map]
  congr 2

omit [Fintype J] [DecidableEq J] in
theorem glueView_vertices_idxOf (A : Enumeration ι) (D : ∀ i, MultipoleView (F i))
    (pd : PairData F J) (P : PairView pd) (a : ι) (v : (F a).Vertex) :
    (glueView A D pd P).vertices.values.idxOf ⟨a, v⟩ =
      fOffset (flatComps A D) (A.values.idxOf a) + (D a).vertices.values.idxOf v := by
  change (A.sigma fun i => (D i).vertices).values.idxOf ⟨a, v⟩ = _
  rw [Enum.sigma_values, Enum.idxOf_flatMap_sigma _ A.nodup _ (A.complete a)
    ((D a).vertices.complete v), fOffset_flatComps]

omit [Fintype J] [DecidableEq J] in
omit [Fintype ι] [(i : ι) → DecidableEq (F i).Vertex] in
theorem kept_iff_any (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (pd : PairData F J)
    (P : PairView pd) (e : Edge F) :
    pd.toPairing.Kept e ↔ ((flatPairs A D P).any fun q => q.1 == loc A D e) = false := by
  rw [PairData.kept_iff]
  simp only [flatPairs, List.any_map, Function.comp_def, List.any_eq_false, beq_iff_eq,
    (loc_injective A D).eq_iff, P.drop_eq]
  exact ⟨fun h j _ => h j, fun h j => h j (P.indices.complete j)⟩

omit [Fintype J] [DecidableEq J] in
theorem glueView_edges_val (A : Enumeration ι) (D : ∀ i, MultipoleView (F i))
    (pd : PairData F J) (P : PairView pd) :
    (glueView A D pd P).edges.values.map Subtype.val =
      (A.values.flatMap fun a => (D a).edges.values.map (Sigma.mk a)).filter
        (fun e => !((flatPairs A D P).any fun q => q.1 == loc A D e)) := by
  simp only [glueView, Enumeration.subtype, List.map_map, Function.comp_def]
  rw [List.attach_map_subtype_val, Enum.sigma_values]
  apply List.filter_congr
  intro e _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [kept_iff_any A D pd P e]
  simp

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem kept_loc (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (pd : PairData F J)
    (P : PairView pd) :
    ((A.values.flatMap fun a => (D a).edges.values.map (Sigma.mk a)).filter
        (fun e => !((flatPairs A D P).any fun q => q.1 == loc A D e))).map (loc A D) =
      fKept (flatComps A D) (flatPairs A D P) := by
  rw [List.filter_flatMap, List.map_flatMap]
  simp only [fKept, flatComps, List.length_map]
  rw [← map_val_finRange A.values.length, List.flatMap_map]
  conv_lhs => rw [← List.map_get_finRange A.values]
  rw [List.flatMap_map]
  congr 1
  funext c
  have hc : A.values.idxOf (A.values.get c) = c.val := Enum.idxOf_getElem A c c.isLt
  rw [← hc]
  have hg := getD_flatComps A D (A.values.get c)
  simp only [flatComps] at hg
  rw [hg, flatM_data]
  simp only [List.length_map]
  rw [← map_val_finRange, List.filter_map, List.map_map]
  conv_lhs => rw [← List.map_get_finRange (D (A.values.get c)).edges.values]
  simp only [List.filter_map, List.map_map]
  have hi : ∀ i : Fin (D (A.values.get c)).edges.values.length,
      (D (A.values.get c)).edges.values.idxOf ((D (A.values.get c)).edges.values.get i) = i.val :=
    fun i => Enum.idxOf_getElem _ i i.isLt
  congr 1
  · funext i
    simp only [Function.comp_apply, loc, hi]
  · congr 1
    funext i
    simp only [Function.comp_apply, loc, hi]

omit [Fintype J] [DecidableEq J] in
omit [Fintype ι] [(i : ι) → DecidableEq (F i).Vertex] in
theorem find?_flatPairs (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (pd : PairData F J)
    (P : PairView pd) (e : Edge F) :
    (flatPairs A D P).find? (fun q => q.2 == loc A D e) =
      (P.indices.values.find? fun j => decide (P.name j = e)).map
        (fun j => (loc A D (P.drop j), loc A D (P.name j))) := by
  rw [flatPairs, List.find?_map]
  congr 2
  funext j
  show (loc A D (P.name j) == loc A D e) = decide (P.name j = e)
  rw [beq_eq_decide]
  exact decide_eq_decide.mpr (loc_injective A D).eq_iff

omit [Fintype J] [DecidableEq J] in
theorem glueView_end (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (pd : PairData F J)
    (P : PairView pd) (r : (glue pd.toPairing).Edge) :
    ((glueView A D pd P).vertices.values.idxOf ((glueView A D pd P).ends r).1,
      (((glueView A D pd P).ends r).2.map (glueView A D pd P).vertices.values.idxOf).getD 0,
      ((glueView A D pd P).ends r).2.isSome) =
      fEnd (flatComps A D) (flatPairs A D P) (loc A D r.val) := by
  obtain ⟨⟨a, x⟩, hr⟩ := r
  have hlp : P.lookupPartner ⟨a, x⟩ =
      (P.indices.values.find? fun j => decide (P.name j = ⟨a, x⟩)).map P.drop := rfl
  have hends : (glueView A D pd P).ends ⟨⟨a, x⟩, hr⟩ =
      (⟨a, ((D a).ends x).1⟩, (P.lookupPartner ⟨a, x⟩).elim (((D a).ends x).2.map (Sigma.mk a))
        fun e => some ⟨e.1, ((D e.1).ends e.2).1⟩) := rfl
  rw [hends, hlp]
  have hv := glueView_vertices_idxOf A D pd P
  cases h : P.indices.values.find? (fun j => decide (P.name j = ⟨a, x⟩)) with
  | none =>
    have hf : (flatPairs A D P).find? (fun q => q.2 == loc A D ⟨a, x⟩) = none := by
      rw [find?_flatPairs, h]
      rfl
    simp only [fEnd, hf, getD_getD_flatComps_loc, Option.map_none, Option.elim_none]
    cases hp : ((D a).ends x).2 with
    | none =>
      simp only [Option.map_none, Option.getD_none, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      erw [hv]
      rfl
    | some v =>
      simp only [Option.map_some, Option.getD_some, Option.isSome_some, ite_true]
      erw [hv, hv]
      rfl
  | some j =>
    have hf : (flatPairs A D P).find? (fun q => q.2 == loc A D ⟨a, x⟩) =
        some (loc A D (P.drop j), loc A D (P.name j)) := by
      rw [find?_flatPairs, h]
      rfl
    simp only [fEnd, hf, getD_getD_flatComps_loc, Option.map_some, Option.elim_some,
      Option.getD_some, Option.isSome_some]
    erw [hv, glueView_vertices_idxOf A D pd P (P.drop j).1]
    rfl

omit [Fintype J] [DecidableEq J] in
theorem flatM_glueView (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) (pd : PairData F J)
    (P : PairView pd) :
    flatM (glueView A D pd P).data = fGlue (flatComps A D) (flatPairs A D P) := by
  rw [flatM_data, fGlue]
  congr 1
  · change (A.sigma fun i => (D i).vertices).values.length = _
    rw [Enum.sigma_values, List.length_flatMap]
    simp [flatComps, flatM_data, Function.comp_def]
  · rw [← kept_loc A D pd P, ← glueView_edges_val A D pd P, List.map_map, List.map_map]
    apply List.map_congr_left
    intro r _
    exact glueView_end A D pd P r

end Glue

end KempeComplexity.Reduction
