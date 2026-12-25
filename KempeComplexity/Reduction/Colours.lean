import KempeComplexity.Reduction.Network

/-!
# The colors of the gadget network on flat data

The executable colors of the network (`Compiler.networkColours`) lift a canonical 3-coloring of
the network for three colors (`Canonical.colour`, built from a Tait coloring `τ` and an
orientation `x` of the source) through the cover of each gadget (`Covers.networkCover`). This file
computes the same colors on flat data:

* `ColourTables` and `colourTables hk`: the cover tables of the four `k`-gadgets and the canonical
  color tables of the 3-gadgets, constants for a fixed number `k` of colors;
* `fColour`: the color of the kept edge at a position, from the source, `τ` and `x`;
* `fNetworkColours`: the colors of all kept edges.

`vals_networkColours` proves that `fNetworkColours` agrees with the executable colors.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.ProtectedGates.Gates (PairData input output triangle pendant)

/-! ## Constant tables -/

/-- The cover tables of a gadget, edge by edge in the order of the gadget's table: whether the
edge is added, its added color, whether it is parallel, whether it is the first of its pair, and
the position of the edge of the 3-gadget under it. -/
structure CoverTab where
  added : List Bool
  addedCol : List ℕ
  parallel : List Bool
  first : List Bool
  lower : List ℕ

/-- The cover tables of a gadget view `D'` over a 3-gadget view `D3`. -/
noncomputable def coverTab {F' F : Multipole} {R : KempeClawFree.AddedColours.RawCoverData F' F}
    [DecidableEq F'.Edge] [DecidableEq F.Edge] (D' : MultipoleView F') (D3 : MultipoleView F)
    (C : ColourCover R) : CoverTab where
  added := D'.edges.values.map C.added
  addedCol := D'.edges.values.map C.addedColour
  parallel := D'.edges.values.map C.parallel
  first := D'.edges.values.map C.first
  lower := D'.edges.values.map fun e => D3.edges.values.idxOf (C.«over» e)

/-- The local state with code `c`: bit `j` of `c` for slot `j`. -/
def stateOf (c : ℕ) : KempeClawFree.ProtectedSource.State := fun j => Nat.testBit c j.val

/-- The code of a local state. -/
def stateCode (β : KempeClawFree.ProtectedSource.State) : ℕ :=
  bi (β 0) + 2 * bi (β 1) + 4 * bi (β 2)

/-- A color `0, 1, 2` from a number. -/
def fin3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

/-- The constant tables for the colors of the network. -/
structure ColourTables where
  cAnd : CoverTab
  cOr : CoverTab
  cTri : CoverTab
  cNeg : CoverTab
  sAnd : List (List ℕ)
  sOr : List (List ℕ)
  tri3 : List ℕ
  w3 : List (List ℕ)

section Tables

variable {k : ℕ} (hk : 3 ≤ k)

/-- The color tables computed by the executable covers and canonical colorings. -/
noncomputable def colourTables : ColourTables where
  cAnd := coverTab (Gadgets.gateView hk .and) (Gadgets.gateView (le_refl 3) .and)
    (Covers.gateCover hk .and)
  cOr := coverTab (Gadgets.gateView hk .or) (Gadgets.gateView (le_refl 3) .or)
    (Covers.gateCover hk .or)
  cTri := coverTab (Gadgets.triangleView k) (Gadgets.triangleView 3) (Covers.triangleCover k)
  cNeg := coverTab (Gadgets.negatorView k) (Gadgets.negatorView 3) (Covers.negatorCover k)
  sAnd := (List.range 8).map fun c => (Gadgets.gateView (le_refl 3) .and).edges.values.map
    fun e => (Canonical.sigma .and (stateOf c) e).val
  sOr := (List.range 8).map fun c => (Gadgets.gateView (le_refl 3) .or).edges.values.map
    fun e => (Canonical.sigma .or (stateOf c) e).val
  tri3 := (Gadgets.triangleView 3).edges.values.map fun e =>
    match e with
    | ⟨.inl j, _⟩ => (j + 2 : Fin 3).val
    | ⟨.inr j, _⟩ => j.val
  w3 := (List.range 81).map fun c => (Gadgets.negatorView 3).edges.values.map fun e =>
    (KempeClawFree.CubicNegators.Three.w3Colouring (fin3 (c / 27)) (fin3 (c / 9)) (fin3 (c / 3))
      (fin3 c) e).val

end Tables

/-! ## Flat colors -/

/-- `Protected.Gates.gamma`. -/
def fGamma (t : Bool) (j : ℕ) : ℕ := (if t then [1, 0, 0] else [1, 0, 1]).getD j 0

/-- `CubicNegators.Three.third` on colors `0, 1, 2`. -/
def fThird (a b : ℕ) : ℕ := (6 - a - b) % 3

/-- `DigonSeries.Adding.otherTwoD`, first or second component. -/
def fOther (a : ℕ) (first : Bool) : ℕ :=
  if first then (if a = 0 then 1 else 0) else (if a = 2 then 1 else 2)

/-- The edge at slot `j` of vertex `v`, and the end of that edge at `v`. -/
def fSlotAt (S : FlatS) (v j : ℕ) : ℕ × Bool := (S.slotAt.getD v []).getD j (0, false)

/-- `Canonical.tau`: the Tait color of the edge at slot `j` of vertex `v`. -/
def fTau (S : FlatS) (τ : List ℕ) (v j : ℕ) : ℕ := τ.getD (fSlotAt S v j).1 0

/-- `ProtectedSource.Graph.localState`: whether the edge at slot `j` of `v` points to `v`. -/
def fLocalBit (S : FlatS) (x : List Bool) (v j : ℕ) : Bool :=
  x.getD (fSlotAt S v j).1 false == (fSlotAt S v j).2

/-- The code of the local state of vertex `v`. -/
def fStateCode (S : FlatS) (x : List Bool) (v : ℕ) : ℕ :=
  bi (fLocalBit S x v 0) + 2 * bi (fLocalBit S x v 1) + 4 * bi (fLocalBit S x v 2)

/-- `Canonical.first`. -/
def fFirst (S : FlatS) (τ : List ℕ) (f i : ℕ) : ℕ :=
  if i < fWl S f then
    fTau S τ (fEndV S f false) (fGamma (fKind S (fEndV S f false)) (fEndSlot S f false))
  else fTau S τ (fEndV S f true) (fGamma (fKind S (fEndV S f true)) (fEndSlot S f true))

/-- `Canonical.equal`. -/
def fEqual (S : FlatS) (x : List Bool) (f i : ℕ) : Bool :=
  xor (xor (fLocalBit S x (fEndV S f false) (fEndSlot S f false))
    (fPBit (fKind S (fEndV S f false)) (fEndSlot S f false))) (i % 2 == 1)

/-- `Canonical.second`. -/
def fSecond (S : FlatS) (τ : List ℕ) (x : List Bool) (f i : ℕ) : ℕ :=
  if fEqual S x f i then fFirst S τ f i else fThird (τ.getD f 0) (fFirst S τ f i)

/-- For each component position: `(0, z, 0)` for the gate of vertex `z`, `(1, z, 0)` for its
triangle, `(2, f, i)` for negator `i` of the wire of edge `f`. -/
def fCompInfo (S : FlatS) : List (ℕ × ℕ × ℕ) :=
  (List.range S.n).map (fun z => (0, z, 0)) ++ (List.range S.n).map (fun z => (1, z, 0)) ++
    (List.range S.ends.length).flatMap fun f => (List.range (fWl S f)).map fun i => (2, f, i)

/-- `Canonical.component`: the canonical color of the edge at position `l` of the network for
three colors. -/
def fCanon (C : ColourTables) (S : FlatS) (τ : List ℕ) (x : List Bool) (l : ℕ × ℕ) : ℕ :=
  if ((fCompInfo S).getD l.1 (0, 0, 0)).1 = 0 then
    fTau S τ ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
      (((if fKind S ((fCompInfo S).getD l.1 (0, 0, 0)).2.1 then C.sOr else C.sAnd).getD
        (fStateCode S x ((fCompInfo S).getD l.1 (0, 0, 0)).2.1) []).getD l.2 0)
  else if ((fCompInfo S).getD l.1 (0, 0, 0)).1 = 1 then
    fTau S τ ((fCompInfo S).getD l.1 (0, 0, 0)).2.1 (C.tri3.getD l.2 0)
  else
    (C.w3.getD (27 * fFirst S τ ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
        ((fCompInfo S).getD l.1 (0, 0, 0)).2.2 +
      9 * fSecond S τ x ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
        ((fCompInfo S).getD l.1 (0, 0, 0)).2.2 +
      3 * fFirst S τ ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
        (((fCompInfo S).getD l.1 (0, 0, 0)).2.2 + 1) +
      fSecond S τ x ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
        (((fCompInfo S).getD l.1 (0, 0, 0)).2.2 + 1)) []).getD l.2 0

/-- The representative of position `l`: the position naming its pair if it is dropped. -/
def fRep (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) (l : ℕ × ℕ) : ℕ × ℕ :=
  ((ps.find? fun p => p.1 == l).map Prod.snd).getD l

/-- The cover table of the component at position `c`. -/
def fCover (C : ColourTables) (S : FlatS) (c : ℕ) : CoverTab :=
  if c < S.n then (if fKind S c then C.cOr else C.cAnd)
  else if c < 2 * S.n then C.cTri else C.cNeg

/-- The color of the kept edge at position `l` (`ColourCover.lift`). -/
def fColour (k : ℕ) (T3 : Tables) (C : ColourTables) (S : FlatS) (τ : List ℕ) (x : List Bool)
    (l : ℕ × ℕ) : ℕ :=
  if (fCover C S l.1).added.getD l.2 false then (fCover C S l.1).addedCol.getD l.2 0 % k
  else if (fCover C S l.1).parallel.getD l.2 false then
    fOther (fCanon C S τ x (fRep (fPairs 3 T3 S) (l.1, (fCover C S l.1).lower.getD l.2 0)))
      ((fCover C S l.1).first.getD l.2 false)
  else fCanon C S τ x (fRep (fPairs 3 T3 S) (l.1, (fCover C S l.1).lower.getD l.2 0))

/-- The colors of the network. -/
def fNetworkColours (k : ℕ) (Tk T3 : Tables) (C : ColourTables) (S : FlatS) (τ : List ℕ)
    (x : List Bool) : List ℕ :=
  (fKept (fComps Tk S) (fPairs k Tk S)).map (fColour k T3 C S τ x)

/-! ## Agreement: table lookups -/

theorem getD_values_map {α β : Type} [DecidableEq α] (A : Enumeration α) (f : α → β) (a : α)
    (d : β) : (A.values.map f).getD (A.values.idxOf a) d = f a := by
  rw [List.getD_eq_getElem _ _ (by simpa using Enum.idxOf_lt A a), List.getElem_map,
    Enum.getElem_idxOf]

theorem getD_map_range {β : Type} {m : ℕ} (g : ℕ → β) {c : ℕ} (hc : c < m) (d : β) :
    ((List.range m).map g).getD c d = g c := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

theorem stateOf_stateCode (β : KempeClawFree.ProtectedSource.State) : stateOf (stateCode β) = β := by
  funext j
  fin_cases j <;> cases h0 : β 0 <;> cases h1 : β 1 <;> cases h2 : β 2 <;>
    simp_all [stateOf, stateCode, bi] <;> decide

theorem stateCode_lt (β : KempeClawFree.ProtectedSource.State) : stateCode β < 8 := by
  simp only [stateCode, bi]
  split_ifs <;> omega

theorem fGamma_eq (t : KempeClawFree.ConstraintLogic.VertexType) (j : KempeClawFree.ProtectedSource.Slot) :
    fGamma (decide (t = .or)) j.val = (KempeClawFree.ProtectedGates.Protected.Gates.gamma t j).val := by
  cases t <;> fin_cases j <;> rfl

theorem fThird_eq (a b : Fin 3) :
    fThird a.val b.val = (KempeClawFree.CubicNegators.Three.third a b).val := by
  fin_cases a <;> fin_cases b <;> rfl

theorem fOther_true (a : Fin 3) :
    fOther a.val true = (KempeClawFree.DigonSeries.Adding.otherTwoD a).1.val := by
  fin_cases a <;> rfl

theorem fOther_false (a : Fin 3) :
    fOther a.val false = (KempeClawFree.DigonSeries.Adding.otherTwoD a).2.val := by
  fin_cases a <;> rfl

section TableLookups

variable {k : ℕ} (hk : 3 ≤ k)

theorem coverTab_gate (t : KempeClawFree.ConstraintLogic.VertexType) :
    (if decide (t = .or) then (colourTables hk).cOr else (colourTables hk).cAnd) =
      coverTab (Gadgets.gateView hk t) (Gadgets.gateView (le_refl 3) t) (Covers.gateCover hk t) := by
  cases t <;> rfl

theorem sigma_lookup (t : KempeClawFree.ConstraintLogic.VertexType) (β : KempeClawFree.ProtectedSource.State)
    (e : (KempeClawFree.ProtectedGates.Protected.Gates.gate (le_refl 3) t).Edge) :
    ((if decide (t = .or) then (colourTables hk).sOr else (colourTables hk).sAnd).getD
        (stateCode β) []).getD ((Gadgets.gateView (le_refl 3) t).edges.values.idxOf e) 0 =
      (Canonical.sigma t β e).val := by
  have hb := stateCode_lt β
  cases t <;> simp only [colourTables, decide_true, decide_false, reduceCtorEq, ite_true,
    ite_false, Bool.false_eq_true] <;>
    rw [getD_map_range _ hb, getD_values_map, stateOf_stateCode]

theorem w3_lookup (a b c d : Fin 3) (e : (KempeClawFree.Negators.Negator.negator 3).Edge) :
    ((colourTables hk).w3.getD (27 * a.val + 9 * b.val + 3 * c.val + d.val) []).getD
        ((Gadgets.negatorView 3).edges.values.idxOf e) 0 =
      (KempeClawFree.CubicNegators.Three.w3Colouring a b c d e).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [colourTables]
  rw [getD_map_range _ (by omega), getD_values_map]
  congr 3 <;> apply Fin.ext <;> simp only [fin3] <;> omega

end TableLookups

/-! ## Agreement: the canonical colors -/

theorem sum_range_succ_map (w : ℕ → ℕ) (f : ℕ) :
    ((List.range (f + 1)).map w).sum = ((List.range f).map w).sum + w f := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_range_mono (w : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).map w).sum ≤ ((List.range b).map w).sum := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [sum_range_succ_map]
      have := ih (by omega)
      omega
    · rw [show a = b + 1 by omega]

theorem length_flatMap_range {β : Type} (m : ℕ) (w : ℕ → ℕ) (g : ℕ → ℕ → β) :
    ((List.range m).flatMap fun f => (List.range (w f)).map (g f)).length =
      ((List.range m).map w).sum := by
  rw [List.length_flatMap]
  simp

theorem getElem?_flatMap_range {β : Type} (m : ℕ) (w : ℕ → ℕ) (g : ℕ → ℕ → β) {f i : ℕ}
    (hf : f < m) (hi : i < w f) :
    ((List.range m).flatMap fun f => (List.range (w f)).map (g f))[
      ((List.range f).map w).sum + i]? = some (g f i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge f m with hfm | hfm
    · have hle := sum_range_mono w (show f + 1 ≤ m by omega)
      rw [sum_range_succ_map] at hle
      rw [List.getElem?_append_left (by rw [length_flatMap_range]; omega)]
      exact ih hfm
    · obtain rfl : f = m := by omega
      rw [List.getElem?_append_right (by rw [length_flatMap_range]; omega), length_flatMap_range]
      simp [hi]

section Generic

variable {I : Input} [DecidableEq I.X.V] [DecidableEq I.X.E] {V : Enumeration I.X.V}
  {E : Enumeration I.X.E} {S : FlatS}

/-- `Lists` together with the slot table of the flat source. -/
structure ListsC (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E] (V : Enumeration I.X.V)
    (E : Enumeration I.X.E) (S : FlatS) : Prop extends Lists I V E S where
  slotAt : S.slotAt = V.values.map fun v => (List.finRange 3).map fun j =>
    (E.values.idxOf (I.X.edgeAt v j), I.X.endAt v j)

theorem ListsC.fSlotAt (h : ListsC I V E S) (v : I.X.V) (j : KempeClawFree.ProtectedSource.Slot) :
    fSlotAt S (V.values.idxOf v) j.val = (E.values.idxOf (I.X.edgeAt v j), I.X.endAt v j) := by
  rw [KempeComplexity.Reduction.fSlotAt, h.slotAt, getD_values_map, getD_map_finRange]

theorem ListsC.fTau (h : ListsC I V E S) (τ : I.X.E → Fin 3) (v : I.X.V)
    (j : KempeClawFree.ProtectedSource.Slot) :
    fTau S (E.values.map fun f => (τ f).val) (V.values.idxOf v) j.val =
      (τ (I.X.edgeAt v j)).val := by
  rw [KempeComplexity.Reduction.fTau, h.fSlotAt, getD_values_map]

theorem ListsC.fLocalBit (h : ListsC I V E S) (x : I.X.Orientation) (v : I.X.V)
    (j : KempeClawFree.ProtectedSource.Slot) :
    fLocalBit S (E.values.map x) (V.values.idxOf v) j.val = I.X.localState x v j := by
  rw [KempeComplexity.Reduction.fLocalBit, h.fSlotAt]
  simp only
  rw [getD_values_map, beq_eq_decide]
  rfl

theorem ListsC.fStateCode (h : ListsC I V E S) (x : I.X.Orientation) (v : I.X.V) :
    fStateCode S (E.values.map x) (V.values.idxOf v) = stateCode (I.X.localState x v) := by
  have h0 := h.fLocalBit x v 0
  have h1 := h.fLocalBit x v 1
  have h2 := h.fLocalBit x v 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  simp only [KempeComplexity.Reduction.fStateCode, stateCode, h0, h1, h2]

theorem ListsC.fFirst (h : ListsC I V E S) (τ : I.X.E → Fin 3) (f : I.X.E) (i : ℕ) :
    fFirst S (E.values.map fun f => (τ f).val) (E.values.idxOf f) i =
      (Canonical.first I τ f i).val := by
  simp only [KempeComplexity.Reduction.fFirst, Canonical.first, Network.wireLength_eq, h.fWl,
    h.fEndV, h.fKind, h.fEndSlot,
    fGamma_eq, h.fTau, Canonical.tau]
  split_ifs with hi <;> simp [hi]

theorem ListsC.fEqual (h : ListsC I V E S) (x : I.X.Orientation) (f : I.X.E) (i : ℕ) :
    fEqual S (E.values.map x) (E.values.idxOf f) i = Canonical.equal I x f i := by
  simp only [KempeComplexity.Reduction.fEqual, Canonical.equal, h.fEndV, h.fEndSlot, h.fLocalBit,
    h.fKind, fPBit_eq,
    beq_eq_decide]

theorem ListsC.fSecond (h : ListsC I V E S) (τ : I.X.E → Fin 3) (x : I.X.Orientation)
    (f : I.X.E) (i : ℕ) :
    fSecond S (E.values.map fun f => (τ f).val) (E.values.map x) (E.values.idxOf f) i =
      (Canonical.second I τ x f i).val := by
  simp only [KempeComplexity.Reduction.fSecond, Canonical.second, h.fEqual, h.fFirst,
    getD_values_map, fThird_eq]
  split_ifs <;> simp [*]

omit [DecidableEq I.X.E] in
theorem Lists.compInfo_gate (h : Lists I V E S) (z : I.X.V) :
    (fCompInfo S).getD (V.values.idxOf z) (0, 0, 0) = (0, V.values.idxOf z, 0) := by
  have hz := Enum.idxOf_lt V z
  rw [fCompInfo, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_left (by simp [h.n]; omega), List.getElem?_map, List.getElem?_range
      (by rw [h.n]; omega)]
  rfl

omit [DecidableEq I.X.E] in
theorem Lists.compInfo_tri (h : Lists I V E S) (z : I.X.V) :
    (fCompInfo S).getD (V.values.length + V.values.idxOf z) (0, 0, 0) =
      (1, V.values.idxOf z, 0) := by
  have hz := Enum.idxOf_lt V z
  rw [fCompInfo, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by simp [h.n]), List.getElem?_append_left (by simp [h.n]; omega),
    List.getElem?_map]
  simp only [List.length_map, List.length_range, h.n, Nat.add_sub_cancel_left]
  rw [List.getElem?_range hz]
  rfl

theorem Lists.compInfo_wire (h : Lists I V E S) (f : I.X.E) {i : ℕ} (hi : i < I.wireLength f) :
    (fCompInfo S).getD (fWireOff S (E.values.idxOf f) + i) (0, 0, 0) =
      (2, E.values.idxOf f, i) := by
  have hf := Enum.idxOf_lt E f
  have hw : i < KempeComplexity.Reduction.fWl S (E.values.idxOf f) := by rw [h.fWl]; exact hi
  rw [fCompInfo, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [fWireOff]; omega)]
  simp only [List.length_append, List.length_map, List.length_range, fWireOff]
  rw [show 2 * S.n + ((List.range (E.values.idxOf f)).map
        (KempeComplexity.Reduction.fWl S)).sum + i - (S.n + S.n) =
      ((List.range (E.values.idxOf f)).map (KempeComplexity.Reduction.fWl S)).sum + i by omega,
    getElem?_flatMap_range _ _ _ (by rw [h.length_ends]; exact hf) hw]
  rfl

end Generic

/-! ## Agreement: representatives, covers and colors -/

theorem loc_cachedRepresentative {ι J : Type} [Fintype ι] [Fintype J] {F : ι → Multipole}
    [DecidableEq J] [DecidableEq ι] [∀ i, DecidableEq (F i).Vertex] [∀ i, DecidableEq (F i).Edge]
    (A : Enumeration ι) (D : ∀ i, MultipoleView (F i)) {pd : PairData F J} (P : PairView pd)
    (e : Edge F) :
    loc A D (P.cachedRepresentative e).val = fRep (flatPairs A D P) (loc A D e) := by
  have hc : (P.cachedRepresentative e).val =
      ((P.indices.values.find? fun j => decide (P.drop j = e)).map P.name).getD e := rfl
  have hf : (flatPairs A D P).find? (fun p => p.1 == loc A D e) =
      (P.indices.values.find? fun j => decide (P.drop j = e)).map
        (fun j => (loc A D (P.drop j), loc A D (P.name j))) := by
    rw [flatPairs, List.find?_map]
    congr 2
    funext j
    show (loc A D (P.drop j) == loc A D e) = decide (P.drop j = e)
    rw [beq_eq_decide]
    exact decide_eq_decide.mpr (loc_injective A D).eq_iff
  rw [hc, fRep, hf]
  cases P.indices.values.find? (fun j => decide (P.drop j = e)) <;> rfl

section CoverTabs

variable {F' F : Multipole} {R : KempeClawFree.AddedColours.RawCoverData F' F} [DecidableEq F'.Edge]
  [DecidableEq F.Edge] (D' : MultipoleView F') (D3 : MultipoleView F) (C : ColourCover R)
  (e : F'.Edge)

theorem coverTab_added : (coverTab D' D3 C).added.getD (D'.edges.values.idxOf e) false =
    C.added e := getD_values_map _ _ _ _

theorem coverTab_addedCol : (coverTab D' D3 C).addedCol.getD (D'.edges.values.idxOf e) 0 =
    C.addedColour e := getD_values_map _ _ _ _

theorem coverTab_parallel : (coverTab D' D3 C).parallel.getD (D'.edges.values.idxOf e) false =
    C.parallel e := getD_values_map _ _ _ _

theorem coverTab_first : (coverTab D' D3 C).first.getD (D'.edges.values.idxOf e) false =
    C.first e := getD_values_map _ _ _ _

theorem coverTab_lower : (coverTab D' D3 C).lower.getD (D'.edges.values.idxOf e) 0 =
    D3.edges.values.idxOf (C.«over» e) := getD_values_map _ _ _ _

end CoverTabs

section Colour

variable {I : Input} [DecidableEq I.X.V] [DecidableEq I.X.E] {V : Enumeration I.X.V}
  {E : Enumeration I.X.E} {S : FlatS} {k : ℕ} (hk : 3 ≤ k)

theorem lift_val {F' F : Multipole} {R : KempeClawFree.AddedColours.RawCoverData F' F}
    (D : ColourCover R) (c : F.Edge → Fin 3) (e : F'.Edge) :
    (D.lift hk c e).val = if D.added e then D.addedColour e % k
      else if D.parallel e then fOther (c (D.«over» e)).val (D.first e)
      else (c (D.«over» e)).val := by
  unfold ColourCover.lift
  split_ifs <;> simp [fOther_true, fOther_false, *]

omit [DecidableEq I.X.E] in
theorem Lists.fCover_gate (h : Lists I V E S) (z : I.X.V) :
    fCover (colourTables hk) S (V.values.idxOf z) =
      coverTab (Gadgets.gateView hk (I.X.vertexType z))
        (Gadgets.gateView (le_refl 3) (I.X.vertexType z)) (Covers.gateCover hk (I.X.vertexType z)) := by
  have hz : V.values.idxOf z < S.n := by rw [h.n]; exact Enum.idxOf_lt V z
  simp only [fCover, hz, ite_true, h.fKind]
  exact coverTab_gate hk _

omit [DecidableEq I.X.E] in
theorem Lists.fCover_tri (h : Lists I V E S) (z : I.X.V) :
    fCover (colourTables hk) S (V.values.length + V.values.idxOf z) =
      coverTab (Gadgets.triangleView k) (Gadgets.triangleView 3) (Covers.triangleCover k) := by
  have hz := Enum.idxOf_lt V z
  have h1 : ¬ V.values.length + V.values.idxOf z < S.n := by rw [h.n]; omega
  have h2 : V.values.length + V.values.idxOf z < 2 * S.n := by rw [h.n]; omega
  simp only [fCover, h1, h2, ite_true, ite_false]
  rfl

theorem Lists.fCover_wire (_h : Lists I V E S) (f : I.X.E) (i : ℕ) :
    fCover (colourTables hk) S (fWireOff S (E.values.idxOf f) + i) =
      coverTab (Gadgets.negatorView k) (Gadgets.negatorView 3) (Covers.negatorCover k) := by
  have h1 : ¬ fWireOff S (E.values.idxOf f) + i < S.n := by simp only [fWireOff]; omega
  have h2 : ¬ fWireOff S (E.values.idxOf f) + i < 2 * S.n := by simp only [fWireOff]; omega
  simp only [fCover, h1, h2, ite_false]
  rfl

theorem ListsC.fCanon (h : ListsC I V E S) (τ : I.X.E → Fin 3) (x : I.X.Orientation)
    (e : Edge (I.comp (le_refl 3))) :
    KempeComplexity.Reduction.fCanon (colourTables hk) S (E.values.map fun f => (τ f).val)
        (E.values.map x)
        (loc (Network.components I V E) (Network.componentView I (le_refl 3)) e) =
      (Canonical.component I τ x e.1 e.2).val := by
  rcases e with ⟨(z | z) | ⟨f, i⟩, ol⟩
  · rw [loc_gate]
    simp only [KempeComplexity.Reduction.fCanon, h.compInfo_gate, ite_true, h.fKind,
      h.fStateCode, sigma_lookup, h.fTau]
    rfl
  · rw [loc_tri]
    simp only [KempeComplexity.Reduction.fCanon, h.compInfo_tri]
    simp only [show (1 : ℕ) = 0 ↔ False by decide, ite_false, ite_true]
    simp only [colourTables, getD_values_map]
    rcases ol with ⟨j | j, m⟩
    · exact h.fTau τ z (j + 2)
    · exact h.fTau τ z j
  · rw [loc_wire (h := h.toLists)]
    simp only [KempeComplexity.Reduction.fCanon, h.compInfo_wire f i.isLt]
    simp only [show (2 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 1 ↔ False by decide, ite_false,
      h.fFirst, h.fSecond]
    exact w3_lookup hk _ _ _ _ ol

theorem ListsC.fColour (h : ListsC I V E S) (τ : I.X.E → Fin 3) (x : I.X.Orientation)
    (r : (I.network hk).Edge) :
    KempeComplexity.Reduction.fColour k (tables (le_refl 3)) (colourTables hk) S
        (E.values.map fun f => (τ f).val) (E.values.map x)
        (loc (Network.components I V E) (Network.componentView I hk) r.val) =
      ((Covers.networkCover I E hk).lift hk (Canonical.colour I τ x) r).val := by
  have hp := flatPairs_network I V E (le_refl 3) h.toLists
  rw [lift_val]
  obtain ⟨⟨i, le⟩, hr⟩ := r
  rcases i with (z | z) | ⟨f, i⟩
  · simp only [KempeComplexity.Reduction.fColour, loc_gate, h.toLists.fCover_gate hk,
      coverTab_added, coverTab_addedCol, coverTab_parallel, coverTab_first, coverTab_lower]
    rw [← loc_gate I V E (le_refl 3) z, ← hp, ← loc_cachedRepresentative, h.fCanon hk]
    rfl
  · change (triangle k).Edge at le
    simp only [KempeComplexity.Reduction.fColour, loc_tri, h.toLists.fCover_tri hk]
    rw [coverTab_added, coverTab_addedCol, coverTab_parallel, coverTab_first, coverTab_lower,
      ← loc_tri I V E (le_refl 3) z, ← hp, ← loc_cachedRepresentative, h.fCanon hk]
    rfl
  · change (KempeClawFree.Negators.Negator.negator k).Edge at le
    simp only [KempeComplexity.Reduction.fColour, loc_wire (h := h.toLists),
      h.toLists.fCover_wire hk]
    rw [coverTab_added, coverTab_addedCol, coverTab_parallel, coverTab_first, coverTab_lower,
      ← loc_wire (I := I) (V := V) (E := E) (hk := le_refl 3) (h := h.toLists) (f := f) (i := i),
      ← hp, ← loc_cachedRepresentative,
      h.fCanon hk]
    rfl

theorem glue_cast_edges {ι : Type} {F : ι → Multipole} (i1 i2 : Fintype ι) (p : Pairing F)
    (h : @glue ι F i1 p = @glue ι F i2 p) (D : MultipoleView (@glue ι F i1 p)) :
    (h ▸ D).edges.values = D.edges.values := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

theorem finRange_map_listVector' {α β : Type} (L : List α) (φ : α → β) :
    (List.finRange L.length).map (fun e => φ ((listVector L).get e)) = L.map φ :=
  List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)

/-- **The colors of the network agree with `fNetworkColours`.** -/
theorem ListsC.vals_networkColours (h : ListsC I V E S) (τ : I.X.E → Fin 3)
    (x : I.X.Orientation) :
    vals (Compiler.networkColours I V E hk τ x) =
      fNetworkColours k (tables hk) (tables (le_refl 3)) (colourTables hk) S
        (E.values.map fun f => (τ f).val) (E.values.map x) := by
  have hc : ∀ r : (I.network hk).Edge,
      ((Covers.networkCover I E hk).lift hk (Canonical.colour I τ x) r).val =
        KempeComplexity.Reduction.fColour k (tables (le_refl 3)) (colourTables hk) S
          (E.values.map fun f => (τ f).val) (E.values.map x)
          (loc (Network.components I V E) (Network.componentView I hk) r.val) :=
    fun r => (h.fColour hk τ x r).symm
  unfold Compiler.networkColours finiteColours
  dsimp only
  erw [vals_ofFn, finRange_map_listVector' (Network.view I V E hk).edges.values
    (fun r => ((Covers.networkCover I E hk).lift hk (Canonical.colour I τ x) r).val)]
  unfold Network.view
  dsimp only
  rw [glue_cast_edges, fNetworkColours, ← flatComps_network (h := h.toLists),
    ← flatPairs_network (h := h.toLists), ← kept_loc,
    ← @glueView_edges_val _ _ (Network.components I V E).fintype,
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro r _
  exact hc r

end Colour

/-! ## The colors of the network of a prepared source -/

/-- The values of a vector of Booleans. -/
def bools {m : ℕ} (x : Vector Bool m) : List Bool := (List.finRange m).map x.get

section Prepared

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)
  (hprotected : (X.graph hX).Protected) {k : ℕ} (hk : 3 ≤ k)

theorem listsC_flatS :
    ListsC (Prepared.input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m)
      (flatS X) where
  toLists := lists_flatS X hX hloop hprotected
  slotAt := by
    simp only [flatS, FlatS.slotAt, Enum.fin_values]
    apply List.map_congr_left
    intro v _
    apply List.map_congr_left
    intro j _
    exact Prod.ext (Enum.idxOf_finRange _).symm rfl

/-- **The colors of the network of a prepared source agree with `fNetworkColours`.** -/
theorem vals_prepared_networkColours (τ : Vector (Fin 3) X.m) (x : Vector Bool X.m) :
    vals (Prepared.networkColours X hX hloop hprotected hk τ x) =
      fNetworkColours k (tables hk) (tables (le_refl 3)) (colourTables hk) (flatS X) (vals τ)
        (bools x) :=
  (listsC_flatS X hX hloop hprotected).vals_networkColours hk τ.get x.get

end Prepared

end KempeComplexity.Reduction
