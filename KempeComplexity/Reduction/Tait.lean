import KempeComplexity.Reduction.Source

/-!
# The Tait step of the source preparation on flat data

After the OR step, the source preparation (`KempeClawFreeProofs.Executable.SourceTait`) colors
the light edges greedily (`SourceLight.greedy`), finds the edges whose two ends see different
colors (mismatched edges), splits each such edge into a path with two new OR vertices, pairs the
ports of the same color (`SourcePairing`), and joins each pair by a four-vertex core. The result
carries a Tait coloring (`SourceTait.compile`), and orientations are lifted to it
(`SourceTait.encode`). This file computes all of it on flat data:

* `fGreedy`: the greedy colors, one per edge;
* `fPorts`, `fFibre`, `fCores`, `fEquiv`, `fEquivSymm`: ports, color fibres, cores, and the
  pairing;
* `fTait`, `fTaitColours`, `fTaitX`: the new source, its Tait coloring, and the lifted
  orientation.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.ProtectedSource KempeClawFree.ConstraintLogic KempeClawFree.SourcePreprocessing

/-! ## Greedy colors -/

/-- `SourceLight.available` on colors `0, 1, 2`, with `3` for no color. -/
def fAvail (a b : ℕ) : ℕ := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- `SourceLight.otherSlot`. -/
def fOtherSlot (j : ℕ) : ℕ := if j = 1 then 2 else if j = 2 then 1 else 0

/-- `SourceLight.neighbour`: the edge at the other light slot of the end of `e` on side `b`. -/
def fNeighbour (S : FlatS) (e : ℕ) (b : Bool) : ℕ :=
  (fSlotAt S (fEndV S e b) (fOtherSlot (fEndSlot S e b))).1

/-- One step of the greedy coloring: the color of edge `e` from the colors of the earlier
edges. -/
def fGreedyStep (S : FlatS) (acc : List ℕ) (e : ℕ) : ℕ :=
  if S.weights.getD e 0 = 0 then
    fAvail (if fNeighbour S e false < e then acc.getD (fNeighbour S e false) 3 else 3)
      (if fNeighbour S e true < e then acc.getD (fNeighbour S e true) 3 else 3)
  else 0

/-- The greedy colors of all edges (`SourceLight.greedy`). -/
def fGreedy (S : FlatS) : List ℕ :=
  (List.range S.ends.length).foldl (fun acc e => acc ++ [fGreedyStep S acc e]) []

/-! ## Colors at slots, mismatches and ports -/

/-- `SourceLight.colourAt`, from the greedy colors `G`. -/
def fColourAt (S : FlatS) (G : List ℕ) (v j : ℕ) : ℕ :=
  if fKind S v then j
  else if j = 0 then fAvail (G.getD (fSlotAt S v 1).1 0) (G.getD (fSlotAt S v 2).1 0)
  else G.getD (fSlotAt S v j).1 0

/-- `SourceLight.incColour`. -/
def fIncColour (S : FlatS) (G : List ℕ) (e : ℕ) (b : Bool) : ℕ :=
  fColourAt S G (fEndV S e b) (fEndSlot S e b)

/-- `SourceLight.mismatch`. -/
def fMismatch (S : FlatS) (G : List ℕ) (e : ℕ) : Bool :=
  fIncColour S G e false != fIncColour S G e true

/-- The mismatched edges, in increasing order. -/
def fMis (S : FlatS) (G : List ℕ) : List ℕ := (List.range S.ends.length).filter (fMismatch S G)

/-- The ports: each mismatched edge with each side (`SourcePairing.ports`). -/
def fPorts (S : FlatS) (G : List ℕ) : List (ℕ × Bool) :=
  (fMis S G).flatMap fun e => [(e, false), (e, true)]

/-- The color of a port (`SourcePairing.colour`). -/
def fPortColour (S : FlatS) (G : List ℕ) (g : ℕ × Bool) : ℕ := fIncColour S G g.1 (!g.2)

/-- The ports of color `c`, in the order of the ports. -/
def fFibre (S : FlatS) (G : List ℕ) (c : ℕ) : List (ℕ × Bool) :=
  (fPorts S G).filter fun g => fPortColour S G g == c

/-- The cores: for each color `c`, one core per pair of ports of color `c`. -/
def fCores (S : FlatS) (G : List ℕ) : List (ℕ × ℕ) :=
  [0, 1, 2].flatMap fun c => (List.range ((fFibre S G c).length / 2)).map fun i => (c, i)

/-- The pairing of a port: its core and its side (`SourcePairing.equiv`). -/
def fEquiv (S : FlatS) (G : List ℕ) (g : ℕ × Bool) : (ℕ × ℕ) × Bool :=
  ((fPortColour S G g, (fFibre S G (fPortColour S G g)).idxOf g / 2),
    (fFibre S G (fPortColour S G g)).idxOf g % 2 == 1)

/-- The port of a core on a side (`SourcePairing.equiv.symm`). -/
def fEquivSymm (S : FlatS) (G : List ℕ) (c i : ℕ) (b : Bool) : ℕ × Bool :=
  (fFibre S G c).getD (2 * i + bi b) (0, false)

/-! ## The new source -/

/-- The new vertex of a port. -/
def fVPort (S : FlatS) (G : List ℕ) (g : ℕ × Bool) : ℕ := S.n + (fPorts S G).idxOf g

/-- Vertex `q` (`L, T, R, B` as `0, 1, 2, 3`) of a core. -/
def fVCore (S : FlatS) (G : List ℕ) (c : ℕ × ℕ) (q : ℕ) : ℕ :=
  S.n + (fPorts S G).length + 4 * (fCores S G).idxOf c + q

/-- The path edge of a port, the port edge of a port, and core edge `k` of a core. -/
def fEPath (S : FlatS) (G : List ℕ) (g : ℕ × Bool) : ℕ := S.ends.length + (fPorts S G).idxOf g

def fEPort (S : FlatS) (G : List ℕ) (g : ℕ × Bool) : ℕ :=
  S.ends.length + (fPorts S G).length + (fPorts S G).idxOf g

def fECore (S : FlatS) (G : List ℕ) (c : ℕ × ℕ) (k : ℕ) : ℕ :=
  S.ends.length + 2 * (fPorts S G).length + 5 * (fCores S G).idxOf c + k

/-- `Tait.qInc`: the vertex and slot of each end of core edge `k`. -/
def qTab : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 1)), ((1, 2), (2, 2)), ((2, 1), (3, 1)), ((3, 2), (0, 2)), ((1, 0), (3, 0))]

/-- The two incidences of every new edge (`SourceTait.inc`): old edges, path edges, port edges,
core edges. -/
def fTaitInc (S : FlatS) (G : List ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((List.range S.ends.length).map fun e =>
    if fMismatch S G e then ((fEndV S e false, fEndSlot S e false), (fVPort S G (e, false), 0))
    else ((fEndV S e false, fEndSlot S e false), (fEndV S e true, fEndSlot S e true))) ++
  ((fPorts S G).map fun g =>
    if g.2 then ((fVPort S G (g.1, true), 0), (fEndV S g.1 true, fEndSlot S g.1 true))
    else ((fVPort S G (g.1, false), 1), (fVPort S G (g.1, true), 1))) ++
  ((fPorts S G).map fun g =>
    ((fVPort S G g, 2), (fVCore S G (fEquiv S G g).1 (if (fEquiv S G g).2 then 0 else 2), 0))) ++
  ((fCores S G).flatMap fun c => (List.range 5).map fun k =>
    ((fVCore S G c (qTab.getD k ((0, 0), (0, 0))).1.1, (qTab.getD k ((0, 0), (0, 0))).1.2),
      (fVCore S G c (qTab.getD k ((0, 0), (0, 0))).2.1, (qTab.getD k ((0, 0), (0, 0))).2.2)))

/-- The edges at the slots of the new vertices (`SourceTait.slotAt`). -/
def fTaitSlotAt (S : FlatS) (G : List ℕ) : List (List (ℕ × Bool)) :=
  ((List.range S.n).map fun v => (List.range 3).map fun j =>
    if fMismatch S G (fSlotAt S v j).1 then
      (if (fSlotAt S v j).2 then (fEPath S G ((fSlotAt S v j).1, true), true)
        else ((fSlotAt S v j).1, false))
    else fSlotAt S v j) ++
  ((fPorts S G).map fun g =>
    [if g.2 then (fEPath S G (g.1, true), false) else (g.1, true),
      (fEPath S G (g.1, false), g.2), (fEPort S G g, false)]) ++
  ((fCores S G).flatMap fun c =>
    [[(fEPort S G (fEquivSymm S G c.1 c.2 true), true), (fECore S G c 0, false),
        (fECore S G c 3, true)],
      [(fECore S G c 4, false), (fECore S G c 0, true), (fECore S G c 1, false)],
      [(fEPort S G (fEquivSymm S G c.1 c.2 false), true), (fECore S G c 2, false),
        (fECore S G c 1, true)],
      [(fECore S G c 4, true), (fECore S G c 2, true), (fECore S G c 3, false)]])

/-- The kinds of the new vertices: old vertices keep theirs, port vertices are OR vertices, core
vertices are AND vertices. -/
def fTaitKinds (S : FlatS) (G : List ℕ) : List Bool :=
  (List.range S.n).map (fKind S) ++ (fPorts S G).map (fun _ => true) ++
    (fCores S G).flatMap fun _ => [false, false, false, false]

/-- The flat Tait step (`SourceTait.data`). -/
def fTait (S : FlatS) : FlatS :=
  (S.n + (fPorts S (fGreedy S)).length + 4 * (fCores S (fGreedy S)).length,
    (fTaitInc S (fGreedy S)).map (fun p => (p.1.1, p.2.1)),
    fTaitKinds S (fGreedy S),
    (fTaitInc S (fGreedy S)).map (fun p =>
      if (fTaitKinds S (fGreedy S)).getD p.1.1 false then 1 else if p.1.2 = 0 then 1 else 0),
    (fTaitInc S (fGreedy S)).map (fun p => (p.1.2, p.2.2)),
    fTaitSlotAt S (fGreedy S))

/-- The Tait coloring of the new source (`SourceTait.edgeColour`). -/
def fTaitColours (S : FlatS) : List ℕ :=
  ((List.range S.ends.length).map fun e => fIncColour S (fGreedy S) e false) ++
  ((fPorts S (fGreedy S)).map fun g =>
    if g.2 then fIncColour S (fGreedy S) g.1 true
    else fAvail (fIncColour S (fGreedy S) g.1 false) (fIncColour S (fGreedy S) g.1 true)) ++
  ((fPorts S (fGreedy S)).map (fPortColour S (fGreedy S))) ++
  ((fCores S (fGreedy S)).flatMap fun c =>
    [(fPortColour S (fGreedy S) (fEquivSymm S (fGreedy S) c.1 c.2 true) + 1) % 3,
      (fPortColour S (fGreedy S) (fEquivSymm S (fGreedy S) c.1 c.2 true) + 2) % 3,
      (fPortColour S (fGreedy S) (fEquivSymm S (fGreedy S) c.1 c.2 true) + 1) % 3,
      (fPortColour S (fGreedy S) (fEquivSymm S (fGreedy S) c.1 c.2 true) + 2) % 3,
      fPortColour S (fGreedy S) (fEquivSymm S (fGreedy S) c.1 c.2 true)])

/-- The orientation lifted to the new source (`TaitChoice.up`). -/
def fTaitX (S : FlatS) (x : List Bool) : List Bool :=
  x ++ (fPorts S (fGreedy S)).map (fun g => x.getD g.1 false) ++
    (fPorts S (fGreedy S)).map (fun _ => true) ++
    (fCores S (fGreedy S)).flatMap fun _ => [true, false, true, false, false]

/-! ## Agreement: greedy colors and colors at slots -/

section Light

variable (Y : SlottedSourceData)

/-- An optional color as a number, `3` for none. -/
def optVal : Option Colour → ℕ
  | some c => c.val
  | none => 3

theorem fAvail_eq (a b : Option Colour) :
    fAvail (optVal a) (optVal b) = (SourceLight.available a b).val := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    (try fin_cases a) <;> (try fin_cases b) <;> rfl

theorem fOtherSlot_eq (j : Slot) : fOtherSlot j.val = (SourceLight.otherSlot j).val := by
  fin_cases j <;> rfl

theorem fEndV_flatS'' (e : Fin Y.m) (b : Bool) :
    fEndV (flatS Y) e.val b = (Y.incidence (e, b)).1.val := by
  simp only [fEndV, FlatS.ends, flatS]
  rw [getD_map_finRange]
  cases b <;> rfl

theorem fEndSlot_flatS'' (e : Fin Y.m) (b : Bool) :
    fEndSlot (flatS Y) e.val b = (Y.incidence (e, b)).2.val := by
  simp only [fEndSlot, FlatS.slots, flatS]
  rw [getD_map_finRange]
  cases b <;> rfl

theorem fSlotAt_flatS' (v : Fin Y.n) (j : Slot) :
    fSlotAt (flatS Y) v.val j.val = ((Y.incidenceInv (v, j)).1.val, (Y.incidenceInv (v, j)).2) := by
  simp only [fSlotAt, FlatS.slotAt, flatS]
  rw [getD_map_finRange, getD_map_finRange]
  rfl

theorem fNeighbour_eq (e : Fin Y.m) (b : Bool) :
    fNeighbour (flatS Y) e.val b = (SourceLight.neighbour Y e b).val := by
  rw [fNeighbour, fEndV_flatS'', fEndSlot_flatS'', fOtherSlot_eq, fSlotAt_flatS']
  rfl

theorem fWeight_eq (e : Fin Y.m) : (flatS Y).weights.getD e.val 0 = (Y.weight.get e).val := by
  simp only [FlatS.weights, flatS]
  rw [getD_map_finRange]

/-- The colors of the first `k` edges. -/
def greedyPrefix (k : ℕ) : List ℕ :=
  ((List.finRange Y.m).map fun e => (SourceLight.greedy Y e).val).take k

theorem greedyPrefix_getD {k a : ℕ} (ha : a < k) (hk : k ≤ Y.m) :
    (greedyPrefix Y k).getD a 3 = (SourceLight.greedy Y ⟨a, by omega⟩).val := by
  rw [greedyPrefix, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem fGreedyStep_eq {k : ℕ} (hk : k < Y.m) :
    fGreedyStep (flatS Y) (greedyPrefix Y k) k = (SourceLight.greedy Y ⟨k, hk⟩).val := by
  have hn : ∀ b, fNeighbour (flatS Y) k b = (SourceLight.neighbour Y ⟨k, hk⟩ b).val :=
    fun b => fNeighbour_eq Y ⟨k, hk⟩ b
  have hw := fWeight_eq Y ⟨k, hk⟩
  have hopt : ∀ b, (if (SourceLight.neighbour Y ⟨k, hk⟩ b).val < k then
        (greedyPrefix Y k).getD (SourceLight.neighbour Y ⟨k, hk⟩ b).val 3 else 3) =
      optVal (if h : (SourceLight.neighbour Y ⟨k, hk⟩ b).val < (⟨k, hk⟩ : Fin Y.m).val then
        some (SourceLight.greedy Y (SourceLight.neighbour Y ⟨k, hk⟩ b)) else none) := by
    intro b
    by_cases hb : (SourceLight.neighbour Y ⟨k, hk⟩ b).val < k
    · simp only [hb, ite_true, dite_true, greedyPrefix_getD Y hb hk.le]
      rfl
    · simp only [hb, ite_false, dite_false]
      rfl
  rw [SourceLight.greedy]
  unfold fGreedyStep
  rw [hw, hn, hn]
  by_cases h0 : (Y.weight.get ⟨k, hk⟩).val = 0
  · simp only [h0, ite_true]
    rw [hopt false, hopt true, fAvail_eq]
  · simp only [h0, ite_false]
    rfl

theorem fold_greedy {k : ℕ} (hk : k ≤ Y.m) :
    (List.range k).foldl (fun acc e => acc ++ [fGreedyStep (flatS Y) acc e]) [] =
      greedyPrefix Y k := by
  induction k with
  | zero => simp [greedyPrefix]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [fGreedyStep_eq Y (by omega : k < Y.m)]
    apply List.ext_getElem (by simp [greedyPrefix]; omega)
    intro i h₁ h₂
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp [greedyPrefix]; omega)]
      simp [greedyPrefix]
    · have hik : i = k := by simp [greedyPrefix] at h₁; omega
      subst hik
      rw [List.getElem_append_right (by simp [greedyPrefix])]
      simp [greedyPrefix]

theorem fGreedy_eq : fGreedy (flatS Y) = (List.finRange Y.m).map fun e => (SourceLight.greedy Y e).val := by
  rw [fGreedy, show (flatS Y).ends.length = Y.m by simp [flatS, FlatS.ends], fold_greedy Y le_rfl,
    greedyPrefix, List.take_of_length_le (by simp)]

theorem fGreedy_getD (e : Fin Y.m) : (fGreedy (flatS Y)).getD e.val 0 = (SourceLight.greedy Y e).val := by
  rw [fGreedy_eq, getD_map_finRange]

theorem fGreedy_getD_val (e : Fin Y.m) (d : ℕ) :
    (fGreedy (flatS Y)).getD e.val d = (SourceLight.greedy Y e).val := by
  rw [fGreedy_eq, getD_map_finRange]

theorem fColourAt_eq (v : Fin Y.n) (j : Slot) :
    fColourAt (flatS Y) (fGreedy (flatS Y)) v.val j.val = (SourceLight.colourAt Y v j).val := by
  have h1 := fSlotAt_flatS' Y v 1
  have h2 := fSlotAt_flatS' Y v 2
  simp only [Fin.val_one, Fin.val_two] at h1 h2
  unfold fColourAt SourceLight.colourAt
  rw [fKind_flatS', h1, h2, fSlotAt_flatS']
  simp only [fGreedy_getD_val]
  cases hv : Y.kind.get v with
  | or => simp
  | and =>
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]
    by_cases hj : j = 0
    · subst hj
      simp only [Fin.val_zero, ite_true, SourceLight.thirdColor]
      exact fAvail_eq (some _) (some _)
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hj, hj', ite_false]

theorem fIncColour_eq (e : Fin Y.m) (b : Bool) :
    fIncColour (flatS Y) (fGreedy (flatS Y)) e.val b = (SourceLight.incColour Y (e, b)).val := by
  rw [fIncColour, fEndV_flatS'', fEndSlot_flatS'', fColourAt_eq]
  rfl

theorem fMismatch_eq (e : Fin Y.m) :
    fMismatch (flatS Y) (fGreedy (flatS Y)) e.val = SourceLight.mismatch Y e := by
  rw [fMismatch, fIncColour_eq, fIncColour_eq, SourceLight.mismatch]
  rw [Bool.eq_iff_iff]
  simp [Fin.val_inj]

end Light

/-! ## Agreement: ports, fibres, cores and the pairing -/

section Pairing

variable (Y : SlottedSourceData) (hy : Y.Valid) (hloop : (Y.graph hy).Loopless)

/-- A port as flat data. -/
def flatPort (g : SourcePairing.Choice Y hy) : ℕ × Bool := (g.1.val.val, g.2)

theorem flatPort_injective : Function.Injective (flatPort Y hy) := by
  rintro ⟨⟨e, he⟩, b⟩ ⟨⟨f, hf⟩, c⟩ h
  simp only [flatPort, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have : e = f := Fin.ext h1
  subst this
  rfl

theorem mismatchDec_decide (e : Fin Y.m) :
    @decide _ (SourcePairing.mismatchDec Y hy hloop e) = SourceLight.mismatch Y e := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact (SourceLight.mismatch_iff Y hy hloop e).symm

theorem fMis_eq :
    fMis (flatS Y) (fGreedy (flatS Y)) =
      ((@Enumeration.subtype (Fin Y.m) (Enumeration.fin Y.m) _
        (SourcePairing.mismatchDec Y hy hloop)).values).map fun e => e.val.val := by
  rw [show (fun e : {e : Fin Y.m // _} => e.val.val) = Fin.val ∘ Subtype.val from rfl,
    ← List.map_map, subtype_values_map_val', fMis,
    show (flatS Y).ends.length = Y.m by simp [flatS, FlatS.ends], ← map_val_finRange,
    List.filter_map, Enum.fin_values]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_apply, fMismatch_eq, mismatchDec_decide]

theorem fPorts_eq :
    fPorts (flatS Y) (fGreedy (flatS Y)) =
      (SourcePairing.ports Y hy hloop).values.map (flatPort Y hy) := by
  rw [SourcePairing.ports, prod_values', Enum.bool_values, List.map_flatMap, fPorts,
    fMis_eq Y hy hloop, List.flatMap_map]
  rfl

theorem fPortColour_eq (g : SourcePairing.Choice Y hy) :
    fPortColour (flatS Y) (fGreedy (flatS Y)) (flatPort Y hy g) =
      (SourcePairing.colour Y hy g).val := by
  rw [fPortColour, flatPort]
  exact fIncColour_eq Y g.1.val (!g.2)

theorem fFibre_eq (c : Colour) :
    fFibre (flatS Y) (fGreedy (flatS Y)) c.val =
      (SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy) c).values.map
        fun x => flatPort Y hy x.val := by
  rw [show (fun x : {a // SourcePairing.colour Y hy a = c} => flatPort Y hy x.val) =
      flatPort Y hy ∘ Subtype.val from rfl, ← List.map_map, SourcePairing.fibre,
    subtype_values_map_val', fFibre, fPorts_eq Y hy hloop, List.filter_map]
  congr 1
  apply List.filter_congr
  intro g _
  simp only [Function.comp_apply, fPortColour_eq]
  rw [Bool.eq_iff_iff]
  simp [Fin.val_inj]

theorem length_fFibre (c : Colour) :
    (fFibre (flatS Y) (fGreedy (flatS Y)) c.val).length =
      (SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy) c).values.length := by
  rw [fFibre_eq Y hy hloop, List.length_map]

theorem fCores_eq :
    fCores (flatS Y) (fGreedy (flatS Y)) =
      (SourcePairing.coreEnumeration (SourcePairing.ports Y hy hloop)
        (SourcePairing.colour Y hy)).values.map fun c => (c.1.val, c.2.val) := by
  rw [SourcePairing.coreEnumeration, Enum.sigma_values, List.map_flatMap, fCores,
    show ([0, 1, 2] : List ℕ) = (List.finRange 3).map Fin.val by decide, List.flatMap_map]
  congr 1
  funext c
  rw [length_fFibre Y hy hloop c, Enum.fin_values, ← map_val_finRange, List.map_map, List.map_map]
  rfl

/-- The rank of a port in its fibre. -/
def rank (g : SourcePairing.Choice Y hy) : ℕ :=
  @List.idxOf _ instBEqOfDecidableEq ⟨g, rfl⟩
    (SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy)
      (SourcePairing.colour Y hy g)).values

theorem pairing_equiv_fst (g : SourcePairing.Choice Y hy) :
    ((SourcePairing.pairing Y hy hloop).equiv g).1.1 = SourcePairing.colour Y hy g := rfl

theorem pairing_equiv_core' (g : SourcePairing.Choice Y hy) :
    (((SourcePairing.pairing Y hy hloop).equiv g).1.2).val =
      ((SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy)
        (SourcePairing.colour Y hy g)).equiv.symm ⟨g, rfl⟩).val / 2 := rfl

theorem pairing_equiv_snd' (g : SourcePairing.Choice Y hy) :
    ((SourcePairing.pairing Y hy hloop).equiv g).2 =
      (((SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy)
        (SourcePairing.colour Y hy g)).equiv.symm ⟨g, rfl⟩).val % 2 == 1) := by
  show ((⟨_ % 2, _⟩ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.ext_iff]
  rfl

theorem fibre_symm_val (g : SourcePairing.Choice Y hy) :
    ((SourcePairing.fibre (SourcePairing.ports Y hy hloop) (SourcePairing.colour Y hy)
      (SourcePairing.colour Y hy g)).equiv.symm ⟨g, rfl⟩).val = rank Y hy hloop g := by
  rw [Enum.equiv_symm_val, rank]

theorem pairing_equiv_core (g : SourcePairing.Choice Y hy) :
    (((SourcePairing.pairing Y hy hloop).equiv g).1.2).val = rank Y hy hloop g / 2 := by
  rw [pairing_equiv_core', fibre_symm_val]

theorem pairing_equiv_snd (g : SourcePairing.Choice Y hy) :
    ((SourcePairing.pairing Y hy hloop).equiv g).2 = (rank Y hy hloop g % 2 == 1) := by
  rw [pairing_equiv_snd', fibre_symm_val]

theorem idxOf_fFibre (g : SourcePairing.Choice Y hy) :
    (fFibre (flatS Y) (fGreedy (flatS Y)) (SourcePairing.colour Y hy g).val).idxOf (flatPort Y hy g) =
      rank Y hy hloop g := by
  rw [fFibre_eq Y hy hloop, rank, idxOf_inst_eq (inst := instBEqOfDecidableEq)]
  change List.idxOf ((fun x : {a // SourcePairing.colour Y hy a = SourcePairing.colour Y hy g} =>
      flatPort Y hy x.val) ⟨g, rfl⟩) _ = _
  rw [idxOf_map_inj (iα := instBEqOfDecidableEq)
    (fun x y h => Subtype.ext (flatPort_injective Y hy h))]

theorem fEquiv_eq (g : SourcePairing.Choice Y hy) :
    fEquiv (flatS Y) (fGreedy (flatS Y)) (flatPort Y hy g) =
      (((((SourcePairing.pairing Y hy hloop).equiv g).1.1).val,
          (((SourcePairing.pairing Y hy hloop).equiv g).1.2).val),
        ((SourcePairing.pairing Y hy hloop).equiv g).2) := by
  rw [fEquiv, fPortColour_eq Y hy, idxOf_fFibre, pairing_equiv_core, pairing_equiv_snd]
  rfl

include hloop in
theorem flatPort_mem_fPorts (g : SourcePairing.Choice Y hy) :
    flatPort Y hy g ∈ fPorts (flatS Y) (fGreedy (flatS Y)) := by
  rw [fPorts_eq Y hy hloop]
  exact List.mem_map_of_mem ((SourcePairing.ports Y hy hloop).complete g)

theorem fEquivSymm_eq (c : (SourcePairing.pairing Y hy hloop).Core) (b : Bool) :
    fEquivSymm (flatS Y) (fGreedy (flatS Y)) c.1.val c.2.val b =
      flatPort Y hy ((SourcePairing.pairing Y hy hloop).equiv.symm (c, b)) := by
  set x := (SourcePairing.pairing Y hy hloop).equiv.symm (c, b) with hx
  have he : (SourcePairing.pairing Y hy hloop).equiv x = (c, b) := by simp [hx]
  have hf := fEquiv_eq Y hy hloop x
  rw [he] at hf
  simp only [fEquiv, Prod.mk.injEq] at hf
  obtain ⟨⟨hc, hr⟩, hb⟩ := hf
  rw [hc] at hr hb
  have hmem : flatPort Y hy x ∈ fFibre (flatS Y) (fGreedy (flatS Y)) c.1.val := by
    rw [fFibre, List.mem_filter]
    exact ⟨flatPort_mem_fPorts Y hy hloop x, by rw [hc]; simp⟩
  have hr' : (fFibre (flatS Y) (fGreedy (flatS Y)) c.1.val).idxOf (flatPort Y hy x) =
      2 * c.2.val + bi b := by
    generalize (fFibre (flatS Y) (fGreedy (flatS Y)) c.1.val).idxOf (flatPort Y hy x) = r at hr hb ⊢
    cases b
    · simp at hb
      simp only [bi, Bool.false_eq_true, ite_false]
      omega
    · simp at hb
      simp only [bi, ite_true]
      omega
  rw [fEquivSymm, ← hr', List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem),
    List.getElem_idxOf]

end Pairing

/-! ## Agreement: the new source -/

theorem idxOf_flatMap_pairs_gen {α β : Type} [DecidableEq α] [DecidableEq β] (as : List α)
    (has : as.Nodup) (bs : List β) {a : α} (ha : a ∈ as) {b : β} (hb : b ∈ bs) :
    (as.flatMap fun x => bs.map fun y => (x, y)).idxOf (a, b) =
      as.idxOf a * bs.length + bs.idxOf b := by
  induction as with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at has
    rw [List.flatMap_cons]
    by_cases hx : x = a
    · subst hx
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩),
        idxOf_map_of_injective (fun i j h => (Prod.mk.inj h).2), List.idxOf_cons_self]
      simp
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
      rw [List.idxOf_append_of_notMem (fun h => by
          obtain ⟨j, -, hj⟩ := List.mem_map.mp h
          exact hx (congrArg Prod.fst hj)), ih has.2 ha', List.idxOf_cons_ne _ hx]
      simp only [List.length_map, Nat.succ_eq_add_one]
      ring

section TaitGraph

open KempeClawFreeProofs.Executable

attribute [local instance] SourceTait.coreDec

variable (Y : SlottedSourceData) (hy : Y.Valid) (hloop : (Y.graph hy).Loopless)

local notation "TV" => KempeClawFreeProofs.Protected.Source.TaitChoice.TVertex (Y.graph hy)
  (SourceLight.properColouring Y hy) (SourcePairing.pairing Y hy hloop)
local notation "TE" => KempeClawFreeProofs.Protected.Source.TaitChoice.TEdge (Y.graph hy)
  (SourceLight.properColouring Y hy) (SourcePairing.pairing Y hy hloop)

/-- A core as flat data. -/
def flatCore (c : (SourcePairing.pairing Y hy hloop).Core) : ℕ × ℕ := (c.1.val, c.2.val)

/-- The number of a core vertex (`L, T, R, B`). -/
def qIdx : Tait.QVertex → ℕ
  | .L => 0
  | .T => 1
  | .R => 2
  | .B => 3

theorem qVertices_values :
    SourceTait.qVertices.values = [Tait.QVertex.L, .T, .R, .B] := by
  rw [SourceTait.qVertices, Enum.ofList_values _ (by decide)]

theorem idxOf_qVertices (q : Tait.QVertex) : [Tait.QVertex.L, .T, .R, .B].idxOf q = qIdx q := by
  cases q <;> decide

theorem flatCore_injective : Function.Injective (flatCore Y hy hloop) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ h
  simp only [flatCore, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : c = d := Fin.ext h1
  subst this
  have : i = j := Fin.ext h2
  subst this
  rfl

theorem flatS_n : (flatS Y).n = Y.n := rfl

theorem flatS_ends_length : (flatS Y).ends.length = Y.m := by simp [flatS, FlatS.ends]

theorem idxOf_fPorts {inst : BEq (SourcePairing.Choice Y hy)} [@LawfulBEq _ inst]
    (g : SourcePairing.Choice Y hy) :
    (fPorts (flatS Y) (fGreedy (flatS Y))).idxOf (flatPort Y hy g) =
      @List.idxOf _ inst g (SourcePairing.ports Y hy hloop).values := by
  rw [fPorts_eq Y hy hloop]
  exact idxOf_map_inj (flatPort_injective Y hy) _ _

theorem idxOf_fCores {inst : BEq (SourcePairing.pairing Y hy hloop).Core} [@LawfulBEq _ inst]
    (c : (SourcePairing.pairing Y hy hloop).Core) :
    (fCores (flatS Y) (fGreedy (flatS Y))).idxOf (flatCore Y hy hloop c) =
      @List.idxOf _ inst c (SourceTait.cores Y hy hloop).values := by
  rw [fCores_eq Y hy hloop]
  change List.idxOf (flatCore Y hy hloop c)
    ((SourceTait.cores Y hy hloop).values.map (flatCore Y hy hloop)) = _
  exact idxOf_map_inj (flatCore_injective Y hy hloop) _ _

theorem length_fPorts :
    (fPorts (flatS Y) (fGreedy (flatS Y))).length = (SourcePairing.ports Y hy hloop).values.length := by
  rw [fPorts_eq Y hy hloop, List.length_map]

theorem length_fCores :
    (fCores (flatS Y) (fGreedy (flatS Y))).length = (SourceTait.cores Y hy hloop).values.length := by
  rw [fCores_eq Y hy hloop, List.length_map]
  rfl

theorem vertices_values : (SourceTait.vertices Y hy hloop).values =
    ((List.finRange Y.n).map Sum.inl ++
      ((SourcePairing.ports Y hy hloop).values.map Sum.inl ++
        ((SourceTait.cores Y hy hloop).values.flatMap fun c =>
          [Tait.QVertex.L, .T, .R, .B].map fun q => (c, q)).map Sum.inr).map Sum.inr : List TV) := by
  simp only [SourceTait.vertices, sum_values', prod_values', Enum.fin_values, qVertices_values]

theorem edges_values : (SourceTait.edges Y hy hloop).values =
    ((List.finRange Y.m).map Sum.inl ++
      ((SourcePairing.ports Y hy hloop).values.map Sum.inl ++
        ((SourcePairing.ports Y hy hloop).values.map Sum.inl ++
          ((SourceTait.cores Y hy hloop).values.flatMap fun c =>
            (List.finRange 5).map fun i => (c, i)).map Sum.inr).map Sum.inr).map Sum.inr : List TE) := by
  simp only [SourceTait.edges, sum_values', prod_values', Enum.fin_values]

theorem idx_oldV {inst : BEq TV} [@LawfulBEq _ inst] (v : Fin Y.n) :
    @List.idxOf _ inst (Sum.inl v) (SourceTait.vertices Y hy hloop).values = v.val := by
  rw [vertices_values, idxOf_append_mem (List.mem_map_of_mem (List.mem_finRange v)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, idxOf_finRange']

theorem idx_newV {inst : BEq TV} [@LawfulBEq _ inst] (g : SourcePairing.Choice Y hy) :
    @List.idxOf _ inst (Sum.inr (Sum.inl g)) (SourceTait.vertices Y hy hloop).values =
      fVPort (flatS Y) (fGreedy (flatS Y)) (flatPort Y hy g) := by
  rw [vertices_values, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective,
    idxOf_append_mem (List.mem_map_of_mem ((SourcePairing.ports Y hy hloop).complete g)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, fVPort,
    idxOf_fPorts Y hy hloop (inst := instBEqOfDecidableEq), List.length_map, List.length_finRange,
    flatS_n]

theorem idx_coreV {inst : BEq TV} [@LawfulBEq _ inst] (c : (SourcePairing.pairing Y hy hloop).Core)
    (q : Tait.QVertex) :
    @List.idxOf _ inst (Sum.inr (Sum.inr (c, q))) (SourceTait.vertices Y hy hloop).values =
      fVCore (flatS Y) (fGreedy (flatS Y)) (flatCore Y hy hloop c) (qIdx q) := by
  rw [vertices_values, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective,
    idxOf_flatMap_pairs_gen _ (SourceTait.cores Y hy hloop).nodup _
      ((SourceTait.cores Y hy hloop).complete c) (by cases q <;> simp),
    fVCore, idxOf_fCores Y hy hloop (inst := instBEqOfDecidableEq), length_fPorts Y hy hloop,
    idxOf_qVertices, List.length_map, List.length_map, List.length_finRange, flatS_n]
  simp only [List.length_cons, List.length_nil]
  ring

theorem idx_oldE {inst : BEq TE} [@LawfulBEq _ inst] (e : Fin Y.m) :
    @List.idxOf _ inst (Sum.inl e) (SourceTait.edges Y hy hloop).values = e.val := by
  rw [edges_values, idxOf_append_mem (List.mem_map_of_mem (List.mem_finRange e)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, idxOf_finRange']

theorem idx_pathE {inst : BEq TE} [@LawfulBEq _ inst] (g : SourcePairing.Choice Y hy) :
    @List.idxOf _ inst (Sum.inr (Sum.inl g)) (SourceTait.edges Y hy hloop).values =
      fEPath (flatS Y) (fGreedy (flatS Y)) (flatPort Y hy g) := by
  rw [edges_values, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective,
    idxOf_append_mem (List.mem_map_of_mem ((SourcePairing.ports Y hy hloop).complete g)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, fEPath,
    idxOf_fPorts Y hy hloop (inst := instBEqOfDecidableEq), List.length_map, List.length_finRange,
    flatS_ends_length]

theorem idx_portE {inst : BEq TE} [@LawfulBEq _ inst] (g : SourcePairing.Choice Y hy) :
    @List.idxOf _ inst (Sum.inr (Sum.inr (Sum.inl g))) (SourceTait.edges Y hy hloop).values =
      fEPort (flatS Y) (fGreedy (flatS Y)) (flatPort Y hy g) := by
  rw [edges_values, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective,
    idxOf_append_mem (List.mem_map_of_mem ((SourcePairing.ports Y hy hloop).complete g)),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inl_injective, fEPort,
    idxOf_fPorts Y hy hloop (inst := instBEqOfDecidableEq), length_fPorts Y hy hloop,
    List.length_map, List.length_map, List.length_finRange, flatS_ends_length]
  ring

theorem idx_coreE {inst : BEq TE} [@LawfulBEq _ inst] (c : (SourcePairing.pairing Y hy hloop).Core)
    (i : Fin 5) :
    @List.idxOf _ inst (Sum.inr (Sum.inr (Sum.inr (c, i)))) (SourceTait.edges Y hy hloop).values =
      fECore (flatS Y) (fGreedy (flatS Y)) (flatCore Y hy hloop c) i.val := by
  rw [edges_values, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective, idxOf_append_notMem (by simp),
    idxOf_map_inj (iα := instBEqOfDecidableEq) Sum.inr_injective,
    idxOf_flatMap_pairs_gen _ (SourceTait.cores Y hy hloop).nodup _
      ((SourceTait.cores Y hy hloop).complete c) (List.mem_finRange i),
    fECore, idxOf_fCores Y hy hloop (inst := instBEqOfDecidableEq), length_fPorts Y hy hloop,
    idxOf_finRange', List.length_map, List.length_map, List.length_map,
    List.length_finRange, List.length_finRange, flatS_ends_length]
  ring

include hloop in
theorem fMismatch_iff (e : Fin Y.m) :
    fMismatch (flatS Y) (fGreedy (flatS Y)) e.val = true ↔
      KempeClawFree.SourceChoices.Tait.Mismatch (Y.graph hy) (SourceLight.properColouring Y hy) e := by
  rw [fMismatch_eq]
  exact SourceLight.mismatch_iff Y hy hloop e

theorem fEndV_graph (e : Fin Y.m) (b : Bool) :
    fEndV (flatS Y) e.val b = ((Y.graph hy).endV e b).val :=
  fEndV_flatS'' Y e b

theorem fEndSlot_graph (e : Fin Y.m) (b : Bool) :
    fEndSlot (flatS Y) e.val b = ((Y.graph hy).endSlot e b).val :=
  fEndSlot_flatS'' Y e b

theorem fSlotAt_graph (v : Fin Y.n) (j : Slot) :
    fSlotAt (flatS Y) v.val j.val = (((Y.graph hy).edgeAt v j).val, (Y.graph hy).endAt v j) :=
  fSlotAt_flatS' Y v j

/-- The two incidences of every new edge, flat. -/
theorem taitInc_list {instV : BEq TV} [@LawfulBEq _ instV] :
    (SourceTait.edges Y hy hloop).values.map (fun e =>
      ((@List.idxOf _ instV (SourceTait.inc Y hy hloop (e, false)).1
          (SourceTait.vertices Y hy hloop).values, (SourceTait.inc Y hy hloop (e, false)).2.val),
        (@List.idxOf _ instV (SourceTait.inc Y hy hloop (e, true)).1
          (SourceTait.vertices Y hy hloop).values, (SourceTait.inc Y hy hloop (e, true)).2.val))) =
      fTaitInc (flatS Y) (fGreedy (flatS Y)) := by
  rw [edges_values, fTaitInc]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  · rw [flatS_ends_length, ← map_val_finRange Y.m, List.map_map]
    congr 1
    funext e
    simp only [Function.comp_apply]
    by_cases h : KempeClawFree.SourceChoices.Tait.Mismatch (Y.graph hy) (SourceLight.properColouring Y hy) e
    · have hf := (fMismatch_iff Y hy hloop e).mpr h
      simp only [SourceTait.inc, h, dite_true, hf, ite_true, Bool.false_eq_true, ite_false]
      rw [idx_oldV, idx_newV, fEndV_graph, fEndSlot_graph]
      rfl
    · have hf : fMismatch (flatS Y) (fGreedy (flatS Y)) e.val = false := by
        rw [← Bool.not_eq_true, fMismatch_iff Y hy hloop e]
        exact h
      simp only [SourceTait.inc, h, dite_false, hf, Bool.false_eq_true, ite_false]
      rw [idx_oldV, idx_oldV, fEndV_graph, fEndSlot_graph, fEndV_graph, fEndSlot_graph]
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    rcases g with ⟨e, b⟩
    cases b
    · simp only [Function.comp_apply, SourceTait.inc, flatPort, Bool.false_eq_true, ite_false]
      rw [idx_newV, idx_newV]
      rfl
    · simp only [Function.comp_apply, SourceTait.inc, flatPort, ite_true]
      rw [idx_newV, idx_oldV, fEndV_graph, fEndSlot_graph]
      rfl
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    simp only [Function.comp_apply, SourceTait.inc]
    rw [idx_newV, idx_coreV, fEquiv_eq Y hy hloop g]
    generalize (SourcePairing.pairing Y hy hloop).equiv g = r
    rcases r with ⟨c, b⟩
    cases b <;> rfl
  · rw [fCores_eq Y hy hloop, List.flatMap_map, List.map_flatMap]
    congr 1
    funext c
    rw [← map_val_finRange 5, List.map_map, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, SourceTait.inc]
    rw [idx_coreV, idx_coreV]
    fin_cases i <;> rfl

/-- The kinds of the new vertices, flat. -/
theorem taitKinds_eq :
    (SourceTait.vertices Y hy hloop).values.map
        (fun v => decide (SourceTait.kind Y hy hloop v = .or)) =
      fTaitKinds (flatS Y) (fGreedy (flatS Y)) := by
  rw [vertices_values, fTaitKinds]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  · rw [flatS_n, ← map_val_finRange Y.n, List.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply, SourceTait.kind, fKind_flatS']
    congr 1
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
  · rw [fCores_eq Y hy hloop, List.flatMap_map, List.map_flatMap]
    congr 1

/-- The edges at the slots of the new vertices, flat. -/
theorem taitSlotAt_eq {instE : BEq TE} [@LawfulBEq _ instE] :
    (SourceTait.vertices Y hy hloop).values.map (fun v => (List.finRange 3).map (fun j =>
      (@List.idxOf _ instE (SourceTait.slotAt Y hy hloop (v, j)).1 (SourceTait.edges Y hy hloop).values,
        (SourceTait.slotAt Y hy hloop (v, j)).2))) =
      fTaitSlotAt (flatS Y) (fGreedy (flatS Y)) := by
  rw [vertices_values, fTaitSlotAt]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  · rw [flatS_n, ← map_val_finRange Y.n, List.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply]
    rw [← map_val_finRange 3, List.map_map]
    congr 1
    funext j
    simp only [Function.comp_apply]
    rw [fSlotAt_graph Y hy v j]
    by_cases h : KempeClawFree.SourceChoices.Tait.Mismatch (Y.graph hy) (SourceLight.properColouring Y hy)
      ((Y.graph hy).edgeAt v j)
    · have hf := (fMismatch_iff Y hy hloop ((Y.graph hy).edgeAt v j)).mpr h
      simp only [SourceTait.slotAt, h, dite_true, hf, ite_true]
      cases hb : (Y.graph hy).endAt v j
      · simp only [Bool.false_eq_true, ite_false]
        rw [idx_oldE]
      · simp only [ite_true]
        rw [idx_pathE]
        rfl
    · have hf : fMismatch (flatS Y) (fGreedy (flatS Y)) ((Y.graph hy).edgeAt v j).val = false := by
        rw [← Bool.not_eq_true, fMismatch_iff Y hy hloop]
        exact h
      simp only [SourceTait.slotAt, h, dite_false, hf, Bool.false_eq_true, ite_false]
      rw [idx_oldE]
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    rcases g with ⟨e, b⟩
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    cases b
    · simp only [Function.comp_apply, List.map_cons, List.map_nil, SourceTait.slotAt, flatPort,
        Bool.false_eq_true, ite_false]
      rw [idx_oldE, idx_pathE, idx_portE]
      rfl
    · simp only [Function.comp_apply, List.map_cons, List.map_nil, SourceTait.slotAt, flatPort,
        ite_true]
      rw [idx_pathE, idx_pathE, idx_portE]
      rfl
  · rw [fCores_eq Y hy hloop, List.flatMap_map, List.map_flatMap]
    congr 1
    funext c
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp only [Function.comp_apply, List.map_cons, List.map_nil, SourceTait.slotAt, idx_portE,
      idx_coreE]
    rw [fEquivSymm_eq Y hy hloop c true, fEquivSymm_eq Y hy hloop c false]
    rfl

/-- **The flat Tait step agrees with `SourceTait.data`.** -/
theorem flatS_taitData : flatS (SourceTait.data Y hy hloop) = fTait (flatS Y) := by
  have hinc := taitInc_list Y hy hloop
    (instV := @instBEqOfDecidableEq _ (SourceTait.vertexDec Y hy hloop))
  show flatS (@serializeSource _ _ (SourceTait.vertexDec Y hy hloop) (SourceTait.edgeDec Y hy hloop)
    (SourceTait.vertices Y hy hloop) (SourceTait.edges Y hy hloop) (SourceTait.kind Y hy hloop)
    (SourceTait.inc Y hy hloop) (SourceTait.slotAt Y hy hloop)) = _
  rw [flatS_serializeSource]
  simp only [fTait]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> dsimp only
  · simp only [vertices_values, List.length_append, List.length_map, List.length_flatMap,
      List.length_finRange, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, length_fPorts Y hy hloop,
      length_fCores Y hy hloop, flatS_n]
    ring
  · rw [← hinc, List.map_map]
    rfl
  · exact taitKinds_eq Y hy hloop
  · rw [← hinc, List.map_map, ← taitKinds_eq Y hy hloop]
    congr 1
    funext e
    simp only [Function.comp_apply, getD_map_idxOf]
    rcases hk : SourceTait.kind Y hy hloop (SourceTait.inc Y hy hloop (e, false)).1 with _ | _ <;>
      simp [SourceView.bitWeight]; split_ifs <;> simp_all
  · rw [← hinc, List.map_map]
    rfl
  · exact taitSlotAt_eq Y hy hloop (instE := @instBEqOfDecidableEq _ (SourceTait.edgeDec Y hy hloop))

/-- **The flat Tait coloring agrees with `SourceTait.compile`.** -/
theorem vals_taitColours :
    vals (SourceTait.compile Y hy hloop).tait = fTaitColours (flatS Y) := by
  show vals (Vector.ofFn fun e => SourceTait.edgeColour Y hy hloop
    (@Enumeration.equiv _ (SourceTait.edgeDec Y hy hloop) (SourceTait.edges Y hy hloop) e)) = _
  rw [vals_ofFn, @Enum.map_equiv _ (SourceTait.edgeDec Y hy hloop) (SourceTait.edges Y hy hloop) _
    (fun e => (SourceTait.edgeColour Y hy hloop e).val)]
  rw [edges_values, fTaitColours]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  · rw [flatS_ends_length, ← map_val_finRange Y.m, List.map_map]
    congr 1
    funext e
    simp only [Function.comp_apply, SourceTait.edgeColour]
    rw [fIncColour_eq]
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    rcases g with ⟨e, b⟩
    cases b
    · simp only [Function.comp_apply, SourceTait.edgeColour, flatPort, Bool.false_eq_true,
        ite_false]
      rw [fIncColour_eq, fIncColour_eq]
      exact (fAvail_eq (some _) (some _)).symm
    · simp only [Function.comp_apply, SourceTait.edgeColour, flatPort, ite_true]
      rw [fIncColour_eq]
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    simp only [Function.comp_apply, SourceTait.edgeColour]
    rw [fPortColour_eq]
  · rw [fCores_eq Y hy hloop, List.flatMap_map, List.map_flatMap]
    congr 1
    funext c
    rw [fEquivSymm_eq Y hy hloop c true, fPortColour_eq,
      show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
    simp [SourceTait.edgeColour, SourceTait.coreColour, Fin.val_add]

theorem bools_ofFn {n : ℕ} (f : Fin n → Bool) : bools (Vector.ofFn f) = (List.finRange n).map f :=
  List.ext_getElem (by simp [bools]) (fun i h₁ h₂ => by
    simp [bools, KempeClawFree.Executable.vector_get_ofFn])

/-- **The flat lifted orientation agrees with `SourceTait.encode`.** -/
theorem bools_taitEncode (x : Vector Bool Y.m) :
    bools (SourceTait.encode Y hy hloop x) = fTaitX (flatS Y) (bools x) := by
  show bools (Vector.ofFn fun e => KempeClawFreeProofs.Protected.Source.TaitChoice.up (Y.graph hy)
    (SourceLight.properColouring Y hy) (SourcePairing.pairing Y hy hloop) x.get
    (@Enumeration.equiv _ (SourceTait.edgeDec Y hy hloop) (SourceTait.edges Y hy hloop) e)) = _
  rw [bools_ofFn, @Enum.map_equiv _ (SourceTait.edgeDec Y hy hloop) (SourceTait.edges Y hy hloop) _
    (KempeClawFreeProofs.Protected.Source.TaitChoice.up (Y.graph hy)
      (SourceLight.properColouring Y hy) (SourcePairing.pairing Y hy hloop) x.get)]
  rw [edges_values, fTaitX]
  simp only [List.map_append, List.map_map, List.append_assoc]
  congr 1
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
    funext g
    simp only [Function.comp_apply, flatPort, bools]
    rw [getD_map_finRange]
    rfl
  congr 1
  · rw [fPorts_eq Y hy hloop, List.map_map]
    congr 1
  · rw [fCores_eq Y hy hloop, List.flatMap_map, List.map_flatMap]
    congr 1

end TaitGraph

end KempeComplexity.Reduction
