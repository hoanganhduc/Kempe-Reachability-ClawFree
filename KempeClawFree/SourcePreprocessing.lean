import KempeClawFree.ProtectedSource
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Protected Source Preprocessing

Definitions for the two constructions that prepare the source: the replacement of every OR vertex
by the thirteen-vertex protected OR (`lem:protected-endpoint-completion`), and the constraint graph
`Q`, the colors, the mismatched edges and the ports of the Tait construction (`sec:tait-source`).
The graph after the Tait construction is defined in
`KempeClawFreeProofs/Protected/Source/TaitGraph.lean`, and the statements about both constructions
are proved in the folder `KempeClawFreeProofs/Protected/Source`.
-/

namespace KempeClawFree.SourcePreprocessing
open KempeClawFree.ConstraintLogic KempeClawFree.ProtectedSource

namespace OR2009
abbrev Vertex := Fin 13
abbrev InternalEdge := Fin 18
abbrev CoreEdge := Fin 11
abbrev Boundary := Slot → Bool
abbrev Interior := CoreEdge → Bool
abbrev Expanded := InternalEdge → Bool

abbrev tL : Vertex := 0
abbrev tM : Vertex := 1
abbrev tR : Vertex := 2
abbrev bL : Vertex := 3
abbrev bR : Vertex := 4
abbrev uL : Vertex := 5
abbrev uR : Vertex := 6
abbrev aL : Vertex := 7
abbrev aR : Vertex := 8
abbrev t : Vertex := 9
abbrev l : Vertex := 10
abbrev r : Vertex := 11
abbrev b : Vertex := 12

def kind (v : Vertex) : VertexType :=
  if v = uL ∨ v = uR ∨ v = t then .or else .and

/-- An exterior port, or a named end of an internal edge. -/
abbrev LocalIncidence := Slot ⊕ (InternalEdge × Bool)

/-- Endpoints and slots in the fixed eighteen-edge order. -/
def inc : LocalIncidence → Vertex × Slot
  | .inl j => ![(aL, 0), (aR, 0), (tM, 0)] j
  | .inr (e, false) =>
    ![(tL, 1), (tM, 2), (tL, 2), (tR, 2), (tL, 0), (bL, 0),
      (uL, 1), (tR, 0), (bR, 0), (aL, 1), (aR, 1), (t, 2),
      (t, 1), (b, 0), (l, 1), (r, 1), (l, 2), (r, 2)] e
  | .inr (e, true) =>
    ![(tM, 1), (tR, 1), (bL, 1), (bR, 1), (uL, 0), (uL, 2),
      (uR, 1), (uR, 0), (uR, 2), (bL, 2), (bR, 2), (l, 0),
      (r, 0), (t, 0), (b, 1), (b, 2), (aL, 2), (aR, 2)] e

/-- The full incidence list, with the designated protected pairs in slots 0 and 2. -/
def localAt (v : Vertex) (j : Slot) : LocalIncidence :=
  ![![.inr (4, false), .inr (0, false), .inr (2, false)],
    ![.inl 2, .inr (0, true), .inr (1, false)],
    ![.inr (7, false), .inr (1, true), .inr (3, false)],
    ![.inr (5, false), .inr (2, true), .inr (9, true)],
    ![.inr (8, false), .inr (3, true), .inr (10, true)],
    ![.inr (4, true), .inr (6, false), .inr (5, true)],
    ![.inr (7, true), .inr (6, true), .inr (8, true)],
    ![.inl 0, .inr (9, false), .inr (16, true)],
    ![.inl 1, .inr (10, false), .inr (17, true)],
    ![.inr (13, true), .inr (12, false), .inr (11, false)],
    ![.inr (11, true), .inr (14, false), .inr (16, false)],
    ![.inr (12, true), .inr (15, false), .inr (17, false)],
    ![.inr (13, false), .inr (14, true), .inr (15, true)]] v j

set_option maxRecDepth 4096 in
private theorem at_inc : ∀ q : LocalIncidence, localAt (inc q).1 (inc q).2 = q := by decide

set_option maxRecDepth 4096 in
private theorem inc_at : ∀ v j, inc (localAt v j) = (v, j) := by decide

def localIncidence : LocalIncidence ≃ (Vertex × Slot) where
  toFun := inc
  invFun p := localAt p.1 p.2
  left_inv := at_inc
  right_inv p := inc_at p.1 p.2

theorem weight_compatible : ∀ e : InternalEdge,
    slotWeight (kind (inc (.inr (e, false))).1) (inc (.inr (e, false))).2 =
      slotWeight (kind (inc (.inr (e, true))).1) (inc (.inr (e, true))).2 := by decide

theorem port_weight : ∀ j : Slot,
    slotWeight (kind (inc (.inl j)).1) (inc (.inl j)).2 = 2 := by decide

def localState (β : Boundary) (x : Expanded) (v : Vertex) : State := fun j =>
  match localAt v j with
  | .inl q => β q
  | .inr (e, d) => decide (x e = d)

instance (K : VertexType) (β : State) : Decidable (IsLegalState K β) := by
  cases K <;> unfold IsLegalState <;> infer_instance

def ExpandedLegal (β : Boundary) (x : Expanded) : Prop :=
  ∀ v, IsLegalState (kind v) (localState β x v)

instance (β : Boundary) (x : Expanded) : Decidable (ExpandedLegal β x) :=
  inferInstanceAs (Decidable (∀ v, IsLegalState (kind v) (localState β x v)))

/-- Ordinary legality of the seven core vertices and the two degree-two
attachments with threshold one. This intermediate object is not cubic. -/
def IntermediateLegal (β : Boundary) (x : Interior) : Prop :=
  (x 4 = false ∨ (x 0 = false ∧ x 2 = false)) ∧
  (β 2 = true ∨ (x 0 = true ∧ x 1 = false)) ∧
  (x 7 = false ∨ (x 1 = true ∧ x 3 = false)) ∧
  (x 5 = false ∨ (x 2 = true ∧ x 9 = true)) ∧
  (x 8 = false ∨ (x 3 = true ∧ x 10 = true)) ∧
  (x 4 = true ∨ x 6 = false ∨ x 5 = true) ∧
  (x 7 = true ∨ x 6 = true ∨ x 8 = true) ∧
  (β 0 = true ∨ x 9 = false) ∧
  (β 1 = true ∨ x 10 = false)

instance (β : Boundary) (x : Interior) : Decidable (IntermediateLegal β x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The fixed paired-converter completion used in both endpoints. -/
def complete (x : Interior) : Expanded := fun e =>
  if h : e.1 < 11 then x ⟨e.1, h⟩ else true

def restrict (x : Expanded) : Interior := fun e => x ⟨e.1, by omega⟩

@[simp] theorem restrict_complete (x : Interior) : restrict (complete x) = x := by
  funext e
  simp [restrict, complete]

def bits (n : ℕ) : Interior := fun e => n.testBit e.1

/-- The canonical intermediate orientation, prioritizing inward ports C, A, B. -/
def canonical (β : Boundary) : Interior :=
  if β 2 then bits 80 else if β 0 then bits 613 else bits 1289

/-- Changing one of the eleven intermediate edges, with the boundary fixed. -/
def InteriorStep (x y : Interior) : Prop :=
  ∃ e, y e = !(x e) ∧ ∀ f, f ≠ e → y f = x f

def IntermediateReachable (β : Boundary) : Interior → Interior → Prop :=
  Relation.ReflTransGen (fun x y => IntermediateLegal β x ∧ IntermediateLegal β y ∧
    InteriorStep x y)


noncomputable section

variable (X : Graph)

abbrev AndVertex := {v : X.V // X.vertexType v = .and}
abbrev OrVertex := {v : X.V // X.vertexType v = .or}
abbrev NewVertex := AndVertex X ⊕ (OrVertex X × Vertex)
abbrev NewEdge := X.E ⊕ (OrVertex X × InternalEdge)

instance : Fintype (AndVertex X) := Fintype.ofFinite _
instance : Fintype (OrVertex X) := Fintype.ofFinite _

/-- The old incidence is retained at an AND vertex and attached to the appropriate
blue port at an OR replacement. -/
def oldInc (v : X.V) (j : Slot) : NewVertex X × Slot :=
  if h : X.vertexType v = .and then (.inl ⟨v, h⟩, j)
  else (.inr (⟨v, by cases hv : X.vertexType v <;> simp_all⟩, (inc (.inl j)).1),
    (inc (.inl j)).2)

def newInc : NewEdge X × Bool → NewVertex X × Slot
  | (.inl e, d) => oldInc X (X.endV e d) (X.endSlot e d)
  | (.inr (v, e), d) => (.inr (v, (inc (.inr (e, d))).1), (inc (.inr (e, d))).2)

def newAt : NewVertex X × Slot → NewEdge X × Bool
  | (.inl v, j) => (.inl (X.edgeAt v.1 j), X.endAt v.1 j)
  | (.inr (v, q), j) => match localAt q j with
    | .inl s => (.inl (X.edgeAt v.1 s), X.endAt v.1 s)
    | .inr (e, d) => (.inr (v, e), d)

private theorem newAt_oldInc (v : X.V) (j : Slot) :
    newAt X (oldInc X v j) = (.inl (X.edgeAt v j), X.endAt v j) := by
  unfold oldInc
  split
  · rfl
  · simp only [newAt]
    rw [show localAt (inc (.inl j)).1 (inc (.inl j)).2 = .inl j from
      localIncidence.symm_apply_apply (.inl j)]

private theorem newAt_newInc (p : NewEdge X × Bool) : newAt X (newInc X p) = p := by
  rcases p with ⟨e | ⟨v, e⟩, d⟩
  · simp [newInc, newAt_oldInc]
  · simp only [newInc, newAt]
    rw [show localAt (inc (.inr (e, d))).1 (inc (.inr (e, d))).2 = .inr (e, d) from
      localIncidence.symm_apply_apply (.inr (e, d))]

private theorem newInc_newAt (p : NewVertex X × Slot) : newInc X (newAt X p) = p := by
  rcases p with ⟨v | ⟨v, q⟩, j⟩
  · simp [newAt, newInc, oldInc, v.2]
  · have hi : inc (localAt q j) = (q, j) := localIncidence.apply_symm_apply (q, j)
    cases ha : localAt q j with
    | inl s =>
      simp only [ha] at hi
      simp only [newAt, ha, newInc, Graph.endV_edgeAt_endAt, Graph.endSlot_edgeAt_endAt]
      have hv : X.vertexType v.1 ≠ .and := by rw [v.2]; decide
      simp only [oldInc, dite_eq_right hv]
      exact congrArg (fun p : Vertex × Slot =>
        ((Sum.inr (v, p.1) : NewVertex X), p.2)) hi
    | inr ed =>
      rcases ed with ⟨e, d⟩
      simp only [ha] at hi
      simp only [newAt, ha, newInc]
      exact congrArg (fun p : Vertex × Slot =>
        ((Sum.inr (v, p.1) : NewVertex X), p.2)) hi

def incidence : (NewEdge X × Bool) ≃ (NewVertex X × Slot) where
  toFun := newInc X
  invFun := newAt X
  left_inv := newAt_newInc X
  right_inv := newInc_newAt X

def newKind : NewVertex X → VertexType
  | .inl _ => .and
  | .inr (_, q) => kind q

private theorem oldInc_weight (v : X.V) (j : Slot) :
    slotWeight (newKind X (oldInc X v j).1) (oldInc X v j).2 =
      slotWeight (X.vertexType v) j := by
  unfold oldInc
  split
  · rename_i h
    simp [newKind, h]
  · rename_i h
    have hv : X.vertexType v = .or := by cases hv : X.vertexType v <;> simp_all
    rw [hv]
    exact port_weight j

/-- The graph after the replacement of all OR vertices. -/
abbrev graph : Graph where
  V := NewVertex X
  E := NewEdge X
  vertexType := newKind X
  incidence := incidence X
  weight_compatible e := by
    cases e with
    | inl e =>
      change slotWeight (newKind X (oldInc X _ _).1) (oldInc X _ _).2 =
        slotWeight (newKind X (oldInc X _ _).1) (oldInc X _ _).2
      rw [oldInc_weight, oldInc_weight]
      exact X.weight_compatible e
    | inr ve => exact weight_compatible ve.2

/-- All old edge bits are retained; each replacement receives its own interior. -/
def assemble (x : X.Orientation) (z : OrVertex X → Expanded) : (graph X).Orientation
  | .inl e => x e
  | .inr (v, e) => z v e

def oldOrientation (y : (graph X).Orientation) : X.Orientation := fun e => y (.inl e)
def cellOrientation (y : (graph X).Orientation) (v : OrVertex X) : Expanded :=
  fun e => y (.inr (v, e))


abbrev IntermediateChoice (x : X.LegalConfiguration) :=
  (v : OrVertex X) → {z : Interior // IntermediateLegal (X.localState x.1 v.1) z}

end

end OR2009

namespace Tait
inductive QVertex where
  | L | T | R | B
  deriving DecidableEq

instance : Fintype QVertex :=
  ⟨{.L, .T, .R, .B}, fun w => by cases w <;> simp⟩

def qNbr : QVertex → Slot → Option QVertex
  | .L, 0 => none
  | .L, 1 => some .T
  | .L, 2 => some .B
  | .T, 0 => some .B
  | .T, 1 => some .L
  | .T, 2 => some .R
  | .R, 0 => none
  | .R, 1 => some .B
  | .R, 2 => some .T
  | .B, 0 => some .T
  | .B, 1 => some .R
  | .B, 2 => some .L

/-- Every internal core edge has the same numbered slot at both ends. -/
theorem qNbr_symm {w w' : QVertex} {j : Slot} (h : qNbr w j = some w') :
    qNbr w' j = some w := by
  cases w <;> fin_cases j <;> simp [qNbr] at h <;> subst h <;> rfl



def qInc : Fin 5 → Bool → QVertex × Slot
  | 0, false => (.L, 1)
  | 0, true => (.T, 1)
  | 1, false => (.T, 2)
  | 1, true => (.R, 2)
  | 2, false => (.R, 1)
  | 2, true => (.B, 1)
  | 3, false => (.B, 2)
  | 3, true => (.L, 2)
  | 4, false => (.T, 0)
  | 4, true => (.B, 0)

def qPort : Bool → QVertex
  | false => .R
  | true => .L

def qUp : Fin 5 → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => false

theorem colorable_of_degree_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (h : ∀ v, G.degree v ≤ d) : G.Colorable (d + 1) := by
  have key : ∀ s : Finset V, ∃ c : V → Fin (d + 1),
      ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → c v ≠ c w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert v s hv ih =>
      obtain ⟨c, hc⟩ := ih
      have hcard : ((G.neighborFinset v ∩ s).image c).card < Fintype.card (Fin (d + 1)) := by
        calc ((G.neighborFinset v ∩ s).image c).card
            ≤ (G.neighborFinset v ∩ s).card := Finset.card_image_le
          _ ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ d := h v
          _ < Fintype.card (Fin (d + 1)) := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (t := Finset.univ) (s := (G.neighborFinset v ∩ s).image c) (by simpa using hcard)
      refine ⟨Function.update c v col, ?_⟩
      have hfresh : ∀ w ∈ s, G.Adj v w → col ≠ c w := by
        intro w hw hvw hcw
        exact hcol (Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v w).mpr hvw, hw⟩, hcw.symm⟩)
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy G.irrefl
      · have hyx : y ≠ x := fun h => hv (h ▸ hy)
        simpa [Function.update_of_ne hyx] using hfresh y hy hxy
      · have hxy' : x ≠ y := fun h => hv (h ▸ hx)
        simpa [Function.update_of_ne hxy'] using (hfresh x hx hxy.symm).symm
      · have hxv : x ≠ v := fun h => hv (h ▸ hx)
        have hyv : y ≠ v := fun h => hv (h ▸ hy)
        simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using hc x hx y hy hxy
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c fun {v w} hvw =>
    hc v (Finset.mem_univ v) w (Finset.mem_univ w) hvw⟩


variable (X : Graph)

abbrev LightEdge := {e : X.E // X.weight e = 1}

noncomputable instance : Fintype (LightEdge X) := Fintype.ofFinite _
noncomputable instance : DecidableEq (LightEdge X) := Classical.decEq _

def lightGraph : SimpleGraph (LightEdge X) where
  Adj e f := e ≠ f ∧ ∃ b c, X.endV e.1 b = X.endV f.1 c
  symm := ⟨fun _ _ ⟨h, b, c, he⟩ => ⟨h.symm, c, b, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def otherLight : Slot → Slot
  | 0 => 0
  | 1 => 2
  | 2 => 1

theorem weight_one_iff (K : VertexType) (j : Slot) :
    slotWeight K j = 1 ↔ K = .and ∧ j ≠ 0 := by
  cases K <;> fin_cases j <;> simp [slotWeight]

theorem light_slot (e : LightEdge X) (b : Bool) :
    X.vertexType (X.endV e.1 b) = .and ∧ X.endSlot e.1 b ≠ 0 := by
  apply (weight_one_iff _ _).1
  rw [← X.weight_end, e.2]

theorem eq_otherLight {j l : Slot} (hj : j ≠ 0) (hl : l ≠ 0) (hne : l ≠ j) :
    l = otherLight j := by
  fin_cases j <;> fin_cases l <;> simp_all [otherLight]

theorem lightGraph_degree_le [DecidableRel (lightGraph X).Adj] (e : LightEdge X) :
    (lightGraph X).degree e ≤ 2 := by
  classical
  let S : Finset X.E :=
    {X.edgeAt (X.endV e.1 false) (otherLight (X.endSlot e.1 false)),
      X.edgeAt (X.endV e.1 true) (otherLight (X.endSlot e.1 true))}
  have key : ∀ f ∈ (lightGraph X).neighborFinset e, f.1 ∈ S := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨hne, b, c, hv⟩ := hf
    have hj := (light_slot X e b).2
    have hl := (light_slot X f c).2
    have hslots : X.endSlot f.1 c ≠ X.endSlot e.1 b := by
      intro hs
      exact hne (Subtype.ext (X.end_inj hv hs.symm).1)
    have hs := eq_otherLight hj hl hslots
    have hed : f.1 = X.edgeAt (X.endV e.1 b) (otherLight (X.endSlot e.1 b)) := by
      rw [← hs, hv, X.edgeAt_endSlot]
    rw [hed]
    cases b <;> simp [S]
  calc (lightGraph X).degree e = ((lightGraph X).neighborFinset e).card :=
      ((lightGraph X).card_neighborFinset_eq_degree e).symm
    _ ≤ S.card := Finset.card_le_card_of_injOn Subtype.val
      (fun f hf => Finset.mem_coe.mpr (key f (Finset.mem_coe.mp hf)))
      Subtype.val_injective.injOn
    _ ≤ 2 := Finset.card_le_two

theorem lightGraph_colorable : (lightGraph X).Colorable 3 := by
  classical
  exact colorable_of_degree_le (lightGraph X) 2
    (lightGraph_degree_le X)

noncomputable def lightColouring : (lightGraph X).Coloring Colour :=
  (lightGraph_colorable X).toColoring (by simp)

noncomputable def lightAt (v : X.V) (j : Slot) : Colour :=
  if h : X.weight (X.edgeAt v j) = 1 then lightColouring X ⟨X.edgeAt v j, h⟩ else 0



noncomputable def colourAt (v : X.V) : Slot → Colour :=
  match X.vertexType v with
  | .or => fun j => j
  | .and => fun j => match j with
    | 0 => third (lightAt X v 1) (lightAt X v 2)
    | 1 => lightAt X v 1
    | 2 => lightAt X v 2

noncomputable def incColour (p : X.E × Bool) : Colour :=
  colourAt X (X.endV p.1 p.2) (X.endSlot p.1 p.2)

noncomputable def Mismatch (e : X.E) : Prop := incColour X (e, false) ≠ incColour X (e, true)

abbrev MismatchEdge := {e : X.E // Mismatch X e}
abbrev Port := MismatchEdge X × Bool

noncomputable def portColour (p : Port X) : Colour := incColour X (p.1.1, !p.2)

noncomputable instance (e : X.E) : Decidable (Mismatch X e) := Classical.propDecidable _
noncomputable instance : Fintype (MismatchEdge X) := Fintype.ofFinite _
noncomputable instance : DecidableEq (MismatchEdge X) := Classical.decEq _

end Tait

end KempeClawFree.SourcePreprocessing
