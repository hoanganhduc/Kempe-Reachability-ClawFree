import KempeClawFreeProofs.Source.Slotting

/-!
# Source Graphs with Slots

The slotted form of the source graphs of `sec:ncl`. A `SlottedGraph` is a constraint graph with a
slotting and a proof of connectedness; its vertices, graph and vertex types are those of the
constraint graph, `X.edgeAt v j` is the edge at slot `j` of `v`, and the weight of an edge is read
from the type of either end and its slot there (`SlottedGraph.weight_edgeAt`,
`SlottedGraph.weight_compatible`).

An orientation of a slotted graph is given by its inward bits: the bit of slot `j` of `v` is
`true` when the edge at slot `j` of `v` is directed towards `v`, and the two bits of an edge are
complementary. The inflow, the legal configurations, the legal reversals and the reachability
relation `NCLReachable` are stated for these orientations, and `Bridge` identifies them with those
of the constraint graph. A `TaitGraph` is a slotted graph with a Tait coloring, given by the
colors of the edges at the slots of every vertex.
-/

namespace KempeClawFreeProofs.Source

open KempeClawFree.ConstraintLogic

/-- A source graph with slots: a constraint graph together with a slotting and a proof that its
graph is connected. -/
structure SlottedGraph where
  /-- The constraint graph. -/
  base : ConstraintGraph
  /-- The graph is connected. -/
  connected : base.graph.Connected
  /-- The chosen slotting. -/
  slotting : Slotting base

namespace SlottedGraph

variable (X : SlottedGraph)

/-- The vertices. -/
abbrev Vertex : Type := X.base.V

/-- The graph. -/
abbrev graph : SimpleGraph X.Vertex := X.base.graph

/-- The types of the vertices. -/
abbrev kind : X.Vertex → VertexType := X.base.vertexType

noncomputable instance instDecidableEqVertex : DecidableEq X.Vertex := Classical.decEq _

/-- The edge at slot `j` of `v`. -/
def edgeAt (v : X.Vertex) (j : Slot) : X.graph.edgeSet :=
  X.slotting.edgeAt v j

theorem edgeAt_incident (v : X.Vertex) (j : Slot) : v ∈ (X.edgeAt v j : Sym2 X.Vertex) :=
  X.slotting.edgeAt_mem v j

/-- Distinct slots at one vertex hold distinct edges. -/
theorem edgeAt_injective (v : X.Vertex) : Function.Injective (X.edgeAt v) :=
  X.slotting.edgeAt_injective v

/-- Every end of an edge has exactly one slot holding the edge. -/
theorem existsUnique_slot (v : X.Vertex) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.Vertex)) :
    ∃! j, X.edgeAt v j = e :=
  X.slotting.existsUnique_slot v e hv

/-- The slot at `v` of an edge `e` with the end `v`. -/
def slotOf (v : X.Vertex) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.Vertex)) : Slot :=
  X.slotting.slotOf v e hv

theorem edgeAt_slotOf (v : X.Vertex) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.Vertex)) :
    X.edgeAt v (X.slotOf v e hv) = e :=
  X.slotting.edgeAt_slotOf v e hv

theorem slotOf_edgeAt (v : X.Vertex) (j : Slot) (hv : v ∈ (X.edgeAt v j : Sym2 X.Vertex)) :
    X.slotOf v (X.edgeAt v j) hv = j :=
  X.slotting.slotOf_edgeAt v j hv

theorem weight_edgeAt (v : X.Vertex) (j : Slot) :
    X.base.weight (X.edgeAt v j) = slotWeight (X.kind v) j :=
  X.slotting.weight_edgeAt v j

/-- The weight of an edge is the same at its two ends. -/
theorem weight_compatible {v : X.Vertex} {j : Slot} {w : X.Vertex} {k : Slot}
    (h : X.edgeAt v j = X.edgeAt w k) : slotWeight (X.kind v) j = slotWeight (X.kind w) k := by
  rw [← X.weight_edgeAt, ← X.weight_edgeAt, h]

end SlottedGraph

/-- An orientation of a slotted graph, given by its inward bits: the bit of slot `j` of `v` is
`true` when the edge at slot `j` of `v` is directed towards `v`, and the two bits of an edge
differ. -/
structure Orientation (X : SlottedGraph) where
  /-- The inward bits. -/
  inward : X.Vertex → Slot → Bool
  /-- The bits at the two ends of an edge differ. -/
  opposite : ∀ v j w k, v ≠ w → X.edgeAt v j = X.edgeAt w k → inward v j ≠ inward w k

/-- An orientation is determined by its inward bits. -/
@[ext] theorem Orientation.ext {X : SlottedGraph} {x y : Orientation X}
    (h : ∀ v j, x.inward v j = y.inward v j) : x = y := by
  cases x with
  | mk f hf =>
    cases y with
    | mk g hg =>
      have hfg : f = g := funext fun v => funext fun j => h v j
      cases hfg
      rfl

/-- The bits at the two ends of an edge are complementary. -/
theorem Orientation.opposite_eq_not {X : SlottedGraph} (x : Orientation X)
    {v : X.Vertex} {j : Slot} {w : X.Vertex} {k : Slot}
    (hvw : v ≠ w) (he : X.edgeAt v j = X.edgeAt w k) :
    x.inward v j = !x.inward w k := by
  have h := x.opposite v j w k hvw he
  cases h₁ : x.inward v j <;> cases h₂ : x.inward w k <;> simp_all

/-- The inflow at `v`: the sum of the weights of the edges directed towards `v`. -/
def inflow (X : SlottedGraph) (x : Orientation X) (v : X.Vertex) : ℕ :=
  ∑ j : Slot, if x.inward v j then slotWeight (X.kind v) j else 0

/-- A legal configuration: the inflow at every vertex is at least `2`. -/
def IsLegal (X : SlottedGraph) (x : Orientation X) : Prop :=
  ∀ v, 2 ≤ inflow X x v

/-- The legal configurations. -/
abbrev Configuration (X : SlottedGraph) := {x : Orientation X // IsLegal X x}

/-- The inflow at `v` is at least `2` exactly when the local state at `v` is legal. -/
theorem inflow_ge_two_iff (X : SlottedGraph) (x : Orientation X) (v : X.Vertex) :
    2 ≤ inflow X x v ↔ IsLegalState (X.kind v) (x.inward v) :=
  two_le_sum_iff_legal _ _

/-- An orientation is legal exactly when its local state at every vertex is legal. -/
theorem isLegal_iff (X : SlottedGraph) (x : Orientation X) :
    IsLegal X x ↔ ∀ v, IsLegalState (X.kind v) (x.inward v) :=
  forall_congr' fun v => inflow_ge_two_iff X x v

/-- A legal reversal: the bits of one edge are complemented and every other bit is kept. -/
def IsLegalReversal (X : SlottedGraph) (x y : Configuration X) : Prop :=
  ∃ e : X.graph.edgeSet,
    (∀ v j, X.edgeAt v j = e → y.1.inward v j = !x.1.inward v j) ∧
    (∀ v j, X.edgeAt v j ≠ e → y.1.inward v j = x.1.inward v j)

/-- Reachability by a finite, possibly empty, sequence of legal reversals. -/
def NCLReachable (X : SlottedGraph) : Configuration X → Configuration X → Prop :=
  Relation.ReflTransGen (IsLegalReversal X)

/-- Reversing the same edge again restores the configuration. -/
theorem IsLegalReversal.symm {X : SlottedGraph} {x y : Configuration X}
    (h : IsLegalReversal X x y) : IsLegalReversal X y x := by
  obtain ⟨e, hflip, hfix⟩ := h
  refine ⟨e, ?_, ?_⟩
  · intro v j he
    simp only [hflip v j he, Bool.not_not]
  · intro v j he
    exact (hfix v j he).symm

/-- A slotted graph with a Tait coloring: the three edges at every vertex have distinct
colors. -/
structure TaitGraph extends SlottedGraph where
  /-- The Tait coloring. -/
  tait : base.graph.edgeSet → Colour
  /-- The edges at distinct slots of a vertex have distinct colors. -/
  tait_proper : ∀ v j k, j ≠ k →
    tait (toSlottedGraph.edgeAt v j) ≠ tait (toSlottedGraph.edgeAt v k)

end KempeClawFreeProofs.Source
