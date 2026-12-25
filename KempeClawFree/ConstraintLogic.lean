import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Nondeterministic Constraint Logic

We use the finite, simple, loopless AND/OR constraint graphs of the source problem; the underlying
data consist of a graph with vertex types and edge weights, and the source conditions below also
require connectedness.
An *AND/OR constraint graph* is a graph $X$ whose edges have the weight $1$ or $2$ and whose
vertices are AND vertices or OR vertices.
An AND vertex is incident with three edges, of the weights $2$, $1$ and $1$, and an OR vertex is
incident with three edges of weight $2$.
For an orientation of the edges, the *inflow* at a vertex is the sum of the weights of the edges
directed towards it, and the orientation is a *legal configuration* if the inflow at every vertex
is at least $2$.
A *legal reversal* reverses one edge of a legal configuration and gives a legal configuration.
For legal configurations $x$ and $y$, we write $x\sim_X y$ if $y$ is obtained from $x$ by a
finite, possibly empty, sequence of legal reversals.
A *Tait coloring* of $X$ is a proper $3$-edge-coloring of its graph.
The source problem of the reduction is posed on connected simple loopless cubic AND/OR
constraint graphs, as in Hearn and Demaine (2005).
-/

namespace KempeClawFree.ConstraintLogic

/-- The two types of vertices. -/
inductive VertexType
  | and
  | or
  deriving DecidableEq

/-- A finite graph with vertex types and edge weights. -/
structure ConstraintGraph where
  V : Type
  [instFintype : Fintype V]
  graph : SimpleGraph V
  vertexType : V → VertexType
  weight : graph.edgeSet → ℕ

attribute [instance] ConstraintGraph.instFintype

namespace ConstraintGraph

variable (X : ConstraintGraph)

/-- The edges at the vertex `v`. -/
def edgesAt (v : X.V) : Set X.graph.edgeSet := {e | v ∈ (e : Sym2 X.V)}

/-- `X` is a connected (simple, loopless) cubic AND/OR constraint graph: every edge has weight
`1` or `2`, every vertex has three edges, all of weight `2` at an OR vertex and exactly one of
weight `2` at an AND vertex. -/
def IsCubicAndOr : Prop :=
  X.graph.Connected ∧
  (∀ e, X.weight e = 1 ∨ X.weight e = 2) ∧
  ∀ v, Nat.card (X.edgesAt v) = 3 ∧
    (X.vertexType v = .or → ∀ e ∈ X.edgesAt v, X.weight e = 2) ∧
    (X.vertexType v = .and → Nat.card {e // e ∈ X.edgesAt v ∧ X.weight e = 2} = 1)

/-- An orientation directs every edge towards one of its two ends, its head. -/
structure Orientation where
  head : X.graph.edgeSet → X.V
  head_mem : ∀ e : X.graph.edgeSet, head e ∈ (e : Sym2 X.V)

/-- The inflow at `v`: the sum of the weights of the edges directed towards `v`. -/
noncomputable def inflow (x : X.Orientation) (v : X.V) : ℕ :=
  ∑ᶠ (e : X.graph.edgeSet) (_ : x.head e = v), X.weight e

/-- A legal configuration: the inflow at every vertex is at least `2`. -/
def IsLegal (x : X.Orientation) : Prop := ∀ v, 2 ≤ X.inflow x v

/-- The legal configurations of `X`. -/
def LegalConfiguration : Type := {x : X.Orientation // X.IsLegal x}

/-- `y` is obtained from `x` by reversing exactly one edge. -/
def IsLegalReversal (x y : X.LegalConfiguration) : Prop :=
  ∃ e, y.1.head e ≠ x.1.head e ∧ ∀ f, f ≠ e → y.1.head f = x.1.head f

/-- `x ∼_X y`: a finite, possibly empty, sequence of legal reversals. -/
def Reachable : X.LegalConfiguration → X.LegalConfiguration → Prop :=
  Relation.ReflTransGen X.IsLegalReversal

/-- A Tait coloring of `X`: a proper `3`-edge-coloring of its graph. -/
abbrev TaitColouring : Type := X.graph.lineGraph.Coloring (Fin 3)

end ConstraintGraph

end KempeClawFree.ConstraintLogic
