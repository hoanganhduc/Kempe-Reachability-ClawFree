import Mathlib.SetTheory.Cardinal.Finite

/-!
# Multipoles

A *multipole of degree $k$* is a finite multigraph (parallel edges allowed, no loops) whose vertex
set is partitioned into *internal vertices* of degree $k$ and *terminal vertices* of degree one, such
that the neighbor of every terminal vertex is internal.
An edge at a terminal vertex is a *dangling edge*.
A *coloring* of a multipole of degree $k$ with the colors $0,\dots,k-1$ gives distinct colors to
the edges at every internal vertex.
The formal representation suppresses each terminal vertex and records its dangling edge as an edge
with one internal end; `IsOfDegree` imposes looplessness and the internal degrees.
-/

namespace KempeClawFree.Multipoles

/-- A multipole: every edge has a first end and, unless it is dangling, a second end. -/
structure Multipole where
  Vertex : Type
  Edge : Type
  [instFintypeVertex : Fintype Vertex]
  [instFintypeEdge : Fintype Edge]
  ends : Edge → Vertex × Option Vertex

attribute [instance] Multipole.instFintypeVertex Multipole.instFintypeEdge

namespace Multipole

variable (F : Multipole)

/-- The edge `e` has the end `v`. -/
def Incident (v : F.Vertex) (e : F.Edge) : Prop := (F.ends e).1 = v ∨ (F.ends e).2 = some v

/-- `e` is a dangling edge. -/
def IsDangling (e : F.Edge) : Prop := (F.ends e).2 = none

/-- No edge has two equal ends. -/
def Loopless : Prop := ∀ e v, F.ends e ≠ (v, some v)

/-- `F` is a multipole of degree `k`. -/
def IsOfDegree (k : ℕ) : Prop := F.Loopless ∧ ∀ v, Nat.card {e // F.Incident v e} = k

/-- A coloring with the colors `0, …, k-1`: distinct colors on the edges at every internal
vertex. -/
def IsColouring (k : ℕ) (c : F.Edge → Fin k) : Prop :=
  ∀ v e f, F.Incident v e → F.Incident v f → e ≠ f → c e ≠ c f

end Multipole

end KempeClawFree.Multipoles
