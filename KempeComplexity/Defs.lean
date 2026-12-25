/- `PromisePSPACEHard` adapts a definition of cslib-frontier by Samuel Schlesinger. It was changed to fit
the definitions of this project. Apache-2.0. See NOTICE.md. -/
import KempeClawFree.KempeChanges
import KempeClawFree.EdgeKempeChanges
import KempeClawFree.ClawFree
import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Kempe Reachability as decision problems

This file states Theorem 1.1 (`thm:main`) of arXiv:2610.31263 for sets of instances written as bit
strings, in the complexity framework of cslib-frontier (polynomial time and space on the multi-tape
Turing machines of cslib).

* An instance (`Instance`) lists the number `n` of vertices, the edges as pairs of vertices
  `0, …, n - 1`, and two colorings as lists of colors. All numbers are written in unary
  (`encInstance`), so the code of an instance is at least as long as the number of vertices plus
  the number of listed edges.
* `KempeReachability k` is the problem of Definition 2.1 (`def:problem`): the two lists are proper
  `k`-colorings of the graph, and they are Kempe equivalent
  (`KempeClawFree.KempeChanges.KempeEquivalent`).
* `EdgeKempeReachability k` is the edge-coloring problem of Theorem 1.1: the listed edges are
  distinct, the two lists give one color to each listed edge, they are proper `k`-edge-colorings,
  and they are edge-Kempe equivalent (`KempeClawFree.EdgeKempeChanges.EdgeKempeEquivalent`).
* `VertexInstance k` and `EdgeInstance k` are the well-formed instances: valid edges (distinct for
  the edge version) and two lists that are proper `k`-colorings. The yes-instances of each problem
  are well formed.
* "`PSPACE`-complete even when the input graph is in `C`" is `PSPACECompleteOn`: the language is
  in `PSPACE`, and its restriction to `C` is `PSPACE`-hard as a promise problem, that is, every
  problem in `PSPACE` reduces to the language by a reduction whose outputs all lie in `C`.
  In `MainTheorem k`, `C` is a graph class intersected with the well-formed instances, so every
  output of such a reduction is an instance of the problem whose graph is in the class.
* `MainTheorem k` is Theorem 1.1 (`thm:main`) for one number `k` of colors, and `MainStatement` is
  Theorem 1.1: `MainTheorem k` for every fixed `k ≥ 3`.
-/

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

namespace KempeComplexity

/-! ## Instances and their codes -/

/-- An instance: the number of vertices, the list of edges, and two lists of colors. -/
abbrev Instance := ℕ × List (ℕ × ℕ) × List ℕ × List ℕ

/-- The code of an instance, with every number in unary. -/
def encInstance : Instance ↪ List Bool :=
  encProd encUnary
    (encProd (encList (encProd encUnary encUnary)) (encProd (encList encUnary) (encList encUnary)))

/-- The graph of an instance: the vertices are `0, …, n - 1`, and two distinct vertices are
adjacent when one of the two orders of the pair is listed. -/
def graphOf (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (graphOf n es).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)))

/-- Every listed edge joins two distinct vertices among `0, …, n - 1`. -/
def ValidEdges (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

/-- The listed edges are valid and pairwise distinct as unordered pairs. -/
def SimpleEdges (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ValidEdges n es ∧ (es.map fun e => s(e.1, e.2)).Nodup

/-! ## The two languages -/

/-- **Kempe Reachability with `k` colors** (Definition 2.1, `def:problem`): the listed edges are
valid, each list gives one color to each vertex, and the two lists are proper `k`-colorings `c` and
`d` of the graph with `c` Kempe equivalent to `d`. -/
def KempeReachability (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, cs, ct) => ValidEdges n es ∧ cs.length = n ∧ ct.length = n ∧
        ∃ c d : (graphOf n es).Coloring (Fin k), (∀ v, (c v : ℕ) = cs.getD v 0) ∧
          (∀ v, (d v : ℕ) = ct.getD v 0) ∧
          KempeClawFree.KempeChanges.KempeEquivalent (graphOf n es) c d}

/-- **Edge-Kempe Reachability with `k` colors**: the listed edges are valid and distinct, each list
gives one color to each listed edge, and the two lists are proper `k`-edge-colorings `φ` and `ψ` of
the graph with `φ` edge-Kempe equivalent to `ψ`. -/
def EdgeKempeReachability (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, cs, ct) => SimpleEdges n es ∧ cs.length = es.length ∧ ct.length = es.length ∧
        ∃ φ ψ : KempeClawFree.EdgeKempeChanges.EdgeColouring (graphOf n es) k,
          (∀ (e : (graphOf n es).edgeSet) (i : ℕ), i < es.length →
            (e : Sym2 (Fin n)).map Fin.val = s((es.getD i (0, 0)).1, (es.getD i (0, 0)).2) →
              (φ e : ℕ) = cs.getD i 0 ∧ (ψ e : ℕ) = ct.getD i 0) ∧
          KempeClawFree.EdgeKempeChanges.EdgeKempeEquivalent (graphOf n es) φ ψ}

/-! ## Well-formed instances -/

/-- A **well-formed instance** of Kempe Reachability with `k` colors: the listed edges are valid,
and the two lists are proper `k`-colorings of the graph. -/
def VertexInstance (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, cs, ct) => ValidEdges n es ∧ cs.length = n ∧ ct.length = n ∧
        (∃ c : (graphOf n es).Coloring (Fin k), ∀ v, (c v : ℕ) = cs.getD v 0) ∧
        ∃ d : (graphOf n es).Coloring (Fin k), ∀ v, (d v : ℕ) = ct.getD v 0}

/-- A **well-formed instance** of Edge-Kempe Reachability with `k` colors: the listed edges are
valid and distinct, and the two lists are proper `k`-edge-colorings of the graph. -/
def EdgeInstance (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, cs, ct) => SimpleEdges n es ∧ cs.length = es.length ∧ ct.length = es.length ∧
        (∃ φ : KempeClawFree.EdgeKempeChanges.EdgeColouring (graphOf n es) k,
          ∀ (e : (graphOf n es).edgeSet) (i : ℕ), i < es.length →
            (e : Sym2 (Fin n)).map Fin.val = s((es.getD i (0, 0)).1, (es.getD i (0, 0)).2) →
              (φ e : ℕ) = cs.getD i 0) ∧
        ∃ ψ : KempeClawFree.EdgeKempeChanges.EdgeColouring (graphOf n es) k,
          ∀ (e : (graphOf n es).edgeSet) (i : ℕ), i < es.length →
            (e : Sym2 (Fin n)).map Fin.val = s((es.getD i (0, 0)).1, (es.getD i (0, 0)).2) →
              (ψ e : ℕ) = ct.getD i 0}

/-! ## The graph classes of Theorem 1.1

The classes constrain only the graph `graphOf n es` of an instance. `MainTheorem` intersects them
with `VertexInstance k` or `EdgeInstance k`. -/

/-- The input graph is the line graph of a connected simple `k`-regular graph. -/
def LineGraphClass (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, _, _) => ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V), H.Connected ∧
        (∀ v, Nat.card (H.neighborSet v) = k) ∧ Nonempty (graphOf n es ≃g H.lineGraph)}

/-- The input graph is connected, `r`-regular and claw-free. -/
def ClawFreeClass (r : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, _, _) => (graphOf n es).Connected ∧
        (∀ v, Nat.card ((graphOf n es).neighborSet v) = r) ∧
        KempeClawFree.ClawFree.IsClawFree (graphOf n es)}

/-- The input graph is connected and `k`-regular (the edge version also requires simple edges). -/
def RegularClass (k : ℕ) : Set Instance :=
  {x | match x with
    | (n, es, _, _) => (graphOf n es).Connected ∧
        ∀ v, Nat.card ((graphOf n es).neighborSet v) = k}

/-! ## Completeness on a class -/

/-- A promise problem is **`PSPACE`-hard** when every problem in `PSPACE`, with any encoding of its
instances, reduces to it; this is `PromiseProblem.NPHard` with `PSPACE` in place of `NP`. -/
def PromisePSPACEHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Z => PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Z)
    (@PSPACE.{0}) Y

/-- `L` is **`PSPACE`-complete even on the inputs in `C`**: `L` is in `PSPACE`, and the promise
problem whose yes-instances are `L ∩ C` and whose no-instances are `C \ L` is `PSPACE`-hard. -/
def PSPACECompleteOn {β : Type} (encB : β ↪ List Bool) (L C : Set β) : Prop :=
  L ∈ PSPACE encB ∧ PromisePSPACEHard encB ((PromiseProblem.ofSet L).restrict C)

/-! ## The main theorem -/

/-- **Theorem 1.1** (`thm:main`) for one number `k` of colors: Kempe Reachability is
`PSPACE`-complete on line graphs of connected simple `k`-regular graphs and on connected
`(2k - 2)`-regular claw-free graphs, and Edge-Kempe Reachability is `PSPACE`-complete on connected
simple `k`-regular graphs. In each promise problem, the instances are the well-formed instances
whose graph is in the class. -/
def MainTheorem (k : ℕ) : Prop :=
  PSPACECompleteOn encInstance (KempeReachability k) (LineGraphClass k ∩ VertexInstance k) ∧
  PSPACECompleteOn encInstance (KempeReachability k)
    (ClawFreeClass (2 * k - 2) ∩ VertexInstance k) ∧
  PSPACECompleteOn encInstance (EdgeKempeReachability k) (RegularClass k ∩ EdgeInstance k)

/-- **Theorem 1.1** (`thm:main`): `MainTheorem k` for every fixed number `k ≥ 3` of colors. -/
def MainStatement : Prop := ∀ k : ℕ, 3 ≤ k → MainTheorem k

end KempeComplexity
