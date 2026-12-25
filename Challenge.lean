import Challenge.Problems

/-!
# The main results as statements to check

This file states the main results of `KempeComplexity.Theorem`, each with `sorry` in place of its proof.
The files in `Challenge/` repeat every definition of this project that these statements use.
They import nothing from the project, so they can be read on their own.

`lake comparator --config comparator.json` compares this file with `KempeComplexity.Theorem`. The
configuration names all theorems below. The comparison succeeds only if

* every theorem below is proved in `KempeComplexity.Theorem` with the same statement;
* every definition behind the statements has the same type and the same body on both sides;
* the proofs use no axioms except `propext`, `Quot.sound` and `Classical.choice`;
* the Lean kernel accepts the proofs.

A reader who wants to know what has been proved therefore needs to read only this file and its imports.
The comparison ignores comments and the names of bound variables. Whether the definitions express the
notions of the paper remains a question for the reader. The `sorry`s here are intentional. No other
file of the project imports this one or contains a `sorry`.

## How to read the statements

* An instance is a number of vertices, a list of edges and two lists of colors, encoded as a binary word
  with every number in unary. `Challenge/Problems.lean` describes this encoding and the well-formed
  instances: valid edges, pairwise distinct for edge-colorings, and two proper colorings.
* `PSPACECompleteOn encInstance P C` says that the problem `P` is in PSPACE and that every problem in PSPACE
  has a polynomial-time reduction to `P` whose outputs all lie in the class `C`. Each class `C` in
  `MainTheorem k` contains only well-formed instances.
* Polynomial time, polynomial space and the unary encoding are those of cslib-frontier, on the multi-tape
  Turing machines of cslib.
* `Challenge/KempeChanges.lean`, `Challenge/EdgeKempeChanges.lean` and `Challenge/ClawFree.lean` define Kempe
  equivalence, edge-Kempe equivalence and claw-free graphs. Graphs, colorings and line graphs are those of
  Mathlib.
* No published result appears as a hypothesis.
-/

namespace KempeComplexity

/-- **Theorem 1.1** (`thm:main` in paper/paper.tex).
“For every fixed integer $k\geq 3$, \KR{} with $k$ colors is $\PSPACE$-complete even when the input graph is the line graph of a connected simple $k$-regular graph.
In particular, it is $\PSPACE$-complete even when the input graph is a connected $(2k-2)$-regular claw-free graph.
Moreover, deciding whether two proper $k$-edge-colorings of a graph are connected by edge-Kempe changes is $\PSPACE$-complete even on connected simple $k$-regular graphs.”

In the quotation, `\KR` is Kempe Reachability and `\PSPACE` is PSPACE. `MainTheorem k` in
`Challenge/Problems.lean` has one part for each of the three sentences. There is no hypothesis other
than `k ≥ 3`. -/
theorem mainStatement : MainStatement := by
  sorry

end KempeComplexity
