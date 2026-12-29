# Kempe Reachability with k ≥ 3 Colors Is PSPACE-Complete on Claw-Free Graphs

**[Companion website](https://hoanganhduc.github.io/Kempe-Reachability-ClawFree/):** the pages of the paper with the Lean statement next to each formalized passage, and a page for each numbered statement.

## 1. Overview and pinned paper

This Lean project formalizes results from *Kempe Reachability with k ≥ 3 Colors Is PSPACE-Complete on Claw-Free Graphs* by Duc A. Hoang ([arXiv:2610.31263](https://arxiv.org/abs/2610.31263)). A copy of the paper is in [paper/](paper/). Its source, [paper.tex](paper/paper.tex) and [refs.bib](paper/refs.bib), is the version submitted to arXiv as [version 2](https://arxiv.org/abs/2610.31263v2), except for changes that the PDF does not show, and [paper.pdf](paper/paper.pdf) is compiled from it. [CHANGES.md](paper/CHANGES.md) lists the changes in each version. All paper references use this copy. Statement numbers and page numbers are those printed in [paper.pdf](paper/paper.pdf). Line numbers refer to [paper.tex](paper/paper.tex), where the comments `% lax begin <Lean name>` and `% lax end` enclose each passage that the Lean code formalizes. The [statement index](CORRESPONDENCE.md) quotes each statement from it.

The paper uses nondeterministic constraint logic (NCL) as the source problem of its reduction. The hardness of NCL is not a premise of this project: [cslib-frontier] proves it in Lean, as [Section 3](#3-external-premises-and-their-provenance) describes. [KempeComplexity/Theorem.lean](KempeComplexity/Theorem.lean) contains the main results.

The Lean formalization is by Duc A. Hoang. It uses [Mathlib], [cslib] and [cslib-frontier]. The project includes files and passages adapted from two other projects, listed with their authors in [NOTICE.md](NOTICE.md).

## 2. Main results

| Declaration in `KempeComplexity.Theorem` | Result | External premise |
| --- | --- | --- |
| [`mainStatement`](KempeComplexity/Theorem.lean#L25) | Theorem 1.1: for every $$k\geq3$$, Kempe Reachability with $$k$$ colors is PSPACE-complete on line graphs of connected simple $$k$$-regular graphs and on connected $$(2k-2)$$-regular claw-free graphs, and deciding whether two proper $$k$$-edge-colorings are connected by edge-Kempe changes is PSPACE-complete on connected simple $$k$$-regular graphs. | None. The hardness of NCL is proved in Lean, see [Section 3](#3-external-premises-and-their-provenance). |

[`MainStatement`](KempeComplexity/Defs.lean#L170) says that [`MainTheorem k`](KempeComplexity/Defs.lean#L163) holds for every $$k\geq3$$. The three parts of `MainTheorem k` are the three sentences of Theorem 1.1. [`PSPACECompleteOn`](KempeComplexity/Defs.lean#L153) combines membership of the whole problem in PSPACE with polynomial-time reductions whose outputs lie in the stated class on both yes- and no-instances.

## 3. External premises and their provenance

No premise appears as an argument in the Lean statements of the main results. The paper takes the following results from published work. The source references identify their provenance. The proofs in this project do not assume these results.

- **Nondeterministic Constraint Logic (NCL).** The problem asks whether one legal configuration of an AND/OR constraint graph can be changed into another by reversing one edge at a time, so that every configuration on the way is legal. Proposition 2.6 of the paper states that it is PSPACE-complete on connected simple cubic graphs. The source of this result is R. A. Hearn and E. D. Demaine, “[PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic constraint logic model of computation](https://doi.org/10.1016/j.tcs.2005.05.008)”, *Theoretical Computer Science* 343(1–2):72–96, 2005. The Lean proof uses [cslib-frontier] instead, which proves that the problem of true quantified Boolean formulas (TQBF) is PSPACE-hard ([`TQBFCNF_pspaceHard`](https://github.com/cslib-community/cslib-frontier/blob/6c6283871400c91afb3a6009c52bbd68f745e8eb/CslibFrontier/Computability/Complexity/Classes/Space/TQBF/Prenex.lean#L252)) and reduces it to NCL on AND/OR multigraphs ([`polyTimeReducible_TQBFCNF_AndOrNCL`](https://github.com/cslib-community/cslib-frontier/blob/6c6283871400c91afb3a6009c52bbd68f745e8eb/CslibFrontier/Computability/Complexity/Problems/NCL/Hardness.lean#L42)). The graphs of that reduction have no loops, but they may have parallel edges and are not shown to be connected. The proof in this project therefore continues with one connected component ([KempeComplexity/Hardness/](KempeComplexity/Hardness/)), and the construction of the paper accepts parallel edges. Proposition 2.6 itself is not proved in Lean.
- **Membership in PSPACE.** Proposition 2.2 of the paper states that Kempe Reachability is in PSPACE. The source of this result is M. Bonamy, M. Heinrich, T. Ito, Y. Kobayashi, H. Mizuta, M. Mühlenthaler, A. Suzuki and K. Wasa, “[Diameter of colorings under Kempe changes](https://doi.org/10.1016/j.tcs.2020.05.033)”, *Theoretical Computer Science* 838:45–57, 2020. Lean proves membership directly ([`kempeReachability_mem_PSPACE`](KempeComplexity/PSPACE.lean#L119)), with Savitch's theorem for space-bounded reachability from [cslib-frontier] ([`ComputableInPolySpace.reach`](https://github.com/cslib-community/cslib-frontier/blob/6c6283871400c91afb3a6009c52bbd68f745e8eb/CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Space/Reachability.lean#L46)).
- **Protected OR vertices.** The paper replaces every OR vertex of the source graph by the graph in its Figure 2, in which every OR vertex has a protected pair: no legal configuration directs both edges of this pair toward the vertex. The source of this result is R. A. Hearn and E. D. Demaine, [*Games, Puzzles, and Computation*](https://doi.org/10.1201/b10581), A K Peters, 2009. Lean proves it ([`protected_graph`](KempeClawFreeProofs/Protected/Source/OR2009/Graph.lean#L159)).
- **Line graphs.** Lemma 2.3 of the paper relates the edge-Kempe changes of a graph to the Kempe changes of its line graph. The source of this result is J. McDonald, B. Mohar and D. Scheide, “[Kempe equivalence of edge-colorings in subcubic and subquartic graphs](https://doi.org/10.1002/jgt.20613)”, *Journal of Graph Theory* 70(2):226–239, 2012. Lemma 2.4 states three facts about line graphs that follow from the definition. The source of this result is R. Diestel, [*Graph Theory*](https://doi.org/10.1007/978-3-662-70107-2), 6th edition, Springer, 2025. Lean proves both lemmas ([LineGraph.lean](KempeClawFreeProofs/LineGraph.lean)).
- **Inverting components.** Lemma 3.2 of the paper describes the colorings of the graphs from which the negators are built. The source of this result is D. Leven and Z. Galil, “[NP completeness of finding the chromatic index of regular graphs](https://doi.org/10.1016/0196-6774(83)90032-9)”, *Journal of Algorithms* 4(1):35–44, 1983. Lean proves it ([`law`](KempeClawFreeProofs/Inverting.lean#L356)).

## 4. Correspondence and scope

[CORRESPONDENCE.md](CORRESPONDENCE.md) maps 44 of the 46 numbered statements to Lean. It also covers definitions in the running text, such as those of claw-free graphs and Kempe changes, and Tables 1 and 2. Proposition 2.6 and Corollary 2.9 are not formalized. They state that NCL is PSPACE-complete on two classes of graphs, and the proof of Theorem 1.1 in the paper starts from them. The Lean proof starts from the hardness of NCL in [cslib-frontier] instead, as [Section 3](#3-external-premises-and-their-provenance) describes. The running times in Propositions 2.8 and 5.7 and Corollary 5.8 are not formalized either. The Lean proof of Theorem 1.1 does not need them, because it shows separately that its reduction runs in polynomial time ([KempeComplexity/Reduction/](KempeComplexity/Reduction/)).

The Lean statement of Theorem 1.1 differs from the printed one in three ways. “PSPACE-complete even on a class” is read in promise form, as [`PSPACECompleteOn`](KempeComplexity/Defs.lean#L153) in [Section 2](#2-main-results). Membership in PSPACE is proved for the whole problem, as in Proposition 2.2, and not for its restriction to the class. Time and space are measured on the multi-tape Turing machines of [cslib], with every number of an instance in unary ([`encInstance`](KempeComplexity/Defs.lean#L49)). The constraint graphs and multipoles of the construction are multigraphs in which parallel edges are distinct ([`Graph`](KempeClawFree/ProtectedSource.lean#L37), [`Multipole`](KempeClawFree/Multipoles.lean#L19)).

## 5. Faithfulness and trust checks

The [generator](scripts/gen_correspondence.py) reads the numbered statements and the marks from [paper/paper.tex](paper/paper.tex) and the declarations from the Lean files. It stops if a mark names no declaration of the project, if a numbered statement has neither a mark nor a note, or if the quotation of a main result in [Challenge.lean](Challenge.lean) differs from the paper. The other comments of the challenge files are not checked. The numbers and labels must also agree with [an independent list](scripts/expected_paper_labels.tsv), which guards against silent removals. The page numbers come from this list. The index records representation choices for readers comparing the paper with Lean. Checking the numbers and quotations does not establish semantic equivalence.

[The audit](Meta/AxiomsAudit.lean) prints the dependencies of the main results and of all other declarations that the paper marks. Its list must agree with the marks. Each main result must use exactly `propext`, `Classical.choice` and `Quot.sound`. The other declarations may use any subset. An explicit premise is part of the type and does not appear in this list of axioms.

[Challenge.lean](Challenge.lean) states the main results without proofs, and the files in [Challenge/](Challenge/) repeat every definition of this project behind these statements. They import only [Mathlib] and [cslib-frontier], so the claims can be read there without the rest of the project. `lake comparator` checks that `KempeComplexity.Theorem` proves the same statements, that the definitions on both sides agree, that the proofs use only the three axioms above, and that the Lean kernel accepts them. The [configuration](comparator.json) lists the theorems and the permitted axioms. Whether the definitions express the notions of the paper is again left to the reader.

The inventory check follows imports from the default targets, the two modules in [Meta/](Meta/) and `Challenge.lean`. It also checks the libraries of the [Lake configuration](lakefile.toml) and that the challenge and the project do not import each other. The source scan rejects `sorry`, `sorryAx`, `admit`, `axiom` declarations and `native_decide` outside comments and strings. The only exceptions are the placeholder proofs in `Challenge.lean`. The scan reads only the source text and can miss unusual forms, such as code inside an interpolated string (`s!"…{…}…"`). On the compiled default targets, `lake check` replays the public declarations and everything they use through the kernel and rejects every use of an axiom other than the three above.

## 6. Build instructions

The build needs Linux with Bash, Git, `nice` and `ionice`, [elan](https://github.com/leanprover/elan), Python 3.11 or later and network access for the first download. The scripts use only the Python standard library.

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins [Mathlib] at [`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and fixes its dependencies. It also pins [cslib-frontier] at [`6c6283871400c91afb3a6009c52bbd68f745e8eb`](https://github.com/cslib-community/cslib-frontier/tree/6c6283871400c91afb3a6009c52bbd68f745e8eb) and [cslib] at [`563b555c8d96cd552e9943adf7bf560801c12603`](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603). The following commands run from the project root. Here `lake exe cache get` downloads the prebuilt [Mathlib] files. Without it, `lake build` compiles [Mathlib] from source, which is very slow.

```bash
set -eo pipefail
lake exe cache get
nice -n 19 ionice -c3 lake build
nice -n 19 ionice -c3 lake build Meta.AxiomsAudit 2>&1 | \
  python3 scripts/check_axioms.py
python3 scripts/check_inventory.py
python3 scripts/check_axioms.py --scan
python3 scripts/gen_correspondence.py --check
```

Two further checks require a working [Bubblewrap](https://github.com/containers/bubblewrap) sandbox. The first replays the default targets through the kernel, and the second compares `KempeComplexity.Theorem` with `Challenge.lean`:

```bash
nice -n 19 ionice -c3 lake check
nice -n 19 ionice -c3 lake comparator --config comparator.json
```

To regenerate the index after a change of the marks, run `python3 scripts/gen_correspondence.py` without `--check`.

## 7. Layout

| Path | Contents |
| --- | --- |
| [paper/](paper/) | The paper: source and compiled PDF |
| [KempeComplexity.lean](KempeComplexity.lean), [KempeComplexity/](KempeComplexity/) | The main theorem, the decision problems, membership in PSPACE, the polynomial-time reduction and PSPACE-hardness |
| [KempeClawFree.lean](KempeClawFree.lean), [KempeClawFree/](KempeClawFree/) | Definitions of the construction and basic facts about them |
| [KempeClawFreeProofs.lean](KempeClawFreeProofs.lean), [KempeClawFreeProofs/](KempeClawFreeProofs/) | Proofs of the graph-theoretic results, with the construction of the paper in [Protected/](KempeClawFreeProofs/Protected/) and the same construction for graphs with numbered vertices and edges in [Executable/](KempeClawFreeProofs/Executable/) |
| [Challenge.lean](Challenge.lean), [Challenge/](Challenge/) | The main results as statements without proofs, and the definitions behind them |
| [Meta/](Meta/), [scripts/](scripts/) | Axiom audit, inventory, source scan and correspondence checks, and the program that prints the data for a companion website |
| [site/](site/) | Website builder, browser checks and locked JavaScript dependencies |
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | Statement index: each paper statement with its Lean declarations |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain), [comparator.json](comparator.json) | Build, dependency and comparator configuration |
| [LICENSE](LICENSE), [NOTICE.md](NOTICE.md), [licenses/](licenses/) | Licence, third-party components and their licence texts |
| [CITATION.cff](CITATION.cff), [formalization.yaml](formalization.yaml) | Citation and project metadata |

The default targets of the [Lake configuration](lakefile.toml) import every module except those in [Meta/](Meta/) and the challenge.

## 8. CI

[Verify](.github/workflows/verify.yml) runs only when someone starts it, for example from the Actions tab. It uses read-only repository permissions and the [Mathlib] cache. It first removes unused preinstalled software from the runner to free disk space, installs Bubblewrap and lifts the runner's restriction on unprivileged user namespaces, which Bubblewrap needs. It then runs `lake check`, `lake comparator` and the separate axiom audit, saves the statement and docstring of each marked declaration for a companion website, and runs the inventory and source checks and the correspondence check. The comparator, the audit and the saving run only if `lake check` succeeds, and the other three checks run even if it fails. The `verification` artifact contains `verification.json` and, when available, the printed axioms and the saved statements. `verification.json` records the commit, the workflow run and attempt, the outcome of each step from the checkout to the correspondence check, the status of `lake check`, and a SHA-256 digest of the files in the working directory at the end of the run, without `.git`, `.lake`, caches and logs. The digest is `null` if the checkout fails.

The **Build site** job uses the `verification` artifact from that run and checks out the same commit. It builds the Visual and Lean views with [the website builder](site/build_site.py) and tests the pages in Chrome. The home page links to the run that produced the results. A failed check can appear on the site if the data needed to build it are available. If the Lean statements or axiom report are missing, the build stops. After the browser checks pass, the website is available for download as the `site` artifact. Publication on GitHub Pages is a separate step.

## 9. AI-use disclosure

The Lean formalization was written mainly with Claude Code using the model Claude Opus 5.5.

## 10. Citation

To cite the paper:

```bibtex
@misc{Hoang2026Kempe,
  author        = {Duc A. Hoang},
  title         = {{Kempe Reachability with $k\geq 3$ Colors Is PSPACE-Complete on Claw-Free Graphs}},
  year          = {2026},
  eprint        = {2610.31263},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS}
}
```

To cite the Lean formalization:

```bibtex
@misc{Hoang2026KempeLean,
  author       = {Duc A. Hoang},
  title        = {{Lean formalization of Kempe Reachability with $k\geq 3$ Colors Is PSPACE-Complete on Claw-Free Graphs}},
  year         = {2026},
  howpublished = {\url{https://github.com/hoanganhduc/Kempe-Reachability-ClawFree}}
}
```

[CITATION.cff](CITATION.cff) gives the same citations in machine-readable form. [formalization.yaml](formalization.yaml) describes the project in the [formalization.yaml v0.4 format](https://github.com/mathlib-initiative/formalization.yaml).

## 11. Licence

The project uses the [Apache License 2.0](LICENSE). The copy of the paper in [paper/](paper/) uses [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/), the licence of the paper on arXiv. The Python programs in [site/](site/) use [GPL-3.0-or-later](site/COPYING). [NOTICE.md](NOTICE.md) lists the third-party components and their licence texts.

[cslib]: https://github.com/leanprover/cslib
[cslib-frontier]: https://github.com/cslib-community/cslib-frontier
[Mathlib]: https://github.com/leanprover-community/mathlib4
