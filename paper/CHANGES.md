# Changes in the paper

This file lists what changed in the paper, up to the version in [paper.pdf](paper.pdf). Each version after the first has its own section, the newest first, which compares it with the version before. Page numbers and statement numbers are those of the section's own version, unless another version is named.
Versions are numbered as on [arXiv](https://arxiv.org/abs/2610.31263); the newest one may be missing there.

## Version 2

Version 2 differs from [version 1](https://arxiv.org/abs/2610.31263v1) in three places. The results, the statement numbers and the page numbers are the same.

### Proof of Lemma 3.4(b), page 20

The proof counts how often each color occurs on the $$k+2$$ dangling edges of the negator. Version 1 refers for this count to the argument of Lemma 3.2(a). Lemma 3.2 is a result of Leven and Galil, which both versions state without proof, so version 1 does not contain that argument. Version 2 writes the count out. This makes the proof clearer and corrects no error.

- Version 1: “The number $$8k-17$$ is odd, so by Lemma 2.5 and the argument of Lemma 3.2(a), one color $$h$$ occurs on three of the $$k+2$$ dangling edges and every other color on one.”
- Version 2: “The number $$8k-17$$ of internal vertices is odd, so by Lemma 2.5 every color occurs on an odd number of dangling edges. These $$k$$ positive odd integers sum to $$k+2$$, so one color $$h$$ occurs on exactly three dangling edges, and every other color occurs on exactly one.”

### Sentence before Lemma 3.2, page 18

In version 2, the proof of Lemma 3.4(b) does not refer to Lemma 3.2(a), so version 2 uses only part (b) of Lemma 3.2. In both quotations, “them” stands for the two parts of this lemma, which is about the inverting components $$H_i$$.

- Version 1: “We state them in our notation; they are the only properties of $$H_i$$ needed for the construction and its projection.”
- Version 2: “We state them in our notation; only part (b) is needed for the construction and its projection.”

### AI Declaration, page 43

Version 2 has one more sentence: “A Lean formalization of our main result is available at <https://github.com/hoanganhduc/Kempe-Reachability-ClawFree>.”
