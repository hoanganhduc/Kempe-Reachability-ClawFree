import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.NegatorAdded

/-!
# The Edge Classes of the Digon Cover of One Negator

`lem:reduct`(b) shows that deleting the added edges from `W_k` gives `W_3` with digons inserted
into edges (`def:digon`). `KempeClawFreeProofs.Adding.NegatorCover` builds this cover from the
following two classifications of the edges of `W_k`.

* `overCls J x` is the class of `W_3` that a non-added edge `⟨(J, x), m⟩` of `W_k` lies over, or
  that the digon containing it is inserted into: itself, at the first copy, and `d` for `u` and
  `d` themselves or `c` for `o`, `q`, `c`, `p`, `s` and `a`, at a later copy.
* `isParallelCls J x` says that `⟨(J, x), m⟩` is a parallel edge of a digon: this is exactly `u`,
  `p`, `s` or `a` at a copy after the first, and then the raw indices `0` and `J.val` are its two
  parallel edges, `0` being the first.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator Finset

variable {k : ℕ}

/- The class of `W_3` that the non-added edge `⟨(J, x), m⟩` of `W_k` lies over, or that its
digon is inserted into (`lem:reduct`(b)). -/
export KempeClawFree.AddedColours.Adding (overCls)

export KempeClawFree.AddedColours.Adding (isParallelCls)

end KempeClawFreeProofs.Adding
