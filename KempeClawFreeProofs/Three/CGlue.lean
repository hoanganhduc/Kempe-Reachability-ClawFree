import KempeClawFree.CanonicalColourings
import Mathlib.Data.Fintype.Inv
import KempeClawFreeProofs.Gates

/-!
# A Computable Copy of the Glue

`Pairing.partner` finds the dropped edge of the pair that an edge names by an existential over all
edges, discharged classically; hence `glue` is noncomputable, and `decide` cannot evaluate the
incidence of an edge that crosses between two components of a glue. For a `PairData` with a finite
index set, whose ambient edges have decidable equality, `KempeClawFree.CanonicalColourings`
searches the index set instead and picks the index by `Fintype.choose`, which is computable given
the uniqueness that `PairData.r_injective` supplies, and shows that the multipole obtained this way
is isomorphic to `glue pd.toPairing` by the identity maps of the vertices and of the edges.

* `PairData.cpartner`: a computable replacement for `Pairing.partner`.
* `PairData.cpartner_eq_partner`: the two agree on every edge.
* `cglue`: the computable copy of `glue pd.toPairing`, with the same `Vertex` and `Edge` types.
* `cglueIso`: the isomorphism `Multipole.Iso (cglue pd) (glue pd.toPairing)` by the identity maps.
-/

namespace KempeClawFreeProofs.Gates

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue

variable {ι : Type} [Fintype ι] {F F' : ι → Multipole} {J : Type} [Fintype J]

section CPartner

variable [DecidableEq (Edge F)] (pd : PairData F J)

/- The dropped edge of the pair named by `r`, found by `Fintype.choose` over the pairing index
(unique by `PairData.r_injective` whenever it exists) instead of by an unbounded existential: a
computable replacement for `Pairing.partner`. -/
namespace PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cpartner)
end PairData

namespace PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cpartner_eq_none_iff)
end PairData

namespace PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cpartner_eq_some_iff)
end PairData

/- The computable replacement `PairData.cpartner` agrees with `Pairing.partner` on every
edge. -/
namespace PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cpartner_eq_partner)
end PairData

/- A computable instance for `Pairing.Kept`, used to make `cglue` computable; distinct from the
classical instance derived from `Pairing.partner`. -/
namespace PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cKeptDecidable)
end PairData

end CPartner

end KempeClawFreeProofs.Gates

namespace KempeClawFreeProofs.Glue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Gates

variable {ι : Type} [Fintype ι] {F : ι → Multipole} {J : Type} [Fintype J]
  [DecidableEq (Edge F)] (pd : PairData F J)

/- The computable copy of `glue pd.toPairing`: the same vertices and the same edges, with `ends`
computed by the finite search `PairData.cpartner` instead of `Pairing.partner`. -/
export KempeClawFree.CanonicalColourings.Glue (cglue)

/- `cglue pd` and `glue pd.toPairing` have, by construction, the same edges; their `ends`
functions agree pointwise because `PairData.cpartner` agrees with `Pairing.partner`. -/
export KempeClawFree.CanonicalColourings.Glue (cglue_ends)

/- The isomorphism `Multipole.Iso (cglue pd) (glue pd.toPairing)` by the identity maps of the
vertices and of the edges (they are literally the same types). -/
export KempeClawFree.CanonicalColourings.Glue (cglueIso)

end KempeClawFreeProofs.Glue

/-! The same names in the namespace of `PairData`, for use with dot notation. -/

namespace KempeClawFree.ProtectedGates.Gates.PairData
export KempeClawFree.CanonicalColourings.Gates.PairData (cpartner cpartner_eq_none_iff cpartner_eq_some_iff cpartner_eq_partner cKeptDecidable)
end KempeClawFree.ProtectedGates.Gates.PairData
