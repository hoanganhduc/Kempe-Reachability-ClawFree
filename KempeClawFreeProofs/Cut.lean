import KempeClawFreeProofs.Glue
import KempeClawFreeProofs.Kempe

/-!
# Kempe Chains of a Part

Let an embedding `φ` present a multipole `F'` as a part of a multipole `F`
(`sec:prelim-multipoles`), and let `c` be a coloring of `F`.

* A set of edges colored `a` or `b` is closed exactly when it is closed at every vertex
  (`ClosedAt`, `isClosed_iff_forall_closedAt`).
* Two edges of a Kempe chain of the restriction `c|_{F'}` are joined in `F` through edges colored
  `a` or `b` (`reachable_image`).
* A closed set whose edges are all joined to one of them through edges colored `a` or `b` is one
  Kempe chain (`isChain_of_isClosed`).
-/

namespace KempeClawFreeProofs.Cut

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  SimpleGraph

variable {F F' : Multipole} {k : ℕ}

/-! ## Closedness at a Vertex -/

/-- `W` is closed at the vertex `v` for `c` and `{a, b}`: every edge colored `a` or `b` at `v`
other than an edge of `W` at `v` lies in `W`. -/
def ClosedAt (c : F.Edge → Fin k) (a b : Fin k) (W : Set F.Edge) (v : F.Vertex) : Prop :=
  ∀ e ∈ W, F.Incident v e →
    ∀ f, F.Incident v f → f ≠ e → (c f = a ∨ c f = b) → f ∈ W

/-- A set is closed exactly when its edges are colored `a` or `b` and it is closed at every
vertex (the hypothesis of `lem:closed-set`). -/
theorem isClosed_iff_forall_closedAt (c : F.Edge → Fin k) (a b : Fin k) (W : Set F.Edge) :
    IsClosed (shareGraph F) c a b W ↔
      (∀ e ∈ W, c e = a ∨ c e = b) ∧ ∀ v, ClosedAt c a b W v := by
  constructor
  · rintro ⟨hW, hcl⟩
    exact ⟨hW, fun v e he hve f hvf hne hf =>
      hcl e he f (twoColourGraph_adj.2 ⟨hne.symm, hW e he, hf, v, hve, hvf⟩)⟩
  · rintro ⟨hW, hcl⟩
    exact isClosed_of_forall hW fun e he v hve f hvf hne hf => hcl v e he hve f hvf hne hf

variable (φ : Embedding F' F)

/-! ## Kempe Chains of the Part -/

/-- The embedding maps the two-color adjacency of the restriction into the two-color
adjacency of `c`. -/
def twoColourHom (c : F.Edge → Fin k) (a b : Fin k) :
    twoColourGraph (φ.restrict c) a b →g twoColourGraph c a b where
  toFun := φ.emap
  map_rel' := fun {e f} h => by
    rw [twoColourGraph_adj] at h ⊢
    obtain ⟨hne, he, hf, v, hve, hvf⟩ := h
    exact ⟨fun h => hne (φ.emap_injective h), he, hf, φ.vmap v, (φ.incident_iff v e).1 hve,
      (φ.incident_iff v f).1 hvf⟩

/-- Two edges of a Kempe chain of the restriction are joined in `F` through edges colored `a`
or `b`. -/
theorem reachable_image {c : F.Edge → Fin k} {a b : Fin k} {S' : Set F'.Edge}
    (hS' : IsChain (φ.restrict c) a b S') {e f : F'.Edge} (he : e ∈ S') (hf : f ∈ S') :
    (twoColourGraph c a b).Reachable (φ.emap e) (φ.emap f) := by
  obtain ⟨e₀, -, rfl⟩ := hS'
  exact Reachable.map (twoColourHom φ c a b) (Reachable.trans (Reachable.symm he) hf)

/-- A closed set whose edges are all joined to one of them through edges colored `a` or `b` is
one Kempe chain. -/
theorem isChain_of_isClosed {c : F.Edge → Fin k} {a b : Fin k} {W : Set F.Edge}
    (hW : IsClosed (shareGraph F) c a b W) {e₀ : F.Edge} (h₀ : e₀ ∈ W)
    (hconn : ∀ e ∈ W, (twoColourGraph c a b).Reachable e₀ e) : IsChain c a b W :=
  ⟨e₀, hW.1 e₀ h₀, Set.Subset.antisymm hconn (hW.chain_subset h₀)⟩

end KempeClawFreeProofs.Cut
