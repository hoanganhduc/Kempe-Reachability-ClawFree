import KempeClawFree.MultipoleOperations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import KempeClawFreeProofs.Multipole

/-!
# Gluing Multipoles

The multipoles of `sec:construction` and `sec:closing` are built from smaller multipoles by
identifying dangling edges (`sec:prelim-multipoles`): two dangling edges at internal vertices `g`
and `g'` of two components become one edge `gg'`, regarded as each of them. This file proves the
lemmas on the gluing of a finite family of multipoles along a pairing of dangling edges between
different components, and on the notions of `sec:prelim-multipoles` that the constructions need. The
definitions are in `KempeClawFree.MultipoleOperations`.

* An *isomorphism* of multipoles (`sec:iso`) is a pair of bijections of the vertices and
  of the edges that preserves incidence and dangling edges. A coloring is transported along an
  isomorphism; that the transport preserves colorings and P-related pairs follows from the lemmas
  on embeddings in `KempeClawFreeProofs.Multipole`.
* A multipole is *connected* when any two internal vertices are joined by a path of internal
  edges (`lem:closure-graph`(d)).
* A `Pairing` of a family `F i` records, for every dangling edge identified with a dangling edge
  of another component, which edge of the pair names the identified edge. The *glue* along a
  pairing has the vertices of all components; its edges are the edges that are not dropped, and
  an identified pair is one edge joining the ends of its two dangling edges.
* `emb` is the embedding of a component into the glue. The glue has degree `k` when every
  component has, a coloring of the glue restricts to every component, and colorings of the
  components that agree on the two edges of every pair give a coloring of the glue.
* For a set `S` of components, the glue of the subfamily along the pairs inside `S` is the *part*
  of `sec:prelim-multipoles` formed by these components, and `partEmb` embeds it into the whole
  glue. The pairs with one edge outside `S` are dangling edges of the part.
* The glue is connected when every component is connected and the components are joined by the
  pairs, and two glues are isomorphic when the components are isomorphic along a bijection of
  the indices that carries the pairs of one glue onto the pairs of the other.
-/

namespace KempeClawFreeProofs.Multipole

open KempeClawFree.Multipoles

variable {F F' F'' : Multipole} {k : ℕ}

/-! ## Embeddings, Continued -/

namespace Embedding

variable (φ : Embedding F' F)

/- The edges of `F` at an image vertex are exactly the images of the edges of `F'` at the
vertex. -/
export KempeClawFree.MultipoleOperations.Multipole.Embedding (incident_vmap_iff)

/- Two embeddings with the same maps are equal. -/
export KempeClawFree.MultipoleOperations.Multipole.Embedding (ext)

end Embedding

/-! ## Connected Multipoles -/

/- The simple graph on the internal vertices of `F` in which two distinct vertices are adjacent
when an edge of `F` has both as ends. -/
export KempeClawFree.MultipoleOperations.Multipole (adjGraph)

export KempeClawFree.MultipoleOperations.Multipole (adjGraph_adj)

/- A multipole is connected when any two internal vertices are joined by a path of internal
edges (`lem:closure-graph`(d)). -/
export KempeClawFree.MultipoleOperations.Multipole (Connected)

/- An embedding maps adjacent vertices to adjacent vertices. -/
namespace Embedding
export KempeClawFree.MultipoleOperations.Multipole.Embedding (adjHom)
end Embedding

/-! ## Isomorphisms -/

/- An isomorphism of multipoles (`sec:iso`): bijections of the vertices and of the edges
that preserve incidence and map dangling edges to dangling edges. -/
export KempeClawFree.MultipoleOperations.Multipole (Iso)
namespace Iso
export KempeClawFree.MultipoleOperations.Multipole.Iso (casesOn ctorIdx edgeEquiv incident_iff isDangling_iff mk noConfusion noConfusionType rec recOn vertexEquiv)
end Iso

namespace Iso

variable (θ : Iso F F')

/- The embedding underlying an isomorphism. -/
export KempeClawFree.MultipoleOperations.Multipole.Iso (toEmbedding)

@[simp] theorem toEmbedding_emap (e : F.Edge) : θ.toEmbedding.emap e = θ.edgeEquiv e := rfl


/- The identity isomorphism. -/
export KempeClawFree.MultipoleOperations.Multipole.Iso (refl)

/- The inverse isomorphism. -/
export KempeClawFree.MultipoleOperations.Multipole.Iso (symm)

/- The composite of the isomorphisms `θ : F → F'` and `θ' : F' → F''`. -/
export KempeClawFree.MultipoleOperations.Multipole.Iso (trans)

@[simp] theorem symm_edgeEquiv : θ.symm.edgeEquiv = θ.edgeEquiv.symm := rfl


/- The transport of a coloring of `F'` to `F` along the isomorphism: every edge receives the
color of its image. The coloring `Θ_* c` of `sec:iso` is the transport along the
inverse isomorphism. -/
export KempeClawFree.MultipoleOperations.Multipole.Iso (restrict)

@[simp] theorem restrict_apply (c : F'.Edge → Fin k) (e : F.Edge) :
    θ.restrict c e = c (θ.edgeEquiv e) := rfl


@[simp] theorem restrict_symm_restrict (c : F.Edge → Fin k) :
    θ.restrict (θ.symm.restrict c) = c :=
  funext fun e => by simp


end Iso

end KempeClawFreeProofs.Multipole

namespace KempeClawFreeProofs.Glue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset

variable {ι : Type} {F : ι → Multipole} {k : ℕ}

export KempeClawFree.MultipoleOperations.Glue (false_of_eq_none_of_eq_some)

export KempeClawFree.MultipoleOperations.Glue (sigma_mk_inj)

/-! ## The Disjoint Union of a Family -/

/- The internal vertices of the components of the family `F`, indexed by the component. -/
export KempeClawFree.MultipoleOperations.Glue (Vertex)

/- The edges of the components of the family `F`, indexed by the component. -/
export KempeClawFree.MultipoleOperations.Glue (Edge)

/- The first end of an edge of a component. -/
export KempeClawFree.MultipoleOperations.Glue (firstEnd)

/- The second end of an edge of a component, if the edge is not dangling. -/
export KempeClawFree.MultipoleOperations.Glue (secondEnd)

export KempeClawFree.MultipoleOperations.Glue (firstEnd_mk_eq_mk_iff)

export KempeClawFree.MultipoleOperations.Glue (secondEnd_mk_eq_some_mk_iff)

export KempeClawFree.MultipoleOperations.Glue (fst_eq_of_firstEnd_eq)

export KempeClawFree.MultipoleOperations.Glue (fst_eq_of_secondEnd_eq)

/- The subfamily of the components in `S`. -/
export KempeClawFree.MultipoleOperations.Glue (subfamily)

/- An edge of the subfamily `S`, as an edge of the family. -/
export KempeClawFree.MultipoleOperations.Glue (total)

export KempeClawFree.MultipoleOperations.Glue (total_injective)

/-! ## Pairings -/

/- A pairing of dangling edges of the family `F` between different components, which records
the identifications of `sec:prelim-multipoles`. `drop e = some r` says that the dangling edge `e`
is identified with the dangling edge `r` of another component and that the identified edge is
named after `r`: the edge `e` is dropped and `r` is kept. An edge names at most one pair, and an
edge naming a pair is not dropped. -/
export KempeClawFree.MultipoleOperations.Glue (Pairing)
namespace Pairing
export KempeClawFree.MultipoleOperations.Glue.Pairing (casesOn ctorIdx drop drop_injective dropped_isDangling instDecidablePredEdgeKept mk noConfusion noConfusionType rec recOn rep_isDangling rep_kept rep_ne)
end Pairing

namespace Pairing

variable (p : Pairing F)

/- The edge `e` is kept, that is, not dropped; the kept edges are the edges of the glue. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (Kept)

instance : DecidablePred p.Kept := fun e => inferInstanceAs (Decidable (p.drop e = none))

namespace Kept
export KempeClawFree.MultipoleOperations.Glue.Pairing.Kept (not_drop)
end Kept

/- The edge of the glue carrying `e`: the edge naming the pair of `e` if `e` is dropped, and
`e` itself otherwise. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (rep)

export KempeClawFree.MultipoleOperations.Glue.Pairing (rep_of_kept)

export KempeClawFree.MultipoleOperations.Glue.Pairing (rep_of_drop)

export KempeClawFree.MultipoleOperations.Glue.Pairing (kept_rep)

/- The edges `e` and `r` form a pair: one of them is dropped and the other names the pair. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (Paired)

variable {p} in
theorem Paired.symm {e r : Edge F} (h : p.Paired e r) : p.Paired r e := Or.symm h

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing.Paired
export KempeClawFreeProofs.Glue.Pairing.Paired (symm)
end KempeClawFree.MultipoleOperations.Glue.Pairing.Paired

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
namespace Pairing
variable (p : Pairing F)

export KempeClawFree.MultipoleOperations.Glue.Pairing (partner)

export KempeClawFree.MultipoleOperations.Glue.Pairing (partner_eq_some_iff)

export KempeClawFree.MultipoleOperations.Glue.Pairing (partner_eq_none_iff)

/-! ### The Pairing of a Subfamily -/

section Part

variable (S : ι → Prop) [DecidablePred S]

/- The pairs of `p` inside `S`, on the edges of the subfamily. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (restrictDrop)

export KempeClawFree.MultipoleOperations.Glue.Pairing (restrictDrop_eq_some_iff)

export KempeClawFree.MultipoleOperations.Glue.Pairing (restrictDrop_eq_none_iff)

/- The pairing of the subfamily `S`: the pairs of `p` with both edges in `S`. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (restrict)

/- An edge of the subfamily is kept in the part when it is kept in the whole glue or its pair
is named by an edge outside `S`. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (restrict_kept_iff)

/- The edge of the whole glue carrying an edge of the part depends only on the edge of the
part carrying it. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (rep_total_rep)

end Part

/-! ### The Graph of a Pairing -/

/- The graph of the pairing on the components: two components are adjacent when a pair joins
an edge of one with an edge of the other. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (componentGraph)

@[simp] theorem componentGraph_adj (i j : ι) :
    p.componentGraph.Adj i j ↔
      i ≠ j ∧ ∃ e r, p.drop e = some r ∧ ((e.1 = i ∧ r.1 = j) ∨ (e.1 = j ∧ r.1 = i)) :=
  Iff.rfl

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (componentGraph_adj)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
/-! ### Carrying a Pairing Along Isomorphic Components -/

section Carries

variable {ι' : Type} {F' : ι' → Multipole} (σ : ι ≃ ι') (θ : ∀ i, Iso (F i) (F' (σ i)))

/- The bijection of the vertices of two families whose components are isomorphic along a
bijection of the indices. -/
export KempeClawFree.MultipoleOperations.Glue (mapVertex)

/- The bijection of the edges of two families whose components are isomorphic along a bijection
of the indices. -/
export KempeClawFree.MultipoleOperations.Glue (mapEdge)

export KempeClawFree.MultipoleOperations.Glue (mapEdge_mk)

variable (p : Pairing F) (p' : Pairing F')

/- The isomorphisms of the components carry the pairs of `p` onto the pairs of `p'`. The edges
naming the pairs need not correspond. -/
export KempeClawFree.MultipoleOperations.Glue (Carries)

/-- The pairs are carried when every pair of `p` maps to a pair of `p'` and every pair of `p'`
comes from a pair of `p`. -/
theorem carries_of
    (h₁ : ∀ e r, p.drop e = some r → p'.Paired (mapEdge σ θ e) (mapEdge σ θ r))
    (h₂ : ∀ e r, p'.drop e = some r →
      p.Paired ((mapEdge σ θ).symm e) ((mapEdge σ θ).symm r)) :
    Carries σ θ p p' := by
  intro e r
  constructor
  · rintro (h | h)
    · exact h₁ e r h
    · exact (h₁ r e h).symm
  · rintro (h | h)
    · have := h₂ _ _ h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    · have := h₂ _ _ h
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact this.symm


variable {σ θ p p'}

/- The edge of the second glue carrying the image of an edge depends only on the edge of the
first glue carrying it. -/
export KempeClawFree.MultipoleOperations.Glue (rep_mapEdge_rep)

export KempeClawFree.MultipoleOperations.Glue (rep_mapEdge_injective)

export KempeClawFree.MultipoleOperations.Glue (exists_kept_rep_mapEdge_eq)

end Carries

/-! ## The Glue -/

variable [Fintype ι]

/- The glue of the family `F` along the pairing `p` (`sec:prelim-multipoles`): its internal
vertices are those of all components and its edges are the kept edges. An identified pair is one
edge whose ends are the ends of its two dangling edges, and every other edge keeps its ends. -/
export KempeClawFree.MultipoleOperations.Glue (glue)

namespace Pairing

variable (p : Pairing F)

export KempeClawFree.MultipoleOperations.Glue.Pairing (incident_glue_iff)

/- The dangling edges of the glue are the dangling edges of the components that name no
pair. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (isDangling_glue_iff)

/- The embedding of the component `F i` into the glue: a vertex is itself, and an edge is the
edge of the glue carrying it. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (emb)

@[simp] theorem emb_vmap (i : ι) (v : (F i).Vertex) : (p.emb i).vmap v = ⟨i, v⟩ := rfl

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (emb_vmap)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
variable [Fintype ι]
namespace Pairing
variable (p : Pairing F)

/- A kept edge of a component is carried by itself. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (emb_emap_of_kept)

/-- A dropped edge of a component is carried by the edge naming its pair. -/
theorem emb_emap_of_drop {i : ι} {e : (F i).Edge} {r : Edge F} (h : p.drop ⟨i, e⟩ = some r) :
    ((p.emb i).emap e).1 = r :=
  p.rep_of_drop h


/- The edges of the glue at a vertex of the component `F i` are the images of the edges of
`F i` at the vertex. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (incident_mk_iff)

/-- Every edge of the glue carries an edge of a component. -/
theorem exists_emb_emap_eq (r : (glue p).Edge) : ∃ i e, (p.emb i).emap e = r :=
  ⟨r.1.1, r.1.2, Subtype.ext (p.rep_of_kept r.2)⟩


export KempeClawFree.MultipoleOperations.Glue.Pairing (loopless)

/-- The glue of multipoles of degree `k` is a multipole of degree `k`: at every vertex, the
embedding of its component is a bijection onto the edges of the glue at the vertex. -/
theorem isOfDegree (hF : ∀ i, (F i).IsOfDegree k) : (glue p).IsOfDegree k :=
  ⟨p.loopless fun i => (hF i).1, fun v => by
    obtain ⟨i, v⟩ := v
    rw [← p.emb_vmap i v, (p.emb i).card_incident]
    exact (hF i).2 v⟩


/-- The number of internal vertices of the glue is the sum over the components. -/
theorem card_vertex : Nat.card (glue p).Vertex = ∑ i, Nat.card (F i).Vertex :=
  Nat.card_sigma


/-! ## Colorings of the Glue -/

/- The coloring of the glue given by colorings `c i` of the components: an edge of the glue
receives the color of the edge it is named after. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (colouring)

/-- When the colorings of the components agree on the two edges of every pair, the coloring of
the glue restricts to them. -/
theorem colouring_emb_emap (c : ∀ i, (F i).Edge → Fin k)
    (hc : ∀ e r, p.drop e = some r → c e.1 e.2 = c r.1 r.2) (i : ι) (e : (F i).Edge) :
    p.colouring c ((p.emb i).emap e) = c i e := by
  show c (p.rep ⟨i, e⟩).1 (p.rep ⟨i, e⟩).2 = c i e
  cases hd : p.drop ⟨i, e⟩ with
  | none => rw [p.rep_of_kept hd]
  | some r =>
    rw [p.rep_of_drop hd]
    exact (hc _ _ hd).symm

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (colouring_emb_emap)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
variable [Fintype ι]
namespace Pairing
variable (p : Pairing F)

theorem restrict_colouring (c : ∀ i, (F i).Edge → Fin k)
    (hc : ∀ e r, p.drop e = some r → c e.1 e.2 = c r.1 r.2) (i : ι) :
    (p.emb i).restrict (p.colouring c) = c i :=
  funext (p.colouring_emb_emap c hc i)


/-- Colorings of the components that agree on the two edges of every pair give a coloring of
the glue. -/
theorem isColouring_colouring (c : ∀ i, (F i).Edge → Fin k)
    (hc : ∀ e r, p.drop e = some r → c e.1 e.2 = c r.1 r.2)
    (hcol : ∀ i, (F i).IsColouring k (c i)) : (glue p).IsColouring k (p.colouring c) := by
  rintro ⟨i, v⟩ r r' hr hr' hne
  obtain ⟨e, he, rfl⟩ := (p.incident_mk_iff i v r).1 hr
  obtain ⟨e', he', rfl⟩ := (p.incident_mk_iff i v r').1 hr'
  rw [p.colouring_emb_emap c hc, p.colouring_emb_emap c hc]
  exact hcol i v e e' he he' fun h => hne (h ▸ rfl)


/-! ## Parts -/

section Part

variable (S : ι → Prop) [DecidablePred S]

/- The edge of the whole glue carrying an edge of the part. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (partEmap)

/- The embedding of a component into the part, followed by the map of the part into the whole
glue, is the embedding of the component into the whole glue. -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (partEmap_emb_emap)

export KempeClawFree.MultipoleOperations.Glue.Pairing (partEmap_injective)

/- The embedding of the part formed by the components in `S` into the whole glue
(`sec:prelim-multipoles`). -/
export KempeClawFree.MultipoleOperations.Glue.Pairing (partEmb)

/-- The embedding of a component into the part, composed with the embedding of the part, is
the embedding of the component into the whole glue. -/
theorem partEmb_comp_emb (i : {i // S i}) :
    (p.partEmb S).comp ((p.restrict S).emb i) = p.emb i.1 :=
  Embedding.ext rfl (funext fun e => p.partEmap_emb_emap S i e)


/-- A dropped edge in `S` that is kept in the part, that is, whose pair is named by an edge
outside `S`, is a dangling edge of the part. -/
theorem isDangling_restrict_of_drop {e : Edge (subfamily F S)} {r : Edge F}
    (hd : p.drop (total S e) = some r) (he : (p.restrict S).Kept e) :
    (glue (p.restrict S)).IsDangling ⟨e, he⟩ := by
  rw [(p.restrict S).isDangling_glue_iff]
  refine ⟨p.dropped_isDangling _ _ hd, (p.restrict S).partner_eq_none_iff.2 fun e' he' => ?_⟩
  exact false_of_eq_none_of_eq_some (p.rep_kept _ _ ((p.restrictDrop_eq_some_iff S).1 he')) hd

end Part
end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (isDangling_restrict_of_drop)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
variable [Fintype ι]
namespace Pairing
variable (p : Pairing F)
section Part
variable (S : ι → Prop) [DecidablePred S]

/-- An edge in `S` naming a pair whose dropped edge lies outside `S` is a dangling edge of the
part. -/
theorem isDangling_restrict_of_drop' {e : Edge F} {r : Edge (subfamily F S)}
    (hd : p.drop e = some (total S r)) (hS : ¬ S e.1) (hr : (p.restrict S).Kept r) :
    (glue (p.restrict S)).IsDangling ⟨r, hr⟩ := by
  rw [(p.restrict S).isDangling_glue_iff]
  refine ⟨p.rep_isDangling _ _ hd, (p.restrict S).partner_eq_none_iff.2 fun e' he' => ?_⟩
  have h := p.drop_injective _ _ _ ((p.restrictDrop_eq_some_iff S).1 he') hd
  apply hS
  rw [← h]
  exact e'.1.2


end Part

/-! ## Connectedness -/

/-- The two ends of an identified pair are adjacent in the glue. -/
theorem adj_of_drop {e r : Edge F} (h : p.drop e = some r) :
    (adjGraph (glue p)).Adj (firstEnd r) (firstEnd e) := by
  rw [adjGraph_adj]
  refine ⟨fun h' => p.rep_ne e r h (congrArg Sigma.fst h').symm, ⟨r, p.rep_kept e r h⟩,
    Or.inl rfl, Or.inr ?_⟩
  show (p.partner r).elim (secondEnd r) (fun e => some (firstEnd e)) = some (firstEnd e)
  rw [p.partner_eq_some_iff.2 h, Option.elim_some]

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (adj_of_drop)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
variable [Fintype ι]
namespace Pairing
variable (p : Pairing F)

/-- Two vertices of a connected component are joined in the glue. -/
theorem reachable_emb {i : ι} (hF : Connected (F i)) (v w : (F i).Vertex) :
    (adjGraph (glue p)).Reachable ⟨i, v⟩ ⟨i, w⟩ :=
  (hF.preconnected v w).map (p.emb i).adjHom

end Pairing
end KempeClawFreeProofs.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (reachable_emb)
end KempeClawFree.MultipoleOperations.Glue.Pairing

namespace KempeClawFreeProofs.Glue
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole Finset
variable {ι : Type} {F : ι → Multipole} {k : ℕ}
variable [Fintype ι]
namespace Pairing
variable (p : Pairing F)

/-- The glue is connected when every component is connected and the components are joined by
the pairs (`lem:closure-graph`(d)). -/
theorem connected (hF : ∀ i, Connected (F i)) (hp : p.componentGraph.Connected) :
    Connected (glue p) := by
  have key : ∀ i j, p.componentGraph.Reachable i j → ∀ (v : (F i).Vertex) (w : (F j).Vertex),
      (adjGraph (glue p)).Reachable ⟨i, v⟩ ⟨j, w⟩ := by
    intro i j hij
    rw [SimpleGraph.reachable_iff_reflTransGen] at hij
    induction hij with
    | refl => exact fun v w => p.reachable_emb (hF i) v w
    | tail _ hjl ih =>
      intro v w
      obtain ⟨-, ⟨j', e⟩, ⟨l', r⟩, hd, h⟩ := (p.componentGraph_adj _ _).1 hjl
      have hadj := p.adj_of_drop hd
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ih v ((F j').ends e).1).trans
          (hadj.symm.reachable.trans (p.reachable_emb (hF l') ((F l').ends r).1 w))
      · exact (ih v ((F l').ends r).1).trans
          (hadj.reachable.trans (p.reachable_emb (hF j') ((F j').ends e).1 w))
  obtain ⟨i₀⟩ := hp.nonempty
  obtain ⟨v₀⟩ := (hF i₀).nonempty
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨⟨i₀, v₀⟩⟩⟩
  rintro ⟨i, v⟩ ⟨j, w⟩
  exact key i j (hp.preconnected i j) v w


end Pairing

/-! ## Isomorphic Glues -/

section Iso

variable {ι' : Type} [Fintype ι'] {F' : ι' → Multipole} {σ : ι ≃ ι'}
  {θ : ∀ i, Iso (F i) (F' (σ i))} {p : Pairing F} {p' : Pairing F'}

/- The isomorphism of the glues of two families whose components are isomorphic along a
bijection of the indices carrying the pairs (`sec:iso`). -/
export KempeClawFree.MultipoleOperations.Glue (glueIso)

/-- The isomorphism of the glues restricts to the isomorphism of every component: the embedding
of `F i` followed by the isomorphism is the isomorphism `θ i` followed by the embedding of
`F' (σ i)`. -/
theorem glueIso_comp_emb (hc : Carries σ θ p p') (i : ι) :
    (glueIso hc).toEmbedding.comp (p.emb i) = (p'.emb (σ i)).comp (θ i).toEmbedding :=
  Embedding.ext rfl (funext fun e => Subtype.ext (by
    show p'.rep (mapEdge σ θ (p.rep ⟨i, e⟩)) = p'.rep ⟨σ i, (θ i).edgeEquiv e⟩
    rw [rep_mapEdge_rep hc]
    rfl))


end Iso

end KempeClawFreeProofs.Glue

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.MultipoleOperations.Multipole.Iso
export KempeClawFreeProofs.Multipole.Iso (toEmbedding_emap symm_edgeEquiv restrict_apply restrict_symm_restrict)
end KempeClawFree.MultipoleOperations.Multipole.Iso

namespace KempeClawFree.MultipoleOperations.Glue
export KempeClawFreeProofs.Glue (carries_of glueIso_comp_emb)
end KempeClawFree.MultipoleOperations.Glue

namespace KempeClawFree.MultipoleOperations.Glue.Pairing
export KempeClawFreeProofs.Glue.Pairing (emb_emap_of_drop exists_emb_emap_eq isOfDegree card_vertex restrict_colouring isColouring_colouring partEmb_comp_emb isDangling_restrict_of_drop' connected)
end KempeClawFree.MultipoleOperations.Glue.Pairing
