import KempeClawFreeProofs.Adding.DigonCover

/-!
# Digon Covers of Glued Multipoles

`lem:reduct`(b) describes the digon cover of `F^k_X` over `F^3_X` component by component. This
file assembles a digon cover from local ones.

* `DigonCover.ofCharts` builds a digon cover of `F'` over `F` from digon covers of `A' i` over
  `A i`, embeddings `A' i → F'` and `A i → F` whose images cover the vertices of `F'`, and global
  data that agrees with the local data along the embeddings. Every condition of a digon cover is
  local at a vertex, so it is checked in a component.
* `DigonCover.ofGlue` applies this to two glues along pairings `p'` and `p`, when the two edges
  of every pair of `p'` are both added with the same color, or both lie over edges of the
  components of `p` that the glue along `p` identifies (`PairCompat`).
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue

variable {F' F : Multipole} {k : ℕ}

namespace DigonCover

/-- A property of the edges at an image vertex, transported from the edges at the vertex: the
unique edge of `A'` at `u` with the property `Q` gives the unique edge of `F'` at `ψ u` with the
property `P`, when `P` and `Q` agree along `ψ`. -/
theorem existsUnique_emap {A' : Multipole} (ψ : Embedding A' F') (u : A'.Vertex)
    {P : F'.Edge → Prop} {Q : A'.Edge → Prop} (hPQ : ∀ e, A'.Incident u e → (P (ψ.emap e) ↔ Q e))
    (h : ∃! e, A'.Incident u e ∧ Q e) : ∃! e, F'.Incident (ψ.vmap u) e ∧ P e := by
  obtain ⟨e, ⟨hue, hQ⟩, huniq⟩ := h
  refine ⟨ψ.emap e, ⟨(ψ.incident_iff u e).1 hue, (hPQ e hue).2 hQ⟩, ?_⟩
  rintro e₂ ⟨hve₂, hP₂⟩
  obtain ⟨e₂', rfl⟩ := ψ.exists_emap_eq u e₂ hve₂
  have hue₂ := (ψ.incident_iff u e₂').2 hve₂
  rw [huniq e₂' ⟨hue₂, (hPQ e₂' hue₂).1 hP₂⟩]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (existsUnique_emap)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover

section Charts

variable {ι : Type} {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (φ' : ∀ i, Embedding (A' i) F') (φ : ∀ i, Embedding (A i) F)
  (IsAdded : F'.Edge → Prop) (addedColour : F'.Edge → ℕ) (overEdge : F'.Edge → F.Edge)
  (IsParallel IsFirst : F'.Edge → Prop) (vertex : F'.Vertex → F.Vertex ⊕ F.Edge)
  (hv : ∀ v, ∃ i u, (φ' i).vmap u = v)
  (hAdded : ∀ i e, IsAdded ((φ' i).emap e) ↔ (Dl i).IsAdded e)
  (hColour : ∀ i e, (Dl i).IsAdded e → addedColour ((φ' i).emap e) = (Dl i).addedColour e)
  (hOver : ∀ i e, ¬ (Dl i).IsAdded e →
    overEdge ((φ' i).emap e) = (φ i).emap ((Dl i).overEdge e))
  (hPar : ∀ i e, IsParallel ((φ' i).emap e) ↔ (Dl i).IsParallel e)
  (hFirst : ∀ i e, (Dl i).IsParallel e → (IsFirst ((φ' i).emap e) ↔ (Dl i).IsFirst e))
  (hVertex : ∀ i u, vertex ((φ' i).vmap u) = Sum.map (φ i).vmap (φ i).emap ((Dl i).vertex u))

include hv in
/-- Every edge of `F'` is the image of an edge of some `A' i`: its first end is an image
vertex. -/
theorem exists_chart_emap (e : F'.Edge) : ∃ i e', (φ' i).emap e' = e := by
  obtain ⟨i, u, hu⟩ := hv (F'.ends e).1
  obtain ⟨e', he'⟩ := (φ' i).exists_emap_eq u e (by rw [hu]; exact Or.inl rfl)
  exact ⟨i, e', he'⟩

end Charts
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (exists_chart_emap)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Charts
variable {ι : Type} {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (φ' : ∀ i, Embedding (A' i) F') (φ : ∀ i, Embedding (A i) F)
  (IsAdded : F'.Edge → Prop) (addedColour : F'.Edge → ℕ) (overEdge : F'.Edge → F.Edge)
  (IsParallel IsFirst : F'.Edge → Prop) (vertex : F'.Vertex → F.Vertex ⊕ F.Edge)
  (hv : ∀ v, ∃ i u, (φ' i).vmap u = v)
  (hAdded : ∀ i e, IsAdded ((φ' i).emap e) ↔ (Dl i).IsAdded e)
  (hColour : ∀ i e, (Dl i).IsAdded e → addedColour ((φ' i).emap e) = (Dl i).addedColour e)
  (hOver : ∀ i e, ¬ (Dl i).IsAdded e →
    overEdge ((φ' i).emap e) = (φ i).emap ((Dl i).overEdge e))
  (hPar : ∀ i e, IsParallel ((φ' i).emap e) ↔ (Dl i).IsParallel e)
  (hFirst : ∀ i e, (Dl i).IsParallel e → (IsFirst ((φ' i).emap e) ↔ (Dl i).IsFirst e))
  (hVertex : ∀ i u, vertex ((φ' i).vmap u) = Sum.map (φ i).vmap (φ i).emap ((Dl i).vertex u))

include hVertex in
/-- An image vertex whose global class is original comes from an original vertex. -/
theorem chart_vertex_inl {i : ι} {u : (A' i).Vertex} {vF : F.Vertex}
    (h : vertex ((φ' i).vmap u) = Sum.inl vF) :
    ∃ uF, (Dl i).vertex u = Sum.inl uF ∧ (φ i).vmap uF = vF := by
  rw [hVertex] at h
  rcases hd : (Dl i).vertex u with uF | ε
  · rw [hd, Sum.map_inl, Sum.inl.injEq] at h
    exact ⟨uF, rfl, h⟩
  · rw [hd, Sum.map_inr] at h
    exact absurd h Sum.inr_ne_inl

end Charts
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (chart_vertex_inl)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Charts
variable {ι : Type} {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (φ' : ∀ i, Embedding (A' i) F') (φ : ∀ i, Embedding (A i) F)
  (IsAdded : F'.Edge → Prop) (addedColour : F'.Edge → ℕ) (overEdge : F'.Edge → F.Edge)
  (IsParallel IsFirst : F'.Edge → Prop) (vertex : F'.Vertex → F.Vertex ⊕ F.Edge)
  (hv : ∀ v, ∃ i u, (φ' i).vmap u = v)
  (hAdded : ∀ i e, IsAdded ((φ' i).emap e) ↔ (Dl i).IsAdded e)
  (hColour : ∀ i e, (Dl i).IsAdded e → addedColour ((φ' i).emap e) = (Dl i).addedColour e)
  (hOver : ∀ i e, ¬ (Dl i).IsAdded e →
    overEdge ((φ' i).emap e) = (φ i).emap ((Dl i).overEdge e))
  (hPar : ∀ i e, IsParallel ((φ' i).emap e) ↔ (Dl i).IsParallel e)
  (hFirst : ∀ i e, (Dl i).IsParallel e → (IsFirst ((φ' i).emap e) ↔ (Dl i).IsFirst e))
  (hVertex : ∀ i u, vertex ((φ' i).vmap u) = Sum.map (φ i).vmap (φ i).emap ((Dl i).vertex u))

include hVertex in
/-- An image vertex whose global class is a digon vertex comes from a digon vertex. -/
theorem chart_vertex_inr {i : ι} {u : (A' i).Vertex} {ε : F.Edge}
    (h : vertex ((φ' i).vmap u) = Sum.inr ε) :
    ∃ ε', (Dl i).vertex u = Sum.inr ε' ∧ (φ i).emap ε' = ε := by
  rw [hVertex] at h
  rcases hd : (Dl i).vertex u with uF | ε'
  · rw [hd, Sum.map_inl] at h
    exact absurd h Sum.inl_ne_inr
  · rw [hd, Sum.map_inr, Sum.inr.injEq] at h
    exact ⟨ε', rfl, h⟩

end Charts
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (chart_vertex_inr)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Charts
variable {ι : Type} {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (φ' : ∀ i, Embedding (A' i) F') (φ : ∀ i, Embedding (A i) F)
  (IsAdded : F'.Edge → Prop) (addedColour : F'.Edge → ℕ) (overEdge : F'.Edge → F.Edge)
  (IsParallel IsFirst : F'.Edge → Prop) (vertex : F'.Vertex → F.Vertex ⊕ F.Edge)
  (hv : ∀ v, ∃ i u, (φ' i).vmap u = v)
  (hAdded : ∀ i e, IsAdded ((φ' i).emap e) ↔ (Dl i).IsAdded e)
  (hColour : ∀ i e, (Dl i).IsAdded e → addedColour ((φ' i).emap e) = (Dl i).addedColour e)
  (hOver : ∀ i e, ¬ (Dl i).IsAdded e →
    overEdge ((φ' i).emap e) = (φ i).emap ((Dl i).overEdge e))
  (hPar : ∀ i e, IsParallel ((φ' i).emap e) ↔ (Dl i).IsParallel e)
  (hFirst : ∀ i e, (Dl i).IsParallel e → (IsFirst ((φ' i).emap e) ↔ (Dl i).IsFirst e))
  (hVertex : ∀ i u, vertex ((φ' i).vmap u) = Sum.map (φ i).vmap (φ i).emap ((Dl i).vertex u))

/-- **A digon cover from local digon covers.** -/
def ofCharts : DigonCover F' F k where
  IsAdded := IsAdded
  addedColour := addedColour
  addedColour_mem := by
    intro e ha
    obtain ⟨i, e', rfl⟩ := exists_chart_emap φ' hv e
    have ha' := (hAdded i e').1 ha
    rw [hColour i e' ha']
    exact (Dl i).addedColour_mem ha'
  existsUnique_added := by
    intro v h h3
    obtain ⟨i, u, rfl⟩ := hv v
    refine existsUnique_emap (φ' i) u (Q := fun e => (Dl i).IsAdded e ∧
      (Dl i).addedColour e = h.val) (fun e _ => ?_) ((Dl i).existsUnique_added u h h3)
    constructor
    · rintro ⟨ha, hc⟩
      have ha' := (hAdded i e).1 ha
      exact ⟨ha', by rw [← hColour i e ha']; exact hc⟩
    · rintro ⟨ha', hc⟩
      exact ⟨(hAdded i e).2 ha', by rw [hColour i e ha']; exact hc⟩
  overEdge := overEdge
  IsParallel := IsParallel
  IsFirst := IsFirst
  not_isAdded_of_isParallel := by
    intro e hp
    obtain ⟨i, e', rfl⟩ := exists_chart_emap φ' hv e
    rw [hAdded]
    exact (Dl i).not_isAdded_of_isParallel ((hPar i e').1 hp)
  vertex := vertex
  original_of_nonadded := by
    intro v vF e hdv hve hae
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨uF, hdu, rfl⟩ := chart_vertex_inl Dl φ' φ vertex hVertex hdv
    obtain ⟨e', rfl⟩ := (φ' i).exists_emap_eq u e hve
    have hue := ((φ' i).incident_iff u e').2 hve
    have hae' : ¬ (Dl i).IsAdded e' := fun h => hae ((hAdded i e').2 h)
    obtain ⟨hp, hinc⟩ := (Dl i).original_of_nonadded hdu hue hae'
    refine ⟨fun h => hp ((hPar i e').1 h), ?_⟩
    rw [hOver i e' hae']
    exact ((φ i).incident_iff uF _).1 hinc
  original_existsUnique := by
    intro v vF hdv f hf
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨uF, hdu, rfl⟩ := chart_vertex_inl Dl φ' φ vertex hVertex hdv
    obtain ⟨f', rfl⟩ := (φ i).exists_emap_eq uF f hf
    have hf' := ((φ i).incident_iff uF f').2 hf
    refine existsUnique_emap (φ' i) u (Q := fun e => ¬ (Dl i).IsAdded e ∧
      (Dl i).overEdge e = f') (fun e _ => ?_) ((Dl i).original_existsUnique hdu f' hf')
    constructor
    · rintro ⟨ha, ho⟩
      have ha' : ¬ (Dl i).IsAdded e := fun h => ha ((hAdded i e).2 h)
      rw [hOver i e ha'] at ho
      exact ⟨ha', (φ i).emap_injective ho⟩
    · rintro ⟨ha', ho⟩
      exact ⟨fun h => ha' ((hAdded i e).1 h), by rw [hOver i e ha', ho]⟩
  digon_of_nonadded := by
    intro v ε e hdv hve hae
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨ε', hdu, rfl⟩ := chart_vertex_inr Dl φ' φ vertex hVertex hdv
    obtain ⟨e', rfl⟩ := (φ' i).exists_emap_eq u e hve
    have hue := ((φ' i).incident_iff u e').2 hve
    have hae' : ¬ (Dl i).IsAdded e' := fun h => hae ((hAdded i e').2 h)
    rw [hOver i e' hae', (Dl i).digon_of_nonadded hdu hue hae']
  digon_over := by
    intro v ε hdv
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨ε', hdu, rfl⟩ := chart_vertex_inr Dl φ' φ vertex hVertex hdv
    refine existsUnique_emap (φ' i) u (Q := fun e => ¬ (Dl i).IsAdded e ∧
      ¬ (Dl i).IsParallel e ∧ (Dl i).overEdge e = ε') (fun e _ => ?_) ((Dl i).digon_over hdu)
    constructor
    · rintro ⟨ha, hp, ho⟩
      have ha' : ¬ (Dl i).IsAdded e := fun h => ha ((hAdded i e).2 h)
      rw [hOver i e ha'] at ho
      exact ⟨ha', fun h => hp ((hPar i e).2 h), (φ i).emap_injective ho⟩
    · rintro ⟨ha', hp', ho⟩
      exact ⟨fun h => ha' ((hAdded i e).1 h), fun h => hp' ((hPar i e).1 h),
        by rw [hOver i e ha', ho]⟩
  digon_first := by
    intro v ε hdv
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨ε', hdu, rfl⟩ := chart_vertex_inr Dl φ' φ vertex hVertex hdv
    refine existsUnique_emap (φ' i) u (Q := fun e => (Dl i).IsParallel e ∧
      (Dl i).IsFirst e ∧ (Dl i).overEdge e = ε') (fun e _ => ?_) ((Dl i).digon_first hdu)
    constructor
    · rintro ⟨hp, hf, ho⟩
      have hp' := (hPar i e).1 hp
      have ha' := (Dl i).not_isAdded_of_isParallel hp'
      rw [hOver i e ha'] at ho
      exact ⟨hp', (hFirst i e hp').1 hf, (φ i).emap_injective ho⟩
    · rintro ⟨hp', hf', ho⟩
      have ha' := (Dl i).not_isAdded_of_isParallel hp'
      exact ⟨(hPar i e).2 hp', (hFirst i e hp').2 hf', by rw [hOver i e ha', ho]⟩
  digon_second := by
    intro v ε hdv
    obtain ⟨i, u, rfl⟩ := hv v
    obtain ⟨ε', hdu, rfl⟩ := chart_vertex_inr Dl φ' φ vertex hVertex hdv
    refine existsUnique_emap (φ' i) u (Q := fun e => (Dl i).IsParallel e ∧
      ¬ (Dl i).IsFirst e ∧ (Dl i).overEdge e = ε') (fun e _ => ?_) ((Dl i).digon_second hdu)
    constructor
    · rintro ⟨hp, hf, ho⟩
      have hp' := (hPar i e).1 hp
      have ha' := (Dl i).not_isAdded_of_isParallel hp'
      rw [hOver i e ha'] at ho
      exact ⟨hp', fun h => hf ((hFirst i e hp').2 h), (φ i).emap_injective ho⟩
    · rintro ⟨hp', hf', ho⟩
      have ha' := (Dl i).not_isAdded_of_isParallel hp'
      exact ⟨(hPar i e).2 hp', fun h => hf' ((hFirst i e hp').1 h), by rw [hOver i e ha', ho]⟩

end Charts
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (ofCharts)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue

variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)

/-- The local covers agree along the pairs of `p'`: the two edges of a pair are never parallel
edges, and they are both added with the same color, or both non-added and over edges of the
components of `A` that the glue along `p` identifies. -/
def PairCompat : Prop :=
  ∀ e r : Edge A', p'.drop e = some r →
    ¬ (Dl e.1).IsParallel e.2 ∧ ¬ (Dl r.1).IsParallel r.2 ∧
    ((Dl e.1).IsAdded e.2 ↔ (Dl r.1).IsAdded r.2) ∧
    ((Dl e.1).IsAdded e.2 → (Dl e.1).addedColour e.2 = (Dl r.1).addedColour r.2) ∧
    (¬ (Dl e.1).IsAdded e.2 →
      (p.emb e.1).emap ((Dl e.1).overEdge e.2) = (p.emb r.1).emap ((Dl r.1).overEdge r.2))

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (PairCompat)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)

/-- The glued data on an edge of the family `A'`: an added edge. -/
def gIsAdded (x : Edge A') : Prop := (Dl x.1).IsAdded x.2

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (gIsAdded)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
/-- The glued data on an edge of the family `A'`: the fixed color. -/
def gAddedColour (x : Edge A') : ℕ := (Dl x.1).addedColour x.2

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (gAddedColour)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
/-- The glued data on an edge of the family `A'`: the edge of the glue along `p` below. -/
noncomputable def gOverEdge (x : Edge A') : (glue p).Edge :=
  (p.emb x.1).emap ((Dl x.1).overEdge x.2)

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (gOverEdge)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
/-- The glued data on an edge of the family `A'`: a parallel edge. -/
def gIsParallel (x : Edge A') : Prop := (Dl x.1).IsParallel x.2

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (gIsParallel)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
/-- The glued data on an edge of the family `A'`: a first parallel edge. -/
def gIsFirst (x : Edge A') : Prop := (Dl x.1).IsFirst x.2

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (gIsFirst)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)

/-- An edge of a component is carried in the glue by itself, or by the edge naming its pair. -/
theorem emb_emap_cases (i : ι) (e : (A' i).Edge) :
    ((p'.emb i).emap e).1 = ⟨i, e⟩ ∨ ∃ r, p'.drop ⟨i, e⟩ = some r ∧ ((p'.emb i).emap e).1 = r := by
  cases hd : p'.drop ⟨i, e⟩ with
  | none => exact Or.inl (p'.emb_emap_of_kept hd)
  | some r => exact Or.inr ⟨r, rfl, p'.emb_emap_of_drop hd⟩

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (emb_emap_cases)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)

variable {Dl p' p}

theorem glue_isAdded (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge) :
    gIsAdded Dl ((p'.emb i).emap e).1 ↔ (Dl i).IsAdded e := by
  rcases emb_emap_cases p' i e with he | ⟨r, hd, he⟩
  · rw [he]; exact Iff.rfl
  · rw [he]; exact (h _ _ hd).2.2.1.symm

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (glue_isAdded)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem glue_addedColour (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge)
    (ha : (Dl i).IsAdded e) : gAddedColour Dl ((p'.emb i).emap e).1 = (Dl i).addedColour e := by
  rcases emb_emap_cases p' i e with he | ⟨r, hd, he⟩
  · rw [he]; rfl
  · rw [he]; exact ((h _ _ hd).2.2.2.1 ha).symm

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (glue_addedColour)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem glue_overEdge (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge)
    (ha : ¬ (Dl i).IsAdded e) :
    gOverEdge Dl p ((p'.emb i).emap e).1 = (p.emb i).emap ((Dl i).overEdge e) := by
  rcases emb_emap_cases p' i e with he | ⟨r, hd, he⟩
  · rw [he]; rfl
  · rw [he]; exact ((h _ _ hd).2.2.2.2 ha).symm

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (glue_overEdge)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem glue_isParallel (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge) :
    gIsParallel Dl ((p'.emb i).emap e).1 ↔ (Dl i).IsParallel e := by
  rcases emb_emap_cases p' i e with he | ⟨r, hd, he⟩
  · rw [he]; exact Iff.rfl
  · rw [he]; exact iff_of_false (h _ _ hd).2.1 (h _ _ hd).1

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (glue_isParallel)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem glue_isFirst (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge)
    (hp : (Dl i).IsParallel e) : gIsFirst Dl ((p'.emb i).emap e).1 ↔ (Dl i).IsFirst e := by
  rcases emb_emap_cases p' i e with he | ⟨r, hd, he⟩
  · rw [he]; exact Iff.rfl
  · exact absurd hp (h _ _ hd).1

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (glue_isFirst)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

/-- **The digon cover of a glue**, from digon covers of the components that agree along the
pairs. -/
noncomputable def ofGlue (h : PairCompat Dl p' p) : DigonCover (glue p') (glue p) k :=
  ofCharts Dl (fun i => p'.emb i) (fun i => p.emb i)
    (fun r => gIsAdded Dl r.1) (fun r => gAddedColour Dl r.1) (fun r => gOverEdge Dl p r.1)
    (fun r => gIsParallel Dl r.1) (fun r => gIsFirst Dl r.1)
    (fun v => Sum.map (p.emb v.1).vmap (p.emb v.1).emap ((Dl v.1).vertex v.2))
    (fun v => ⟨v.1, v.2, rfl⟩) (glue_isAdded h) (glue_addedColour h) (glue_overEdge h)
    (glue_isParallel h) (glue_isFirst h) (fun _ _ => rfl)

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (ofGlue)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem ofGlue_isAdded (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge) :
    (ofGlue h).IsAdded ((p'.emb i).emap e) ↔ (Dl i).IsAdded e :=
  glue_isAdded h i e

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (ofGlue_isAdded)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem ofGlue_overEdge (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge)
    (ha : ¬ (Dl i).IsAdded e) :
    (ofGlue h).overEdge ((p'.emb i).emap e) = (p.emb i).emap ((Dl i).overEdge e) :=
  glue_overEdge h i e ha

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (ofGlue_overEdge)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
section Glue
variable {ι : Type} [Fintype ι] {A' A : ι → Multipole} (Dl : ∀ i, DigonCover (A' i) (A i) k)
  (p' : Pairing A') (p : Pairing A)
variable {Dl p' p}

theorem ofGlue_isParallel (h : PairCompat Dl p' p) (i : ι) (e : (A' i).Edge) :
    (ofGlue h).IsParallel ((p'.emb i).emap e) ↔ (Dl i).IsParallel e :=
  glue_isParallel h i e

end Glue
end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (ofGlue_isParallel)
end KempeClawFree.DigonSeries.Adding.DigonCover

