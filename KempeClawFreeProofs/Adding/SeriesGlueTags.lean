import KempeClawFreeProofs.Adding.SeriesGlueEdges
import KempeClawFreeProofs.Adding.SeriesGlueIncidence

/-! # Cover Tags Under Exact Serial Concatenation -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

variable {ι J : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (P : PairData A J)

theorem digonToGlobal_base (d : LocalDigon n) :
    (digonToGlobal n P.toPairing d).1 =
      (P.toPairing.emb d.1.1).emap d.1.2 := by
  unfold digonToGlobal
  split
  · rename_i hd
    apply Subtype.ext
    exact (P.toPairing.rep_of_kept hd).symm
  · rename_i r hd
    apply Subtype.ext
    exact (P.toPairing.rep_of_drop hd).symm

theorem segmentToGlobal_base (s : LocalSegment n P.toPairing) :
    (segmentToGlobal n P.toPairing s).1 =
      (P.toPairing.emb s.1.1.1).emap s.1.1.2 := by
  unfold segmentToGlobal
  split
  · rename_i hd
    apply Subtype.ext
    exact (P.toPairing.rep_of_kept hd).symm
  · rename_i r hd
    apply Subtype.ext
    exact (P.toPairing.rep_of_drop hd).symm

theorem edgeToGlobal_base (e : (glue (expandedPairs n P).toPairing).Edge) :
    SeriesExpansion.overEdge (edgeToGlobal n P e) =
      (P.toPairing.emb e.1.1).emap e.1.2.1 := by
  rcases e with ⟨⟨i, ⟨e, j | ⟨j, b⟩⟩⟩, h⟩
  · erw [edgeToGlobal_segment n P
      ⟨⟨⟨i, e⟩, j⟩, (segment_kept_iff n P _).mp h⟩]
    exact segmentToGlobal_base n P _
  · erw [edgeToGlobal_parallel n P ⟨⟨i, e⟩, j⟩ b]
    exact digonToGlobal_base n P _

theorem edgeToGlobal_parallel_iff (e : (glue (expandedPairs n P).toPairing).Edge) :
    SeriesExpansion.IsParallel (edgeToGlobal n P e) ↔ SeriesExpansion.IsParallel e.1.2 := by
  rcases e with ⟨⟨i, ⟨e, j | ⟨j, b⟩⟩⟩, h⟩
  · erw [edgeToGlobal_segment n P
      ⟨⟨⟨i, e⟩, j⟩, (segment_kept_iff n P _).mp h⟩]
    rfl
  · erw [edgeToGlobal_parallel n P ⟨⟨i, e⟩, j⟩ b]
    rfl

theorem edgeToGlobal_first_iff (e : (glue (expandedPairs n P).toPairing).Edge) :
    SeriesExpansion.IsFirst (edgeToGlobal n P e) ↔ SeriesExpansion.IsFirst e.1.2 := by
  rcases e with ⟨⟨i, ⟨e, j | ⟨j, b⟩⟩⟩, h⟩
  · erw [edgeToGlobal_segment n P
      ⟨⟨⟨i, e⟩, j⟩, (segment_kept_iff n P _).mp h⟩]
    rfl
  · erw [edgeToGlobal_parallel n P ⟨⟨i, e⟩, j⟩ b]
    rfl

namespace ExactPairs

variable {J' : Type} {A' : ι → Multipole} {k : ℕ}
  {Dl : ∀ i, DigonCover (A' i) (A i) k} {P' : PairData A' J'}
  {n P} (C : ExactPairs Dl P' P) (W : ∀ i, SeriesWitness (Dl i) (n i))

theorem localMap_kept {e : Edge (expandedFamily n)}
    (he : (expandedPairs n P).toPairing.Kept e) :
    C.retainedPairs.toPairing.Kept (localMap W e) := by
  apply C.retainedPairs.kept_iff _ |>.mpr
  intro j hj
  have h := (C.localMap_dropped W j).trans hj
  exact ((expandedPairs n P).kept_iff e).mp he (C.pairEquiv j)
    ((localMap W).injective h)

theorem expandedRetainedIso_edge (e : (glue (expandedPairs n P).toPairing).Edge) :
    ((C.expandedRetainedIso W).edgeEquiv e).val.val = forget Dl (localMap W e.val) := by
  change forget Dl (C.retainedPairs.toPairing.rep (localMap W e.val)) = _
  rw [C.retainedPairs.toPairing.rep_of_kept (C.localMap_kept W e.property)]

theorem expandedRetainedIso_vertex_tag (v : (glue (expandedPairs n P).toPairing).Vertex) :
    (DigonCover.ofGlue C.compatible).vertex ((C.expandedRetainedIso W).vertexEquiv v) =
      SeriesExpansion.vertex (vertexToGlobal n P.toPairing v) := by
  rcases v with ⟨i, v | ⟨⟨e, j⟩, b⟩⟩
  · change Sum.map (P.toPairing.emb i).vmap (P.toPairing.emb i).emap
      ((Dl i).vertex ((W i).iso.vertexEquiv (.inl v))) = _
    rw [(W i).vertex_eq]
    rfl
  · change Sum.map (P.toPairing.emb i).vmap (P.toPairing.emb i).emap
      ((Dl i).vertex ((W i).iso.vertexEquiv (.inr (⟨e, j⟩, b)))) = _
    rw [(W i).vertex_eq]
    change Sum.inr ((P.toPairing.emb i).emap e) =
      Sum.inr (digonToGlobal n P.toPairing ⟨⟨i, e⟩, j⟩).1
    exact congrArg Sum.inr (digonToGlobal_base n P ⟨⟨i, e⟩, j⟩).symm

theorem expandedRetainedIso_over_tag (e : (glue (expandedPairs n P).toPairing).Edge) :
    (DigonCover.ofGlue C.compatible).overEdge ((C.expandedRetainedIso W).edgeEquiv e).val =
      SeriesExpansion.overEdge (edgeToGlobal n P e) := by
  change DigonCover.gOverEdge Dl P.toPairing
    ((C.expandedRetainedIso W).edgeEquiv e).val.val = _
  rw [C.expandedRetainedIso_edge]
  rcases e with ⟨⟨i, e⟩, h⟩
  change (P.toPairing.emb i).emap ((Dl i).overEdge ((W i).iso.edgeEquiv e).val) = _
  rw [(W i).overEdge_eq]
  exact (edgeToGlobal_base n P ⟨⟨i, e⟩, h⟩).symm

theorem expandedRetainedIso_parallel_tag (e : (glue (expandedPairs n P).toPairing).Edge) :
    (DigonCover.ofGlue C.compatible).IsParallel ((C.expandedRetainedIso W).edgeEquiv e).val ↔
      SeriesExpansion.IsParallel (edgeToGlobal n P e) := by
  change DigonCover.gIsParallel Dl
    ((C.expandedRetainedIso W).edgeEquiv e).val.val ↔ _
  rw [C.expandedRetainedIso_edge]
  rcases e with ⟨⟨i, e⟩, h⟩
  change (Dl i).IsParallel ((W i).iso.edgeEquiv e).val ↔ _
  rw [(W i).parallel_iff]
  exact (edgeToGlobal_parallel_iff n P ⟨⟨i, e⟩, h⟩).symm

theorem expandedRetainedIso_first_tag (e : (glue (expandedPairs n P).toPairing).Edge)
    (hp : SeriesExpansion.IsParallel (edgeToGlobal n P e)) :
    (DigonCover.ofGlue C.compatible).IsFirst ((C.expandedRetainedIso W).edgeEquiv e).val ↔
      SeriesExpansion.IsFirst (edgeToGlobal n P e) := by
  change DigonCover.gIsFirst Dl
    ((C.expandedRetainedIso W).edgeEquiv e).val.val ↔ _
  rw [C.expandedRetainedIso_edge]
  rcases e with ⟨⟨i, e⟩, h⟩
  change (Dl i).IsFirst ((W i).iso.edgeEquiv e).val ↔ _
  rw [(W i).first_iff e ((edgeToGlobal_parallel_iff n P ⟨⟨i, e⟩, h⟩).mp hp)]
  exact (edgeToGlobal_first_iff n P ⟨⟨i, e⟩, h⟩).symm

/-- Compose the physical concatenation isomorphism with the retained-glue isomorphism.
The coordinate equations preserve the original vertices and both parallel-edge labels. -/
noncomputable def seriesWitnessOfIso
    (T : Iso (SeriesExpansion (glue P.toPairing) (count n P.toPairing))
      (glue (expandedPairs n P).toPairing))
    (hv : ∀ v, vertexToGlobal n P.toPairing (T.vertexEquiv v) = v)
    (he : ∀ e, edgeToGlobal n P (T.edgeEquiv e) = e) :
    SeriesWitness (DigonCover.ofGlue C.compatible) (count n P.toPairing) where
  iso := T.trans (C.expandedRetainedIso W)
  vertex_eq := by
    intro v
    change (DigonCover.ofGlue C.compatible).vertex
      ((C.expandedRetainedIso W).vertexEquiv (T.vertexEquiv v)) = _
    rw [C.expandedRetainedIso_vertex_tag W, hv]
  overEdge_eq := by
    intro e
    change (DigonCover.ofGlue C.compatible).overEdge
      ((C.expandedRetainedIso W).edgeEquiv (T.edgeEquiv e)).val = _
    rw [C.expandedRetainedIso_over_tag W, he]
  parallel_iff := by
    intro e
    change (DigonCover.ofGlue C.compatible).IsParallel
      ((C.expandedRetainedIso W).edgeEquiv (T.edgeEquiv e)).val ↔ _
    rw [C.expandedRetainedIso_parallel_tag W, he]
  first_iff := by
    intro e hp
    change (DigonCover.ofGlue C.compatible).IsFirst
      ((C.expandedRetainedIso W).edgeEquiv (T.edgeEquiv e)).val ↔ _
    have hp' : SeriesExpansion.IsParallel (edgeToGlobal n P (T.edgeEquiv e)) :=
      (he e).symm ▸ hp
    rw [C.expandedRetainedIso_first_tag W _ hp', he]

/-- The series structures of the components give the series structure of the glued cover. -/
noncomputable def seriesWitness :
    SeriesWitness (DigonCover.ofGlue C.compatible) (count n P.toPairing) :=
  C.seriesWitnessOfIso W (concatIso n P)
    (fun v => (vertexToGlobal n P.toPairing).apply_symm_apply v)
    (fun e => (edgeToGlobal n P).apply_symm_apply e)

end ExactPairs
end KempeClawFreeProofs.Adding.SeriesGlue
