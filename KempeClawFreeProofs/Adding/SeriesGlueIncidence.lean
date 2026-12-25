import KempeClawFreeProofs.Adding.SeriesGlueEndpointMaps

/-! # Incidence of the Explicit Concatenation Bijections -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

/-- Ordered endpoints correspond directly, or the two ends of an internal edge
are reversed. The condition includes dangling status. -/
def EndsCorrespond {F G : Multipole} (V : F.Vertex ≃ G.Vertex) (e : F.Edge) (f : G.Edge) : Prop :=
  (V (F.ends e).1 = (G.ends f).1 ∧ ((F.ends e).2.map V) = (G.ends f).2) ∨
    (((F.ends e).2.map V) = some (G.ends f).1 ∧ (G.ends f).2 = some (V (F.ends e).1))

theorem incident_map_iff {F : Multipole} {β : Type} (V : F.Vertex ≃ β)
    (v : F.Vertex) (e : F.Edge) :
    F.Incident v e ↔ V (F.ends e).1 = V v ∨ (F.ends e).2.map V = some (V v) := by
  change (F.ends e).1 = v ∨ (F.ends e).2 = some v ↔ _
  cases h : (F.ends e).2 <;> simp

theorem EndsCorrespond.incident {F G : Multipole} {V : F.Vertex ≃ G.Vertex}
    {e : F.Edge} {f : G.Edge} (h : EndsCorrespond V e f) (v : F.Vertex) :
    F.Incident v e ↔ G.Incident (V v) f := by
  rw [incident_map_iff V]
  change _ ↔ (G.ends f).1 = V v ∨ (G.ends f).2 = some (V v)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [Option.some.injEq, or_comm]

theorem EndsCorrespond.dangling {F G : Multipole} {V : F.Vertex ≃ G.Vertex}
    {e : F.Edge} {f : G.Edge} (h : EndsCorrespond V e f) :
    F.IsDangling e ↔ G.IsDangling f := by
  change (F.ends e).2 = none ↔ (G.ends f).2 = none
  have hm : (F.ends e).2.map V = none ↔ (F.ends e).2 = none := by simp
  rw [← hm]
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h1, h2]
    simp

variable {ι J : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (P : PairData A J)

private theorem parallel_ends (d : LocalDigon n) (b : Bool) :
    (glue (expandedPairs n P).toPairing).ends ⟨familyParallel n d b, parallel_kept n P d b⟩ =
      (⟨d.1.1, .inr (⟨d.1.2, d.2⟩, false)⟩,
        some ⟨d.1.1, .inr (⟨d.1.2, d.2⟩, true)⟩) := by
  change (firstEnd (familyParallel n d b),
    ((expandedPairs n P).toPairing.partner (familyParallel n d b)).elim
      (secondEnd (familyParallel n d b)) (fun f => some (firstEnd f))) = _
  rw [expanded_partner_parallel]
  rfl

private theorem parallel_correspond (d : LocalDigon n) (b : Bool) :
    EndsCorrespond (F := glue (expandedPairs n P).toPairing)
      (G := SeriesExpansion (glue P.toPairing) (count n P.toPairing))
      (vertexToGlobal n P.toPairing)
      (⟨familyParallel n d b, parallel_kept n P d b⟩ : (glue (expandedPairs n P).toPairing).Edge)
      (edgeToGlobal n P ⟨familyParallel n d b, parallel_kept n P d b⟩) := by
  unfold EndsCorrespond
  rw [parallel_ends, edgeToGlobal_parallel]
  change
    ((vertexToGlobal n P.toPairing ⟨d.1.1, .inr (⟨d.1.2, d.2⟩, false)⟩ =
        .inr (digonToGlobal n P.toPairing d, false) ∧
      (some ⟨d.1.1, .inr (⟨d.1.2, d.2⟩, true)⟩).map (vertexToGlobal n P.toPairing) =
        some (.inr (digonToGlobal n P.toPairing d, true))) ∨ _)
  simp only [Option.map_some]
  have hf := vertexToGlobal_digon n P.toPairing d.1 d.2 false
  have ht := vertexToGlobal_digon n P.toPairing d.1 d.2 true
  rw [hf, ht]
  dsimp only [SeriesExpansion.ends]
  by_cases hd : P.toPairing.drop d.1 = none
  · left; simp [side, hd]
  · right; simp [side, hd]

private theorem segment_ends (s : LocalSegment n P.toPairing) :
    (glue (expandedPairs n P).toPairing).ends
      ⟨familySegment n s.1, (segment_kept_iff n P s.1).mpr s.2⟩ =
      (familyBefore n s.1.1 s.1.2,
        ((expandedPairs n P).toPairing.partner (familySegment n s.1)).elim
          (familyAfter n s.1.1 s.1.2) (fun f => some (firstEnd f))) := rfl

private theorem segment_correspond (s : LocalSegment n P.toPairing) :
    EndsCorrespond (F := glue (expandedPairs n P).toPairing)
      (G := SeriesExpansion (glue P.toPairing) (count n P.toPairing))
      (vertexToGlobal n P.toPairing)
      (⟨familySegment n s.1, (segment_kept_iff n P s.1).mpr s.2⟩ :
        (glue (expandedPairs n P).toPairing).Edge)
      (edgeToGlobal n P ⟨familySegment n s.1, (segment_kept_iff n P s.1).mpr s.2⟩) := by
  rcases s with ⟨⟨e, j⟩, hs⟩
  unfold EndsCorrespond
  rw [segment_ends, edgeToGlobal_segment]
  cases hd : P.toPairing.drop e with
  | none =>
    rw [segmentToGlobal_kept n P.toPairing e hd]
    apply Or.inl
    refine ⟨map_before_kept n P.toPairing e hd j, ?_⟩
    by_cases hj : j.1 < localCount n e
    · rw [expanded_partner_nonterminal n P ⟨e, j⟩ hj]
      exact map_after_kept n P.toPairing e hd j hj
    · have hlast : j = ⟨localCount n e, Nat.lt_succ_self _⟩ := by
        apply Fin.ext
        change j.1 = localCount n e
        have hlt := j.2
        omega
      subst j
      change (((expandedPairs n P).toPairing.partner (expandedTerminal n e)).elim
        (familyAfter n e ⟨localCount n e, Nat.lt_succ_self _⟩)
        (fun f => some (firstEnd f))).map (vertexToGlobal n P.toPairing) = _
      rw [expanded_partner_terminal]
      cases hp : P.toPairing.partner e with
      | none =>
        rw [Option.map_none]
        exact map_after_kept_unpaired n P.toPairing e hd hp _ rfl
      | some f =>
        rw [Option.map_some]
        have hdrop := P.toPairing.partner_eq_some_iff.mp hp
        have hm := map_before_dropped n P.toPairing f e hdrop
          ⟨localCount n f, Nat.lt_succ_self _⟩
        rw [droppedSegment_last n P.toPairing f e hdrop hd] at hm
        exact hm
  | some r =>
    rw [segmentToGlobal_dropped n P.toPairing e r hd]
    have hj : j.1 < localCount n e := by
      rcases hs with hs | hs
      · rw [hd] at hs; cases hs
      · exact hs
    rw [expanded_partner_nonterminal n P ⟨e, j⟩ hj]
    exact Or.inr ⟨map_after_dropped n P.toPairing e r hd j hj,
      (map_before_dropped n P.toPairing e r hd j).symm⟩

/-- Every edge has exactly the endpoints described by the concatenation maps. -/
theorem concat_ends (e : (glue (expandedPairs n P).toPairing).Edge) :
    EndsCorrespond (F := glue (expandedPairs n P).toPairing)
      (G := SeriesExpansion (glue P.toPairing) (count n P.toPairing))
      (vertexToGlobal n P.toPairing) e (edgeToGlobal n P e) := by
  obtain ⟨s | ⟨d, b⟩, hs⟩ := (classifyKept n P).symm.surjective e
  · subst e
    exact segment_correspond n P s
  · subst e
    exact parallel_correspond n P d b

/-- The explicit expansion of the glued graph is isomorphic to the glued local
expansions. Its parallel labels are unchanged even when an edge is reversed. -/
noncomputable def concatIso :
    Iso (SeriesExpansion (glue P.toPairing) (count n P.toPairing))
      (glue (expandedPairs n P).toPairing) :=
  Iso.symm {
    vertexEquiv := vertexToGlobal n P.toPairing
    edgeEquiv := edgeToGlobal n P
    incident_iff v e := (concat_ends n P e).incident v
    isDangling_iff e := (concat_ends n P e).dangling }

end KempeClawFreeProofs.Adding.SeriesGlue
