import KempeClawFreeProofs.Adding.SeriesGlueSegments
import KempeClawFreeProofs.Adding.SeriesGlueVertices

/-! # The Edge Bijection for Concatenated Series -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

variable {ι J : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (P : PairData A J)

def familySegment (s : SegmentData n) : Edge (expandedFamily n) :=
  ⟨s.1.1, SeriesExpansion.segment (A s.1.1) (n s.1.1) s.1.2 s.2⟩

def familyParallel (d : LocalDigon n) (b : Bool) : Edge (expandedFamily n) :=
  ⟨d.1.1, SeriesExpansion.parallel (A d.1.1) (n d.1.1) d.1.2 d.2 b⟩

omit [Fintype ι] in
theorem terminal_eq_segment_iff (e : Edge A) (s : SegmentData n) :
    expandedTerminal n e = familySegment n s ↔ e = s.1 ∧ s.2.1 = localCount n s.1 := by
  rcases s with ⟨f, j⟩
  constructor
  · intro h
    have he := congrArg (expandedBase n) h
    change e = f at he
    subst e
    refine ⟨rfl, ?_⟩
    rcases f with ⟨i, f⟩
    simpa [expandedTerminal, familySegment, SeriesExpansion.terminal,
      SeriesExpansion.segment, Fin.ext_iff, eq_comm] using h
  · rintro ⟨rfl, hj⟩
    have hji : j = ⟨localCount n e, Nat.lt_succ_self _⟩ := Fin.ext hj
    subst j
    rfl

omit [Fintype ι] in
theorem terminal_ne_parallel (e : Edge A) (d : LocalDigon n) (b : Bool) :
    expandedTerminal n e ≠ familyParallel n d b := by
  intro h
  have he := congrArg (expandedBase n) h
  change e = d.1 at he
  subst e
  rcases d with ⟨⟨i, e⟩, j⟩
  simp [expandedTerminal, familyParallel, SeriesExpansion.terminal,
    SeriesExpansion.segment, SeriesExpansion.parallel] at h

omit [Fintype ι] in
theorem segment_kept_iff (s : SegmentData n) :
    (expandedPairs n P).toPairing.Kept (familySegment n s) ↔ SegmentKept n P.toPairing s := by
  rw [PairData.kept_iff]
  change (∀ j, expandedTerminal n (P.d j) ≠ familySegment n s) ↔ _
  by_cases hi : s.2.1 < localCount n s.1
  · constructor
    · intro _; exact Or.inr hi
    · intro _ j h
      have hh := (terminal_eq_segment_iff n _ _).mp h
      omega
  · have heq : s.2.1 = localCount n s.1 := by have := s.2.2; omega
    constructor
    · intro h
      apply Or.inl
      apply P.drop_eq_none_iff.mpr
      intro j hj
      exact h j ((terminal_eq_segment_iff n _ _).mpr ⟨hj, heq⟩)
    · rintro (hk | hk) j h
      · exact (P.drop_eq_none_iff.mp hk j) ((terminal_eq_segment_iff n _ _).mp h).1
      · exact hi hk

omit [Fintype ι] in
theorem parallel_kept (d : LocalDigon n) (b : Bool) :
    (expandedPairs n P).toPairing.Kept (familyParallel n d b) :=
  (expandedPairs n P).kept_iff _ |>.mpr fun j => terminal_ne_parallel n (P.d j) d b

noncomputable def classifyKept : (glue (expandedPairs n P).toPairing).Edge ≃
    LocalSegment n P.toPairing ⊕ (LocalDigon n × Bool) where
  toFun
    | ⟨⟨i, ⟨e, .inl j⟩⟩, h⟩ => .inl ⟨⟨⟨i, e⟩, j⟩, (segment_kept_iff n P _).mp h⟩
    | ⟨⟨i, ⟨e, .inr (j, b)⟩⟩, _⟩ => .inr (⟨⟨i, e⟩, j⟩, b)
  invFun
    | .inl s => ⟨familySegment n s.1, (segment_kept_iff n P s.1).mpr s.2⟩
    | .inr (d, b) => ⟨familyParallel n d b, parallel_kept n P d b⟩
  left_inv e := by
    rcases e with ⟨⟨i, ⟨e, j | ⟨j, b⟩⟩⟩, h⟩ <;> rfl
  right_inv e := by
    rcases e with ⟨⟨⟨i, e⟩, j⟩, h⟩ | ⟨⟨⟨i, e⟩, j⟩, b⟩ <;> rfl

def flattenGlobalEdges (p : Pairing A) : (SeriesExpansion (glue p) (count n p)).Edge ≃
    GlobalSegment n p ⊕ (GlobalDigon n p × Bool) where
  toFun
    | ⟨e, .inl j⟩ => .inl ⟨e, j⟩
    | ⟨e, .inr (j, b)⟩ => .inr (⟨e, j⟩, b)
  invFun
    | .inl ⟨e, j⟩ => ⟨e, .inl j⟩
    | .inr (⟨e, j⟩, b) => ⟨e, .inr (j, b)⟩
  left_inv e := by rcases e with ⟨e, j | ⟨j, b⟩⟩ <;> rfl
  right_inv e := by rcases e with ⟨e, j⟩ | ⟨⟨e, j⟩, b⟩ <;> rfl

/-- Both parallel-edge labels are retained under reversal of the dropped series. -/
noncomputable def edgeToGlobal : (glue (expandedPairs n P).toPairing).Edge ≃
    (SeriesExpansion (glue P.toPairing) (count n P.toPairing)).Edge :=
  (classifyKept n P).trans
    ((Equiv.sumCongr (segmentEquiv n P.toPairing)
      (Equiv.prodCongr (digonEquiv n P.toPairing) (Equiv.refl Bool))).trans
        (flattenGlobalEdges n P.toPairing).symm)

@[simp] theorem edgeToGlobal_segment (s : LocalSegment n P.toPairing) :
    edgeToGlobal n P ⟨familySegment n s.1, (segment_kept_iff n P s.1).mpr s.2⟩ =
      ⟨(segmentToGlobal n P.toPairing s).1, .inl (segmentToGlobal n P.toPairing s).2⟩ := by
  rcases s with ⟨⟨⟨i, e⟩, j⟩, h⟩
  rfl

@[simp] theorem edgeToGlobal_parallel (d : LocalDigon n) (b : Bool) :
    edgeToGlobal n P ⟨familyParallel n d b, parallel_kept n P d b⟩ =
      ⟨(digonToGlobal n P.toPairing d).1, .inr ((digonToGlobal n P.toPairing d).2, b)⟩ := by
  rcases d with ⟨⟨i, e⟩, j⟩
  rfl

end KempeClawFreeProofs.Adding.SeriesGlue
