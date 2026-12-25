import KempeClawFreeProofs.Adding.SeriesGlueEdges

/-! # Explicit Local Formulas for the Concatenation Maps -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

variable {ι J : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

theorem count_ge (r : (glue p).Edge) : localCount n r.1 ≤ count n p r := by
  unfold count
  omega

noncomputable def keptDigon (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e)) : GlobalDigon n p :=
  ⟨⟨e, hd⟩, j.castLE (count_ge n p ⟨e, hd⟩)⟩

noncomputable def droppedDigon (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e)) : GlobalDigon n p :=
  ⟨⟨r, p.rep_kept e r hd⟩, ⟨localCount n r + localCount n e - 1 - j.1, by
    have hc := count_some n p ⟨r, p.rep_kept e r hd⟩ e (p.partner_eq_some_iff.mpr hd)
    change count n p ⟨r, _⟩ = localCount n r + localCount n e at hc
    have hj := j.2
    omega⟩⟩

theorem digonToGlobal_kept (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e)) : digonToGlobal n p ⟨e, j⟩ = keptDigon n p e hd j := by
  unfold digonToGlobal
  split
  · rfl
  · rename_i r hr
    rw [hd] at hr
    cases hr

theorem digonToGlobal_dropped (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e)) : digonToGlobal n p ⟨e, j⟩ = droppedDigon n p e r hd j := by
  unfold digonToGlobal
  split
  · rename_i hn
    rw [hd] at hn
    cases hn
  · rename_i r' hr
    have heq : r' = r := Option.some.inj (hr.symm.trans hd)
    subst r'
    rfl

noncomputable def keptSegment (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e + 1)) : GlobalSegment n p :=
  ⟨⟨e, hd⟩, j.castLE (Nat.add_le_add_right (count_ge n p ⟨e, hd⟩) 1)⟩

noncomputable def droppedSegment (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e + 1)) : GlobalSegment n p :=
  ⟨⟨r, p.rep_kept e r hd⟩, ⟨localCount n r + localCount n e - j.1, by
    have hc := count_some n p ⟨r, p.rep_kept e r hd⟩ e (p.partner_eq_some_iff.mpr hd)
    change count n p ⟨r, _⟩ = localCount n r + localCount n e at hc
    omega⟩⟩

theorem segmentToGlobal_kept (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e + 1)) (hs : SegmentKept n p ⟨e, j⟩) :
    segmentToGlobal n p ⟨⟨e, j⟩, hs⟩ = keptSegment n p e hd j := by
  unfold segmentToGlobal
  split
  · rfl
  · rename_i r hr
    rw [hd] at hr
    cases hr

theorem segmentToGlobal_dropped (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e + 1)) (hs : SegmentKept n p ⟨e, j⟩) :
    segmentToGlobal n p ⟨⟨e, j⟩, hs⟩ = droppedSegment n p e r hd j := by
  unfold segmentToGlobal
  split
  · rename_i hn
    rw [hd] at hn
    cases hn
  · rename_i r' hr
    have heq : r' = r := Option.some.inj (hr.symm.trans hd)
    subst r'
    rfl

variable (P : PairData A J)

omit [Fintype ι] in
theorem expanded_partner_parallel (d : LocalDigon n) (b : Bool) :
    (expandedPairs n P).toPairing.partner (familyParallel n d b) = none := by
  apply (expandedPairs n P).toPairing.partner_eq_none_iff.mpr
  intro e he
  obtain ⟨j, _, hr⟩ := (expandedPairs n P).drop_eq_some_iff.mp he
  exact terminal_ne_parallel n (P.r j) d b hr

omit [Fintype ι] in
theorem expanded_partner_nonterminal (s : SegmentData n) (hs : s.2.1 < localCount n s.1) :
    (expandedPairs n P).toPairing.partner (familySegment n s) = none := by
  apply (expandedPairs n P).toPairing.partner_eq_none_iff.mpr
  intro e he
  obtain ⟨j, _, hr⟩ := (expandedPairs n P).drop_eq_some_iff.mp he
  have hj := (terminal_eq_segment_iff n (P.r j) s).mp hr
  omega

omit [Fintype ι] in
theorem expanded_partner_terminal (e : Edge A) :
    (expandedPairs n P).toPairing.partner (expandedTerminal n e) =
      (P.toPairing.partner e).map (expandedTerminal n) := by
  cases hp : P.toPairing.partner e with
  | none =>
    rw [Option.map_none]
    apply (expandedPairs n P).toPairing.partner_eq_none_iff.mpr
    intro f hf
    obtain ⟨j, _, hr⟩ := (expandedPairs n P).drop_eq_some_iff.mp hf
    have hre : P.r j = e := by
      simpa only [expandedPairs, expandedBase_terminal] using congrArg (expandedBase n) hr
    have hd : P.toPairing.drop (P.d j) = some e := by rw [← hre]; exact P.drop_d j
    have hh := P.toPairing.partner_eq_some_iff.mpr hd
    rw [hp] at hh
    cases hh
  | some f =>
    rw [Option.map_some]
    apply (expandedPairs n P).toPairing.partner_eq_some_iff.mpr
    obtain ⟨j, hd, hr⟩ := P.drop_eq_some_iff.mp (P.toPairing.partner_eq_some_iff.mp hp)
    exact (expandedPairs n P).drop_eq_some_iff.mpr
      ⟨j, congrArg (expandedTerminal n) hd, congrArg (expandedTerminal n) hr⟩

def familyBefore (e : Edge A) (j : Fin (localCount n e + 1)) : Vertex (expandedFamily n) :=
  ⟨e.1, SeriesExpansion.before (A e.1) (n e.1) e.2 j⟩

def familyAfter (e : Edge A) (j : Fin (localCount n e + 1)) : Option (Vertex (expandedFamily n)) :=
  (SeriesExpansion.after (A e.1) (n e.1) e.2 j).map (Sigma.mk e.1)

end KempeClawFreeProofs.Adding.SeriesGlue
