import KempeClawFreeProofs.Adding.SeriesGlueLocal

/-! # Endpoint Equations for Forward and Reversed Serial Segments -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
open scoped Classical

variable {ι : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

theorem map_before_kept (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e + 1)) :
    vertexToGlobal n p (familyBefore n e j) =
      SeriesExpansion.before (glue p) (count n p)
        (keptSegment n p e hd j).1 (keptSegment n p e hd j).2 := by
  dsimp only [keptSegment]
  by_cases hz : j.1 = 0
  · simp only [familyBefore, SeriesExpansion.before, Fin.val_castLE, dite_eq_left hz]
    rfl
  · simp only [familyBefore, SeriesExpansion.before, Fin.val_castLE, dite_eq_right hz]
    rw [vertexToGlobal_digon, digonToGlobal_kept n p e hd, side_kept n p _ hd]
    rfl

theorem map_after_kept (e : Edge A) (hd : p.drop e = none)
    (j : Fin (localCount n e + 1)) (hj : j.1 < localCount n e) :
    (familyAfter n e j).map (vertexToGlobal n p) =
      SeriesExpansion.after (glue p) (count n p)
        (keptSegment n p e hd j).1 (keptSegment n p e hd j).2 := by
  have hg : j.1 < count n p ⟨e, hd⟩ := lt_of_lt_of_le hj (count_ge n p ⟨e, hd⟩)
  dsimp only [keptSegment]
  simp only [familyAfter, SeriesExpansion.after, Fin.val_castLE, dite_eq_left hj, dite_eq_left hg,
    Option.map_some]
  rw [vertexToGlobal_digon, digonToGlobal_kept n p e hd, side_kept n p _ hd]
  rfl

theorem map_before_dropped (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e + 1)) :
    some (vertexToGlobal n p (familyBefore n e j)) =
      SeriesExpansion.after (glue p) (count n p)
        (droppedSegment n p e r hd j).1 (droppedSegment n p e r hd j).2 := by
  have hp := p.partner_eq_some_iff.mpr hd
  have hc : count n p ⟨r, p.rep_kept e r hd⟩ = localCount n r + localCount n e :=
    count_some n p _ e hp
  have hj := j.2
  dsimp only [droppedSegment]
  by_cases hz : j.1 = 0
  · have hg : ¬ localCount n r + localCount n e - j.1 < count n p ⟨r, p.rep_kept e r hd⟩ := by omega
    simp only [familyBefore, SeriesExpansion.before, dite_eq_left hz, 
      SeriesExpansion.after, dite_eq_right hg]
    change some (.inl (firstEnd e)) =
      ((p.partner r).elim (secondEnd r) (fun f => some (firstEnd f))).map Sum.inl
    rw [hp]
    rfl
  · have hg : localCount n r + localCount n e - j.1 < count n p ⟨r, p.rep_kept e r hd⟩ := by omega
    simp only [familyBefore, SeriesExpansion.before, dite_eq_right hz,
      SeriesExpansion.after, dite_eq_left hg]
    rw [vertexToGlobal_digon, digonToGlobal_dropped n p e r hd, side_dropped n p _ r hd]
    simp only [Bool.not_true, droppedDigon]
    congr 5; omega

theorem map_after_dropped (e r : Edge A) (hd : p.drop e = some r)
    (j : Fin (localCount n e + 1)) (hj : j.1 < localCount n e) :
    (familyAfter n e j).map (vertexToGlobal n p) =
      some (SeriesExpansion.before (glue p) (count n p)
        (droppedSegment n p e r hd j).1 (droppedSegment n p e r hd j).2) := by
  have hz : localCount n r + localCount n e - j.1 ≠ 0 := by omega
  dsimp only [droppedSegment]
  simp only [familyAfter, SeriesExpansion.after, dite_eq_left hj, Option.map_some,
    SeriesExpansion.before, dite_eq_right hz]
  rw [vertexToGlobal_digon, digonToGlobal_dropped n p e r hd, side_dropped n p _ r hd]
  simp only [Bool.not_false, droppedDigon]
  congr 5; omega

theorem map_after_kept_unpaired (e : Edge A) (hd : p.drop e = none)
    (hp : p.partner e = none) (j : Fin (localCount n e + 1))
    (hj : j.1 = localCount n e) :
    (familyAfter n e j).map (vertexToGlobal n p) =
      SeriesExpansion.after (glue p) (count n p)
        (keptSegment n p e hd j).1 (keptSegment n p e hd j).2 := by
  have hc : count n p ⟨e, hd⟩ = localCount n e := count_none n p _ hp
  have hl : ¬ j.1 < localCount n e := by omega
  have hg : ¬ j.1 < count n p ⟨e, hd⟩ := by omega
  dsimp only [keptSegment]
  simp only [familyAfter, SeriesExpansion.after, Fin.val_castLE, dite_eq_right hl, dite_eq_right hg]
  change (((A e.1).ends e.2).2.map Sum.inl |>.map (Sigma.mk e.1)).map
      (vertexToGlobal n p) =
    ((p.partner e).elim (secondEnd e) (fun f => some (firstEnd f))).map Sum.inl
  rw [hp]
  cases he : ((A e.1).ends e.2).2 <;> simp [secondEnd, he]; rfl

theorem droppedSegment_last (e r : Edge A) (hd : p.drop e = some r)
    (hr : p.drop r = none) :
    droppedSegment n p e r hd ⟨localCount n e, Nat.lt_succ_self _⟩ =
      keptSegment n p r hr ⟨localCount n r, Nat.lt_succ_self _⟩ := by
  dsimp only [droppedSegment, keptSegment]
  apply congrArg (fun j : Fin (count n p ⟨r, hr⟩ + 1) =>
    (⟨⟨r, hr⟩, j⟩ : GlobalSegment n p))
  apply Fin.ext
  dsimp [droppedSegment, keptSegment]
  omega

end KempeClawFreeProofs.Adding.SeriesGlue
