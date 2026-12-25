import KempeClawFreeProofs.Adding.SeriesGlueIndices

/-! # Serial Segments Under Terminal Gluing -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
open scoped Classical

variable {ι : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

abbrev SegmentData := Σ e : Edge A, Fin (localCount n e + 1)
def SegmentKept (s : SegmentData n) : Prop := p.drop s.1 = none ∨ s.2.1 < localCount n s.1
abbrev LocalSegment := {s : SegmentData n // SegmentKept n p s}
abbrev GlobalSegment := Σ r : (glue p).Edge, Fin (count n p r + 1)

noncomputable def segmentToGlobal (s : LocalSegment n p) : GlobalSegment n p :=
  match hd : p.drop s.1.1 with
  | none => ⟨⟨s.1.1, hd⟩, ⟨s.1.2.1, by
      have hi := s.1.2.2
      change s.1.2.1 < localCount n s.1.1 + (p.partner s.1.1).elim 0 (localCount n) + 1
      omega⟩⟩
  | some r => ⟨⟨r, p.rep_kept s.1.1 r hd⟩,
      ⟨localCount n r + localCount n s.1.1 - s.1.2.1, by
        have hc := count_some n p ⟨r, p.rep_kept s.1.1 r hd⟩ s.1.1
          (p.partner_eq_some_iff.mpr hd)
        change count n p ⟨r, _⟩ = localCount n r + localCount n s.1.1 at hc
        omega⟩⟩

noncomputable def segmentToLocal (s : GlobalSegment n p) : LocalSegment n p :=
  if h : s.2.1 ≤ localCount n s.1.1 then
    ⟨⟨s.1.1, ⟨s.2.1, by omega⟩⟩, Or.inl s.1.2⟩
  else match hp : p.partner s.1.1 with
    | none => False.elim (by
        have hi := s.2.2
        have hc := count_none n p s.1 hp
        omega)
    | some e => ⟨⟨e, ⟨count n p s.1 - s.2.1, by
        have hc := count_some n p s.1 e hp
        omega⟩⟩, Or.inr (by
        change count n p s.1 - s.2.1 < localCount n e
        have hc := count_some n p s.1 e hp
        have hi := s.2.2
        omega)⟩

theorem segmentToLocal_toGlobal (s : LocalSegment n p) :
    segmentToLocal n p (segmentToGlobal n p s) = s := by
  rcases s with ⟨⟨e, i⟩, hs⟩
  unfold segmentToGlobal
  split
  · rename_i hd
    unfold segmentToLocal
    split
    · rfl
    · rename_i hn
      have hi := i.2
      change ¬ i.1 ≤ localCount n e at hn
      omega
  · rename_i r hd
    have hp := p.partner_eq_some_iff.mpr hd
    have hi : i.1 < localCount n e := by
      rcases hs with hs | hs
      · rw [hd] at hs; cases hs
      · exact hs
    unfold segmentToLocal
    split
    · rename_i hn
      change localCount n r + localCount n e - i.1 ≤ localCount n r at hn
      omega
    · split
      · rename_i hn
        change p.partner r = none at hn
        rw [hp] at hn
        cases hn
      · rename_i f hf
        change p.partner r = some f at hf
        have hfe : f = e := Option.some.inj (hf.symm.trans hp)
        subst f
        apply Subtype.ext
        dsimp only
        congr 1
        apply Fin.ext
        change count n p ⟨r, _⟩ - (localCount n r + localCount n e - i.1) = i.1
        have hc := count_some n p ⟨r, p.rep_kept e r hd⟩ e hp
        change count n p ⟨r, _⟩ = localCount n r + localCount n e at hc
        omega

theorem segmentToGlobal_toLocal (s : GlobalSegment n p) :
    segmentToGlobal n p (segmentToLocal n p s) = s := by
  rcases s with ⟨r, i⟩
  unfold segmentToLocal
  split
  · rename_i hi
    unfold segmentToGlobal
    split
    · rfl
    · rename_i e he
      change p.drop r.1 = some e at he
      have hk : p.drop r.1 = none := r.2
      rw [hk] at he
      cases he
  · rename_i hi
    change ¬ i.1 ≤ localCount n r.1 at hi
    split
    · rename_i hp
      change p.partner r.1 = none at hp
      have hc := count_none n p r hp
      have hlt := i.2
      omega
    · rename_i e hp
      have hd := p.partner_eq_some_iff.mp hp
      have hlt := i.2
      have hc := count_some n p r e hp
      unfold segmentToGlobal
      split
      · rename_i hn
        change p.drop e = none at hn
        rw [hd] at hn
        cases hn
      · rename_i r' hr'
        change p.drop e = some r' at hr'
        have heq : r' = r.1 := Option.some.inj (hr'.symm.trans hd)
        subst r'
        congr 1
        apply Fin.ext
        change localCount n r.1 + localCount n e - (count n p r - i.1) = i.1
        omega

noncomputable def segmentEquiv : LocalSegment n p ≃ GlobalSegment n p where
  toFun := segmentToGlobal n p
  invFun := segmentToLocal n p
  left_inv := segmentToLocal_toGlobal n p
  right_inv := segmentToGlobal_toLocal n p

end KempeClawFreeProofs.Adding.SeriesGlue
