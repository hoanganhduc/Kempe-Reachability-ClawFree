import KempeClawFreeProofs.Adding.SeriesNegator

namespace KempeClawFreeProofs.Adding.NegatorSeries

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

noncomputable section

variable {k : ℕ}

abbrev Retained (hk : 3 ≤ k) := (negatorCover hk).retained

def firstEdge (hk : 3 ≤ k) (x : Cls) : (Retained hk).Edge :=
  ⟨mkEdge ⟨0, by omega⟩ x 0 (nc_mult_zero_pos hk rfl x),
    (nc_not_isAdded_zero_iff rfl x _).mpr rfl⟩

def serialEdge (hk : 3 ≤ k) (J : Fin (k - 2)) (x : Cls)
    (hx : x = .c ∨ x = .q ∨ x = .o ∨ x = .d) : (Retained hk).Edge :=
  ⟨mkEdge J x 0 (by
    have := J.isLt
    rcases hx with rfl | rfl | rfl | rfl <;> simp [mult, KempeClawFree.InvertingComponent.multiplicity] <;> omega), by
    change ¬ IsAddedRaw J x 0
    rcases hx with rfl | rfl | rfl | rfl <;> simp [IsAddedRaw]⟩

def parallelEdge (hk : 3 ≤ k) (J : Fin (k - 2)) (x : Cls)
    (hx : x = .u ∨ x = .p ∨ x = .s ∨ x = .a) (t : Bool) : (Retained hk).Edge :=
  ⟨mkEdge J x (if t then J.val else 0) (by
    have := J.isLt
    rcases hx with rfl | rfl | rfl | rfl <;> cases t <;>
      simp [mult, KempeClawFree.InvertingComponent.multiplicity]; omega), by
    change ¬ IsAddedRaw J x (if t then J.val else 0)
    rcases hx with rfl | rfl | rfl | rfl <;> cases t <;> simp [IsAddedRaw]⟩

def edgeToSeries (hk : 3 ≤ k) (e : (Retained hk).Edge) : (Model k).Edge := by
  rcases e with ⟨⟨⟨J, x⟩, r⟩, h⟩
  have hn : ¬ IsAddedRaw J x r.val := h
  by_cases hJ : J.val = 0
  · exact SeriesExpansion.segment _ _ (clsEdge3 x) 0
  · let j : Fin (k - 3) := ⟨J.val - 1, by have := J.isLt; omega⟩
    cases x with
    | u => exact SeriesExpansion.parallel _ _ (clsEdge3 .d) (dDigon j).2 (r.val != 0)
    | p => exact SeriesExpansion.parallel _ _ (clsEdge3 .c) (cDigon j 1).2 (r.val != 0)
    | s => exact SeriesExpansion.parallel _ _ (clsEdge3 .c) (cDigon j 2).2 (r.val != 0)
    | a => exact SeriesExpansion.parallel _ _ (clsEdge3 .c) (cDigon j 0).2 (r.val != 0)
    | q =>
      exact SeriesExpansion.segment _ _ (clsEdge3 .c)
        ⟨3 * (J.val - 1) + 1, by simp; have := J.isLt; omega⟩
    | o =>
      exact SeriesExpansion.segment _ _ (clsEdge3 .c)
        ⟨3 * (J.val - 1) + 2, by simp; have := J.isLt; omega⟩
    | c =>
      exact SeriesExpansion.segment _ _ (clsEdge3 .c)
        ⟨3 * J.val, by simp; have := J.isLt; omega⟩
    | d =>
      exact SeriesExpansion.segment _ _ (clsEdge3 .d)
        ⟨J.val, by simp; have := J.isLt; omega⟩
    | b => have := r.isLt; simp [mult, hJ] at this
    | t | v | r | e => exact (hn hJ).elim

def edgeFromSeries (hk : 3 ≤ k) : (Model k).Edge → (Retained hk).Edge
  | ⟨e, .inl i⟩ =>
    if hc : e.1.2 = .c then
      if hr : i.val % 3 = 0 then
        serialEdge hk ⟨i.val / 3, by
          have hi := i.isLt
          simp [negatorSeriesCount, hc] at hi
          omega⟩ .c (Or.inl rfl)
      else
        let J : Fin (k - 2) := ⟨i.val / 3 + 1, by
          have hi := i.isLt
          simp [negatorSeriesCount, hc] at hi
          omega⟩
        if i.val % 3 = 1 then serialEdge hk J .q (Or.inr (Or.inl rfl))
        else serialEdge hk J .o (Or.inr (Or.inr (Or.inl rfl)))
    else if hd : e.1.2 = .d then
      serialEdge hk ⟨i.val, by
        have hi := i.isLt
        simp [negatorSeriesCount, hd] at hi
        omega⟩ .d (Or.inr (Or.inr (Or.inr rfl)))
    else firstEdge hk e.1.2
  | ⟨e, .inr (i, t)⟩ =>
    if hc : e.1.2 = .c then
      let J : Fin (k - 2) := ⟨i.val / 3 + 1, by
        have hi := i.isLt
        simp [negatorSeriesCount, hc] at hi
        omega⟩
      if i.val % 3 = 0 then parallelEdge hk J .a (Or.inr (Or.inr (Or.inr rfl))) t
      else if i.val % 3 = 1 then parallelEdge hk J .p (Or.inr (Or.inl rfl)) t
      else parallelEdge hk J .s (Or.inr (Or.inr (Or.inl rfl))) t
    else if hd : e.1.2 = .d then
      parallelEdge hk ⟨i.val + 1, by
        have hi := i.isLt
        simp [negatorSeriesCount, hd] at hi
        omega⟩ .u (Or.inl rfl) t
    else False.elim (by
      have hi := i.isLt
      simp [negatorSeriesCount, hc, hd] at hi)


end

end KempeClawFreeProofs.Adding.NegatorSeries
