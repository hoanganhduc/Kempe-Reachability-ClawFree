import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.SeriesClassification
import KempeClawFreeProofs.Adding.NegatorCover

/-! # Indices for the Digons of One Negator -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator
open scoped Classical

/- Only the two output edges of the cubic negator acquire serial digons. -/
export KempeClawFree.AddedColours.Adding (negatorSeriesCount)

@[simp] theorem negatorSeriesCount_c (k : ℕ) :
    negatorSeriesCount k (clsEdge3 .c) = 3 * (k - 3) := by simp [negatorSeriesCount, clsEdge3]

@[simp] theorem negatorSeriesCount_d (k : ℕ) :
    negatorSeriesCount k (clsEdge3 .d) = k - 3 := by simp [negatorSeriesCount, clsEdge3]

theorem negatorSeriesCount_other (k : ℕ) (e : (negator 3).Edge)
    (hc : e.1.2 ≠ .c) (hd : e.1.2 ≠ .d) : negatorSeriesCount k e = 0 := by
  simp [negatorSeriesCount, hc, hd]

theorem edge3_class_eq_iff (e : (negator 3).Edge) (x : Cls) :
    e.1.2 = x ↔ e = clsEdge3 x := by
  constructor
  · intro h; rw [edge3_eq e, h]
  · rintro rfl; rfl

theorem sum_negatorSeriesCount (k : ℕ) :
    ∑ e : (negator 3).Edge, negatorSeriesCount k e = 4 * (k - 3) := by
  have hf : ∀ e : (negator 3).Edge, negatorSeriesCount k e =
      (if e = clsEdge3 .c then 3 * (k - 3) else 0) +
        (if e = clsEdge3 .d then k - 3 else 0) := by
    intro e
    by_cases hc : e = clsEdge3 .c
    · subst e
      simp [negatorSeriesCount, clsEdge3]
    · have hc' : e.1.2 ≠ .c := fun h => hc ((edge3_class_eq_iff e .c).mp h)
      by_cases hd : e = clsEdge3 .d
      · subst e
        simp [negatorSeriesCount, clsEdge3]
      · have hd' : e.1.2 ≠ .d := fun h => hd ((edge3_class_eq_iff e .d).mp h)
        simp [negatorSeriesCount, hc, hc', hd, hd']
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp
  omega

namespace NegatorSeries

variable {k : ℕ}

abbrev Model (k : ℕ) := SeriesExpansion (negator 3) (negatorSeriesCount k)

def cDigon (j : Fin (k - 3)) (r : Fin 3) :
    SeriesExpansion.Digon (negator 3) (negatorSeriesCount k) :=
  ⟨clsEdge3 .c, ⟨3 * j.val + r.val, by simp only [negatorSeriesCount_c]; omega⟩⟩

def dDigon (j : Fin (k - 3)) :
    SeriesExpansion.Digon (negator 3) (negatorSeriesCount k) :=
  ⟨clsEdge3 .d, ⟨j.val, by simp⟩⟩

/-- Old vertices remain old. At stage `J>0`, the physical pairs are `(Zprev,A)`,
`(R,M)`, `(L,C)` on `c`, and `(B,D)` on `d`. -/
def vertexToSeries : (negator k).Vertex → (Model k).Vertex
  | .inl (J, v) =>
    if h : J.val = 0 then .inl (.inl (0, v)) else
      let j : Fin (k - 3) := ⟨J.val - 1, by have := J.isLt; omega⟩
      match v with
      | .B => .inr (dDigon j, false)
      | .D => .inr (dDigon j, true)
      | .M => .inr (cDigon j 1, true)
      | .L => .inr (cDigon j 2, false)
      | .R => .inr (cDigon j 1, false)
      | .A => .inr (cDigon j 0, true)
      | .C => .inr (cDigon j 2, true)
  | .inr j => .inr (cDigon j 0, false)

def vertexFromSeries (hk : 3 ≤ k) : (Model k).Vertex → (negator k).Vertex
  | .inl (.inl (_, v)) => .inl (⟨0, by omega⟩, v)
  | .inl (.inr j) => Fin.elim0 j
  | .inr (⟨e, i⟩, b) =>
    if hc : e.1.2 = .c then
      let j : Fin (k - 3) := ⟨i.val / 3, by
        have hi := i.isLt
        simp only [negatorSeriesCount, hc, ↓reduceIte] at hi
        omega⟩
      let J : Fin (k - 2) := ⟨j.val + 1, by have := j.isLt; omega⟩
      if i.val % 3 = 0 then if b then .inl (J, .A) else .inr j
      else if i.val % 3 = 1 then .inl (J, if b then .M else .R)
      else .inl (J, if b then .C else .L)
    else if hd : e.1.2 = .d then
      let J : Fin (k - 2) := ⟨i.val + 1, by
        have hi := i.isLt
        simp [negatorSeriesCount, hd] at hi
        omega⟩
      .inl (J, if b then .D else .B)
    else False.elim (by
      have hi := i.isLt
      simp [negatorSeriesCount, hc, hd] at hi)

@[simp] theorem vertexFromSeries_toSeries (hk : 3 ≤ k) (v : (negator k).Vertex) :
    vertexFromSeries hk (vertexToSeries v) = v := by
  rcases v with ⟨J, v⟩ | j
  · by_cases hJ : J.val = 0
    · simp [vertexToSeries, hJ, vertexFromSeries, Fin.ext_iff]
    · have hJpos : 0 < J.val := Nat.pos_of_ne_zero hJ
      cases v <;>
        simp [vertexToSeries, hJ, vertexFromSeries, cDigon, dDigon, clsEdge3,
          Nat.add_div, Nat.add_mod, Fin.ext_iff] <;> omega
  · simp [vertexToSeries, vertexFromSeries, cDigon, clsEdge3]

theorem card_model_vertex (hk : 3 ≤ k) : Nat.card (Model k).Vertex = 8 * k - 17 := by
  rw [SeriesExpansion.card_vertex, sum_negatorSeriesCount, Negator.card_vertex (le_refl 3)]
  omega

/-- The vertex correspondence is bijective, including every original vertex and both ends
of every physical indexed digon. -/
noncomputable def vertexEquiv (hk : 3 ≤ k) : (negator k).Vertex ≃ (Model k).Vertex :=
  Equiv.ofBijective vertexToSeries
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Function.LeftInverse.injective (vertexFromSeries_toSeries hk), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Negator.card_vertex hk, card_model_vertex hk]⟩)

@[simp] theorem vertexEquiv_apply (hk : 3 ≤ k) (v : (negator k).Vertex) :
    vertexEquiv hk v = vertexToSeries v := rfl

end NegatorSeries

end KempeClawFreeProofs.Adding
