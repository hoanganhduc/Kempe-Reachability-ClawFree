import KempeComplexity.Check
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Colorings as words of bits

The search of the decider runs over words of a fixed number of bits. A list of `n` colors below
`k` becomes the word of `n * k` bits made of the rows of its colors (`wordOf`); the row of a color
`c` has `k` bits, and only bit `c` is set. `colorsOf` reads the colors back from the rows, and
`validWordB` checks that a word is the word of its colors and that these are `n` colors below `k`.
-/

namespace KempeComplexity

/-- The row of the color `c`: `k` bits, of which only bit `c` is set. -/
def rowOf (k c : ℕ) : List Bool := (List.range k).map fun a => a == c

/-- The word of a list of colors: the rows of its colors, one after another. -/
def wordOf (k : ℕ) (l : List ℕ) : List Bool := (l.map (rowOf k)).flatten

/-- The colors read from the first `n` rows of width `k`: the position of the first set bit of
each row. -/
def colorsOf (k n : ℕ) (w : List Bool) : List ℕ :=
  (Cslib.BitString.listRows n k w).map fun r => r.idxOf true

/-- A word is valid when it is the word of its colors and these are `n` colors below `k`. -/
def validWordB (k n : ℕ) (w : List Bool) : Bool :=
  (wordOf k (colorsOf k n w) == w) && colorsB k n (colorsOf k n w)

@[simp] theorem length_rowOf (k c : ℕ) : (rowOf k c).length = k := by
  simp [rowOf]

theorem length_wordOf (k : ℕ) (l : List ℕ) : (wordOf k l).length = l.length * k := by
  induction l with
  | nil => simp [wordOf]
  | cons c l ih =>
    simp only [wordOf, List.map_cons, List.flatten_cons, List.length_append, length_rowOf] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem idxOf_rowOf {k c : ℕ} (h : c < k) : (rowOf k c).idxOf true = c := by
  unfold List.idxOf
  rw [List.findIdx_eq (by simpa using h)]
  simp only [rowOf, List.getElem_map, List.getElem_range, beq_self_eq_true, true_and]
  intro j hj
  simp [Nat.ne_of_lt hj]

theorem colorsOf_wordOf {k : ℕ} {l : List ℕ} (h : ∀ c ∈ l, c < k) :
    colorsOf k l.length (wordOf k l) = l := by
  unfold colorsOf wordOf
  have hrows := Cslib.BitString.listRows_flatten (l.map (rowOf k)) (width := k) (by simp)
  rw [List.length_map] at hrows
  rw [hrows, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro c hc
  exact idxOf_rowOf (h c hc)

theorem validWordB_wordOf {k n : ℕ} {l : List ℕ} (h : colorsB k n l = true) :
    validWordB k n (wordOf k l) = true := by
  obtain ⟨hl, hk⟩ := colorsB_eq_true_iff.1 h
  have hc := colorsOf_wordOf hk
  rw [hl] at hc
  simp [validWordB, hc, h]

theorem wordOf_colorsOf_of_validWordB {k n : ℕ} {w : List Bool} (h : validWordB k n w = true) :
    wordOf k (colorsOf k n w) = w ∧ colorsB k n (colorsOf k n w) = true := by
  simpa [validWordB] using h

end KempeComplexity
