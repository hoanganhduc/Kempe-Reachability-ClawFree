/- `fit`, `length_fit`, `fit_eq`, `guardB`, `searchB` and `decideB` adapt declarations of cslib-frontier by
Xuyang Peng. They were changed to fit the definitions of this project. Apache-2.0. See NOTICE.md. -/
import KempeComplexity.Word
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# The decider of Kempe Reachability

`decideB k x` checks the instance (`guardB`) and then runs Savitch's midpoint recursion
(`Cslib.Reachability.reach`) over the words of `n * k` bits, at depth `n * k`, with one exchange of
two colors on a closed set as a step (`stepB`). There are at most `2 ^ (n * k)` colorings, so this
depth suffices (`card_coloring_le`). `decideB_eq_true_iff`: the decider accepts exactly the members
of `KempeReachability k`. Its space bound is proved in `KempeComplexity.PSPACE`. The form of the
decider and of the proof of its space bound follows the decider of AND/OR constraint logic in
cslib-frontier (`AndOrNCL_mem_PSPACE`).
-/

open KempeClawFree.KempeChanges KempeClawFree.MultipoleKempe.Kempe

namespace KempeComplexity

/-- Cut or pad a word to `m` bits, as in the NCL decider of cslib-frontier, so that both ends of
the search have the search width on every input. -/
def fit (m : ℕ) (w : List Bool) : List Bool := w.take m ++ List.replicate (m - w.length) false

theorem length_fit (m : ℕ) (w : List Bool) : (fit m w).length = m := by
  simp only [fit, List.length_append, List.length_take, List.length_replicate]
  omega

theorem fit_eq {m : ℕ} {w : List Bool} (h : w.length = m) : fit m w = w := by
  simp [fit, ← h]

/-- One step of the search: two valid words whose colorings are proper and differ by one
exchange of two colors on a closed set. -/
def stepB (k : ℕ) (x : Instance) (u w : List Bool) : Bool :=
  validWordB k x.1 u && validWordB k x.1 w && properB x.2.1 (colorsOf k x.1 u) &&
    properB x.2.1 (colorsOf k x.1 w) &&
    closedStepB k x.1 x.2.1 (colorsOf k x.1 u) (colorsOf k x.1 w)

/-- The checks of the instance itself. -/
def guardB (k : ℕ) (x : Instance) : Bool :=
  validEdgesB x.1 x.2.1 && colorsB k x.1 x.2.2.1 && colorsB k x.1 x.2.2.2 &&
    properB x.2.1 x.2.2.1 && properB x.2.1 x.2.2.2

/-- Savitch's search from the word of the first coloring to the word of the second. -/
def searchB (k : ℕ) (x : Instance) : Bool :=
  Cslib.Reachability.reach (stepB k x) (x.1 * k) (x.1 * k)
    (fit (x.1 * k) (wordOf k x.2.2.1)) (fit (x.1 * k) (wordOf k x.2.2.2))

/-- The decider of `KempeReachability k`. -/
def decideB (k : ℕ) (x : Instance) : Bool := guardB k x && searchB k x

section

variable {k n : ℕ} {es : List (ℕ × ℕ)}

/-- The list of colors of a coloring. -/
def listOf (e : (graphOf n es).Coloring (Fin k)) : List ℕ := List.ofFn fun v => (e v : ℕ)

@[simp] theorem length_listOf (e : (graphOf n es).Coloring (Fin k)) : (listOf e).length = n := by
  simp [listOf]

theorem getD_listOf (e : (graphOf n es).Coloring (Fin k)) (v : Fin n) :
    (listOf e).getD v 0 = e v := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [listOf]

theorem colorsB_listOf (e : (graphOf n es).Coloring (Fin k)) : colorsB k n (listOf e) = true := by
  rw [colorsB_eq_true_iff]
  refine ⟨length_listOf e, fun c hc => ?_⟩
  obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hc
  exact (e v).isLt

theorem listOf_eq {e : (graphOf n es).Coloring (Fin k)} {l : List ℕ} (hl : l.length = n)
    (he : ∀ v, (e v : ℕ) = l.getD v 0) : listOf e = l :=
  List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
    simp only [listOf, List.getElem_ofFn]
    rw [he, List.getD_eq_getElem _ _ h₂]

instance (n k : ℕ) (es : List (ℕ × ℕ)) : Finite ((graphOf n es).Coloring (Fin k)) :=
  Finite.of_injective (fun e => (⇑e : Fin n → Fin k)) DFunLike.coe_injective

/-- There are at most `2 ^ (n * k) + 1` colorings. -/
theorem card_coloring_le : Nat.card ((graphOf n es).Coloring (Fin k)) ≤ 2 ^ (n * k) + 1 := by
  have h1 : Nat.card ((graphOf n es).Coloring (Fin k)) ≤ Nat.card (Fin n → Fin k) :=
    Nat.card_le_card_of_injective (fun e => (⇑e : Fin n → Fin k)) DFunLike.coe_injective
  have h3 : k ^ n ≤ 2 ^ (n * k) :=
    calc k ^ n ≤ (2 ^ k) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      _ = 2 ^ (n * k) := by rw [← pow_mul, mul_comm]
  have h2 : Nat.card (Fin n → Fin k) = k ^ n := by simp [Nat.card_eq_fintype_card]
  omega

/-- A step of the search from the word of a coloring `e` gives a coloring Kempe equivalent to
`e`. -/
theorem kempe_of_stepB (hv : ValidEdges n es) {s t : List ℕ} {u w : List Bool}
    (h : stepB k (n, es, s, t) u w = true) (e : (graphOf n es).Coloring (Fin k))
    (he : ∀ v, (e v : ℕ) = (colorsOf k n u).getD v 0) :
    ∃ e' : (graphOf n es).Coloring (Fin k), (∀ v, (e' v : ℕ) = (colorsOf k n w).getD v 0) ∧
      KempeEquivalent (graphOf n es) e e' := by
  simp only [stepB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hw⟩, -⟩, hpw⟩, hcs⟩ := h
  obtain ⟨-, hcw⟩ := wordOf_colorsOf_of_validWordB hw
  refine ⟨coloringOf _ hcw hpw, fun v => rfl, ?_⟩
  obtain ⟨a, b, W, hW, hd⟩ :=
    (closedStepB_eq_true_iff hv e (coloringOf _ hcw hpw) he (fun v => rfl)).1 hcs
  exact kempeEquivalent_of_isClosed (Set.toFinite W) hW _ hd

/-- An exchange on a closed set is a step of the search between the words of the colorings. -/
theorem stepB_of_closed (hv : ValidEdges n es) {s t : List ℕ}
    (e e' : (graphOf n es).Coloring (Fin k))
    (h : ∃ a b W, IsClosed (graphOf n es) ⇑e a b W ∧ ⇑e' = swapOn ⇑e a b W) :
    stepB k (n, es, s, t) (wordOf k (listOf e)) (wordOf k (listOf e')) = true := by
  have hc1 := colorsOf_wordOf (k := k) (l := listOf e)
    (colorsB_eq_true_iff.1 (colorsB_listOf e)).2
  have hc2 := colorsOf_wordOf (k := k) (l := listOf e')
    (colorsB_eq_true_iff.1 (colorsB_listOf e')).2
  rw [length_listOf] at hc1 hc2
  simp only [stepB, Bool.and_eq_true, hc1, hc2]
  refine ⟨⟨⟨⟨validWordB_wordOf (colorsB_listOf e), validWordB_wordOf (colorsB_listOf e')⟩,
    properB_of_coloring hv e fun v => (getD_listOf e v).symm⟩,
    properB_of_coloring hv e' fun v => (getD_listOf e' v).symm⟩, ?_⟩
  exact (closedStepB_eq_true_iff hv e e' (fun v => (getD_listOf e v).symm)
    (fun v => (getD_listOf e' v).symm)).2 h

end

/-- **The decider is correct**: it accepts exactly the members of `KempeReachability k`. -/
theorem decideB_eq_true_iff (k : ℕ) (x : Instance) :
    decideB k x = true ↔ x ∈ KempeReachability k := by
  obtain ⟨n, es, s, t⟩ := x
  simp only [decideB, guardB, searchB, Bool.and_eq_true, KempeReachability, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hv, hcs⟩, hct⟩, hps⟩, hpt⟩, hr⟩
    have hv' := validEdgesB_eq_true_iff.1 hv
    have hsl := (colorsB_eq_true_iff.1 hcs).1
    have htl := (colorsB_eq_true_iff.1 hct).1
    have hws : (wordOf k s).length = n * k := by rw [length_wordOf, hsl]
    have hwt : (wordOf k t).length = n * k := by rw [length_wordOf, htl]
    have hcols : colorsOf k n (wordOf k s) = s := by
      rw [← hsl]
      exact colorsOf_wordOf (colorsB_eq_true_iff.1 hcs).2
    have hcolt : colorsOf k n (wordOf k t) = t := by
      rw [← htl]
      exact colorsOf_wordOf (colorsB_eq_true_iff.1 hct).2
    rw [fit_eq hws, fit_eq hwt, Cslib.Reachability.reach_iff hws hwt] at hr
    set c : (graphOf n es).Coloring (Fin k) := coloringOf s hcs hps
    set d : (graphOf n es).Coloring (Fin k) := coloringOf t hct hpt
    have key : ∀ w, Relation.ReflTransGen
        (fun a b => a.length = n * k ∧ b.length = n * k ∧ stepB k (n, es, s, t) a b = true)
        (wordOf k s) w → ∃ e : (graphOf n es).Coloring (Fin k),
          (∀ v, (e v : ℕ) = (colorsOf k n w).getD v 0) ∧ KempeEquivalent (graphOf n es) c e := by
      intro w hw
      induction hw with
      | refl => exact ⟨c, fun v => by rw [hcols]; rfl, Relation.ReflTransGen.refl⟩
      | tail _ hstep ih =>
        obtain ⟨e, he, hce⟩ := ih
        obtain ⟨e', he', hee'⟩ := kempe_of_stepB hv' hstep.2.2 e he
        exact ⟨e', he', hce.trans hee'⟩
    obtain ⟨e, he, hce⟩ := key _ hr.reflTransGen
    have hed : e = d := RelHom.ext fun v => Fin.ext (by rw [he, hcolt]; rfl)
    exact ⟨hv', hsl, htl, c, d, fun v => rfl, fun v => rfl, hed ▸ hce⟩
  · rintro ⟨hv', hsl, htl, c, d, hc, hd, hcd⟩
    have hls : listOf c = s := listOf_eq hsl hc
    have hlt : listOf d = t := listOf_eq htl hd
    have hcs : colorsB k n s = true := hls ▸ colorsB_listOf c
    have hct : colorsB k n t = true := hlt ▸ colorsB_listOf d
    refine ⟨⟨⟨⟨⟨validEdgesB_eq_true_iff.2 hv', hcs⟩, hct⟩, properB_of_coloring hv' c hc⟩,
      properB_of_coloring hv' d hd⟩, ?_⟩
    have hws : (wordOf k s).length = n * k := by rw [length_wordOf, hsl]
    have hwt : (wordOf k t).length = n * k := by rw [length_wordOf, htl]
    rw [fit_eq hws, fit_eq hwt, Cslib.Reachability.reach_iff hws hwt]
    have hrel := (kempeEquivalent_iff_closed c d).1 hcd
    have hw := (Relation.reflTransGen_iff_relatesWithinSteps (card_coloring_le (es := es))).1 hrel
    have hh := hw.map
      (r' := fun a b => a.length = n * k ∧ b.length = n * k ∧ stepB k (n, es, s, t) a b = true)
      (fun e => wordOf k (listOf e)) (fun a b hab =>
        ⟨by rw [length_wordOf, length_listOf], by rw [length_wordOf, length_listOf],
          stepB_of_closed hv' a b hab⟩)
    simpa only [hls, hlt] using hh

end KempeComplexity
