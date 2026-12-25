import KempeComplexity.Defs
import KempeComplexity.ClosedSet

/-!
# Boolean checks for Kempe Reachability

The decider of `KempeReachability` works on lists of colors. This file defines its checks and
proves what they mean: valid edges (`validEdgesB`), one color below `k` per vertex (`colorsB`),
properness (`properB`), and one exchange of two colors on a closed set (`closedStepB`). The last
check needs no search for components: a set is closed exactly when every listed edge whose ends
are both colored `a` or `b` has both ends changed or both unchanged.
-/

open KempeClawFree.KempeChanges KempeClawFree.MultipoleKempe.Kempe

namespace KempeComplexity

variable {k n : ℕ} {es : List (ℕ × ℕ)}

/-! ## Edges and colors -/

/-- Check of `ValidEdges`. -/
def validEdgesB (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all fun e => decide (e.1 < n) && decide (e.2 < n) && !(e.1 == e.2)

theorem validEdgesB_eq_true_iff : validEdgesB n es = true ↔ ValidEdges n es := by
  simp [validEdgesB, ValidEdges, and_assoc]

/-- Each of the `n` vertices gets one color below `k`. -/
def colorsB (k n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = n) && l.all fun c => decide (c < k)

theorem colorsB_eq_true_iff {l : List ℕ} :
    colorsB k n l = true ↔ l.length = n ∧ ∀ c ∈ l, c < k := by
  simp [colorsB]

theorem getD_lt_of_colorsB {l : List ℕ} (h : colorsB k n l = true) (v : Fin n) :
    l.getD v 0 < k := by
  obtain ⟨hl, hk⟩ := colorsB_eq_true_iff.1 h
  have hv : (v : ℕ) < l.length := hl ▸ v.isLt
  rw [List.getD_eq_getElem _ _ hv]
  exact hk _ (List.getElem_mem hv)

/-- No listed edge has equal colors at its two ends. -/
def properB (es : List (ℕ × ℕ)) (l : List ℕ) : Bool :=
  es.all fun e => !(l.getD e.1 0 == l.getD e.2 0)

theorem properB_eq_true_iff {l : List ℕ} :
    properB es l = true ↔ ∀ e ∈ es, l.getD e.1 0 ≠ l.getD e.2 0 := by
  simp [properB]

/-- The coloring of the graph given by a checked list of colors. -/
def coloringOf (l : List ℕ) (hc : colorsB k n l = true) (hp : properB es l = true) :
    (graphOf n es).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (fun v => ⟨l.getD v 0, getD_lt_of_colorsB hc v⟩) (fun {u v} huv => by
    intro h
    have h' : l.getD u 0 = l.getD v 0 := congrArg Fin.val h
    have hp' := properB_eq_true_iff.1 hp
    rcases huv.2 with he | he
    · exact hp' _ he h'
    · exact hp' _ he h'.symm)

@[simp] theorem coe_coloringOf (l : List ℕ) (hc : colorsB k n l = true)
    (hp : properB es l = true) (v : Fin n) : ((coloringOf l hc hp v : Fin k) : ℕ) = l.getD v 0 :=
  rfl

/-- A proper coloring gives a list that passes `properB`, on valid edges. -/
theorem properB_of_coloring (hv : ValidEdges n es) (c : (graphOf n es).Coloring (Fin k))
    {l : List ℕ} (hl : ∀ v, (c v : ℕ) = l.getD v 0) : properB es l = true := by
  rw [properB_eq_true_iff]
  intro e he h
  obtain ⟨h1, h2, h12⟩ := hv e he
  have hadj : (graphOf n es).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
    ⟨fun h => h12 (congrArg Fin.val h), Or.inl he⟩
  apply c.valid hadj
  apply Fin.ext
  rw [hl, hl]
  exact h

/-! ## One exchange on a closed set -/

/-- One exchange of two colors `a`, `b` on a closed set: every vertex that changes exchanges `a`
and `b`, and every listed edge whose ends are both colored `a` or `b` has both ends changed or
both unchanged. -/
def closedStepB (k n : ℕ) (es : List (ℕ × ℕ)) (s t : List ℕ) : Bool :=
  (List.range k).any fun a => (List.range k).any fun b =>
    ((List.range n).all fun v => s.getD v 0 == t.getD v 0 ||
      (s.getD v 0 == a && t.getD v 0 == b) || (s.getD v 0 == b && t.getD v 0 == a)) &&
    es.all fun e => !((s.getD e.1 0 == a || s.getD e.1 0 == b) &&
        (s.getD e.2 0 == a || s.getD e.2 0 == b)) ||
      ((s.getD e.1 0 == t.getD e.1 0) == (s.getD e.2 0 == t.getD e.2 0))

/-- **The meaning of `closedStepB`**: for proper colorings `c` and `d` given by the lists `s` and
`t`, the check passes exactly when `d` exchanges two colors of `c` on a closed set. -/
theorem closedStepB_eq_true_iff (hv : ValidEdges n es) (c d : (graphOf n es).Coloring (Fin k))
    {s t : List ℕ} (hs : ∀ v, (c v : ℕ) = s.getD v 0) (ht : ∀ v, (d v : ℕ) = t.getD v 0) :
    closedStepB k n es s t = true ↔
      ∃ a b W, IsClosed (graphOf n es) ⇑c a b W ∧ ⇑d = swapOn ⇑c a b W := by
  -- the values of `c` and `d` at a listed end
  have hend : ∀ e (he : e ∈ es), (s.getD e.1 0 = c ⟨e.1, (hv e he).1⟩) ∧
      (s.getD e.2 0 = c ⟨e.2, (hv e he).2.1⟩) ∧ (t.getD e.1 0 = d ⟨e.1, (hv e he).1⟩) ∧
      (t.getD e.2 0 = d ⟨e.2, (hv e he).2.1⟩) := fun e he =>
    ⟨(hs ⟨e.1, (hv e he).1⟩).symm, (hs ⟨e.2, (hv e he).2.1⟩).symm,
      (ht ⟨e.1, (hv e he).1⟩).symm, (ht ⟨e.2, (hv e he).2.1⟩).symm⟩
  constructor
  · intro h
    simp only [closedStepB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true] at h
    obtain ⟨a, ha, b, hb, hvert, hedge⟩ := h
    -- the vertex condition, for `Fin n` and `Fin k`
    have hv' : ∀ v : Fin n, c v = d v ∨ (c v = ⟨a, ha⟩ ∧ d v = ⟨b, hb⟩) ∨
        (c v = ⟨b, hb⟩ ∧ d v = ⟨a, ha⟩) := by
      intro v
      have := hvert v (v.isLt)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      simp only [Fin.ext_iff, hs, ht]
      exact or_assoc.mp this
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, {v | c v ≠ d v}, ⟨?_, ?_⟩, ?_⟩
    · intro v hv0
      rcases hv' v with h | h | h
      · exact absurd h hv0
      · exact Or.inl h.1
      · exact Or.inr h.1
    · intro u hu w huw
      obtain ⟨⟨_, hmem⟩, hcu, hcw⟩ := huw
      have key : ∀ e ∈ es, ((s.getD e.1 0 = a ∨ s.getD e.1 0 = b) ∧
          (s.getD e.2 0 = a ∨ s.getD e.2 0 = b)) →
          (s.getD e.1 0 = t.getD e.1 0 ↔ s.getD e.2 0 = t.getD e.2 0) := by
        intro e he hab
        have := hedge e he
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          Bool.beq_eq_decide_eq, decide_eq_true_eq] at this
        rcases this with ((h1 | h1) | h1)
        · simp_all
        · simp_all
        · simpa using h1
      have hcu' : (c u : ℕ) = a ∨ (c u : ℕ) = b := by
        rcases hcu with h | h <;> simp [h]
      have hcw' : (c w : ℕ) = a ∨ (c w : ℕ) = b := by
        rcases hcw with h | h <;> simp [h]
      have hu' : (c u : ℕ) ≠ d u := fun h => hu (Fin.ext h)
      show c w ≠ d w
      intro hw
      apply hu'
      rcases hmem with he | he
      · have := key _ he (by simpa [hs] using And.intro hcu' hcw')
        simp only [hs, ht] at this ⊢
        exact this.2 (by simpa [hs, ht] using congrArg Fin.val hw)
      · have := key _ he (by simpa [hs] using And.intro hcw' hcu')
        simp only [hs, ht] at this ⊢
        exact this.1 (by simpa [hs, ht] using congrArg Fin.val hw)
    · funext v
      by_cases hcd : c v = d v
      · rw [swapOn, ite_eq_right (show v ∉ {v | c v ≠ d v} from fun h => h hcd)]
        exact hcd.symm
      · rw [swapOn, ite_eq_left (show v ∈ {v | c v ≠ d v} from hcd)]
        rcases hv' v with h | h | h
        · exact absurd h hcd
        · rw [h.1, h.2, Equiv.swap_apply_left]
        · rw [h.1, h.2, Equiv.swap_apply_right]
  · rintro ⟨a, b, W, hW, hd⟩
    have hd' : ∀ v, d v = swapOn ⇑c a b W v := fun v => congrFun hd v
    -- a vertex changes exactly when it lies in `W` and `a ≠ b`
    have hchange : ∀ v, ¬ c v = d v ↔ v ∈ W ∧ a ≠ b := by
      intro v
      rw [hd' v]
      by_cases hvW : v ∈ W
      · rw [swapOn, ite_eq_left hvW]
        rcases hW.1 v hvW with h | h
        · rw [h, Equiv.swap_apply_left]
          exact ⟨fun hne => ⟨hvW, hne⟩, fun h => h.2⟩
        · rw [h, Equiv.swap_apply_right]
          exact ⟨fun hne => ⟨hvW, Ne.symm hne⟩, fun h => Ne.symm h.2⟩
      · rw [swapOn, ite_eq_right hvW]
        simp [hvW]
    simp only [closedStepB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true]
    refine ⟨a, a.isLt, b, b.isLt, ?_, ?_⟩
    · intro v hv0
      have hv1 : v < n := hv0
      have e1 := hs ⟨v, hv1⟩
      have e2 := ht ⟨v, hv1⟩
      simp only at e1 e2
      rw [← e1, ← e2]
      by_cases hcd : c ⟨v, hv1⟩ = d ⟨v, hv1⟩
      · simp [hcd]
      · obtain ⟨hvW, hab⟩ := (hchange _).1 hcd
        rw [hd' ⟨v, hv1⟩, swapOn, ite_eq_left hvW]
        rcases hW.1 _ hvW with h | h
        · simp [h, Equiv.swap_apply_left]
        · simp [h, Equiv.swap_apply_right]
    · intro e he
      obtain ⟨h1, h2, h12⟩ := hv e he
      obtain ⟨es1, es2, et1, et2⟩ := hend e he
      rw [es1, es2, et1, et2]
      set u : Fin n := ⟨e.1, h1⟩
      set w : Fin n := ⟨e.2, h2⟩
      have hadj : (graphOf n es).Adj u w := ⟨fun h => h12 (congrArg Fin.val h), Or.inl he⟩
      by_cases hboth : (c u = a ∨ c u = b) ∧ (c w = a ∨ c w = b)
      · have hab2 : (twoColour (graphOf n es) ⇑c a b).Adj u w := ⟨hadj, hboth.1, hboth.2⟩
        have huw : u ∈ W → w ∈ W := fun h => hW.2 u h w hab2
        have hwu : w ∈ W → u ∈ W := fun h => hW.2 w h u hab2.symm
        have hiff : (c u = d u) ↔ (c w = d w) := by
          rw [← not_iff_not, hchange u, hchange w]
          exact ⟨fun h => ⟨huw h.1, h.2⟩, fun h => ⟨hwu h.1, h.2⟩⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          Bool.beq_eq_decide_eq, decide_eq_true_eq]
        right
        simp only [Fin.val_inj]
        exact decide_eq_decide.mpr hiff
      · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq]
        left
        rw [not_and_or] at hboth
        rcases hboth with h | h
        · left
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          simp only [not_or] at h
          exact ⟨fun hc => h.1 (Fin.ext hc), fun hc => h.2 (Fin.ext hc)⟩
        · right
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          simp only [not_or] at h
          exact ⟨fun hc => h.1 (Fin.ext hc), fun hc => h.2 (Fin.ext hc)⟩

end KempeComplexity
