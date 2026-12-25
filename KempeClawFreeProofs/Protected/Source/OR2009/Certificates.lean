import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.OR2009.Model
import Mathlib.Tactic.Tauto

/-! # Kernel-Checked Local Properties of the Protected OR Replacement -/

namespace KempeClawFreeProofs.Protected.Source.OR2009

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (IsLegalState)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def legalityFormula (β : Boundary) (x : Expanded) : Vertex → Prop :=
  ![(x 4 = false ∨ (x 0 = false ∧ x 2 = false)),
    (β 2 = true ∨ (x 0 = true ∧ x 1 = false)),
    (x 7 = false ∨ (x 1 = true ∧ x 3 = false)),
    (x 5 = false ∨ (x 2 = true ∧ x 9 = true)),
    (x 8 = false ∨ (x 3 = true ∧ x 10 = true)),
    (x 4 = true ∨ (x 6 = false ∨ x 5 = true)),
    (x 7 = true ∨ (x 6 = true ∨ x 8 = true)),
    (β 0 = true ∨ (x 9 = false ∧ x 16 = true)),
    (β 1 = true ∨ (x 10 = false ∧ x 17 = true)),
    (x 13 = true ∨ (x 12 = false ∨ x 11 = false)),
    (x 11 = true ∨ (x 14 = false ∧ x 16 = false)),
    (x 12 = true ∨ (x 15 = false ∧ x 17 = false)),
    (x 13 = false ∨ (x 14 = true ∧ x 15 = true))]

theorem legalityFormula_iff (β : Boundary) (x : Expanded) (v : Vertex) :
    IsLegalState (kind v) (localState β x v) ↔ legalityFormula β x v := by
  fin_cases v
  · change (decide (x 4 = false) = true ∨ (decide (x 0 = false) = true ∧ decide (x 2 = false) = true)) ↔ (x 4 = false ∨ (x 0 = false ∧ x 2 = false))
    simp only [decide_eq_true_eq]
  · change (β 2 = true ∨ (decide (x 0 = true) = true ∧ decide (x 1 = false) = true)) ↔ (β 2 = true ∨ (x 0 = true ∧ x 1 = false))
    simp only [decide_eq_true_eq]
  · change (decide (x 7 = false) = true ∨ (decide (x 1 = true) = true ∧ decide (x 3 = false) = true)) ↔ (x 7 = false ∨ (x 1 = true ∧ x 3 = false))
    simp only [decide_eq_true_eq]
  · change (decide (x 5 = false) = true ∨ (decide (x 2 = true) = true ∧ decide (x 9 = true) = true)) ↔ (x 5 = false ∨ (x 2 = true ∧ x 9 = true))
    simp only [decide_eq_true_eq]
  · change (decide (x 8 = false) = true ∨ (decide (x 3 = true) = true ∧ decide (x 10 = true) = true)) ↔ (x 8 = false ∨ (x 3 = true ∧ x 10 = true))
    simp only [decide_eq_true_eq]
  · change (decide (x 4 = true) = true ∨ (decide (x 6 = false) = true ∨ decide (x 5 = true) = true)) ↔ (x 4 = true ∨ (x 6 = false ∨ x 5 = true))
    simp only [decide_eq_true_eq]
  · change (decide (x 7 = true) = true ∨ (decide (x 6 = true) = true ∨ decide (x 8 = true) = true)) ↔ (x 7 = true ∨ (x 6 = true ∨ x 8 = true))
    simp only [decide_eq_true_eq]
  · change (β 0 = true ∨ (decide (x 9 = false) = true ∧ decide (x 16 = true) = true)) ↔ (β 0 = true ∨ (x 9 = false ∧ x 16 = true))
    simp only [decide_eq_true_eq]
  · change (β 1 = true ∨ (decide (x 10 = false) = true ∧ decide (x 17 = true) = true)) ↔ (β 1 = true ∨ (x 10 = false ∧ x 17 = true))
    simp only [decide_eq_true_eq]
  · change (decide (x 13 = true) = true ∨ (decide (x 12 = false) = true ∨ decide (x 11 = false) = true)) ↔ (x 13 = true ∨ (x 12 = false ∨ x 11 = false))
    simp only [decide_eq_true_eq]
  · change (decide (x 11 = true) = true ∨ (decide (x 14 = false) = true ∧ decide (x 16 = false) = true)) ↔ (x 11 = true ∨ (x 14 = false ∧ x 16 = false))
    simp only [decide_eq_true_eq]
  · change (decide (x 12 = true) = true ∨ (decide (x 15 = false) = true ∧ decide (x 17 = false) = true)) ↔ (x 12 = true ∨ (x 15 = false ∧ x 17 = false))
    simp only [decide_eq_true_eq]
  · change (decide (x 13 = false) = true ∨ (decide (x 14 = true) = true ∧ decide (x 15 = true) = true)) ↔ (x 13 = false ∨ (x 14 = true ∧ x 15 = true))
    simp only [decide_eq_true_eq]

/--
Proves part of Lemma 2.7 (`lem:protected-endpoint-completion`) of the paper.
The completion of an intermediate orientation is legal exactly when the intermediate orientation
is. The fixed converter supplies exactly one unit at each attachment.
-/
theorem complete_legal (β : Boundary) (x : Interior) :
    ExpandedLegal β (complete x) ↔ IntermediateLegal β x := by
  change (∀ v, IsLegalState (kind v) (localState β (complete x) v)) ↔ _
  simp only [legalityFormula_iff, Fin.forall_fin_succ]
  dsimp [legalityFormula, complete, IntermediateLegal]
  simp only [Fin.forall_fin_zero, and_true, or_true, true_or]

/--
Proves part of Lemma 2.7 (`lem:protected-endpoint-completion`) of the paper.
Every legal expanded orientation restricts to a legal intermediate orientation.
-/
theorem restrict_legal (β : Boundary) (x : Expanded) (h : ExpandedLegal β x) :
    IntermediateLegal β (restrict x) := by
  have h0 := (legalityFormula_iff β x 0).mp (h 0)
  have h1 := (legalityFormula_iff β x 1).mp (h 1)
  have h2 := (legalityFormula_iff β x 2).mp (h 2)
  have h3 := (legalityFormula_iff β x 3).mp (h 3)
  have h4 := (legalityFormula_iff β x 4).mp (h 4)
  have h5 := (legalityFormula_iff β x 5).mp (h 5)
  have h6 := (legalityFormula_iff β x 6).mp (h 6)
  have h7 := (legalityFormula_iff β x 7).mp (h 7)
  have h8 := (legalityFormula_iff β x 8).mp (h 8)
  exact ⟨h0, h1, h2, h3, h4, h5, h6,
    h7.imp_right And.left, h8.imp_right And.left⟩

/-- All outward ports are impossible under ordinary intermediate legality. -/
theorem intermediate_or (β : Boundary) (x : Interior) (h : IntermediateLegal β x) :
    IsLegalState .or β := by
  simp only [IntermediateLegal, IsLegalState] at *
  simp only [Bool.eq_false_iff] at h
  tauto

/-- The prescribed internal orientation works for every nonzero boundary. -/
theorem canonical_legal (β : Boundary) (h : IsLegalState .or β) :
    IntermediateLegal β (canonical β) := by
  have hh : ∀ b0 b1 b2 : Bool,
      IsLegalState .or ![b0, b1, b2] →
      IntermediateLegal ![b0, b1, b2] (canonical ![b0, b1, b2]) := by decide
  have heq : ![β 0, β 1, β 2] = β := by funext j; fin_cases j <;> rfl
  have H := hh (β 0) (β 1) (β 2)
  rw [heq] at H
  exact H h

theorem local_or_law (β : Boundary) :
    (∃ x, IntermediateLegal β x) ↔ IsLegalState .or β :=
  ⟨fun ⟨x, hx⟩ => intermediate_or β x hx, fun h => ⟨canonical β, canonical_legal β h⟩⟩

theorem expanded_or (β : Boundary) (x : Expanded) (h : ExpandedLegal β x) :
    IsLegalState .or β := intermediate_or β _ (restrict_legal β x h)

/-- Protection is derived for every ordinary legal expanded orientation. -/
theorem expanded_protected (β : Boundary) (x : Expanded) (h : ExpandedLegal β x)
    (v : Vertex) (hv : kind v = .or) :
    ¬ (localState β x v 0 = true ∧ localState β x v 2 = true) := by
  have h0 := (legalityFormula_iff β x 0).mp (h 0)
  have h2 := (legalityFormula_iff β x 2).mp (h 2)
  have h3 := (legalityFormula_iff β x 3).mp (h 3)
  have h4 := (legalityFormula_iff β x 4).mp (h 4)
  have h10 := (legalityFormula_iff β x 10).mp (h 10)
  have h12 := (legalityFormula_iff β x 12).mp (h 12)
  have hv' : v = uL ∨ v = uR ∨ v = t := by
    by_contra hn
    have hh : kind v = .and := ite_eq_right hn
    rw [hh] at hv
    cases hv
  dsimp [legalityFormula] at h0 h2 h3 h4 h10 h12
  simp only [Bool.eq_false_iff] at h0 h2 h3 h4 h10 h12
  rcases hv' with hv | hv | hv <;> subst v
  · change ¬ (decide (x 4 = true) = true ∧ decide (x 5 = true) = true)
    simp only [decide_eq_true_eq]
    tauto
  · change ¬ (decide (x 7 = true) = true ∧ decide (x 8 = true) = true)
    simp only [decide_eq_true_eq]
    tauto
  · change ¬ (decide (x 13 = true) = true ∧ decide (x 11 = false) = true)
    simp only [decide_eq_true_eq, Bool.eq_false_iff]
    tauto

/-- Keeping more exterior edges inward preserves intermediate legality. -/
theorem intermediate_mono {β γ : Boundary} {x : Interior}
    (hβγ : ∀ j, β j = true → γ j = true) (hx : IntermediateLegal β x) :
    IntermediateLegal γ x := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h0, h1.imp_left (hβγ 2), h2, h3, h4, h5, h6,
    h7.imp_left (hβγ 0), h8.imp_left (hβγ 1)⟩

theorem complete_step {x y : Interior} (h : InteriorStep x y) :
    ∃ e : InternalEdge, complete y e = !(complete x e) ∧
      ∀ f, f ≠ e → complete y f = complete x f := by
  obtain ⟨e, he, hf⟩ := h
  refine ⟨⟨e.1, by omega⟩, ?_, ?_⟩
  · simpa [complete, e.isLt] using he
  · intro f hfe
    by_cases h : f.1 < 11
    · simp only [complete, dite_eq_left h]
      apply hf
      intro h'
      exact hfe (Fin.ext (congrArg (fun q : CoreEdge => q.1) h'))
    · simp [complete, h]

end KempeClawFreeProofs.Protected.Source.OR2009
