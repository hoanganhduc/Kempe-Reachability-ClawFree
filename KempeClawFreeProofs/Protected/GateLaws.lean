import KempeClawFreeProofs.Protected.Gates
import KempeClawFreeProofs.Projection

/-! # All-Color Laws of the Gates -/

namespace KempeClawFreeProofs.Protected.Gates

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Source Finset
open scoped Classical

variable {k : ℕ} (hk : 3 ≤ k)

/-- The star at `x_0` is attached to the edge `a(g_0)`. This theorem and the next three give the
attachments of the AND gate (`def:gates`). -/
theorem andStar0_input : (andStarEmb hk 0).emap (.inl false) =
    (andNegEmb hk 0).emap (inputA hk) := (andPairs hk).emb_emap_d (.inl 0)

theorem andStar1_output : (andStarEmb hk 1).emap (.inl false) =
    (andNegEmb hk 0).emap (outputD hk) := (andPairs hk).emb_emap_d (.inl 1)

theorem andStar2_input : (andStarEmb hk 2).emap (.inl false) =
    (andNegEmb hk 1).emap (inputB hk) := (andPairs hk).emb_emap_d (.inl 2)

theorem andStar1_residual (m : Fin (k - 2)) : (andStarEmb hk 1).emap (.inr m) =
    (andNegEmb hk 1).emap (residual m) := (andPairs hk).emb_emap_d (.inr m)

/-- The part of `lem:gate-laws`(b) that uses only the gate: if slot 0 is equal, then slot 1 is
unequal, and if slot 2 is unequal too, then slots 1 and 2 have the same two colors. The triangle
excludes the last case (`lem:triangle`). -/
theorem and_zero_law (col : (andGate hk).Edge → Fin k)
    (hcol : (andGate hk).IsColouring k col)
    (h0 : col (andSlot hk 0 false) = col (andSlot hk 0 true)) :
    col (andSlot hk 1 false) ≠ col (andSlot hk 1 true) ∧
      (col (andSlot hk 2 false) ≠ col (andSlot hk 2 true) →
        ({col (andSlot hk 1 false), col (andSlot hk 1 true)} : Finset (Fin k)) =
          {col (andSlot hk 2 false), col (andSlot hk 2 true)}) := by
  have hstar0 := KempeClawFreeProofs.Projection.starSlot_ne hcol (andStarEmb hk 0)
  rw [andStar0_input hk] at hstar0
  change col ((andNegEmb hk 0).emap (inputA hk)) ≠ col (andSlot hk 0 false) at hstar0
  rw [h0] at hstar0
  have hout : col ((andNegEmb hk 0).emap (outputC hk)) =
      col ((andNegEmb hk 0).emap (outputD hk)) := by
    by_contra h
    exact hstar0 ((law_a hk _ ((andNegEmb hk 0).isColouring_restrict hcol)).2 h)
  have hstar1 := KempeClawFreeProofs.Projection.starSlot_ne hcol (andStarEmb hk 1)
  rw [andStar1_output hk, ← hout] at hstar1
  have h1 : col (andSlot hk 1 false) ≠ col (andSlot hk 1 true) := hstar1.symm
  refine ⟨h1, fun h2 => ?_⟩
  let c1 := (andNegEmb hk 1).restrict col
  have hc1 : (negator k).IsColouring k c1 := (andNegEmb hk 1).isColouring_restrict hcol
  have hin1 : c1 (inputA hk) = c1 (inputB hk) := (law_a hk c1 hc1).2 h2
  apply Finset.ext
  intro x
  have hneg := (law_b hk c1 hc1).2 x
  rw [unequalConnector, ite_eq_left hin1] at hneg
  change (∃ m, col ((andNegEmb hk 1).emap (residual m)) = x) ↔
    x ≠ col (andSlot hk 2 false) ∧ x ≠ col (andSlot hk 2 true) at hneg
  have hs := KempeClawFreeProofs.Projection.exists_starResidual_colour_iff
    (andGate_isOfDegree hk) hcol (andStarEmb hk 1) x
  simp only [andStar1_residual hk] at hs
  rw [andStar1_output hk, ← hout] at hs
  change (∃ m, col ((andNegEmb hk 1).emap (residual m)) = x) ↔
    x ∉ ({col (andSlot hk 1 true), col (andSlot hk 1 false)} : Finset (Fin k)) at hs
  rw [hneg] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  tauto

theorem gateState_eq_slotBit (t : VertexType) (col : (gate hk t).Edge → Fin k) (j : Slot) :
    gateState hk t col j = slotBit hk t j col := rfl

/-- Reordering the first OR connector preserves its equality law. -/
theorem or_some_slot_equal (col : (gate hk .or).Edge → Fin k)
    (hcol : (gate hk .or).IsColouring k col) :
    ∃ j, col (slot hk .or j false) = col (slot hk .or j true) := by
  obtain ⟨j, hj⟩ := KempeClawFreeProofs.Projection.exists_orSlot_eq hk col hcol
  refine ⟨j, ?_⟩
  by_cases h : j = 0
  · simpa [slot, orCoord, h] using hj.symm
  · simpa [slot, orCoord, h] using hj

/-- Under a proper coloring, the gate represents a legal local state if there are pairwise distinct
sets `pi 0`, `pi 1` and `pi 2` of colors such that, for every slot `j` whose two edges have
different colors, these two colors form `pi j`. By `lem:triangle`, the color pairs at the triangle
have this property. -/
theorem gateState_isLegal (t : VertexType) (col : (gate hk t).Edge → Fin k)
    (hcol : (gate hk t).IsColouring k col) (pi : Slot → Finset (Fin k))
    (hdist : ∀ j j', j ≠ j' → pi j ≠ pi j')
    (hpi : ∀ j, col (slot hk t j false) ≠ col (slot hk t j true) →
      pi j = {col (slot hk t j false), col (slot hk t j true)}) :
    IsLegalState t (gateState hk t col) := by
  cases t
  · change gateState hk .and col 0 = true ∨
      (gateState hk .and col 1 = true ∧ gateState hk .and col 2 = true)
    cases h0 : gateState hk .and col 0
    · have heq : col (andSlot hk 0 false) = col (andSlot hk 0 true) := by
        by_contra hne
        have ht : slotBit hk .and 0 col = true :=
          (slotBit_eq_true_iff hk .and 0 col).2 (by simp [pBit, slot, hne])
        change gateState hk .and col 0 = true at ht
        rw [h0] at ht
        contradiction
      obtain ⟨h1, hpair⟩ := and_zero_law hk col hcol heq
      have h2 : col (andSlot hk 2 false) = col (andSlot hk 2 true) := by
        by_contra hne
        apply hdist 1 2 (by decide)
        rw [hpi 1 h1, hpi 2 hne]
        exact hpair hne
      refine Or.inr ⟨?_, ?_⟩
      · exact (slotBit_eq_true_iff hk .and 1 col).2 (by simp [pBit, slot, h1])
      · exact (slotBit_eq_true_iff hk .and 2 col).2 (by simp [pBit, slot, h2])
    · exact Or.inl rfl
  · obtain ⟨j, hj⟩ := or_some_slot_equal hk col hcol
    have hb : gateState hk .or col j = true :=
      (slotBit_eq_true_iff hk .or j col).2 (by simp [pBit, hj])
    fin_cases j
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)

end KempeClawFreeProofs.Protected.Gates
