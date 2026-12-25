import KempeClawFreeProofs.Protected.Gates
import KempeClawFreeProofs.Adding.GateCover

/-! # Digon Covers of the AND Gate and of the OR Gate with Slot 0 Reversed -/

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
open KempeClawFreeProofs.Source (Slot)
open KempeClawFreeProofs.Adding (DigonCover NegIface starCover triangleCover pairCompat_of_pairData)

variable {k : ℕ} (hk : 3 ≤ k) (Dn : DigonCover (negator k) (negator 3) k)

def andCovers : ∀ i : AndIdx, DigonCover (andFamily k i) (andFamily 3 i) k
  | .inl _ => Dn
  | .inr _ => starCover hk

variable {hk Dn}

theorem andPairCompat (hD : NegIface hk Dn) :
    KempeClawFreeProofs.Adding.DigonCover.PairCompat (andCovers hk Dn) (andPairs hk).toPairing
      (andPairs (le_refl 3)).toPairing := by
  refine pairCompat_of_pairData _ _ _ ?_
  rintro (j | m)
  · fin_cases j
    · refine ⟨fun h => h, hD.inputA.2.1,
        Or.inr ⟨fun h => h, hD.inputA.1, .inl 0, rfl, ?_⟩⟩
      show (⟨.inl 0, Dn.overEdge (inputA hk)⟩ : Edge (andFamily 3)) = _
      rw [hD.inputA.2.2]
      rfl
    · refine ⟨fun h => h, hD.outputD.2.1,
        Or.inr ⟨fun h => h, hD.outputD.1, .inl 1, rfl, ?_⟩⟩
      show (⟨.inl 0, Dn.overEdge (outputD hk)⟩ : Edge (andFamily 3)) = _
      rw [hD.outputD.2.2]
      rfl
    · refine ⟨fun h => h, hD.inputB.2.1,
        Or.inr ⟨fun h => h, hD.inputB.1, .inl 2, rfl, ?_⟩⟩
      show (⟨.inl 1, Dn.overEdge (inputB hk)⟩ : Edge (andFamily 3)) = _
      rw [hD.inputB.2.2]
      rfl
  · refine ⟨fun h => h, hD.residual_isParallel m, ?_⟩
    by_cases hm : m.val = 0
    · refine Or.inr ⟨fun h => h hm, fun h => ((hD.residual_isAdded m).1 h) hm,
        .inr ⟨0, by norm_num⟩, rfl, ?_⟩
      show (⟨.inl 1, Dn.overEdge (residual m)⟩ : Edge (andFamily 3)) = _
      rw [hD.residual_overEdge m hm]
      rfl
    · exact Or.inl ⟨hm, (hD.residual_isAdded m).2 hm, (hD.residual_addedColour m).symm⟩

noncomputable def andGateCover (hD : NegIface hk Dn) :
    DigonCover (andGate hk) (andGate (le_refl 3)) k :=
  KempeClawFreeProofs.Adding.DigonCover.ofGlue (andPairCompat hD)

theorem andGateCover_neg (hD : NegIface hk Dn) (i : Fin 2)
    (e : (negator k).Edge) (e3 : (negator 3).Edge)
    (ha : ¬ Dn.IsAdded e) (hp : ¬ Dn.IsParallel e) (ho : Dn.overEdge e = e3) :
    ¬ (andGateCover hD).IsAdded ((andNegEmb hk i).emap e) ∧
      ¬ (andGateCover hD).IsParallel ((andNegEmb hk i).emap e) ∧
      (andGateCover hD).overEdge ((andNegEmb hk i).emap e) =
        (andNegEmb (le_refl 3) i).emap e3 := by
  unfold andNegEmb andGateCover
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded, KempeClawFreeProofs.Adding.DigonCover.ofGlue_isParallel]
  refine ⟨ha, hp, ?_⟩
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_overEdge _ _ _ ha]
  exact congrArg ((andPairs (le_refl 3)).toPairing.emb (.inl i)).emap ho

theorem andGateCover_star (hD : NegIface hk Dn) (i : Fin 3) (b : Bool) :
    ¬ (andGateCover hD).IsAdded ((andStarEmb hk i).emap (.inl b)) ∧
      ¬ (andGateCover hD).IsParallel ((andStarEmb hk i).emap (.inl b)) ∧
      (andGateCover hD).overEdge ((andStarEmb hk i).emap (.inl b)) =
        (andStarEmb (le_refl 3) i).emap (.inl b) := by
  unfold andStarEmb andGateCover
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded, KempeClawFreeProofs.Adding.DigonCover.ofGlue_isParallel]
  refine ⟨fun h => h, fun h => h, ?_⟩
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_overEdge _ _ _ (fun h => h)]
  rfl

noncomputable def gateCover (hD : NegIface hk Dn) :
    ∀ t : VertexType, DigonCover (gate hk t) (gate (le_refl 3) t) k
  | .and => andGateCover hD
  | .or => KempeClawFreeProofs.Adding.orGateCover hD

theorem gateCover_slot (hD : NegIface hk Dn) (t : VertexType) (j : Slot) (b : Bool) :
    ¬ (gateCover hD t).IsAdded (slot hk t j b) ∧
      ¬ (gateCover hD t).IsParallel (slot hk t j b) ∧
      (gateCover hD t).overEdge (slot hk t j b) = slot (le_refl 3) t j b := by
  cases t
  · fin_cases j <;> cases b
    · exact andGateCover_star hD 0 true
    · exact andGateCover_neg hD 0 _ _ hD.inputB.1 hD.inputB.2.1 hD.inputB.2.2
    · exact andGateCover_star hD 1 true
    · exact andGateCover_neg hD 0 _ _ hD.outputC.1 hD.outputC.2.1 hD.outputC.2.2
    · exact andGateCover_neg hD 1 _ _ hD.outputC.1 hD.outputC.2.1 hD.outputC.2.2
    · exact andGateCover_neg hD 1 _ _ hD.outputD.1 hD.outputD.2.1 hD.outputD.2.2
  · exact KempeClawFreeProofs.Adding.orGateCover_slot hD j (orCoord j b)

end KempeClawFreeProofs.Protected.Adding
