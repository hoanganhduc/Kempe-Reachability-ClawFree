import KempeClawFreeProofs.Protected.GateCover
import KempeClawFreeProofs.Protected.Network

/-!
# The Digon Cover of the Network

`lem:reduct`(b) for the whole network: `F^k_X` is a digon cover of `F^3_X`. The network is the
glue of the gates, the triangles and the wire negators (`Network.Input.network`), so its cover is
glued from `gateCover`, `triangleCover` and a cover of the negator (`KempeClawFreeProofs.Adding.DigonCover.ofGlue`).

* `networkCover` is the cover.
* `networkCover_slotEdge`: the slot edges of `F^k_X` lie over the slot edges of `F^3_X`.
-/

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Adding (DigonCover NegIface triangleCover pairCompat_of_pairData)

variable {k : ℕ} (I : Network.Input) {hk : 3 ≤ k} {Dn : DigonCover (negator k) (negator 3) k}

/-- The covers of the components of the network. -/
noncomputable def netCovers (hD : NegIface hk Dn) :
    ∀ i : I.Idx, DigonCover (I.comp hk i) (I.comp (le_refl 3) i) k
  | .inl (.inl z) => gateCover hD (I.X.vertexType z)
  | .inl (.inr _) => triangleCover hk
  | .inr _ => Dn

variable {I}

theorem netPairCompat (hD : NegIface hk Dn) :
    KempeClawFreeProofs.Adding.DigonCover.PairCompat (netCovers I hD) (I.netPairs hk).toPairing
      (I.netPairs (le_refl 3)).toPairing := by
  refine pairCompat_of_pairData _ _ _ ?_
  rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
  · exact ⟨(hD.input b).2.1, (hD.output b).2.1, Or.inr ⟨(hD.input b).1, (hD.output b).1,
      ⟨f, .inl (i, b)⟩, Sigma.ext rfl (heq_of_eq (hD.input b).2.2),
      Sigma.ext rfl (heq_of_eq (hD.output b).2.2)⟩⟩
  · have hs := gateCover_slot hD (I.X.vertexType (I.endV f e)) (I.endSlot f e) b
    cases e
    · exact ⟨(hD.input b).2.1, hs.2.1, Or.inr ⟨(hD.input b).1, hs.1,
        ⟨f, .inr (.inl (false, b))⟩, Sigma.ext rfl (heq_of_eq (hD.input b).2.2),
        Sigma.ext rfl (heq_of_eq hs.2.2)⟩⟩
    · exact ⟨(hD.output b).2.1, hs.2.1, Or.inr ⟨(hD.output b).1, hs.1,
        ⟨f, .inr (.inl (true, b))⟩, Sigma.ext rfl (heq_of_eq (hD.output b).2.2),
        Sigma.ext rfl (heq_of_eq hs.2.2)⟩⟩
  · refine ⟨hD.residual_isParallel m, fun h => h, ?_⟩
    by_cases hm : m.val = 0
    · exact Or.inr ⟨fun h => ((hD.residual_isAdded m).1 h) hm, fun h => h hm,
        ⟨f, .inr (.inr (e, ⟨0, by norm_num⟩))⟩,
        Sigma.ext rfl (heq_of_eq (hD.residual_overEdge m hm)), rfl⟩
    · exact Or.inl ⟨(hD.residual_isAdded m).2 hm, hm, hD.residual_addedColour m⟩

/-- **The digon cover of the network** (`lem:reduct`(b)). -/
noncomputable def networkCover (hD : NegIface hk Dn) :
    DigonCover (I.network hk) (I.network (le_refl 3)) k :=
  KempeClawFreeProofs.Adding.DigonCover.ofGlue (netPairCompat hD)

/-- The slot edges of `F^k_X` lie over the slot edges of `F^3_X`. -/
theorem networkCover_slotEdge (hD : NegIface hk Dn) (z : I.X.V) (j : Slot) (b : Bool) :
    ¬ (networkCover hD).IsAdded (I.slotEdge hk z j b) ∧
      ¬ (networkCover hD).IsParallel (I.slotEdge hk z j b) ∧
      (networkCover hD).overEdge (I.slotEdge hk z j b) = I.slotEdge (le_refl 3) z j b := by
  have hs := gateCover_slot hD (I.X.vertexType z) j b
  unfold Input.slotEdge Input.gateEmb networkCover
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded, KempeClawFreeProofs.Adding.DigonCover.ofGlue_isParallel]
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_overEdge (netPairCompat hD) (I.gateIdx z) _ hs.1]
  exact congrArg ((I.netPairs (le_refl 3)).toPairing.emb (I.gateIdx z)).emap hs.2.2

end KempeClawFreeProofs.Protected.Adding
