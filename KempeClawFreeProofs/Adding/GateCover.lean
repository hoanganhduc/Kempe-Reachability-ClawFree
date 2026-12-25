import KempeClawFreeProofs.Adding.GlueCover
import KempeClawFreeProofs.Adding.ComponentCovers

/-!
# The Digon Cover of the OR Gate

`lem:reduct`(b) for the OR gate: the OR gate for `k` colors is a digon cover of the OR gate for
three colors. The gate is a glue of negators and a star (`Gates.orGate`), so the cover is glued from
the covers of the components (`DigonCover.ofGlue`), given a digon cover of the negator with the
expected behavior on its dangling edges (`NegIface`). The AND gate is treated in
`KempeClawFreeProofs.Protected.GateCover`.

* `pairCompat_of_pairData` checks the compatibility condition `PairCompat` pair by pair.
* `orGateCover` is the cover of the OR gate, and `orGateCover_slot` says that the slot edges of the
  gate lie over the slot edges of the gate for three colors.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates KempeClawFreeProofs.Negator KempeClawFreeProofs.Source

variable {k : ℕ}

/-! ## Compatibility Pair by Pair -/

/-- The edge of a glue carrying an edge of the family depends only on the edge of the family. -/
theorem emb_emap_congr {ι : Type} [Fintype ι] {A : ι → Multipole} (p : Pairing A) {x y : Edge A}
    (h : x = y) : (p.emb x.1).emap x.2 = (p.emb y.1).emap y.2 := by
  subst h; rfl

/-- `PairCompat` for pairings given by `PairData`, checked pair by pair: the two edges of every
pair of `P'` are not parallel, and they are both added with the same color, or both non-added and
over the two edges of a pair of `P`. -/
theorem pairCompat_of_pairData {ι J' J : Type} [Fintype ι] {A' A : ι → Multipole}
    (Dl : ∀ i, DigonCover (A' i) (A i) k) (P' : PairData A' J') (P : PairData A J)
    (h : ∀ j', ¬ (Dl (P'.d j').1).IsParallel (P'.d j').2 ∧
      ¬ (Dl (P'.r j').1).IsParallel (P'.r j').2 ∧
      (((Dl (P'.d j').1).IsAdded (P'.d j').2 ∧ (Dl (P'.r j').1).IsAdded (P'.r j').2 ∧
          (Dl (P'.d j').1).addedColour (P'.d j').2 = (Dl (P'.r j').1).addedColour (P'.r j').2) ∨
        (¬ (Dl (P'.d j').1).IsAdded (P'.d j').2 ∧ ¬ (Dl (P'.r j').1).IsAdded (P'.r j').2 ∧
          ∃ j, (⟨(P'.d j').1, (Dl (P'.d j').1).overEdge (P'.d j').2⟩ : Edge A) = P.d j ∧
            (⟨(P'.r j').1, (Dl (P'.r j').1).overEdge (P'.r j').2⟩ : Edge A) = P.r j))) :
    DigonCover.PairCompat Dl P'.toPairing P.toPairing := by
  intro e r hd
  obtain ⟨j', rfl, rfl⟩ := P'.drop_eq_some_iff.1 hd
  obtain ⟨hpd, hpr, hadd | ⟨had, har, j, hjd, hjr⟩⟩ := h j'
  · exact ⟨hpd, hpr, iff_of_true hadd.1 hadd.2.1, fun _ => hadd.2.2, fun h => absurd hadd.1 h⟩
  · refine ⟨hpd, hpr, iff_of_false had har, fun h => absurd h had, fun _ => ?_⟩
    rw [emb_emap_congr P.toPairing hjd, emb_emap_congr P.toPairing hjr]
    exact P.emb_emap_d j

/-! ## The Expected Behavior of a Negator Cover on the Dangling Edges -/

/-- A digon cover of the negator behaves as `lem:reduct`(b) says on the dangling edges: the four
connector edges and the residual edge `0` are over the same edges of `W_3`, and the residual edge
`m ≠ 0` is added with the color `m + 2`. -/
structure NegIface (hk : 3 ≤ k) (Dn : DigonCover (negator k) (negator 3) k) : Prop where
  inputA : ¬ Dn.IsAdded (inputA hk) ∧ ¬ Dn.IsParallel (inputA hk) ∧
    Dn.overEdge (inputA hk) = Negator.inputA (le_refl 3)
  inputB : ¬ Dn.IsAdded (inputB hk) ∧ ¬ Dn.IsParallel (inputB hk) ∧
    Dn.overEdge (inputB hk) = Negator.inputB (le_refl 3)
  outputC : ¬ Dn.IsAdded (outputC hk) ∧ ¬ Dn.IsParallel (outputC hk) ∧
    Dn.overEdge (outputC hk) = Negator.outputC (le_refl 3)
  outputD : ¬ Dn.IsAdded (outputD hk) ∧ ¬ Dn.IsParallel (outputD hk) ∧
    Dn.overEdge (outputD hk) = Negator.outputD (le_refl 3)
  residual_isAdded : ∀ m : Fin (k - 2), Dn.IsAdded (residual m) ↔ m.val ≠ 0
  residual_addedColour : ∀ m : Fin (k - 2), Dn.addedColour (residual m) = m.val + 2
  residual_isParallel : ∀ m : Fin (k - 2), ¬ Dn.IsParallel (residual m)
  residual_overEdge : ∀ m : Fin (k - 2), m.val = 0 →
    Dn.overEdge (residual m) = residual (⟨0, by norm_num⟩ : Fin (3 - 2))

namespace NegIface

variable {hk : 3 ≤ k} {Dn : DigonCover (negator k) (negator 3) k}

theorem input (hD : NegIface hk Dn) (b : Bool) : ¬ Dn.IsAdded (Gates.input hk b) ∧
    ¬ Dn.IsParallel (Gates.input hk b) ∧ Dn.overEdge (Gates.input hk b) = Gates.input (le_refl 3) b := by
  cases b
  · exact hD.inputA
  · exact hD.inputB

theorem output (hD : NegIface hk Dn) (b : Bool) : ¬ Dn.IsAdded (Gates.output hk b) ∧
    ¬ Dn.IsParallel (Gates.output hk b) ∧
    Dn.overEdge (Gates.output hk b) = Gates.output (le_refl 3) b := by
  cases b
  · exact hD.outputC
  · exact hD.outputD

end NegIface

/-! ## The OR Gate -/

section Or

variable (hk : 3 ≤ k) (Dn : DigonCover (negator k) (negator 3) k)

/-- The covers of the components of the OR gate. -/
def orCovers : ∀ i : OrIdx, DigonCover (orFamily k i) (orFamily 3 i) k
  | .inl _ => Dn
  | .inr _ => starCover hk

variable {hk Dn}

theorem orPairCompat (hD : NegIface hk Dn) :
    DigonCover.PairCompat (orCovers hk Dn) (orPairs hk).toPairing (orPairs (le_refl 3)).toPairing := by
  refine pairCompat_of_pairData _ _ _ ?_
  rintro (i | b)
  · refine ⟨hD.inputA.2.1, hD.inputB.2.1, Or.inr ⟨hD.inputA.1, hD.inputB.1, .inl i, ?_, ?_⟩⟩
    · show (⟨.inl i.succ, Dn.overEdge (inputA hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputA.2.2]; rfl
    · show (⟨.inl i.castSucc, Dn.overEdge (inputB hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputB.2.2]; rfl
  · cases b
    · refine ⟨fun h => h, hD.inputA.2.1, Or.inr ⟨fun h => h, hD.inputA.1, .inr false, rfl, ?_⟩⟩
      show (⟨.inl 0, Dn.overEdge (inputA hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputA.2.2]; rfl
    · refine ⟨fun h => h, hD.inputB.2.1, Or.inr ⟨fun h => h, hD.inputB.1, .inr true, rfl, ?_⟩⟩
      show (⟨.inl 2, Dn.overEdge (inputB hk)⟩ : Edge (orFamily 3)) = _
      rw [hD.inputB.2.2]; rfl

/-- **The digon cover of the OR gate.** -/
noncomputable def orGateCover (hD : NegIface hk Dn) :
    DigonCover (orGate hk) (orGate (le_refl 3)) k :=
  DigonCover.ofGlue (orPairCompat hD)

/-- The slot edges of the OR gate are over the slot edges of the OR gate for three colors. -/
theorem orGateCover_slot (hD : NegIface hk Dn) (j : Slot) (b : Bool) :
    ¬ (orGateCover hD).IsAdded (orSlot hk j b) ∧ ¬ (orGateCover hD).IsParallel (orSlot hk j b) ∧
      (orGateCover hD).overEdge (orSlot hk j b) = orSlot (le_refl 3) j b := by
  unfold orSlot orNegEmb orGateCover
  rw [DigonCover.ofGlue_isAdded, DigonCover.ofGlue_isParallel]
  refine ⟨(hD.output b).1, (hD.output b).2.1, ?_⟩
  rw [DigonCover.ofGlue_overEdge _ _ _ (hD.output b).1]
  show ((orPairs (le_refl 3)).toPairing.emb (.inl j)).emap (Dn.overEdge (output hk b)) = _
  rw [(hD.output b).2.2]

end Or

end KempeClawFreeProofs.Adding
