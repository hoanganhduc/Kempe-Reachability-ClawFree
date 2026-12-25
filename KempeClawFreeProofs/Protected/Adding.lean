import KempeClawFreeProofs.Protected.NetworkCover
import KempeClawFreeProofs.Protected.Canonical
import KempeClawFreeProofs.Adding.AddingColours

/-! # The All-Color Lift of the Protected Canonical Encoder -/

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network KempeClawFreeProofs.Protected.Projection
open KempeClawFreeProofs.Source (Slot)
open KempeClawFreeProofs.Adding (DigonCover NegIface)

variable {k : ℕ} {I : Network.Input} {hk : 3 ≤ k}
  {Dn : DigonCover (negator k) (negator 3) k}

theorem lift_slotEdge (hD : NegIface hk Dn) (c : (I.network (le_refl 3)).Edge → Fin 3)
    (z : I.X.V) (j : Slot) (b : Bool) :
    (networkCover hD).lift hk c (I.slotEdge hk z j b) =
      (c (I.slotEdge (le_refl 3) z j b)).castLE hk := by
  obtain ⟨ha, hp, ho⟩ := networkCover_slotEdge hD z j b
  rw [KempeClawFreeProofs.Adding.DigonCover.lift_of_not_added_not_parallel _ hk c ha hp, ho]

theorem slotBit_lift (hD : NegIface hk Dn) (c : (I.network (le_refl 3)).Edge → Fin 3)
    (z : I.X.V) (j : Slot) :
    slotBit hk (I.X.vertexType z) j ((I.gateEmb hk z).restrict ((networkCover hD).lift hk c)) =
      slotBit (le_refl 3) (I.X.vertexType z) j ((I.gateEmb (le_refl 3) z).restrict c) := by
  unfold slotBit
  simp only [Embedding.restrict_apply]
  change xor (decide ((networkCover hD).lift hk c (I.slotEdge hk z j false) =
      (networkCover hD).lift hk c (I.slotEdge hk z j true))) _ =
    xor (decide (c (I.slotEdge (le_refl 3) z j false) = c (I.slotEdge (le_refl 3) z j true))) _
  rw [lift_slotEdge, lift_slotEdge]
  congr 2
  exact propext (Fin.castLE_injective hk).eq_iff

theorem project_lift (hD : NegIface hk Dn) (c : (I.network (le_refl 3)).Edge → Fin 3) :
    project hk I ((networkCover hD).lift hk c) = project (le_refl 3) I c := by
  funext f
  unfold project
  rw [slotBit_lift]

noncomputable def cover (I : Network.Input) (hk : 3 ≤ k) :
    DigonCover (I.network hk) (I.network (le_refl 3)) k :=
  networkCover (KempeClawFreeProofs.Adding.negatorCover_negIface hk)

noncomputable def hat (I : Network.Input) (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) : (I.network hk).Edge → Fin k :=
  (cover I hk).lift hk (Three.canonical I (le_refl 3) τ x)

theorem hat_isColouring (I : Network.Input) (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (I.network hk).IsColouring k (hat I hk τ x) :=
  (cover I hk).isColouring_lift hk (Three.canonical_isColouring I (le_refl 3) τ x)

theorem project_hat (I : Network.Input) (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    project hk I (hat I hk τ x) = x.1 :=
  (project_lift (KempeClawFreeProofs.Adding.negatorCover_negIface hk)
    (Three.canonical I (le_refl 3) τ x)).trans (Three.project_canonical I (le_refl 3) τ x)

/-- If the canonical colorings of `x` and `y` with three colors are joined by moves, then so are
their lifts `hat`. -/
theorem lift_reachable (I : Network.Input) (hk : 3 ≤ k) (τ : I.X.TaitColouring)
    (x y : I.X.LegalConfiguration)
    (h : MoveEquiv (Three.canonical I (le_refl 3) τ x)
      (Three.canonical I (le_refl 3) τ y)) :
    MoveEquiv (hat I hk τ x) (hat I hk τ y) :=
  (cover I hk).moveEquiv_lift hk h

end KempeClawFreeProofs.Protected.Adding
