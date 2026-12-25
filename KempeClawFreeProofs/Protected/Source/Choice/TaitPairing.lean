import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.Choice.TaitColours

/-!
# Even Port Fibers and Their Color-Preserving Pairing

As in `Protected/Source/TaitPairing.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Source (Slot Colour)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour)

/-- A partition of a type into pairs `{a, partner a}` whose two elements have the same value under
`f`, with a side that tells the two elements of every pair apart. -/
structure EqualPairing {α β : Type} (f : α → β) where
  partner : α → α
  side : α → Bool
  partner_partner : ∀ a, partner (partner a) = a
  side_partner : ∀ a, side (partner a) = !side a
  map_partner : ∀ a, f (partner a) = f a

theorem EqualPairing.nonempty_of_even {α β : Type} [Finite α] (f : α → β)
    (h : ∀ b, Even (Nat.card {a // f a = b})) : Nonempty (EqualPairing f) := by
  classical
  let γ : β → Type := fun b => Fin (Nat.card {a // f a = b} / 2)
  have hk : ∀ b, Nat.card {a // f a = b} =
      Nat.card {a // f a = b} / 2 + Nat.card {a // f a = b} / 2 := by
    intro b
    have := Nat.two_mul_div_two_of_even (h b)
    omega
  obtain ⟨E, hE⟩ : ∃ E : α ≃ Σ b, γ b ⊕ γ b, ∀ a, (E a).1 = f a :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun b =>
      (Finite.equivFin _).trans ((finCongr (hk b)).trans finSumFinEquiv.symm)), fun _ => rfl⟩
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ : ∃ σ : (Σ b, γ b ⊕ γ b) → Σ b, γ b ⊕ γ b,
      (∀ s, σ (σ s) = s) ∧ (∀ s, (σ s).1 = s.1) ∧
        (∀ s, (σ s).2.isLeft = !s.2.isLeft) := by
    refine ⟨fun s => ⟨s.1, s.2.swap⟩, ?_, fun _ => rfl, ?_⟩
    · rintro ⟨b, x⟩
      simp
    · rintro ⟨b, x⟩
      cases x <;> rfl
  refine ⟨{ partner := fun a => E.symm (σ (E a))
            side := fun a => (E a).2.isLeft
            partner_partner := ?_
            side_partner := ?_
            map_partner := ?_ }⟩
  · intro a
    simp only [Equiv.apply_symm_apply, hσ1, Equiv.symm_apply_apply]
  · intro a
    show (E (E.symm (σ (E a)))).2.isLeft = !(E a).2.isLeft
    rw [Equiv.apply_symm_apply]
    exact hσ3 (E a)
  · intro a
    rw [← hE (E.symm _), Equiv.apply_symm_apply, hσ2, hE]

theorem free_parity (hloop : X.Loopless) (ζ : Colour) :
    Even (Nat.card {p : Port X χ // portColour X χ p = ζ}) := by
  classical
  let A := {p : X.E × Bool // incColour X χ p = ζ}
  let B := {p : X.V × Slot // colourAt X χ p.1 p.2 = ζ}
  have eAB : A ≃ B := X.incidence.subtypeEquiv (fun _ => Iff.rfl)
  have eBV : B ≃ X.V :=
    { toFun := fun p => p.1.1
      invFun := fun v => ⟨(v, (colourEquiv X χ hloop v).symm ζ),
        (colourEquiv X χ hloop v).apply_symm_apply ζ⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl
        ((colourEquiv X χ hloop p.1.1).symm_apply_eq.mpr p.2.symm))
      right_inv := fun _ => rfl }
  have hA : Nat.card A = Nat.card X.V := Nat.card_congr (eAB.trans eBV)
  have hsplit : Nat.card A = Nat.card {p : A // ¬Mismatch X χ p.1.1} +
      Nat.card {p : A // Mismatch X χ p.1.1} := by
    rw [← Nat.card_sum]
    simpa only [not_not] using Nat.card_congr (Equiv.sumCompl (fun p : A => ¬Mismatch X χ p.1.1)).symm
  have hmatched : Even (Nat.card {p : A // ¬Mismatch X χ p.1.1}) := by
    refine KempeClawFreeProofs.Source.Tait.even_card_of_involution
      (fun p => ⟨⟨(p.1.1.1, !p.1.1.2),
        (incColour_flip X χ p.2 p.1.1.2).trans p.1.2⟩, p.2⟩) ?_ ?_
    · intro p
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (Bool.not_not _)
    · intro p h
      have hb := congrArg (fun r : {p : A // ¬Mismatch X χ p.1.1} => r.1.1.2) h
      exact Bool.not_ne_self _ hb
  have hmismatch : Even (Nat.card {p : A // Mismatch X χ p.1.1}) := by
    have heven := even_card_vertex X
    rw [← hA, hsplit, Nat.even_add] at heven
    exact heven.mp hmatched
  have e : {p : Port X χ // portColour X χ p = ζ} ≃ {p : A // Mismatch X χ p.1.1} :=
    { toFun := fun p => ⟨⟨(p.1.1.1, !p.1.2), p.2⟩, p.1.1.2⟩
      invFun := fun p => ⟨(⟨p.1.1.1, p.2⟩, !p.1.1.2), by
        change incColour X χ (p.1.1.1, !!p.1.1.2) = ζ
        simpa using p.1.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext rfl) (Bool.not_not _))
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Bool.not_not _))) }
  rw [Nat.card_congr e]
  exact hmismatch

/-- Each core receives two ports of the same color, named by its Boolean side. -/
structure PortPairing where
  Core : Type
  [instFintype : Fintype Core]
  equiv : Port X χ ≃ (Core × Bool)
  same_colour : ∀ c, portColour X χ (equiv.symm (c, false)) =
    portColour X χ (equiv.symm (c, true))

attribute [instance] PortPairing.instFintype

namespace PortPairing

variable (P : EqualPairing (portColour X χ))

abbrev CoreOf := {p : Port X χ // P.side p = true}

noncomputable instance : Fintype (CoreOf X χ P) := Fintype.ofFinite _

noncomputable def coreOf (p : Port X χ) : CoreOf X χ P :=
  if h : P.side p = true then ⟨p, h⟩
  else ⟨P.partner p, by rw [P.side_partner]; cases hs : P.side p <;> simp_all⟩

noncomputable def toPair (p : Port X χ) : CoreOf X χ P × Bool := (coreOf X χ P p, P.side p)

def fromPair (p : CoreOf X χ P × Bool) : Port X χ :=
  if p.2 then p.1.1 else P.partner p.1.1

theorem left_inv : Function.LeftInverse (fromPair X χ P) (toPair X χ P) := by
  intro p
  by_cases h : P.side p = true
  · simp [toPair, fromPair, coreOf, h]
  · have hf : P.side p = false := Bool.eq_false_iff.mpr h
    simp [toPair, fromPair, coreOf, h, P.partner_partner]

theorem right_inv : Function.RightInverse (fromPair X χ P) (toPair X χ P) := by
  rintro ⟨c, b⟩
  have hc := c.2
  cases b
  · have hp : P.side (P.partner c.1) = false := by rw [P.side_partner, hc]; rfl
    apply Prod.ext
    · apply Subtype.ext
      simp [fromPair, toPair, coreOf, hp, P.partner_partner]
    · simp [fromPair, toPair, hp]
  · apply Prod.ext
    · apply Subtype.ext
      simp [fromPair, toPair, coreOf, hc]
    · simp [fromPair, toPair, hc]

noncomputable def ofPairing : PortPairing X χ where
  Core := CoreOf X χ P
  equiv := ⟨toPair X χ P, fromPair X χ P, left_inv X χ P, right_inv X χ P⟩
  same_colour c := P.map_partner c.1

end PortPairing

noncomputable def pairing (hloop : X.Loopless) : PortPairing X χ :=
  PortPairing.ofPairing X χ
    (EqualPairing.nonempty_of_even (portColour X χ) (free_parity X χ hloop)).some

namespace PortPairing

variable (P : PortPairing X χ)

noncomputable def colour (c : P.Core) : Colour := portColour X χ (P.equiv.symm (c, true))

theorem colour_pair (c : P.Core) (b : Bool) :
    portColour X χ (P.equiv.symm (c, b)) = colour X χ P c := by
  cases b
  · exact P.same_colour c
  · rfl

theorem card_core : Nat.card P.Core = Nat.card (MismatchEdge X χ) := by
  have h := Fintype.card_congr P.equiv
  simp only [Port, Fintype.card_prod, Fintype.card_bool] at h
  simp only [Nat.card_eq_fintype_card]
  omega

end PortPairing
end KempeClawFreeProofs.Protected.Source.TaitChoice
