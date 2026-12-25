import KempeClawFreeProofs.Protected.Canonical
import KempeClawFreeProofs.Protected.DirectPathModel

/-! # Canonical Component Changes Under One Source Reversal -/

namespace KempeClawFreeProofs.Protected.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Source (Slot State)
open KempeClawFreeProofs.Three (third third_third_left w3Colouring)

variable (I : Input) (hk : 3 ≤ 3)

theorem wireEmb_restrict_canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f)) :
    (I.wireEmb hk f i).restrict (canonical I hk τ x) = wireComp I τ x f i :=
  (I.netPairs hk).toPairing.restrict_colouring (netComp I hk τ x)
    (netComp_agree I hk τ x) (I.wire f i)

theorem triEmb_restrict_canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (z : I.X.V) : (I.triEmb hk z).restrict (canonical I hk τ x) = triComp I τ z :=
  (I.netPairs hk).toPairing.restrict_colouring (netComp I hk τ x)
    (netComp_agree I hk τ x) (I.triIdx z)

theorem edgeAt_ne_of_ne_ends (f : I.X.E) (v : I.X.V)
    (h0 : v ≠ I.endV f false) (h1 : v ≠ I.endV f true) (j : Slot) :
    I.X.edgeAt v j ≠ f := by
  intro he
  have h := I.X.endV_edgeAt_endAt v j
  rw [he] at h
  cases hb : I.X.endAt v j
  · rw [hb] at h
    exact h0 h.symm
  · rw [hb] at h
    exact h1 h.symm

theorem canonical_gate_eq_of_not_endpoint (τ : I.X.TaitColouring)
    (x y : I.X.LegalConfiguration) (f : I.X.E)
    (hfix : ∀ g, g ≠ f → y.1 g = x.1 g) (v : I.X.V)
    (h0 : v ≠ I.endV f false) (h1 : v ≠ I.endV f true) :
    (I.gateEmb hk v).restrict (canonical I hk τ x) =
      (I.gateEmb hk v).restrict (canonical I hk τ y) := by
  rw [gateEmb_restrict_canonical, gateEmb_restrict_canonical]
  have hs : I.X.localState x.1 v = I.X.localState y.1 v := by
    funext j
    exact (I.X.localState_eq_iff x.1 y.1 v j).2
      (hfix _ (edgeAt_ne_of_ne_ends I f v h0 h1 j)).symm
  rw [hs]

theorem wireComp_eq_of_unchanged (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration)
    (f : I.X.E) (h : x.1 f = y.1 f) (i : Fin (I.wireLength f)) :
    wireComp I τ x f i = wireComp I τ y f i := by
  have hs : I.X.localState x.1 (I.endV f false) (I.endSlot f false) =
      I.X.localState y.1 (I.endV f false) (I.endSlot f false) := by
    simp only [I.X.localState_end, h]
  unfold wireComp kappaSecond kappaEqual
  rw [hs]

theorem endpoint_transition (x y : I.X.LegalConfiguration) (f : I.X.E)
    (hchange : x.1 f ≠ y.1 f) (hfix : ∀ g, g ≠ f → y.1 g = x.1 g) (b : Bool) :
    DirectPaths.IsTransition (I.X.vertexType (I.endV f b)) (I.endSlot f b)
      (I.X.localState x.1 (I.endV f b)) (I.X.localState y.1 (I.endV f b)) := by
  refine ⟨allowed_localState I x _, allowed_localState I y _, ?_, ?_⟩
  · apply (I.X.localState_ne_iff x.1 y.1 _ _).2
    rw [I.edgeAt_endSlot]
    exact hchange
  · intro j hj
    apply (I.X.localState_eq_iff x.1 y.1 _ _).2
    apply (hfix _ ?_).symm
    intro he
    apply hj
    apply I.X.edgeAt_injective I.loopless (I.endV f b)
    exact he.trans (I.edgeAt_endSlot f b).symm

theorem kappaEqual_flip (x y : I.X.LegalConfiguration) (f : I.X.E)
    (hchange : x.1 f ≠ y.1 f) (i : Fin (I.wireLength f + 1)) :
    kappaEqual I y f i = !(kappaEqual I x f i) := by
  have hs : I.X.localState y.1 (I.endV f false) (I.endSlot f false) =
      !(I.X.localState x.1 (I.endV f false) (I.endSlot f false)) := by
    simp only [I.X.localState_end]
    cases hx : x.1 f <;> cases hy : y.1 f <;> simp_all
  unfold kappaEqual
  rw [hs]
  cases I.X.localState x.1 (I.endV f false) (I.endSlot f false) <;>
    cases pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) <;>
    cases decide (i.val % 2 = 1) <;> decide

theorem kappaSecond_flip (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration)
    (f : I.X.E) (hchange : x.1 f ≠ y.1 f) (i : Fin (I.wireLength f + 1)) :
    kappaSecond I τ y f i = third (τ f) (kappaSecond I τ x f i) := by
  have heq := kappaEqual_flip I x y f hchange i
  unfold kappaSecond
  rw [heq]
  cases h : kappaEqual I x f i <;> simp [third_third_left]

theorem wireComp_flip (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration)
    (f : I.X.E) (hchange : x.1 f ≠ y.1 f) (i : Fin (I.wireLength f)) :
    wireComp I τ y f i =
      w3Colouring (kappaFirst I τ f i.castSucc)
        (third (τ f) (kappaSecond I τ x f i.castSucc)) (kappaFirst I τ f i.succ)
        (third (τ f) (kappaSecond I τ x f i.succ)) := by
  unfold wireComp
  rw [kappaSecond_flip I τ x y f hchange, kappaSecond_flip I τ x y f hchange]

end KempeClawFreeProofs.Protected.Three
