import KempeClawFreeProofs.Protected.DirectPaths
import KempeClawFreeProofs.Protected.CanonicalMoves
import KempeClawFreeProofs.Protected.WirePaths
import KempeClawFreeProofs.Protected.Palette

/-!
# Exact One-Move Simulation

The changed edge set is pair-related and closed because both canonical endpoints
are proper. Explicit gate and wire chains show that every changed edge connects
to the second edge of the first connector of the active wire. This proves one
`IsMove`, rather than only reachability by exchanges on closed sets.
-/

namespace KempeClawFreeProofs.Protected.Simulation

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Protected.Network
  KempeClawFreeProofs.Protected.Three KempeClawFreeProofs.Protected.ChainTools
  KempeClawFreeProofs.Protected.DirectPaths
open KempeClawFreeProofs.Gates (input output)

variable (I : Input) (hk : 3 ≤ 3) (τ : I.X.TaitColouring)
  (x y : I.X.LegalConfiguration) (f : I.X.E)
  (hchange : x.1 f ≠ y.1 f) (hfix : ∀ g, g ≠ f → y.1 g = x.1 g)

include hchange hfix in
private theorem gate_data (b : Bool) :
    PRelated (pairLeft (τ f)) (pairRight (τ f))
      ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ x))
      ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ y)) ∧
    IsChain ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ x))
      (pairLeft (τ f)) (pairRight (τ f))
      (difference ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ x))
        ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ y))) ∧
    slot hk (I.X.vertexType (I.endV f b)) (I.endSlot f b) true ∈
      difference ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ x))
        ((I.gateEmb hk (I.endV f b)).restrict (canonical I hk τ y)) := by
  have hr := gateRoute_of_transition _ _ _ _ (endpoint_transition I x y f hchange hfix b)
  let σ := tauZPerm I τ (I.endV f b)
  have hm : σ (I.endSlot f b) = τ f := tauZ_endSlot I τ f b
  have hp := Palette.related_permute σ (I.endSlot f b) _ _ hr.related
  have hc := Palette.chain_permute σ (I.endSlot f b) _ _ hr.chain
  rw [hm] at hp hc
  rw [gateEmb_restrict_canonical, gateEmb_restrict_canonical]
  refine ⟨hp, hc, ?_⟩
  change slot hk (I.X.vertexType (I.endV f b)) (I.endSlot f b) true ∈
    difference (σ ∘ sigma hk (I.X.vertexType (I.endV f b)) (I.X.localState x.1 (I.endV f b)))
      (σ ∘ sigma hk (I.X.vertexType (I.endV f b)) (I.X.localState y.1 (I.endV f b)))
  rw [Palette.difference_permute]
  exact (hr.slots (I.endSlot f b) true).2 ⟨rfl, rfl⟩

include hchange in
private theorem wire_data (i : Fin (I.wireLength f)) :
    PRelated (pairLeft (τ f)) (pairRight (τ f))
      ((I.wireEmb hk f i).restrict (canonical I hk τ x))
      ((I.wireEmb hk f i).restrict (canonical I hk τ y)) ∧
    IsChain ((I.wireEmb hk f i).restrict (canonical I hk τ x))
      (pairLeft (τ f)) (pairRight (τ f))
      (difference ((I.wireEmb hk f i).restrict (canonical I hk τ x))
        ((I.wireEmb hk f i).restrict (canonical I hk τ y))) ∧
    inputB hk ∈ difference ((I.wireEmb hk f i).restrict (canonical I hk τ x))
      ((I.wireEmb hk f i).restrict (canonical I hk τ y)) ∧
    outputD hk ∈ difference ((I.wireEmb hk f i).restrict (canonical I hk τ x))
      ((I.wireEmb hk f i).restrict (canonical I hk τ y)) := by
  rw [wireEmb_restrict_canonical, wireEmb_restrict_canonical,
    wireComp_flip I τ x y f hchange]
  have hD : WirePaths.Data (τ f) (kappaFirst I τ f i.castSucc)
      (kappaSecond I τ x f i.castSucc) (kappaFirst I τ f i.succ)
      (kappaSecond I τ x f i.succ) :=
    ⟨kappaFirst_ne_tau I τ f i.castSucc, kappaSecond_ne_tau I τ x f i.castSucc,
      kappaFirst_ne_tau I τ f i.succ, kappaSecond_ne_tau I τ x f i.succ,
      wireComp_isColouring_aux I τ x f i⟩
  exact ⟨WirePaths.related _ _ _ _ _ hD, WirePaths.chain _ _ _ _ _ hD,
    WirePaths.input_changed _ _ _ _ _ hD, WirePaths.output_changed _ _ _ _ _ hD⟩

include hchange hfix in
private theorem canonical_related :
    PRelated (pairLeft (τ f)) (pairRight (τ f)) (canonical I hk τ x) (canonical I hk τ y) := by
  intro e
  obtain ⟨i, e, rfl⟩ := (I.netPairs hk).toPairing.exists_emb_emap_eq e
  rcases i with (z | z) | ⟨g, i⟩
  · by_cases hz0 : z = I.endV f false
    · subst z
      exact (gate_data I hk τ x y f hchange hfix false).1 e
    · by_cases hz1 : z = I.endV f true
      · subst z
        exact (gate_data I hk τ x y f hchange hfix true).1 e
      · exact Or.inl (congrFun
          (canonical_gate_eq_of_not_endpoint I hk τ x y f hfix z hz0 hz1) e).symm
  · left
    change (I.triEmb hk z).restrict (canonical I hk τ y) e =
      (I.triEmb hk z).restrict (canonical I hk τ x) e
    rw [triEmb_restrict_canonical, triEmb_restrict_canonical]
  · by_cases hg : g = f
    · subst g
      exact (wire_data I hk τ x y f hchange i).1 e
    · left
      change (I.wireEmb hk g i).restrict (canonical I hk τ y) e =
        (I.wireEmb hk g i).restrict (canonical I hk τ x) e
      rw [wireEmb_restrict_canonical, wireEmb_restrict_canonical]
      exact congrFun (wireComp_eq_of_unchanged I τ y x g (hfix g hg) i) e

include hchange in
/-- Every second connector edge of the active wire is joined to its first one. -/
private theorem connector_reachable (n : ℕ) (hn : n ≤ I.wireLength f) :
    (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
      (I.connector hk f ⟨0, by omega⟩ true) (I.connector hk f ⟨n, by omega⟩ true) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    have hi : n < I.wireLength f := by omega
    let i : Fin (I.wireLength f) := ⟨n, hi⟩
    have hd := wire_data I hk τ x y f hchange i
    have hr := KempeClawFreeProofs.Cut.reachable_image (I.wireEmb hk f i)
      hd.2.1 hd.2.2.1 hd.2.2.2
    change (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
      ((I.wireEmb hk f i).emap (input hk true)) ((I.wireEmb hk f i).emap (output hk true)) at hr
    rw [I.wireEmb_emap_input, I.wireEmb_emap_output] at hr
    exact (ih (by omega)).trans hr

include hchange hfix in
/-- The changed set is connected through the active wire, including with parallel source edges. -/
private theorem changed_reachable (e : (I.network hk).Edge)
    (he : e ∈ difference (canonical I hk τ x) (canonical I hk τ y)) :
    (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
      (I.connector hk f ⟨0, by omega⟩ true) e := by
  obtain ⟨i, e, rfl⟩ := (I.netPairs hk).toPairing.exists_emb_emap_eq e
  rcases i with (z | z) | ⟨g, i⟩
  · by_cases hz0 : z = I.endV f false
    · subst z
      have hd := gate_data I hk τ x y f hchange hfix false
      have hr := KempeClawFreeProofs.Cut.reachable_image (I.gateEmb hk (I.endV f false))
        hd.2.1 hd.2.2 he
      change (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
        (I.slotEdge hk (I.endV f false) (I.endSlot f false) true)
        ((I.gateEmb hk (I.endV f false)).emap e) at hr
      rw [← I.connector_zero hk f true] at hr
      exact hr
    · by_cases hz1 : z = I.endV f true
      · subst z
        have hd := gate_data I hk τ x y f hchange hfix true
        have hr := KempeClawFreeProofs.Cut.reachable_image (I.gateEmb hk (I.endV f true))
          hd.2.1 hd.2.2 he
        change (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
          (I.slotEdge hk (I.endV f true) (I.endSlot f true) true)
          ((I.gateEmb hk (I.endV f true)).emap e) at hr
        rw [← I.connector_last hk f true] at hr
        exact (connector_reachable I hk τ x y f hchange (I.wireLength f) le_rfl).trans hr
      · exact (he (congrFun
          (canonical_gate_eq_of_not_endpoint I hk τ x y f hfix z hz0 hz1) e)).elim
  · exfalso
    apply he
    change (I.triEmb hk z).restrict (canonical I hk τ x) e =
      (I.triEmb hk z).restrict (canonical I hk τ y) e
    rw [triEmb_restrict_canonical, triEmb_restrict_canonical]
  · by_cases hg : g = f
    · subst g
      have hd := wire_data I hk τ x y f hchange i
      have hr := KempeClawFreeProofs.Cut.reachable_image (I.wireEmb hk f i) hd.2.1 hd.2.2.1 he
      change (twoColourGraph (canonical I hk τ x) (pairLeft (τ f)) (pairRight (τ f))).Reachable
        ((I.wireEmb hk f i).emap (input hk true)) ((I.wireEmb hk f i).emap e) at hr
      rw [I.wireEmb_emap_input] at hr
      exact (connector_reachable I hk τ x y f hchange i.val (Nat.le_of_lt i.isLt)).trans hr
    · exfalso
      apply he
      change (I.wireEmb hk g i).restrict (canonical I hk τ x) e =
        (I.wireEmb hk g i).restrict (canonical I hk τ y) e
      rw [wireEmb_restrict_canonical, wireEmb_restrict_canonical]
      exact congrFun (wireComp_eq_of_unchanged I τ x y g (hfix g hg).symm i) e

/-- One legal source reversal is exactly one whole-chain Kempe move. -/
theorem simulation_step (hxy : I.X.IsLegalReversal x y) :
    IsMove (canonical I hk τ x) (canonical I hk τ y) := by
  obtain ⟨f, hflip, hfix⟩ := hxy
  have hchange : x.1 f ≠ y.1 f := by
    rw [hflip]
    cases x.1 f <;> decide
  have hs := (gate_data I hk τ x y f hchange hfix false).2.2
  change canonical I hk τ x (I.slotEdge hk (I.endV f false) (I.endSlot f false) true) ≠
    canonical I hk τ y (I.slotEdge hk (I.endV f false) (I.endSlot f false) true) at hs
  rw [← I.connector_zero hk f true] at hs
  exact isMove_of_connected_difference (pair_ne (τ f))
    (canonical_isColouring I hk τ x) (canonical_isColouring I hk τ y)
    (canonical_related I hk τ x y f hchange hfix) hs
    (changed_reachable I hk τ x y f hchange hfix)

/-- The exact-step theorem supplies the ordinary forward reachability statement. -/
theorem simulation_reachable (hxy : I.X.Reachable x y) :
    MoveEquiv (canonical I hk τ x) (canonical I hk τ y) := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail (simulation_step I hk τ _ _ hstep)

end KempeClawFreeProofs.Protected.Simulation
