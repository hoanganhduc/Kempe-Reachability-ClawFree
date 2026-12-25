import KempeClawFreeProofs.Protected.GateColouring

/-! # Residual Colors of the Canonical AND Gate -/

namespace KempeClawFreeProofs.Protected.Three

open KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Negator
open KempeClawFreeProofs.Source (State IsLegalState)

theorem andComp_residual_zero (β : State) (hβ : IsLegalState .and β) :
    andComp β (.inl 0) (residual (0 : Fin (3 - 2))) =
      if β 1 then (0 : Fin 3) else 2 := by
  have hvec : ![β 0, β 1, β 2] = β :=
    funext (KempeClawFreeProofs.Three.vec_apply β)
  have h : ∀ b0 b1 b2 : Bool, IsLegalState .and ![b0, b1, b2] →
      andComp ![b0, b1, b2] (.inl 0) (residual (0 : Fin (3 - 2))) =
        if b1 then (0 : Fin 3) else 2 := by
    unfold IsLegalState
    decide
  simpa only [hvec] using h (β 0) (β 1) (β 2) (by simpa only [hvec] using hβ)

theorem andComp_residual_one (β : State) (hβ : IsLegalState .and β) :
    andComp β (.inl 1) (residual (0 : Fin (3 - 2))) =
      if β 0 then (2 : Fin 3) else 1 := by
  have hvec : ![β 0, β 1, β 2] = β :=
    funext (KempeClawFreeProofs.Three.vec_apply β)
  have h : ∀ b0 b1 b2 : Bool, IsLegalState .and ![b0, b1, b2] →
      andComp ![b0, b1, b2] (.inl 1) (residual (0 : Fin (3 - 2))) =
        if b0 then (2 : Fin 3) else 1 := by
    unfold IsLegalState
    decide
  simpa only [hvec] using h (β 0) (β 1) (β 2) (by simpa only [hvec] using hβ)

theorem sigmaAnd_residual_zero (hk : 3 ≤ 3) (β : State)
    (hβ : IsLegalState .and β) :
    sigmaAnd hk β ((andNegEmb hk 0).emap (residual (0 : Fin (3 - 2)))) =
      if β 1 then (0 : Fin 3) else 2 := by
  have h := congrFun (andNeg_restrict_sigma hk β 0) (residual (0 : Fin (3 - 2)))
  exact h.trans (andComp_residual_zero β hβ)

theorem sigmaAnd_residual_one (hk : 3 ≤ 3) (β : State)
    (hβ : IsLegalState .and β) :
    sigmaAnd hk β ((andNegEmb hk 1).emap (residual (0 : Fin (3 - 2)))) =
      if β 0 then (2 : Fin 3) else 1 := by
  have h := congrFun (andNeg_restrict_sigma hk β 1) (residual (0 : Fin (3 - 2)))
  exact h.trans (andComp_residual_one β hβ)

end KempeClawFreeProofs.Protected.Three
