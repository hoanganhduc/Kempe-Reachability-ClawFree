import KempeClawFreeProofs.Protected.Source.Choice.TaitColouring

/-!
# Ordinary Legality and Protection in the Tait Preprocessing

As in `Protected/Source/TaitStates.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Protected.Source.Tait (QVertex qPort qInc qUp qNbr q_core)

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour) (P : PortPairing X χ)

@[simp] theorem decide_bool_true (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  cases b
  · exact decide_eq_false Bool.false_ne_true
  · exact decide_eq_true rfl

@[simp] theorem decide_bool_false (b : Bool) [Decidable (b = false)] : decide (b = false) = !b := by
  cases b
  · exact decide_eq_true rfl
  · exact decide_eq_false (Ne.symm Bool.false_ne_true)

def newState (y : (tGraph X χ P).Orientation) (g : Port X χ) : State
  | 0 => if g.2 then !(y (pathE X χ P g.1 true)) else y (oldE X χ P g.1.1)
  | 1 => if g.2 then y (pathE X χ P g.1 false) else !(y (pathE X χ P g.1 false))
  | 2 => !(y (portE X χ P g))

def coreState (y : (tGraph X χ P).Orientation) (c : P.Core) : QVertex → State
  | .L, 0 => y (portE X χ P (P.equiv.symm (c, true)))
  | .L, 1 => !(y (coreE X χ P c 0))
  | .L, 2 => y (coreE X χ P c 3)
  | .T, 0 => !(y (coreE X χ P c 4))
  | .T, 1 => y (coreE X χ P c 0)
  | .T, 2 => !(y (coreE X χ P c 1))
  | .R, 0 => y (portE X χ P (P.equiv.symm (c, false)))
  | .R, 1 => !(y (coreE X χ P c 2))
  | .R, 2 => y (coreE X χ P c 1)
  | .B, 0 => y (coreE X χ P c 4)
  | .B, 1 => y (coreE X χ P c 2)
  | .B, 2 => !(y (coreE X χ P c 3))

theorem localState_new (y : (tGraph X χ P).Orientation) (g : Port X χ) :
    (tGraph X χ P).localState y (newV X χ P g) = newState X χ P y g := by
  funext j
  rcases g with ⟨e, b⟩
  fin_cases j <;> cases b <;>
    simp [Graph.localState, Graph.edgeAt, Graph.endAt, tIncidence, tIncInv,
      newV, newState, oldE, pathE, portE]
  all_goals exact decide_bool_true _

theorem localState_core (y : (tGraph X χ P).Orientation) (c : P.Core) (q : QVertex) :
    (tGraph X χ P).localState y (coreV X χ P c q) = coreState X χ P y c q := by
  funext j
  cases q <;> fin_cases j <;>
    simp [Graph.localState, Graph.edgeAt, Graph.endAt, tIncidence, tIncInv,
      coreV, coreState, coreE, portE]
  all_goals exact decide_bool_true _

theorem coreState_opposite (y : (tGraph X χ P).Orientation) (c : P.Core)
    (q : QVertex) (j : Slot) (q' : QVertex) (h : qNbr q j = some q') :
    coreState X χ P y c q' j = !(coreState X χ P y c q j) := by
  cases q <;> fin_cases j <;> simp [qNbr] at h <;> subst q' <;> simp [coreState]

theorem core_ports_forced (y : (tGraph X χ P).Orientation) (hy : (tGraph X χ P).IsLegal y)
    (c : P.Core) (b : Bool) : y (portE X χ P (P.equiv.symm (c, b))) = true := by
  have hc : ∀ q, IsLegalState .and (coreState X χ P y c q) := by
    intro q
    have h := hy (coreV X χ P c q)
    change IsLegalState .and ((tGraph X χ P).localState y (coreV X χ P c q)) at h
    rwa [localState_core] at h
  have hp := q_core (coreState X χ P y c) (coreState_opposite X χ P y c) hc
  cases b
  · exact hp.2
  · exact hp.1

theorem port_forced (y : (tGraph X χ P).Orientation) (hy : (tGraph X χ P).IsLegal y)
    (g : Port X χ) : y (portE X χ P g) = true := by
  have h := core_ports_forced X χ P y hy (P.equiv g).1 (P.equiv g).2
  simpa using h

theorem last_implies_first (y : (tGraph X χ P).Orientation) (hy : (tGraph X χ P).IsLegal y)
    (e : MismatchEdge X χ) (he : y (pathE X χ P e true) = true) :
    y (oldE X χ P e.1) = true := by
  have hr := hy (newV X χ P (e, true))
  change IsLegalState .or ((tGraph X χ P).localState y (newV X χ P (e, true))) at hr
  rw [localState_new] at hr
  have hpR := port_forced X χ P y hy (e, true)
  have hm : y (pathE X χ P e false) = true := by
    simpa [IsLegalState, newState, he, hpR] using hr
  have hl := hy (newV X χ P (e, false))
  change IsLegalState .or ((tGraph X χ P).localState y (newV X χ P (e, false))) at hl
  rw [localState_new] at hl
  have hpL := port_forced X χ P y hy (e, false)
  simpa [IsLegalState, newState, hm, hpL] using hl

def down (y : (tGraph X χ P).Orientation) : X.Orientation := fun e => y (oldE X χ P e)

theorem down_dominates (y : (tGraph X χ P).Orientation) (hy : (tGraph X χ P).IsLegal y)
    (v : X.V) (j : Slot) (hin : (tGraph X χ P).localState y (oldV X χ P v) j = true) :
    X.localState (down X χ P y) v j = true := by
  rw [Graph.localState_eq_true_iff, t_edgeAt_old, t_endAt_old] at hin
  rw [Graph.localState_eq_true_iff]
  by_cases h : Mismatch X χ (X.edgeAt v j)
  · cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, down] using hin
    · have hlast : y (pathE X χ P ⟨X.edgeAt v j, h⟩ true) = true := by
        simpa [oldSlotEdge, h, hb] using hin
      have hfirst := last_implies_first X χ P y hy ⟨X.edgeAt v j, h⟩ hlast
      simpa [down, hb] using hfirst
  · simpa [oldSlotEdge, h, down] using hin

theorem down_isLegal (y : (tGraph X χ P).Orientation) (hy : (tGraph X χ P).IsLegal y) :
    X.IsLegal (down X χ P y) := by
  intro v
  exact KempeClawFreeProofs.Source.IsLegalState.mono (down_dominates X χ P y hy v) (hy (oldV X χ P v))

theorem protected_tGraph (hX : X.Protected) : (tGraph X χ P).Protected := by
  intro y hy v hv hboth
  rcases v with v | (g | ⟨c, q⟩)
  · exact hX _ (down_isLegal X χ P y hy) v hv
      ⟨down_dominates X χ P y hy v 0 hboth.1, down_dominates X χ P y hy v 2 hboth.2⟩
  · have hfalse := hboth.2
    change (tGraph X χ P).localState y (newV X χ P g) 2 = true at hfalse
    rw [localState_new] at hfalse
    have hp := port_forced X χ P y hy g
    simp [newState, hp] at hfalse
  · cases hv

end KempeClawFreeProofs.Protected.Source.TaitChoice
