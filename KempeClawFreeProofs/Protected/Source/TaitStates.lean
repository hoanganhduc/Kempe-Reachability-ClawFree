import KempeClawFreeProofs.Protected.Source.TaitColouring

/-! # Ordinary Legality and Protection in the Tait Preprocessing -/

namespace KempeClawFreeProofs.Protected.Source.Tait

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : Graph) (P : PortPairing X)

@[simp] theorem decide_bool_true (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  cases b
  · exact decide_eq_false Bool.false_ne_true
  · exact decide_eq_true rfl

@[simp] theorem decide_bool_false (b : Bool) [Decidable (b = false)] : decide (b = false) = !b := by
  cases b
  · exact decide_eq_true rfl
  · exact decide_eq_false (Ne.symm Bool.false_ne_true)

def newState (y : (tGraph X P).Orientation) (g : Port X) : State
  | 0 => if g.2 then !(y (pathE X P g.1 true)) else y (oldE X P g.1.1)
  | 1 => if g.2 then y (pathE X P g.1 false) else !(y (pathE X P g.1 false))
  | 2 => !(y (portE X P g))

def coreState (y : (tGraph X P).Orientation) (c : P.Core) : QVertex → State
  | .L, 0 => y (portE X P (P.equiv.symm (c, true)))
  | .L, 1 => !(y (coreE X P c 0))
  | .L, 2 => y (coreE X P c 3)
  | .T, 0 => !(y (coreE X P c 4))
  | .T, 1 => y (coreE X P c 0)
  | .T, 2 => !(y (coreE X P c 1))
  | .R, 0 => y (portE X P (P.equiv.symm (c, false)))
  | .R, 1 => !(y (coreE X P c 2))
  | .R, 2 => y (coreE X P c 1)
  | .B, 0 => y (coreE X P c 4)
  | .B, 1 => y (coreE X P c 2)
  | .B, 2 => !(y (coreE X P c 3))

theorem localState_new (y : (tGraph X P).Orientation) (g : Port X) :
    (tGraph X P).localState y (newV X P g) = newState X P y g := by
  funext j
  rcases g with ⟨e, b⟩
  fin_cases j <;> cases b <;>
    simp [Graph.localState, Graph.edgeAt, Graph.endAt, tIncidence, tIncInv,
      newV, newState, oldE, pathE, portE]
  all_goals exact decide_bool_true _

theorem localState_core (y : (tGraph X P).Orientation) (c : P.Core) (q : QVertex) :
    (tGraph X P).localState y (coreV X P c q) = coreState X P y c q := by
  funext j
  cases q <;> fin_cases j <;>
    simp [Graph.localState, Graph.edgeAt, Graph.endAt, tIncidence, tIncInv,
      coreV, coreState, coreE, portE]
  all_goals exact decide_bool_true _

theorem coreState_opposite (y : (tGraph X P).Orientation) (c : P.Core)
    (q : QVertex) (j : Slot) (q' : QVertex) (h : qNbr q j = some q') :
    coreState X P y c q' j = !(coreState X P y c q j) := by
  cases q <;> fin_cases j <;> simp [qNbr] at h <;> subst q' <;> simp [coreState]

theorem core_ports_forced (y : (tGraph X P).Orientation) (hy : (tGraph X P).IsLegal y)
    (c : P.Core) (b : Bool) : y (portE X P (P.equiv.symm (c, b))) = true := by
  have hc : ∀ q, IsLegalState .and (coreState X P y c q) := by
    intro q
    have h := hy (coreV X P c q)
    change IsLegalState .and ((tGraph X P).localState y (coreV X P c q)) at h
    rwa [localState_core] at h
  have hp := q_core (coreState X P y c) (coreState_opposite X P y c) hc
  cases b
  · exact hp.2
  · exact hp.1

theorem port_forced (y : (tGraph X P).Orientation) (hy : (tGraph X P).IsLegal y)
    (g : Port X) : y (portE X P g) = true := by
  have h := core_ports_forced X P y hy (P.equiv g).1 (P.equiv g).2
  simpa using h

theorem last_implies_first (y : (tGraph X P).Orientation) (hy : (tGraph X P).IsLegal y)
    (e : MismatchEdge X) (he : y (pathE X P e true) = true) :
    y (oldE X P e.1) = true := by
  have hr := hy (newV X P (e, true))
  change IsLegalState .or ((tGraph X P).localState y (newV X P (e, true))) at hr
  rw [localState_new] at hr
  have hpR := port_forced X P y hy (e, true)
  have hm : y (pathE X P e false) = true := by
    simpa [IsLegalState, newState, he, hpR] using hr
  have hl := hy (newV X P (e, false))
  change IsLegalState .or ((tGraph X P).localState y (newV X P (e, false))) at hl
  rw [localState_new] at hl
  have hpL := port_forced X P y hy (e, false)
  simpa [IsLegalState, newState, hm, hpL] using hl

def down (y : (tGraph X P).Orientation) : X.Orientation := fun e => y (oldE X P e)

theorem down_dominates (y : (tGraph X P).Orientation) (hy : (tGraph X P).IsLegal y)
    (v : X.V) (j : Slot) (hin : (tGraph X P).localState y (oldV X P v) j = true) :
    X.localState (down X P y) v j = true := by
  rw [Graph.localState_eq_true_iff, t_edgeAt_old, t_endAt_old] at hin
  rw [Graph.localState_eq_true_iff]
  by_cases h : Mismatch X (X.edgeAt v j)
  · cases hb : X.endAt v j
    · simpa [oldSlotEdge, h, hb, down] using hin
    · have hlast : y (pathE X P ⟨X.edgeAt v j, h⟩ true) = true := by
        simpa [oldSlotEdge, h, hb] using hin
      have hfirst := last_implies_first X P y hy ⟨X.edgeAt v j, h⟩ hlast
      simpa [down, hb] using hfirst
  · simpa [oldSlotEdge, h, down] using hin

theorem down_isLegal (y : (tGraph X P).Orientation) (hy : (tGraph X P).IsLegal y) :
    X.IsLegal (down X P y) := by
  intro v
  exact KempeClawFreeProofs.Source.IsLegalState.mono (down_dominates X P y hy v) (hy (oldV X P v))

theorem protected_tGraph (hX : X.Protected) : (tGraph X P).Protected := by
  intro y hy v hv hboth
  rcases v with v | (g | ⟨c, q⟩)
  · exact hX _ (down_isLegal X P y hy) v hv
      ⟨down_dominates X P y hy v 0 hboth.1, down_dominates X P y hy v 2 hboth.2⟩
  · have hfalse := hboth.2
    change (tGraph X P).localState y (newV X P g) 2 = true at hfalse
    rw [localState_new] at hfalse
    have hp := port_forced X P y hy g
    simp [newState, hp] at hfalse
  · cases hv

end KempeClawFreeProofs.Protected.Source.Tait
