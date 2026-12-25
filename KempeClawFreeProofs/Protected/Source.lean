import KempeClawFreeProofs.Source.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

/-!
# Constraint Logic with Distinct Edge Identities

An edge has two named incidences, including when both ends are the same vertex.
The incidence equivalence records the three slots at every vertex. Loops and
parallel edges are therefore representable; looplessness is a separate predicate.
Legality is ordinary AND/OR legality. Protection is a property of all legal
orientations, never an additional rule excluding states.
-/

namespace KempeClawFreeProofs.Protected.Source

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot State Colour slotWeight IsLegalState)

/- A finite cubic AND/OR multigraph with separately named edges and incidences. -/
export KempeClawFree.ProtectedSource (Graph)

namespace Graph
export KempeClawFree.ProtectedSource.Graph (mk)
export KempeClawFree.ProtectedSource.Graph (V)
export KempeClawFree.ProtectedSource.Graph (E)
export KempeClawFree.ProtectedSource.Graph (instFintypeV)
export KempeClawFree.ProtectedSource.Graph (instFintypeE)
export KempeClawFree.ProtectedSource.Graph (vertexType)
export KempeClawFree.ProtectedSource.Graph (incidence)
export KempeClawFree.ProtectedSource.Graph (weight_compatible)
end Graph



namespace Graph

variable (X : Graph)




/- The vertex incident with the named end of an edge. -/
export KempeClawFree.ProtectedSource.Graph (endV)

/- The slot occupied by the named end of an edge. -/
export KempeClawFree.ProtectedSource.Graph (endSlot)

/- The edge at a slot. Different slots may hold the same edge only at a loop. -/
export KempeClawFree.ProtectedSource.Graph (edgeAt)

/- Which of the two incidences occupies a slot. -/
export KempeClawFree.ProtectedSource.Graph (endAt)

theorem incidence_end (e : X.E) (b : Bool) :
    X.incidence (e, b) = (X.endV e b, X.endSlot e b) := rfl

@[simp] theorem edgeAt_endSlot (e : X.E) (b : Bool) :
    X.edgeAt (X.endV e b) (X.endSlot e b) = e :=
  congrArg Prod.fst (X.incidence.symm_apply_apply (e, b))

@[simp] theorem endAt_endSlot (e : X.E) (b : Bool) :
    X.endAt (X.endV e b) (X.endSlot e b) = b :=
  congrArg Prod.snd (X.incidence.symm_apply_apply (e, b))

@[simp] theorem endV_edgeAt_endAt (v : X.V) (j : Slot) :
    X.endV (X.edgeAt v j) (X.endAt v j) = v :=
  congrArg Prod.fst (X.incidence.apply_symm_apply (v, j))

@[simp] theorem endSlot_edgeAt_endAt (v : X.V) (j : Slot) :
    X.endSlot (X.edgeAt v j) (X.endAt v j) = j :=
  congrArg Prod.snd (X.incidence.apply_symm_apply (v, j))

/-- A vertex and slot determine the full named incidence. -/
theorem end_inj {e f : X.E} {b c : Bool}
    (hv : X.endV e b = X.endV f c) (hs : X.endSlot e b = X.endSlot f c) :
    e = f ∧ b = c := by
  have h : X.incidence (e, b) = X.incidence (f, c) := Prod.ext hv hs
  have h' := X.incidence.injective h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- Every vertex-slot pair is occupied by an incidence. -/
theorem exists_end (v : X.V) (j : Slot) :
    ∃ e b, X.endV e b = v ∧ X.endSlot e b = j :=
  ⟨X.edgeAt v j, X.endAt v j, X.endV_edgeAt_endAt v j,
    X.endSlot_edgeAt_endAt v j⟩

/- The source has no loops; this does not prohibit parallel edges. -/
export KempeClawFree.ProtectedSource.Graph (Loopless)

theorem endV_injective (hX : X.Loopless) (e : X.E) :
    Function.Injective (X.endV e) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (hX e h).elim
  · exact (hX e h.symm).elim
  · rfl

theorem edgeAt_injective (hX : X.Loopless) (v : X.V) :
    Function.Injective (X.edgeAt v) := by
  intro j l he
  have hv : X.endV (X.edgeAt v l) (X.endAt v j) =
      X.endV (X.edgeAt v l) (X.endAt v l) := by
    rw [← he, X.endV_edgeAt_endAt, he, X.endV_edgeAt_endAt]
  have hb := X.endV_injective hX (X.edgeAt v l) hv
  have hs := X.endSlot_edgeAt_endAt v j
  rw [he, hb, X.endSlot_edgeAt_endAt] at hs
  exact hs.symm

/-- The handshaking identity counts edges with multiplicity, including loops. -/
theorem two_mul_card_edge : 2 * Nat.card X.E = 3 * Nat.card X.V :=
  KempeClawFree.ProtectedSource.Graph.two_mul_card_edge X

/- The edge weight, read from either incidence. -/
export KempeClawFree.ProtectedSource.Graph (weight)

theorem weight_end (e : X.E) (b : Bool) :
    X.weight e = slotWeight (X.vertexType (X.endV e b)) (X.endSlot e b) := by
  cases b
  · rfl
  · exact X.weight_compatible e

@[simp] theorem weight_edgeAt (v : X.V) (j : Slot) :
    X.weight (X.edgeAt v j) = slotWeight (X.vertexType v) j := by
  rw [X.weight_end (X.edgeAt v j) (X.endAt v j), X.endV_edgeAt_endAt,
    X.endSlot_edgeAt_endAt]

/- The simple adjacency graph used only to state connectedness. -/
export KempeClawFree.ProtectedSource.Graph (underlying)

export KempeClawFree.ProtectedSource.Graph (Connected)

/- An orientation selects the head incidence of each separately named edge. -/
export KempeClawFree.ProtectedSource.Graph (Orientation)

export KempeClawFree.ProtectedSource.Graph (head)

/- The inward bits at a vertex. A loop contributes one true and one false bit. -/
export KempeClawFree.ProtectedSource.Graph (localState)

@[simp] theorem localState_eq_true_iff (x : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j = true ↔ x (X.edgeAt v j) = X.endAt v j := by
  simp [localState]

@[simp] theorem localState_end (x : X.Orientation) (e : X.E) (b : Bool) :
    X.localState x (X.endV e b) (X.endSlot e b) = decide (x e = b) := by
  simp [localState]

theorem localState_opposite (x : X.Orientation) (e : X.E) :
    X.localState x (X.endV e false) (X.endSlot e false) =
      !X.localState x (X.endV e true) (X.endSlot e true) := by
  rw [X.localState_end, X.localState_end]
  cases x e <;> decide

/- Ordinary weighted inflow, written as a sum over the three incidences. -/
export KempeClawFree.ProtectedSource.Graph (inflow)

/- Ordinary AND/OR legality, without a protection restriction. -/
export KempeClawFree.ProtectedSource.Graph (IsLegal)

/--
Ordinary legality is exactly the inflow threshold at every vertex.
-/
theorem isLegal_iff_inflow (x : X.Orientation) :
    X.IsLegal x ↔ ∀ v, 2 ≤ X.inflow x v := by
  unfold IsLegal inflow
  exact forall_congr' fun v =>
    (KempeClawFreeProofs.Source.two_le_sum_iff_legal (X.vertexType v) (X.localState x v)).symm

export KempeClawFree.ProtectedSource.Graph (LegalConfiguration)

/- Exactly one edge orientation is complemented; all other edges are fixed. -/
export KempeClawFree.ProtectedSource.Graph (IsLegalReversal)

export KempeClawFree.ProtectedSource.Graph (Reachable)

theorem IsLegalReversal.symm {x y : X.LegalConfiguration}
    (h : X.IsLegalReversal x y) : X.IsLegalReversal y x := by
  obtain ⟨e, he, hf⟩ := h
  refine ⟨e, ?_, fun f hfe => (hf f hfe).symm⟩
  rw [he, Bool.not_not]

theorem IsLegalReversal.changed {x y : X.LegalConfiguration}
    (h : X.IsLegalReversal x y) : ∃ e, y.1 e ≠ x.1 e ∧ ∀ f, f ≠ e → y.1 f = x.1 f := by
  obtain ⟨e, he, hf⟩ := h
  refine ⟨e, ?_, hf⟩
  rw [he]
  cases x.1 e <;> decide

theorem Reachable.refl (x : X.LegalConfiguration) : X.Reachable x x :=
  Relation.ReflTransGen.refl

theorem Reachable.trans {x y z : X.LegalConfiguration}
    (hxy : X.Reachable x y) (hyz : X.Reachable y z) : X.Reachable x z :=
  Relation.ReflTransGen.trans hxy hyz

theorem Reachable.symm {x y : X.LegalConfiguration}
    (hxy : X.Reachable x y) : X.Reachable y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hxy hyz ih =>
    exact (Relation.ReflTransGen.single (IsLegalReversal.symm X hyz)).trans ih

/- The designated OR incidences never both point inward in any ordinary legal state. -/

theorem protected_state (hX : X.Protected) (x : X.LegalConfiguration) (v : X.V)
    (hv : X.vertexType v = .or) :
    ¬ (X.localState x.1 v 0 = true ∧ X.localState x.1 v 2 = true) :=
  hX x.1 x.2 v hv

/- A supplied proper three-edge-coloring; parallel edges remain distinct. -/
export KempeClawFree.ProtectedSource.Graph (TaitColouring)

namespace TaitColouring
export KempeClawFree.ProtectedSource.Graph.TaitColouring (mk)
export KempeClawFree.ProtectedSource.Graph.TaitColouring (colour)
export KempeClawFree.ProtectedSource.Graph.TaitColouring (proper)
end TaitColouring

theorem tait_slot_injective (τ : X.TaitColouring) (v : X.V) :
    Function.Injective (fun j => τ (X.edgeAt v j)) := τ.proper v

theorem loopless_of_tait (τ : X.TaitColouring) : X.Loopless := by
  intro e he
  change X.endV e false = X.endV e true at he
  have hc : τ (X.edgeAt (X.endV e false) (X.endSlot e false)) =
      τ (X.edgeAt (X.endV e false) (X.endSlot e true)) := by
    rw [X.edgeAt_endSlot, he, X.edgeAt_endSlot]
  have hs := τ.proper (X.endV e false) hc
  have hb := (X.end_inj he hs).2
  exact Bool.false_ne_true hb

end Graph
end KempeClawFreeProofs.Protected.Source

namespace KempeClawFree.ProtectedSource.Graph
export KempeClawFreeProofs.Protected.Source.Graph
  (isLegal_iff_inflow protected_state tait_slot_injective loopless_of_tait)
namespace IsLegalReversal
export KempeClawFreeProofs.Protected.Source.Graph.IsLegalReversal (symm changed)
end IsLegalReversal
namespace Reachable
export KempeClawFreeProofs.Protected.Source.Graph.Reachable (refl trans symm)
end Reachable
end KempeClawFree.ProtectedSource.Graph
