import KempeClawFree.ProtectedGates
import KempeClawFreeProofs.Gates

/-!
# Gates for the Protected-Source Reduction

The OR gate is the one of `KempeClawFreeProofs.Gates`, with the two coordinates of slot zero
reversed. The AND gate is the glue of two negators and three stars, with the identifications of
`def:gates`.
-/

namespace KempeClawFreeProofs.Protected.Gates

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator
  KempeClawFreeProofs.Source KempeClawFreeProofs.Gates Finset

variable {k : ℕ}

export KempeClawFree.ProtectedGates.Protected.Gates (AndIdx)

export KempeClawFree.ProtectedGates.Protected.Gates (andFamily)

section AndGate

variable (hk : 3 ≤ k)

/- The star edges identified with negator edges in the AND gate. -/
export KempeClawFree.ProtectedGates.Protected.Gates (andDrop)

/- The negator edges naming the glued pairs. -/
export KempeClawFree.ProtectedGates.Protected.Gates (andName)

export KempeClawFree.ProtectedGates.Protected.Gates (andPairs)

export KempeClawFree.ProtectedGates.Protected.Gates (andGate)

export KempeClawFree.ProtectedGates.Protected.Gates (andNegEmb)

export KempeClawFree.ProtectedGates.Protected.Gates (andStarEmb)

/- Ordered slots `(s₀,b(g₀))`, `(s₁,c(g₀))`, `(c(g₁),d(g₁))`. -/
export KempeClawFree.ProtectedGates.Protected.Gates (andSlotEdge)

export KempeClawFree.ProtectedGates.Protected.Gates (andSlot)

export KempeClawFree.ProtectedGates.Protected.Gates (andResidual0)

export KempeClawFree.ProtectedGates.Protected.Gates (andDrop_ne_slot)

export KempeClawFree.ProtectedGates.Protected.Gates (andName_ne_slot)

export KempeClawFree.ProtectedGates.Protected.Gates (andSlot_val)

export KempeClawFree.ProtectedGates.Protected.Gates (isDangling_andSlot)

export KempeClawFree.ProtectedGates.Protected.Gates (andSlotEdge_inj)

export KempeClawFree.ProtectedGates.Protected.Gates (andSlot_inj)

theorem andDrop_ne_residual0 (m : Fin (k - 2)) (p : Fin 3 ⊕ Fin (k - 2)) :
    andDrop p ≠ ⟨.inr 0, .inr m⟩ := by
  rcases p with j | m'
  · fin_cases j <;> simp [andDrop, Sigma.mk.injEq]
  · simp [andDrop, Sigma.mk.injEq]


theorem andName_ne_residual0 (m : Fin (k - 2)) (p : Fin 3 ⊕ Fin (k - 2)) :
    andName hk p ≠ ⟨.inr 0, .inr m⟩ := by
  rcases p with j | m'
  · fin_cases j <;> simp [andName, Sigma.mk.injEq]
  · simp [andName, Sigma.mk.injEq]


theorem andResidual0_val (m : Fin (k - 2)) :
    (andResidual0 hk m).1 = ⟨.inr 0, .inr m⟩ :=
  (andPairs hk).emb_emap_val_of_not (andDrop_ne_residual0 m)


theorem isDangling_andResidual0 (m : Fin (k - 2)) :
    (andGate hk).IsDangling (andResidual0 hk m) :=
  (andPairs hk).isDangling_emb_emap (star_isDangling _)
    (andDrop_ne_residual0 m) (andName_ne_residual0 hk m)


theorem andResidual0_ne_slot (m : Fin (k - 2)) (j : Slot) (b : Bool) :
    andResidual0 hk m ≠ andSlot hk j b := by
  intro h
  have h' := congrArg Subtype.val h
  rw [andResidual0_val, andSlot_val] at h'
  fin_cases j <;> cases b <;> simp [andSlotEdge, Sigma.mk.injEq] at h'


theorem andGate_isOfDegree : (andGate hk).IsOfDegree k :=
  (andPairs hk).toPairing.isOfDegree fun i => by
    rcases i with j | j
    · exact Negator.isOfDegree hk
    · exact star_isOfDegree (by omega)


theorem card_vertex_andGate : Nat.card (andGate hk).Vertex = 16 * k - 31 := by
  rw [(andPairs hk).toPairing.card_vertex, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_three]
  change (Nat.card (negator k).Vertex + Nat.card (negator k).Vertex) +
    (Nat.card (KempeClawFreeProofs.Gates.star k).Vertex +
      Nat.card (KempeClawFreeProofs.Gates.star k).Vertex +
      Nat.card (KempeClawFreeProofs.Gates.star k).Vertex) = _
  rw [Negator.card_vertex hk, card_vertex_star]
  omega


theorem andGate_connected : Connected (andGate hk) := by
  refine (andPairs hk).toPairing.connected (fun i => ?_) ?_
  · rcases i with j | j
    · exact negator_connected hk
    · exact star_connected
  · have h0 := (andPairs hk).componentGraph_adj (.inl 0)
    have h1 := (andPairs hk).componentGraph_adj (.inl 1)
    have h2 := (andPairs hk).componentGraph_adj (.inl 2)
    have hr := (andPairs hk).componentGraph_adj (.inr ⟨0, by omega⟩)
    have key : ∀ i : AndIdx,
        (andPairs hk).toPairing.componentGraph.Reachable (.inl 0) i := by
      rintro (j | j)
      · fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact h1.symm.reachable.trans hr.reachable
      · fin_cases j
        · exact h0.symm.reachable
        · exact h1.symm.reachable
        · exact (h1.symm.reachable.trans hr.reachable).trans h2.symm.reachable
    exact (SimpleGraph.connected_iff _).2
      ⟨fun i i' => (key i).symm.trans (key i'), ⟨.inl 0⟩⟩


end AndGate

section Uniform

variable (hk : 3 ≤ k)

export KempeClawFree.ProtectedGates.Protected.Gates (orCoord)

export KempeClawFree.ProtectedGates.Protected.Gates (orCoord_injective)

export KempeClawFree.ProtectedGates.Protected.Gates (gate)

export KempeClawFree.ProtectedGates.Protected.Gates (slot)

export KempeClawFree.ProtectedGates.Protected.Gates (gateDangling)

theorem gate_isOfDegree (t : VertexType) : (gate hk t).IsOfDegree k := by
  cases t
  · exact andGate_isOfDegree hk
  · exact KempeClawFreeProofs.Gates.orGate_isOfDegree hk


theorem gate_connected (t : VertexType) : Connected (gate hk t) := by
  cases t
  · exact andGate_connected hk
  · exact KempeClawFreeProofs.Gates.orGate_connected hk


theorem card_vertex_gate_le (t : VertexType) : Nat.card (gate hk t).Vertex ≤ 24 * k - 50 := by
  cases t
  · rw [show gate hk .and = andGate hk from rfl, card_vertex_andGate hk]
    omega
  · exact (KempeClawFreeProofs.Gates.card_vertex_orGate hk).le


export KempeClawFree.ProtectedGates.Protected.Gates (isDangling_slot)

export KempeClawFree.ProtectedGates.Protected.Gates (slot_inj)

theorem isDangling_gateDangling (t : VertexType) :
    (gate hk t).IsDangling (gateDangling hk t) := by
  cases t
  · exact isDangling_andResidual0 hk _
  · exact KempeClawFreeProofs.Gates.isDangling_orResidualT hk _


theorem gateDangling_ne_slot (t : VertexType) (j : Slot) (b : Bool) :
    gateDangling hk t ≠ slot hk t j b := by
  cases t
  · exact andResidual0_ne_slot hk _ j b
  · exact KempeClawFreeProofs.Gates.orResidualT_ne_orSlot hk _ j (orCoord j b)


export KempeClawFree.ProtectedGates.Protected.Gates (pBit)

export KempeClawFree.ProtectedGates.Protected.Gates (gamma)

theorem gamma_ne (t : VertexType) (j : Slot) : gamma t j ≠ j := by
  cases t <;> fin_cases j <;> decide


export KempeClawFree.ProtectedGates.Protected.Gates (slotBit)

export KempeClawFree.ProtectedGates.Protected.Gates (gateState)

theorem slotBit_eq_true_iff (t : VertexType) (j : Slot) (c : (gate hk t).Edge → Fin k) :
    slotBit hk t j c = true ↔
      ((c (slot hk t j false) = c (slot hk t j true)) ↔ pBit t j = false) := by
  unfold slotBit
  cases h : pBit t j <;> cases hc : decide (c (slot hk t j false) = c (slot hk t j true)) <;>
    simp_all


end Uniform

end KempeClawFreeProofs.Protected.Gates

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.ProtectedGates.Protected.Gates
export KempeClawFreeProofs.Protected.Gates (andDrop_ne_residual0 andName_ne_residual0 andResidual0_val isDangling_andResidual0 andResidual0_ne_slot andGate_isOfDegree card_vertex_andGate andGate_connected gate_isOfDegree gate_connected card_vertex_gate_le isDangling_gateDangling gateDangling_ne_slot gamma_ne slotBit_eq_true_iff)
end KempeClawFree.ProtectedGates.Protected.Gates
