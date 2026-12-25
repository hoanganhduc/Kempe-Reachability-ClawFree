import KempeClawFree.ProtectedNetworks
import KempeClawFreeProofs.Protected.Gates
import KempeClawFreeProofs.Protected.Source

/-!
# The Network of a Protected Source

This module applies the gluing of multipoles to the gates of
`KempeClawFreeProofs.Protected.Gates` and to a source whose edges have names, so that
distinct parallel source edges index distinct wires.
The two end negators remain distinct when the wire length is two.
-/

namespace KempeClawFreeProofs.Protected.Network

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)

/- The source conditions needed by the protected network and its endpoint encoder. -/
export KempeClawFree.ProtectedNetworks.Protected.Network (Input)
namespace Input
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (X casesOn ctorIdx isProtected loopless mk noConfusion noConfusionType rec recOn)
end Input

namespace Input

variable (I : Input)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (endV)
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (endSlot)

theorem endV_injective (f : I.X.E) : Function.Injective (I.endV f) :=
  I.X.endV_injective I.loopless f


theorem edgeAt_endSlot (f : I.X.E) (b : Bool) :
    I.X.edgeAt (I.endV f b) (I.endSlot f b) = f := I.X.edgeAt_endSlot f b


export KempeClawFree.ProtectedNetworks.Protected.Network.Input (end_inj)

theorem exists_end (v : I.X.V) (j : Slot) :
    ∃ f b, I.endV f b = v ∧ I.endSlot f b = j := I.X.exists_end v j

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (exists_end)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)

theorem two_mul_card_edge : 2 * Nat.card I.X.E = 3 * Nat.card I.X.V :=
  I.X.two_mul_card_edge

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (two_mul_card_edge)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)

/-! ### The Wires -/

/- The number `q_f` of negators on the wire of `f` (`def:network`): `3` if the bits `p` at the
two ends of `f` agree, and `2` otherwise. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wireLength)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (two_le_wireLength)

theorem wireLength_le_three (f : I.X.E) : I.wireLength f ≤ 3 := by
  unfold wireLength
  split_ifs <;> omega

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (wireLength_le_three)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)

/- The end negator of the wire of `f` at the end `e`: `w_0` at the first end and `w_{q_f - 1}`
at the second end. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (endNeg)

/-! ### The Components -/

/- The components of the network (`def:network`): the gate of every vertex `z`
(`Sum.inl (Sum.inl z)`), the triangle of every vertex `z` (`Sum.inl (Sum.inr z)`), and the
negators `w_i` of the wire of every edge `f` (`Sum.inr ⟨f, i⟩`). -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (Idx)

/- The component index of the gate at `z`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (gateIdx)

/- The component index of the triangle at `z`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (triIdx)

/- The component index of the negator `w_i` of the wire of `f`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wire)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wire_fst)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wire_snd)

/- The pairs of the wire of `f` (`def:network`): `Sum.inl (i, b)` identifies the output
connector of `w_i` with the input connector of `w_{i+1}` at the coordinate `b`;
`Sum.inr (Sum.inl (e, b))` identifies the connector of the end negator at the end `e` with slot
`s_z(f)` of the gate at that end `z`, at the coordinate `b`; and `Sum.inr (Sum.inr (e, m))`
attaches the `m`-th residual edge of the end negator at the end `e` to `S^z_{s_z(f)}`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (WirePair)

/- The pairs of the network, by edges of the source graph. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (PairIdx)

variable {k : ℕ} (hk : 3 ≤ k)

/- The components of the network. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (comp)

/- The connector of the end negator at the end `e` that is identified with the slot of the gate
there: the input connector at the first end and the output connector at the second end. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (endConnector)

/- The dropped edges of the pairs (`def:network`). -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (netDrop)

/- The edges naming the pairs (`def:network`). -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (netName)

/- Two edges of wire negators are equal exactly when the edges, the negators and the edges of
the negators agree. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wireEdge_inj)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (gateEdge_inj)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (triEdge_inj)

export KempeClawFree.ProtectedNetworks.Protected.Network.Input (slot_heq_inj)

theorem not_heq_slot_gateDangling {z z' : I.X.V} {j : Slot} {b : Bool} (hz : z = z')
    (h : HEq (slot hk (I.X.vertexType z) j b) (gateDangling hk (I.X.vertexType z'))) : False := by
  subst hz
  exact gateDangling_ne_slot hk _ j b (eq_of_heq h).symm

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (not_heq_slot_gateDangling)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/- The pairs of the network (`def:network`). -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (netPairs)

/-! ### The Network -/

/- The network `F^k_X` (`def:network`). -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (network)

/-- The network is a multipole of degree `k` (`sec:network`). -/
theorem network_isOfDegree : (I.network hk).IsOfDegree k :=
  (I.netPairs hk).toPairing.isOfDegree fun i => by
    rcases i with (z | z) | ⟨f, i⟩
    · exact gate_isOfDegree hk _
    · exact triangle_isOfDegree (by omega)
    · exact Negator.isOfDegree hk


/-! ### The Embeddings -/

/- The embedding of the gate at `z` into the network. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (gateEmb)

/- The embedding of the triangle at `z` into the network. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (triEmb)

/- The embedding of the negator `w_i` of the wire of `f` into the network. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (wireEmb)

/-! ### The Named Edges -/

/- The edge of the network at the coordinate `b` of the connector of slot `j` of the gate at
`z`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (slotEdge)

/- The `m`-th residual edge at `S^z_j`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (pendantEdge)

/- The side `S^z_j S^z_{j+1}` of the triangle at `z`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (sideEdge)

/- The connector `κ_i` of the wire of `f` at the coordinate `b`, for `0 ≤ i ≤ q_f`: the input
connector of `w_i` for `i < q_f`, and the output connector of `w_{q_f - 1}` for `i = q_f`. -/
export KempeClawFree.ProtectedNetworks.Protected.Network.Input (connector)

/-- The input connector of `w_i` is the connector `κ_i` of its wire. -/
theorem wireEmb_emap_input (f : I.X.E) (i : Fin (I.wireLength f)) (b : Bool) :
    (I.wireEmb hk f i).emap (input hk b) = I.connector hk f ⟨i.val, by omega⟩ b := by
  unfold connector
  rw [dite_eq_left i.2]

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (wireEmb_emap_input)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The output connector of `w_i` is the connector `κ_{i+1}` of its wire. -/
theorem wireEmb_emap_output (f : I.X.E) (i : Fin (I.wireLength f)) (b : Bool) :
    (I.wireEmb hk f i).emap (output hk b) = I.connector hk f ⟨i.val + 1, by omega⟩ b := by
  unfold connector
  split_ifs with h
  · have h' : i.val + 1 < I.wireLength f := h
    exact ((I.netPairs hk).emb_emap_d ⟨f, .inl (⟨i.val, by omega⟩, b)⟩).symm
  · have h' : ¬ i.val + 1 < I.wireLength f := h
    have hi : i = I.endNeg f true := Fin.ext (by
      show i.val = I.wireLength f - 1
      have := i.2
      omega)
    rw [hi]


/-- The connector of the end negator at the end `e` is identified with slot `s_z(f)` of the gate
at that end `z`, coordinate by coordinate. -/
theorem wireEmb_emap_endConnector (f : I.X.E) (e b : Bool) :
    (I.wireEmb hk f (I.endNeg f e)).emap (endConnector hk e b)
      = I.slotEdge hk (I.endV f e) (I.endSlot f e) b :=
  (I.netPairs hk).emb_emap_d ⟨f, .inr (.inl (e, b))⟩

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (wireEmb_emap_endConnector)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The connector `κ_0` of the wire of `f` is the connector of slot `s_u(f)` of the gate at the
first end `u`. -/
theorem connector_zero (f : I.X.E) (b : Bool) :
    I.connector hk f ⟨0, by omega⟩ b = I.slotEdge hk (I.endV f false) (I.endSlot f false) b := by
  rw [← I.wireEmb_emap_endConnector hk f false b]
  exact (I.wireEmb_emap_input hk f (I.endNeg f false) b).symm


/-- The connector `κ_{q_f}` of the wire of `f` is the connector of slot `s_v(f)` of the gate at
the second end `v`. -/
theorem connector_last (f : I.X.E) (b : Bool) :
    I.connector hk f ⟨I.wireLength f, by omega⟩ b
      = I.slotEdge hk (I.endV f true) (I.endSlot f true) b := by
  rw [← I.wireEmb_emap_endConnector hk f true b]
  unfold connector
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl


/-- The residual edges of the end negator at the end `e` are the residual edges at
`S^z_{s_z(f)}`, for the end `z`. -/
theorem wireEmb_emap_residual (f : I.X.E) (e : Bool) (m : Fin (k - 2)) :
    (I.wireEmb hk f (I.endNeg f e)).emap (residual m)
      = I.pendantEdge hk (I.endV f e) (I.endSlot f e) m :=
  (I.netPairs hk).emb_emap_d ⟨f, .inr (.inr (e, m))⟩


/-- The `k` edges at `S^z_j` are the two sides at `S^z_j` and the `k - 2` residual edges
`pendantEdge z j m`, which are the residual edges of the end negator of the wire at slot `j` of
`z` by `wireEmb_emap_residual` (`sec:network`). -/
theorem incident_triVertex_iff (z : I.X.V) (j : Fin 3) (r : (I.network hk).Edge) :
    (I.network hk).Incident ((I.triEmb hk z).vmap j) r ↔
      r = I.sideEdge hk z j ∨ r = I.sideEdge hk z (j + 2) ∨ ∃ m, r = I.pendantEdge hk z j m := by
  rw [Embedding.incident_vmap_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases (incident_triangle_iff j e).1 he with rfl | rfl | ⟨m, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨m, rfl⟩)
  · rintro (rfl | rfl | ⟨m, rfl⟩)
    · exact ⟨_, (incident_triangle_iff j _).2 (Or.inl rfl), rfl⟩
    · exact ⟨_, (incident_triangle_iff j _).2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, (incident_triangle_iff j _).2 (Or.inr (Or.inr ⟨m, rfl⟩)), rfl⟩


/-! ### A Dangling Edge -/

/-- The residual edge `gateDangling` of the gate at `z` is a dangling edge of the network
(`sec:network`). -/
theorem isDangling_gateDanglingEdge (z : I.X.V) :
    (I.network hk).IsDangling ((I.gateEmb hk z).emap (gateDangling hk (I.X.vertexType z))) := by
  refine (I.netPairs hk).isDangling_emb_emap (isDangling_gateDangling hk _) ?_ ?_
  · rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩ h <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)
  · rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩ h
    · exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · obtain ⟨hz, h2⟩ := I.gateEdge_inj hk h
      exact I.not_heq_slot_gateDangling hk hz h2
    · exact absurd (Sum.inl.inj (congrArg Sigma.fst h)) Sum.inr_ne_inl


/-! ### Connectedness -/

/-- The gate at the first end of `f` is joined to every negator of the wire of `f`. -/
theorem reachable_gate_wire (f : I.X.E) (n : ℕ) (hn : n < I.wireLength f) :
    (I.netPairs hk).toPairing.componentGraph.Reachable (I.gateIdx (I.endV f false))
      (I.wire f ⟨n, hn⟩) := by
  induction n with
  | zero =>
    exact ((I.netPairs hk).componentGraph_adj ⟨f, .inr (.inl (false, false))⟩).symm.reachable
  | succ n ih =>
    exact (ih (by omega)).trans
      ((I.netPairs hk).componentGraph_adj ⟨f, .inl (⟨n, by omega⟩, false)⟩).symm.reachable

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (reachable_gate_wire)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The gates at the two ends of an edge are joined through its wire. -/
theorem reachable_gate_gate_of_edge (f : I.X.E) :
    (I.netPairs hk).toPairing.componentGraph.Reachable (I.gateIdx (I.endV f false))
      (I.gateIdx (I.endV f true)) :=
  (I.reachable_gate_wire hk f (I.wireLength f - 1) (by have := I.two_le_wireLength f; omega)).trans
    ((I.netPairs hk).componentGraph_adj ⟨f, .inr (.inl (true, false))⟩).reachable

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (reachable_gate_gate_of_edge)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The gates of adjacent vertices are joined. -/
theorem reachable_gate_gate_of_adj {u v : I.X.V} (huv : I.X.underlying.Adj u v) :
    (I.netPairs hk).toPairing.componentGraph.Reachable (I.gateIdx u) (I.gateIdx v) := by
  obtain ⟨_, f, h | h⟩ := huv
  · simpa only [endV, h.1, h.2] using I.reachable_gate_gate_of_edge hk f
  · simpa only [endV, h.1, h.2] using (I.reachable_gate_gate_of_edge hk f).symm

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (reachable_gate_gate_of_adj)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The gates of any two vertices are joined when the source graph is connected. -/
theorem reachable_gate_gate (hconn : I.X.Connected) (u v : I.X.V) :
    (I.netPairs hk).toPairing.componentGraph.Reachable (I.gateIdx u) (I.gateIdx v) := by
  have h := hconn.preconnected u v
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hvw ih => exact ih.trans (I.reachable_gate_gate_of_adj hk hvw)

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (reachable_gate_gate)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The triangle at `z` is joined to the gate at `z`, through the wire at slot `0` of `z`. -/
theorem reachable_tri_gate (z : I.X.V) :
    (I.netPairs hk).toPairing.componentGraph.Reachable (I.triIdx z) (I.gateIdx z) := by
  obtain ⟨f, e, hz, -⟩ := I.exists_end z 0
  subst hz
  have h1 := (I.netPairs hk).componentGraph_adj ⟨f, .inr (.inr (e, ⟨0, by omega⟩))⟩
  cases e
  · exact h1.symm.reachable.trans (I.reachable_gate_wire hk f 0 _).symm
  · exact h1.symm.reachable.trans
      ((I.reachable_gate_wire hk f (I.wireLength f - 1) _).symm.trans
        (I.reachable_gate_gate_of_edge hk f))

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (reachable_tri_gate)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

/-- The network is connected when the source graph is connected (`sec:network`). -/
theorem network_connected (hconn : I.X.Connected) : Connected (I.network hk) := by
  refine (I.netPairs hk).toPairing.connected (fun i => ?_) ?_
  · rcases i with (z | z) | ⟨f, i⟩
    · exact gate_connected hk _
    · exact triangle_connected
    · exact negator_connected hk
  · obtain ⟨z₀⟩ := hconn.nonempty
    have key : ∀ i, (I.netPairs hk).toPairing.componentGraph.Reachable (I.gateIdx z₀) i := by
      rintro ((z | z) | ⟨f, i⟩)
      · exact I.reachable_gate_gate hk hconn z₀ z
      · exact (I.reachable_gate_gate hk hconn z₀ z).trans (I.reachable_tri_gate hk z).symm
      · exact (I.reachable_gate_gate hk hconn z₀ _).trans (I.reachable_gate_wire hk f i.val i.2)
    exact (SimpleGraph.connected_iff _).2 ⟨fun i i' => (key i).symm.trans (key i'), ⟨I.gateIdx z₀⟩⟩


/-! ### Order Bounds -/

theorem size_arith (n E k : ℕ) (hk : 3 ≤ k) (hE : 2 * E = 3 * n) :
    2 * (n * (24 * k - 50) + n * 3 + E * (3 * (8 * k - 17))) ≤
      (120 * k - 247) * n := by
  obtain ⟨a, ha⟩ : ∃ a, 24 * k - 50 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, 8 * k - 17 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, 120 * k - 247 = c := ⟨_, rfl⟩
  have habc : 2 * a + 6 + 9 * b = c := by omega
  rw [ha, hb, hc]
  refine le_of_eq ?_
  calc 2 * (n * a + n * 3 + E * (3 * b))
      = n * (2 * a + 6) + (2 * E) * (3 * b) := by ring
    _ = n * (2 * a + 6) + (3 * n) * (3 * b) := by rw [hE]
    _ = (2 * a + 6 + 9 * b) * n := by ring
    _ = c * n := by rw [habc]


/-- The doubled-network bound avoids truncating the half-integral coefficient. -/
theorem card_vertex_mul_two_le :
    2 * Nat.card (I.network hk).Vertex ≤ (120 * k - 247) * Nat.card I.X.V := by
  apply le_trans _ (size_arith _ _ k hk I.two_mul_card_edge)
  apply Nat.mul_le_mul_left 2
  rw [(I.netPairs hk).toPairing.card_vertex, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : ∑ z, Nat.card (I.comp hk (I.gateIdx z)).Vertex ≤
      Nat.card I.X.V * (24 * k - 50) := by
    refine le_trans (sum_le_sum fun z _ => card_vertex_gate_le hk (I.X.vertexType z)) ?_
    rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have h2 : ∑ z, Nat.card (I.comp hk (I.triIdx z)).Vertex = Nat.card I.X.V * 3 := by
    rw [sum_congr rfl fun z _ => card_vertex_triangle (k := k), sum_const, card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card]
  have h3 : ∑ f, ∑ i : Fin (I.wireLength f), Nat.card (I.comp hk (I.wire f i)).Vertex ≤
      Nat.card I.X.E * (3 * (8 * k - 17)) := by
    refine le_trans (sum_le_sum (g := fun _ => 3 * (8 * k - 17)) fun f _ => ?_) ?_
    · show ∑ _i : Fin (I.wireLength f), Nat.card (negator k).Vertex ≤ 3 * (8 * k - 17)
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Negator.card_vertex hk]
      exact Nat.mul_le_mul_right _ (I.wireLength_le_three f)
    · rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact add_le_add (add_le_add h1 h2.le) h3

end Input
end KempeClawFreeProofs.Protected.Network

namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (card_vertex_mul_two_le)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input

namespace KempeClawFreeProofs.Protected.Network
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates Finset
open KempeClawFreeProofs.Gates (PairData input output input_injective output_injective
  input_ne_output input_ne_residual output_ne_residual isDangling_input
  isDangling_output isDangling_residual residual_injective negator_connected
  triangle triangle_isOfDegree triangle_connected pendant pendant_inj
  isDangling_pendant side incident_triangle_iff card_vertex_triangle)
namespace Input
variable (I : Input)
variable {k : ℕ} (hk : 3 ≤ k)

theorem card_vertex_le :
    Nat.card (I.network hk).Vertex ≤ ((120 * k - 247) * Nat.card I.X.V) / 2 := by
  have h := I.card_vertex_mul_two_le hk
  omega


end Input

end KempeClawFreeProofs.Protected.Network

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.ProtectedNetworks.Protected.Network.Input
export KempeClawFreeProofs.Protected.Network.Input (endV_injective edgeAt_endSlot network_isOfDegree wireEmb_emap_output connector_zero connector_last wireEmb_emap_residual incident_triVertex_iff isDangling_gateDanglingEdge network_connected size_arith card_vertex_le)
end KempeClawFree.ProtectedNetworks.Protected.Network.Input
