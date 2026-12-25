import KempeClawFree.ProtectedGates
import KempeClawFreeProofs.Negator
import KempeClawFreeProofs.Glue
import KempeClawFreeProofs.Source.Basic

/-!
# The OR Gate and the Components of the Gates

This module contains the lemmas on pairings given pair by pair, on the components of the gates and
of the network, and on the OR gate. The AND gate, the exchange of the two edges of slot 0 of the OR
gate and the polarity vectors are in `KempeClawFreeProofs.Protected.Gates`.

The OR gate consists of three copies `g_0`, `g_1`, `g_2` of the negator `W_k` and a vertex `T`. It
is a glue of these components along pairs of dangling edges (`sec:prelim-multipoles`), and a vertex
that receives attached edges is a *star*, a multipole with one internal vertex and `k` dangling
edges.

* `PairData` describes a pairing pair by pair: an injective family of dropped edges and an
  injective family of naming edges, in different components. `PairData.toPairing` is the pairing,
  and the lemmas of `PairData` describe the glue along it: which edges are carried by which, its
  dangling edges and the adjacency of its components.
* `input hk b` and `output hk b` are the edges of the two connectors of `W_k` at the coordinate
  `b`, `false` for the first and `true` for the second edge. The negator is connected
  (`negator_connected`).
* `star k` and `triangle k` are the small multipoles of the construction, of degree `k`, with
  their incidence, connectedness and vertex counts; `triangle k` is the triangle
  `S_0 S_1 S_2` of `def:network` with `k - 2` dangling edges at every vertex.
* `orGate hk` is the OR gate, of degree `k`, with `24k - 50` internal vertices, connected, with the
  embeddings of its negators and the named slot and residual edges.
-/

namespace KempeClawFreeProofs.Gates

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  Finset

/-! ## Pairings Given Pair by Pair -/

section PairData

variable {ι : Type} {F : ι → Multipole} {J : Type}

/- A pairing of `sec:prelim-multipoles` given pair by pair: for every `j`, the dangling edge `d j`
is identified with the dangling edge `r j` of another component, and the identified edge is named
after `r j`. The two families are injective, and no edge is both dropped and naming. -/
export KempeClawFree.ProtectedGates.Gates (PairData)
namespace PairData
export KempeClawFree.ProtectedGates.Gates.PairData (casesOn ctorIdx d d_injective d_isDangling d_ne_r fst_ne mk noConfusion noConfusionType r r_injective r_isDangling rec recOn)
end PairData

namespace PairData

variable (P : PairData F J)

export KempeClawFree.ProtectedGates.Gates.PairData (drop)

export KempeClawFree.ProtectedGates.Gates.PairData (drop_eq_some_iff)

export KempeClawFree.ProtectedGates.Gates.PairData (drop_eq_none_iff)

export KempeClawFree.ProtectedGates.Gates.PairData (drop_d)

/- The pairing given by the pairs. -/
export KempeClawFree.ProtectedGates.Gates.PairData (toPairing)

export KempeClawFree.ProtectedGates.Gates.PairData (toPairing_drop)

/- An edge is kept exactly when it is dropped in no pair. -/
export KempeClawFree.ProtectedGates.Gates.PairData (kept_iff)

/- An edge names no pair exactly when it is the naming edge of no pair. -/
export KempeClawFree.ProtectedGates.Gates.PairData (partner_eq_none_iff)

/-- The components of the two edges of a pair are adjacent in the graph of the pairing. -/
theorem componentGraph_adj (j : J) : P.toPairing.componentGraph.Adj (P.d j).1 (P.r j).1 :=
  (P.toPairing.componentGraph_adj _ _).2 ⟨P.fst_ne j, P.d j, P.r j, P.drop_d j, Or.inl ⟨rfl, rfl⟩⟩

end PairData
end PairData
end KempeClawFreeProofs.Gates

namespace KempeClawFree.ProtectedGates.Gates.PairData
export KempeClawFreeProofs.Gates.PairData (componentGraph_adj)
end KempeClawFree.ProtectedGates.Gates.PairData

namespace KempeClawFreeProofs.Gates
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  Finset
section PairData
variable {ι : Type} {F : ι → Multipole} {J : Type}
namespace PairData
variable (P : PairData F J)

variable [Fintype ι]

/-- A dropped edge is carried by the edge naming its pair. -/
theorem emb_emap_d_val (j : J) : ((P.toPairing.emb (P.d j).1).emap (P.d j).2).1 = P.r j :=
  P.toPairing.emb_emap_of_drop (P.drop_d j)

end PairData
end PairData
end KempeClawFreeProofs.Gates

namespace KempeClawFree.ProtectedGates.Gates.PairData
export KempeClawFreeProofs.Gates.PairData (emb_emap_d_val)
end KempeClawFree.ProtectedGates.Gates.PairData

namespace KempeClawFreeProofs.Gates
open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  Finset
section PairData
variable {ι : Type} {F : ι → Multipole} {J : Type}
namespace PairData
variable (P : PairData F J)
variable [Fintype ι]

/- An edge dropped in no pair is carried by itself. -/
export KempeClawFree.ProtectedGates.Gates.PairData (emb_emap_val_of_not)

/-- The two edges of a pair are carried by the same edge of the glue. -/
theorem emb_emap_d (j : J) :
    (P.toPairing.emb (P.d j).1).emap (P.d j).2 = (P.toPairing.emb (P.r j).1).emap (P.r j).2 :=
  Subtype.ext ((P.emb_emap_d_val j).trans
    (P.emb_emap_val_of_not fun j' => P.d_ne_r j' j).symm)


/- A dangling edge of a component that lies in no pair is a dangling edge of the glue. -/
export KempeClawFree.ProtectedGates.Gates.PairData (isDangling_emb_emap)

end PairData

end PairData

/-! ## The Connectors of the Negator by Coordinate -/

variable {k : ℕ}

/- The edge of the input connector `(a, b)` of `W_k` at the coordinate `b`: `a` for `false` and
`b` for `true`. -/
export KempeClawFree.ProtectedGates.Gates (input)

/- The edge of the output connector `(c, d)` of `W_k` at the coordinate `b`: `c` for `false`
and `d` for `true`. -/
export KempeClawFree.ProtectedGates.Gates (output)

export KempeClawFree.ProtectedGates.Gates (inputA_eq)

export KempeClawFree.ProtectedGates.Gates (inputB_eq)

export KempeClawFree.ProtectedGates.Gates (outputC_eq)

export KempeClawFree.ProtectedGates.Gates (outputD_eq)

export KempeClawFree.ProtectedGates.Gates (input_eq)

export KempeClawFree.ProtectedGates.Gates (output_eq)

export KempeClawFree.ProtectedGates.Gates (residual_eq)

export KempeClawFree.ProtectedGates.Gates (danglingEdge_eq_iff)

export KempeClawFree.ProtectedGates.Gates (input_injective)

export KempeClawFree.ProtectedGates.Gates (output_injective)

export KempeClawFree.ProtectedGates.Gates (inputA_ne_inputB)

export KempeClawFree.ProtectedGates.Gates (residual_injective)

export KempeClawFree.ProtectedGates.Gates (input_ne_output)

export KempeClawFree.ProtectedGates.Gates (input_ne_residual)

export KempeClawFree.ProtectedGates.Gates (output_ne_residual)

export KempeClawFree.ProtectedGates.Gates (isDangling_input)

export KempeClawFree.ProtectedGates.Gates (isDangling_output)

export KempeClawFree.ProtectedGates.Gates (isDangling_residual)

/-! ## The Negator Is Connected -/

/-- Two vertices of the copy `H_{j+1}` joined by an edge of its multiple edge `x` are adjacent
in `W_k`. -/
theorem negator_adj_inl (j : Fin (k - 2)) (x : Cls) (h : 0 < mult k (j, x)) {v w : Vtx}
    (hne : v ≠ w) (hv : (classEnds x).1 = v) (hw : secondEnd k j x = some (Sum.inl (j, w))) :
    (adjGraph (negator k)).Adj (Sum.inl (j, v)) (Sum.inl (j, w)) :=
  ⟨by simpa using hne, ⟨(j, x), ⟨0, h⟩⟩, Or.inl (by rw [← hv]), Or.inr hw⟩


/-- Every vertex of a copy is joined to its vertex `B` inside the copy. -/
theorem negator_reachable_copy (hk : 3 ≤ k) (j : Fin (k - 2)) (v : Vtx) :
    (adjGraph (negator k)).Reachable (Sum.inl (j, .B)) (Sum.inl (j, v)) := by
  have hBL := negator_adj_inl j .t (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]) (v := .B) (w := .L)
    (by decide) rfl rfl
  have hBD := negator_adj_inl j .u
    (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (v := .B) (w := .D)
    (by decide) rfl rfl
  have hDR := negator_adj_inl j .v (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]) (v := .D) (w := .R)
    (by decide) rfl rfl
  have hLC := negator_adj_inl j .s (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]) (v := .L) (w := .C)
    (by decide) rfl rfl
  have hAC := negator_adj_inl j .r (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]) (v := .A) (w := .C)
    (by decide) rfl rfl
  have hMR := negator_adj_inl j .p (by simp [mult, KempeClawFree.InvertingComponent.multiplicity]) (v := .M) (w := .R)
    (by decide) rfl rfl
  cases v
  · exact SimpleGraph.Reachable.refl _
  · exact hBD.reachable
  · exact hBD.reachable.trans (hDR.reachable.trans hMR.symm.reachable)
  · exact hBL.reachable
  · exact hBD.reachable.trans hDR.reachable
  · exact hBL.reachable.trans (hLC.reachable.trans hAC.symm.reachable)
  · exact hBL.reachable.trans hLC.reachable


/-- The identified edge `d` of a copy joins its vertex `D` to the vertex `B` of the next copy. -/
theorem negator_adj_D_B (j : Fin (k - 2)) (hj : j.val + 1 < k - 2) :
    (adjGraph (negator k)).Adj (Sum.inl (j, .D)) (Sum.inl (⟨j.val + 1, hj⟩, .B)) :=
  ⟨by simp [Fin.ext_iff], ⟨(j, .d), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩, Or.inl rfl,
    (incident_inl_iff _ _ _).2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩


/-- The vertex `Z_{i+1}` is joined to the vertex `A` of the copy `H_{i+2}`. -/
theorem negator_adj_Z_A (i : Fin (k - 3)) :
    (adjGraph (negator k)).Adj (Sum.inr i) (Sum.inl (⟨i.val + 1, by omega⟩, .A)) :=
  ⟨Sum.inr_ne_inl, ⟨(⟨i.val + 1, by omega⟩, .a), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩,
    (incident_inr_iff _ _).2 (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩


/-- The vertex `B` of every copy is joined to the vertex `B` of the first copy. -/
theorem negator_reachable_B (hk : 3 ≤ k) (n : ℕ) (hn : n < k - 2) :
    (adjGraph (negator k)).Reachable (Sum.inl (⟨0, by omega⟩, .B)) (Sum.inl (⟨n, hn⟩, .B)) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    exact (ih (by omega)).trans
      ((negator_reachable_copy hk ⟨n, by omega⟩ .D).trans (negator_adj_D_B ⟨n, by omega⟩ hn).reachable)


/-- The negator `W_k` is connected. -/
theorem negator_connected (hk : 3 ≤ k) : Connected (negator k) := by
  have key : ∀ v, (adjGraph (negator k)).Reachable (Sum.inl (⟨0, by omega⟩, .B)) v := by
    rintro (⟨j, v⟩ | i)
    · exact (negator_reachable_B hk j.val j.2).trans (negator_reachable_copy hk j v)
    · exact ((negator_reachable_B hk (i.val + 1) (by omega)).trans
        (negator_reachable_copy hk _ .A)).trans (negator_adj_Z_A i).symm.reachable
  exact (SimpleGraph.connected_iff _).2
    ⟨fun v w => (key v).symm.trans (key w), ⟨Sum.inl (⟨0, by omega⟩, .B)⟩⟩


/-! ## The Star -/

/- The multipole of a new vertex of a gate (`def:gates`): one internal vertex and `k` dangling
edges, of which the edges `Sum.inl false` and `Sum.inl true` receive the attached edges and the
`k - 2` edges `Sum.inr m` are the further dangling edges. -/
export KempeClawFree.ProtectedGates.Gates (star)

export KempeClawFree.ProtectedGates.Gates (star_isDangling)

theorem star_isOfDegree (hk : 2 ≤ k) : (star k).IsOfDegree k := by
  refine ⟨fun e v h => by simp [star] at h, fun v => ?_⟩
  have hall : ∀ e, (star k).Incident v e := fun e => Or.inl rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin]
  omega


theorem star_connected : Connected (star k) := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ⟨()⟩⟩
  cases v
  cases w
  exact SimpleGraph.Reachable.refl _


theorem card_vertex_star : Nat.card (star k).Vertex = 1 := Nat.card_unique


/-! ## The Triangle -/

/- The multiplicities of the multiple edges of the triangle: the side `Sum.inl j` is a single
edge, and `Sum.inr j` is the multiple dangling edge of multiplicity `k - 2` at `S_j`. -/
export KempeClawFree.ProtectedGates.Gates (triMult)

/- The ends of the multiple edges of the triangle: the side `Sum.inl j` joins `S_j` and
`S_{j+1}`, and `Sum.inr j` is dangling at `S_j`. -/
export KempeClawFree.ProtectedGates.Gates (triEnds)

/- The triangle `S_0 S_1 S_2` of `def:network` with `k - 2` dangling edges at every vertex. -/
export KempeClawFree.ProtectedGates.Gates (triangle)

/- The side `S_j S_{j+1}` of the triangle. -/
export KempeClawFree.ProtectedGates.Gates (side)

/- The `m`-th dangling edge at `S_j`. -/
export KempeClawFree.ProtectedGates.Gates (pendant)

export KempeClawFree.ProtectedGates.Gates (isDangling_pendant)

export KempeClawFree.ProtectedGates.Gates (pendant_inj)

/- The multiple edge `x` of the triangle is at `S_j`. -/
export KempeClawFree.ProtectedGates.Gates (AtS)

instance (j : Fin 3) : DecidablePred (AtS j) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

theorem atS_iff (j : Fin 3) (x : Fin 3 ⊕ Fin 3) :
    AtS j x ↔ x = .inl j ∨ x = .inl (j + 2) ∨ x = .inr j := by
  revert j x
  decide


/-- The edges at `S_j` are the two sides at `S_j` and the `k - 2` dangling edges at `S_j`. -/
theorem incident_triangle_iff (j : Fin 3) (e : (triangle k).Edge) :
    (triangle k).Incident j e ↔ e = side j ∨ e = side (j + 2) ∨ ∃ m, e = pendant j m := by
  obtain ⟨x, m⟩ := e
  change AtS j x ↔ _
  rw [atS_iff]
  have hside : ∀ (i : Fin 3) (m : Fin (triMult k (.inl i))), (⟨.inl i, m⟩ : (triangle k).Edge) = side i := by
    intro i m
    unfold side
    congr
    exact Fin.ext (by have := m.isLt; simp [triMult] at this; omega)
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (hside _ m)
    · exact Or.inr (Or.inl (hside _ m))
    · exact Or.inr (Or.inr ⟨m, rfl⟩)
  · rintro (h | h | ⟨m', h⟩)
    · exact Or.inl (congrArg Sigma.fst h)
    · exact Or.inr (Or.inl (congrArg Sigma.fst h))
    · exact Or.inr (Or.inr (congrArg Sigma.fst h))


theorem triangle_loopless : (triangle k).Loopless := fun e v h =>
  (by decide : ∀ (x : Fin 3 ⊕ Fin 3) (v : Fin 3), triEnds x ≠ (v, some v)) e.1 v h


/-- The triangle is a multipole of degree `k`: every vertex is incident with two sides and `k - 2`
dangling edges (`sec:network`). -/
theorem triangle_isOfDegree (hk : 2 ≤ k) : (triangle k).IsOfDegree k := by
  refine ⟨triangle_loopless, fun j => ?_⟩
  rw [show Nat.card {e // (triangle k).Incident j e}
      = Nat.card {e : Σ x : Fin 3 ⊕ Fin 3, Fin (triMult k x) // AtS j e.1} from rfl,
    card_subtype_sigma_fin]
  have hfilter : univ.filter (AtS j) = {.inl j, .inl (j + 2), .inr j} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, atS_iff]
  have h1 : ∀ j : Fin 3, (Sum.inl j : Fin 3 ⊕ Fin 3) ∉
      ({.inl (j + 2), .inr j} : Finset (Fin 3 ⊕ Fin 3)) := by
    decide
  have h2 : (Sum.inl (j + 2) : Fin 3 ⊕ Fin 3) ∉ ({.inr j} : Finset (Fin 3 ⊕ Fin 3)) := by
    simp
  rw [hfilter, sum_insert (h1 j), sum_insert h2, sum_singleton]
  simp only [triMult]
  omega


theorem triangle_connected : Connected (triangle k) := by
  have h01 : (adjGraph (triangle k)).Adj 0 1 :=
    ⟨(by decide : (0 : Fin 3) ≠ 1), side 0, Or.inl rfl, Or.inr rfl⟩
  have h12 : (adjGraph (triangle k)).Adj 1 2 :=
    ⟨(by decide : (1 : Fin 3) ≠ 2), side 1, Or.inl rfl, Or.inr rfl⟩
  have key : ∀ v : Fin 3, (adjGraph (triangle k)).Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (SimpleGraph.connected_iff _).2 ⟨fun v w => (key v).symm.trans (key w), ⟨0⟩⟩


theorem card_vertex_triangle : Nat.card (triangle k).Vertex = 3 := Nat.card_fin 3


/-! ## The OR Gate -/

/- The components of the OR gate (`def:gates`): the copies `g_j` of `W_k`, indexed by
`Sum.inl j` for `j : Fin 3`, and the vertex `T`, indexed by `Sum.inr ()`. -/
export KempeClawFree.ProtectedGates.Gates (OrIdx)

/- The components of the OR gate. -/
export KempeClawFree.ProtectedGates.Gates (orFamily)

section OrGate

variable (hk : 3 ≤ k)

/- The dropped edges of the pairs of the OR gate: the first edge of the input connector of
`g_{i+1}` for `i : Fin 2`, which is identified with the second edge of the input connector of
`g_i`, and the two attachment edges of `T`. -/
export KempeClawFree.ProtectedGates.Gates (orDrop)

/- The edges naming the pairs of the OR gate: the second edge of the input connector of `g_i`,
and the first edge of the input connector of `g_0` and the second edge of the input connector of
`g_2`, which are attached to `T`. -/
export KempeClawFree.ProtectedGates.Gates (orName)

/- The pairs of the OR gate (`def:gates`). -/
export KempeClawFree.ProtectedGates.Gates (orPairs)

/- The OR gate (`def:gates`). -/
export KempeClawFree.ProtectedGates.Gates (orGate)

/- The embedding of the copy `g_j` of `W_k` into the OR gate. -/
export KempeClawFree.ProtectedGates.Gates (orNegEmb)

/- The edges of slot `j` of the OR gate: the output connector of `g_j`, at the coordinate
`b`. -/
export KempeClawFree.ProtectedGates.Gates (orSlot)

/- The `k - 2` residual edges of the OR gate at `T`. -/
export KempeClawFree.ProtectedGates.Gates (orResidualT)

export KempeClawFree.ProtectedGates.Gates (orDrop_ne_output)

export KempeClawFree.ProtectedGates.Gates (orName_ne_output)

export KempeClawFree.ProtectedGates.Gates (orSlot_val)

/- The slot edges of the OR gate are dangling. -/
export KempeClawFree.ProtectedGates.Gates (isDangling_orSlot)

export KempeClawFree.ProtectedGates.Gates (orSlot_inj)

theorem orResidualT_val (m : Fin (k - 2)) : (orResidualT hk m).1 = ⟨.inr (), .inr m⟩ :=
  (orPairs hk).emb_emap_val_of_not (by
    rintro (i | b) h
    · exact Sum.inl_ne_inr (congrArg Sigma.fst h)
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact Sum.inl_ne_inr (eq_of_heq h2))


/-- The residual edges at `T` are dangling. -/
theorem isDangling_orResidualT (m : Fin (k - 2)) : (orGate hk).IsDangling (orResidualT hk m) :=
  (orPairs hk).isDangling_emb_emap (star_isDangling _)
    (by
      rintro (i | b) h
      · exact Sum.inl_ne_inr (congrArg Sigma.fst h)
      · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
        exact Sum.inl_ne_inr (eq_of_heq h2))
    (by
      rintro (i | b) h
      · exact Sum.inl_ne_inr (congrArg Sigma.fst h)
      · cases b <;> exact Sum.inl_ne_inr (congrArg Sigma.fst h))


theorem orResidualT_ne_orSlot (m : Fin (k - 2)) (j : Fin 3) (b : Bool) :
    orResidualT hk m ≠ orSlot hk j b := by
  intro h
  have h' := congrArg Subtype.val h
  rw [orResidualT_val, orSlot_val] at h'
  exact Sum.inr_ne_inl (congrArg Sigma.fst h')


/-- The OR gate is a multipole of degree `k` (`sec:gates`). -/
theorem orGate_isOfDegree : (orGate hk).IsOfDegree k :=
  (orPairs hk).toPairing.isOfDegree fun i => by
    rcases i with j | u
    · exact Negator.isOfDegree hk
    · exact star_isOfDegree (by omega)


/-- The OR gate has `24k - 50` internal vertices (`sec:gates`). -/
theorem card_vertex_orGate : Nat.card (orGate hk).Vertex = 24 * k - 50 := by
  rw [(orPairs hk).toPairing.card_vertex, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fintype.sum_unique]
  change Nat.card (negator k).Vertex + Nat.card (negator k).Vertex + Nat.card (negator k).Vertex
    + Nat.card (star k).Vertex = _
  rw [Negator.card_vertex hk, card_vertex_star]
  omega


/-- The OR gate is connected. -/
theorem orGate_connected : Connected (orGate hk) := by
  refine (orPairs hk).toPairing.connected (fun i => ?_) ?_
  · rcases i with j | u
    · exact negator_connected hk
    · exact star_connected
  · have h10 := (orPairs hk).componentGraph_adj (.inl 0)
    have h21 := (orPairs hk).componentGraph_adj (.inl 1)
    have hT := (orPairs hk).componentGraph_adj (.inr false)
    have key : ∀ i : OrIdx, (orPairs hk).toPairing.componentGraph.Reachable (.inl 0) i := by
      rintro (j | u)
      · fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact h10.symm.reachable
        · exact h10.symm.reachable.trans h21.symm.reachable
      · exact hT.symm.reachable
    exact (SimpleGraph.connected_iff _).2 ⟨fun i i' => (key i).symm.trans (key i'), ⟨.inl 0⟩⟩


end OrGate

end KempeClawFreeProofs.Gates

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.ProtectedGates.Gates.PairData
export KempeClawFreeProofs.Gates.PairData (emb_emap_d)
end KempeClawFree.ProtectedGates.Gates.PairData

namespace KempeClawFree.ProtectedGates.Gates
export KempeClawFreeProofs.Gates (negator_adj_inl negator_reachable_copy negator_adj_D_B negator_adj_Z_A negator_reachable_B negator_connected star_isOfDegree star_connected card_vertex_star atS_iff incident_triangle_iff triangle_loopless triangle_isOfDegree triangle_connected card_vertex_triangle orResidualT_val isDangling_orResidualT orResidualT_ne_orSlot orGate_isOfDegree card_vertex_orGate orGate_connected)
end KempeClawFree.ProtectedGates.Gates
