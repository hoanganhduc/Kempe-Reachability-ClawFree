import KempeComplexity.Hardness.Legal

/-!
# Valid AND/OR graphs of cslib-frontier give good port data

A valid, loop-free AND/OR graph (`Cslib.Complexity.NCL.AndOrGraph.Valid`,
`ConstraintGraph.LoopFree`) has good port data (`good_of_valid`) and minimum inflow two at every
vertex (`minInflow_of_isAndOr`).
-/

namespace KempeComplexity.Hardness

open Cslib.Complexity Cslib.Complexity.NCL

/-- The ports of a vertex as triples. -/
def triple {m : ℕ} (q : WeightedPort (Fin m)) : ℕ × Bool × ℕ := (q.port.edge.val, q.port.dir, q.weight)

theorem minInflow_of_isAndOr {E : Type} {v : Vertex E} (h : v.IsAndOr) : v.minInflow = 2 := by
  rcases h with ⟨a, b, c, h, -⟩ | ⟨a, b, c, h, -⟩ <;> exact h

theorem shape_of_isAndOr {m : ℕ} {v : Vertex (Fin m)} (h : v.IsAndOr) :
    (v.ports.map triple).length = 3 ∧ (((v.ports.map triple).all fun p => p.2.2 == 2) = true ∨
      (((v.ports.map triple).filter fun p => p.2.2 == 2).length = 1 ∧
        ∀ p ∈ v.ports.map triple, p.2.2 = 1 ∨ p.2.2 = 2)) := by
  rcases h with ⟨a, b, c, -, hp⟩ | ⟨a, b, c, -, hp⟩
  · have hp' := hp.map triple
    refine ⟨by rw [hp'.length_eq]; rfl, Or.inr ⟨?_, ?_⟩⟩
    · rw [(hp'.filter _).length_eq]
      rfl
    · intro p hpm
      rw [hp'.mem_iff] at hpm
      simp only [Vertex.and, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> simp [triple]
  · have hp' := hp.map triple
    refine ⟨by rw [hp'.length_eq]; rfl, Or.inl ?_⟩
    rw [List.all_eq_true]
    intro p hpm
    rw [hp'.mem_iff] at hpm
    simp only [Vertex.or, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hpm
    rcases hpm with rfl | rfl | rfl <;> simp [triple]

/-- The ports of all vertices, as one list. -/
theorem flatten_rawPorts {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) :
    (rawPorts G).flatten = ((List.finRange n).flatMap fun v => (G v).ports).map triple := by
  simp only [rawPorts]
  rw [List.map_flatMap]
  rfl

theorem sum_coe_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.map fun a => (↑(f a) : Multiset β)).sum = ↑(l.flatMap f) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, Multiset.coe_add]

theorem portMultiset_eq {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) :
    G.portMultiset = ↑((List.finRange n).flatMap fun v => (G v).ports) := by
  unfold ConstraintGraph.portMultiset
  rw [Fin.sum_univ_def, sum_coe_flatMap]

/-- **A well-formed, loop-free AND/OR constraint graph has good port data.** -/
theorem good_of {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) (ha : G.IsAndOr)
    (hw : G.WellFormed) (hl : G.LoopFree) : Good (rawPorts G) m := by
  rw [ConstraintGraph.wellFormed_iff_filter] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ps hps
    simp only [rawPorts, List.mem_map, List.mem_finRange, true_and] at hps
    obtain ⟨v, rfl⟩ := hps
    exact shape_of_isAndOr (ha v)
  · intro ps hps p hp
    simp only [rawPorts, List.mem_map, List.mem_finRange, true_and] at hps
    obtain ⟨v, rfl⟩ := hps
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact q.port.edge.isLt
  · intro e he b
    obtain ⟨w, hwe⟩ := hw ⟨e, he⟩
    rw [flatten_rawPorts, List.filter_map, List.length_map]
    have hc := congrArg (fun M => Multiset.card (M.filter fun q => q.port.dir = b)) hwe
    simp only [portMultiset_eq, Multiset.filter_coe, Multiset.coe_card, Multiset.filter_add,
      Multiset.filter_singleton] at hc
    rw [List.filter_filter] at hc
    have : ((List.finRange _).flatMap fun v => (G v).ports).filter
        ((fun p => p.1 == e && p.2.1 == b) ∘ triple) =
        ((List.finRange _).flatMap fun v => (G v).ports).filter
          (fun q => decide (q.port.dir = b) && decide (q.port.edge = ⟨e, he⟩)) := by
      apply List.filter_congr
      intro q _
      simp only [Function.comp_apply, triple, Bool.and_comm, Fin.ext_iff]
      cases q.port.dir <;> cases b <;> simp <;> rw [Bool.eq_iff_iff] <;> simp
    rw [this, hc]
    cases b <;> simp
  · intro p hp q hq hpq
    rw [flatten_rawPorts] at hp hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    simp only [triple] at hpq ⊢
    have he : q'.port.edge = p'.port.edge := (Fin.ext hpq).symm
    obtain ⟨w, hwe⟩ := hw p'.port.edge
    have hmem : ∀ r ∈ ((List.finRange _).flatMap fun v => (G v).ports),
        r.port.edge = p'.port.edge → r.weight = w := by
      intro r hr hre
      have : r ∈ (G.portMultiset.filter fun p => p.port.edge = p'.port.edge) := by
        rw [Multiset.mem_filter, portMultiset_eq]
        exact ⟨Multiset.mem_coe.2 hr, hre⟩
      rw [hwe] at this
      simp only [Multiset.mem_add, Multiset.mem_singleton] at this
      rcases this with rfl | rfl <;> rfl
    rw [hmem p' hp' rfl, hmem q' hq' he]
  · intro ps hps
    simp only [rawPorts, List.mem_map, List.mem_finRange, true_and] at hps
    obtain ⟨v, rfl⟩ := hps
    rw [List.map_map]
    have := (hl v).map Fin.val_injective
    rw [List.map_map] at this
    exact this

/-- **A valid, loop-free AND/OR graph has good port data.** -/
theorem good_of_valid (g : AndOrGraph) (hv : g.Valid) (hl : g.graph.LoopFree) :
    Good (rawPorts g.graph) g.edgeCount :=
  good_of g.graph hv.2.1 hv.2.2 hl

end KempeComplexity.Hardness
