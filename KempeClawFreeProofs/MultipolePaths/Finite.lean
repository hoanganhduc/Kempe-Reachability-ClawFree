import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Finite Components of Maximum Degree Two -/

namespace KempeClawFreeProofs.MultipolePaths

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

omit [Finite V] in
theorem path_internal_degree (u v x : V) (p : G.Walk u v) (hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    (p.toSubgraph.neighborSet x).ncard = 2 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  apply hp.ncard_neighborSet_toSubgraph_internal_eq_two
  · intro hi0
    exact hxu (by simp [hi0])
  · have hin : i ≠ p.length := by
      intro hieq
      exact hxv (by simp [hieq])
    omega

/-- A finite component of maximum degree two containing a leaf is exactly one path.
Its only degree-one vertices are its two distinct endpoints. -/
theorem exists_spanning_path_of_degree_one (hdeg : ∀ x, (G.neighborSet x).ncard ≤ 2)
    (u : V) (hu : (G.neighborSet u).ncard = 1) :
    ∃ (v : V) (p : G.Walk u v), p.IsPath ∧ u ≠ v ∧
      (∀ x, x ∈ p.support ↔ G.Reachable u x) ∧
      (∀ x ∈ p.support, (G.neighborSet x).ncard = 1 ↔ x = u ∨ x = v) := by
  classical
  let := Fintype.ofFinite V
  let lengths : Set ℕ := {n | ∃ (v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}
  have hfinite : lengths.Finite := (Set.finite_le_nat (Fintype.card V)).subset (by
    rintro n ⟨v, p, hp, rfl⟩
    exact hp.length_lt.le)
  obtain ⟨n, ⟨⟨v, p, hp, rfl⟩, hmax⟩⟩ :=
    hfinite.exists_maximal (show lengths.Nonempty from ⟨0, u, .nil, by simp⟩)
  have hlong : ∀ w (q : G.Walk u w), q.IsPath → q.length ≤ p.length := by
    intro w q hq
    have h := hmax (show q.length ∈ lengths from ⟨w, q, hq, rfl⟩)
    omega
  have hpn : ¬ p.Nil := by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet u).ncard ≠ 0)
    have h := hlong w hw.toWalk (Walk.IsPath.of_adj hw)
    change 1 ≤ p.length at h
    intro hp0
    have := hp0.length_eq_zero
    omega
  have huv : u ≠ v := by
    intro huv
    subst v
    exact hpn (hp.nil_iff_eq.2 rfl)
  have hsat : ∀ x ∈ p.support, x ≠ v →
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    intro x hx hxv
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    by_cases hxu : x = u
    · subst x
      rw [hp.neighborSet_toSubgraph_startpoint hpn, Set.ncard_singleton, hu]
    · rw [path_internal_degree u v x p hp hx hxu hxv]
      exact hdeg x
  have hclosed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    by_cases hxv : x = v
    · subst x
      by_contra hy
      have h := hlong y (p.concat hxy) (hp.concat hy hxy)
      simp only [Walk.length_concat] at h
      omega
    · have hsub : p.toSubgraph.Adj x y := by
        change y ∈ p.toSubgraph.neighborSet x
        rw [hsat x hx hxv]
        exact hxy
      exact p.mem_verts_toSubgraph.1 hsub.snd_mem
  have hall : ∀ x ∈ p.support,
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      apply Set.Subset.antisymm (p.toSubgraph.neighborSet_subset v)
      intro y hy
      have hyv : y ≠ v := (show G.Adj v y from hy).ne.symm
      have hsub : p.toSubgraph.Adj y v := by
        change v ∈ p.toSubgraph.neighborSet y
        rw [hsat y (hclosed v p.end_mem_support y hy) hyv]
        exact (show G.Adj v y from hy).symm
      exact hsub.symm
    · exact hsat x hx hxv
  refine ⟨v, p, hp, huv, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨p.takeUntil x hx⟩
    · intro hx
      rw [reachable_iff_reflTransGen] at hx
      induction hx with
      | refl => exact p.start_mem_support
      | tail _ hadj ih => exact hclosed _ ih _ hadj
  · intro x hx
    rw [← hall x hx]
    by_cases hxu : x = u
    · subst x
      simp [hp.neighborSet_toSubgraph_startpoint hpn]
    by_cases hxv : x = v
    · subst x
      simp [hp.neighborSet_toSubgraph_endpoint hpn]
    · rw [path_internal_degree u v x p hp hx hxu hxv]
      simp [hxu, hxv]

/-- A finite component in which every vertex has degree two is exactly one cycle. -/
theorem exists_spanning_cycle_of_component_degree_two (u : V)
    (hdeg : ∀ x, G.Reachable u x → (G.neighborSet x).ncard = 2) :
    ∃ p : G.Walk u u, p.IsCycle ∧ (∀ x, x ∈ p.support ↔ G.Reachable u x) := by
  classical
  let C := G.connectedComponentMk u
  let H := C.toSimpleGraph.spanningCoe
  have hmem : ∀ x, x ∈ C.supp ↔ G.Reachable u x := by
    intro x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reachable_comm
  have hle : H ≤ G := by
    intro x y hxy
    exact (C.adj_spanningCoe_toSimpleGraph.1 hxy).2
  have hnbr : ∀ x, G.Reachable u x → H.neighborSet x = G.neighborSet x := by
    intro x hx
    ext y
    exact (C.adj_spanningCoe_toSimpleGraph).trans (and_iff_right ((hmem x).2 hx))
  have hreach : ∀ x, H.Reachable u x ↔ G.Reachable u x := by
    intro x
    constructor
    · rintro ⟨p⟩
      exact (p.mapLe hle).reachable
    · intro hx
      rw [reachable_iff_reflTransGen] at hx ⊢
      induction hx with
      | refl => exact .refl
      | @tail y z hpath hyz ih =>
        exact ih.tail (C.adj_spanningCoe_toSimpleGraph.2
          ⟨(hmem y).2 ((reachable_iff_reflTransGen _ _).2 hpath), hyz⟩)
  have hcycles : H.IsCycles := by
    intro x hx
    obtain ⟨y, hxy⟩ := hx
    have hxr := (hmem x).1 (C.adj_spanningCoe_toSimpleGraph.1 hxy).1
    rw [hnbr x hxr]
    exact hdeg x hxr
  have hun : (H.neighborSet u).Nonempty := by
    rw [hnbr u (Reachable.refl _)]
    exact Set.nonempty_of_ncard_ne_zero (by rw [hdeg u (Reachable.refl _)]; decide)
  obtain ⟨p, hp, hs⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk u) rfl hun
  refine ⟨p.mapLe hle, hp.mapLe hle, ?_⟩
  intro x
  rw [Walk.support_mapLe_eq_support, ← Walk.mem_verts_toSubgraph, hs,
    ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact reachable_comm.trans (hreach x)

end KempeClawFreeProofs.MultipolePaths
