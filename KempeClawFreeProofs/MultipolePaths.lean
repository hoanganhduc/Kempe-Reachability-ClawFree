import KempeClawFree.MultipoleKempe
import KempeClawFreeProofs.Kempe
import Mathlib.Combinatorics.SimpleGraph.Matching
import KempeClawFreeProofs.MultipolePaths.Finite

/-! # The Physical Two-Color Graph of a Multipole

An edge has its own subdivision vertex, including when another edge has the same ends.
Every dangling edge has its own terminal vertex.
-/

namespace KempeClawFreeProofs.MultipolePaths

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
open SimpleGraph

variable {F : Multipole} {k : ℕ} (c : F.Edge → Fin k) (a b : Fin k)

export KempeClawFree.MultipoleKempe.MultipolePaths (PairEdge)
export KempeClawFree.MultipoleKempe.MultipolePaths (Terminal)
export KempeClawFree.MultipoleKempe.MultipolePaths (Node)

export KempeClawFree.MultipoleKempe.MultipolePaths (internal)
export KempeClawFree.MultipoleKempe.MultipolePaths (edgeNode)
export KempeClawFree.MultipoleKempe.MultipolePaths (terminal)

export KempeClawFree.MultipoleKempe.MultipolePaths (Adj)

export KempeClawFree.MultipoleKempe.MultipolePaths (physicalGraph)

theorem internal_adj_edge (v : F.Vertex) (e : PairEdge c a b) :
    (physicalGraph c a b).Adj (internal c a b v) (edgeNode c a b e) ↔
      F.Incident v e.1 := Iff.rfl


theorem edge_adj_terminal (e : PairEdge c a b) (t : Terminal c a b) :
    (physicalGraph c a b).Adj (edgeNode c a b e) (terminal c a b t) ↔
      e = t.1 := Iff.rfl


theorem terminal_neighborSet (t : Terminal c a b) :
    (physicalGraph c a b).neighborSet (terminal c a b t) = {edgeNode c a b t.1} := by
  ext x
  rcases x with v | (e | s) <;> simp [neighborSet, physicalGraph, Adj, terminal, edgeNode]


theorem terminal_degree (t : Terminal c a b) :
    ((physicalGraph c a b).neighborSet (terminal c a b t)).ncard = 1 := by
  rw [terminal_neighborSet, Set.ncard_singleton]


theorem internal_neighborSet (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (v : F.Vertex) : ∃ ea eb : PairEdge c a b,
    c ea.1 = a ∧ c eb.1 = b ∧
    (physicalGraph c a b).neighborSet (internal c a b v) =
      {edgeNode c a b ea, edgeNode c a b eb} := by
  obtain ⟨ea, ⟨hea, hca⟩, huniqA⟩ := existsUnique_incident hF hc v a
  obtain ⟨eb, ⟨heb, hcb⟩, huniqB⟩ := existsUnique_incident hF hc v b
  refine ⟨⟨ea, Or.inl hca⟩, ⟨eb, Or.inr hcb⟩, hca, hcb, ?_⟩
  ext x
  rcases x with w | (e | t)
  · simp [neighborSet, physicalGraph, Adj, internal, edgeNode]
  · change F.Incident v e.1 ↔ _
    constructor
    · intro he
      rcases e.2 with hec | hec
      · have heq : e = ⟨ea, Or.inl hca⟩ := Subtype.ext (huniqA e.1 ⟨he, hec⟩)
        simp [heq, edgeNode]
      · have heq : e = ⟨eb, Or.inr hcb⟩ := Subtype.ext (huniqB e.1 ⟨he, hec⟩)
        simp [heq, edgeNode]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, edgeNode,
        Sum.inr.injEq, Sum.inl.injEq]
      rintro (rfl | rfl) <;> assumption
  · simp [neighborSet, physicalGraph, Adj, internal, edgeNode]


theorem internal_degree (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) (v : F.Vertex) :
    ((physicalGraph c a b).neighborSet (internal c a b v)).ncard = 2 := by
  obtain ⟨ea, eb, hca, hcb, hs⟩ := internal_neighborSet c a b hF hc v
  rw [hs, Set.ncard_pair]
  intro h
  have heq : ea = eb := Sum.inl.inj (Sum.inr.inj h)
  exact hab (hca.symm.trans (heq ▸ hcb))


theorem edge_neighborSet_dangling (e : PairEdge c a b) (he : F.IsDangling e.1) :
    (physicalGraph c a b).neighborSet (edgeNode c a b e) =
      {internal c a b (F.ends e.1).1, terminal c a b ⟨e, he⟩} := by
  change (F.ends e.1).2 = none at he
  ext x
  rcases x with v | (f | t)
  · simp [neighborSet, physicalGraph, Adj, edgeNode, internal, terminal,
      Multipole.Incident, Multipole.IsDangling, he, eq_comm]
  · simp [neighborSet, physicalGraph, Adj, edgeNode, internal, terminal]
  · simp [neighborSet, physicalGraph, Adj, edgeNode, internal, terminal,
      Subtype.ext_iff, eq_comm]


theorem edge_neighborSet_internal (e : PairEdge c a b) (w : F.Vertex)
    (he : (F.ends e.1).2 = some w) :
    (physicalGraph c a b).neighborSet (edgeNode c a b e) =
      {internal c a b (F.ends e.1).1, internal c a b w} := by
  ext x
  rcases x with v | (f | t)
  · simp [neighborSet, physicalGraph, Adj, edgeNode, internal, 
      Multipole.Incident, he, eq_comm]
  · simp [neighborSet, physicalGraph, Adj, edgeNode, internal]
  · have hne : e ≠ t.1 := by
      intro h
      have ht := t.2
      rw [← h] at ht
      exact Option.some_ne_none w (he.symm.trans ht)
    simp [neighborSet, physicalGraph, Adj, edgeNode, internal, hne]


theorem edge_degree (hF : F.IsOfDegree k) (e : PairEdge c a b) :
    ((physicalGraph c a b).neighborSet (edgeNode c a b e)).ncard = 2 := by
  cases he : (F.ends e.1).2 with
  | none =>
    rw [edge_neighborSet_dangling c a b e he, Set.ncard_pair]
    exact Sum.inl_ne_inr
  | some w =>
    rw [edge_neighborSet_internal c a b e w he, Set.ncard_pair]
    intro h
    have hw := Sum.inl.inj h
    apply hF.1 e.1 w
    exact Prod.ext hw he


theorem source_reachable_of_incident (e f : PairEdge c a b) (v : F.Vertex)
    (he : F.Incident v e.1) (hf : F.Incident v f.1) :
    (twoColourGraph c a b).Reachable e.1 f.1 := by
  by_cases hef : e.1 = f.1
  · exact hef ▸ Reachable.refl _
  · exact (twoColourGraph_adj.2 ⟨hef, e.2, f.2, v, he, hf⟩).reachable


export KempeClawFree.MultipoleKempe.MultipolePaths (readEdge)

theorem readEdge_adj_reachable (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    {x y : Node c a b} (hxy : (physicalGraph c a b).Adj x y) :
    (twoColourGraph c a b).Reachable (readEdge c a b hF hc x).1
      (readEdge c a b hF hc y).1 := by
  rcases x with v | (e | t) <;> rcases y with w | (f | s)
  · exact hxy.elim
  · exact source_reachable_of_incident c a b _ _ v
      (existsUnique_incident hF hc v a).choose_spec.1.1 hxy
  · exact hxy.elim
  · exact source_reachable_of_incident c a b _ _ w hxy
      (existsUnique_incident hF hc w a).choose_spec.1.1
  · exact hxy.elim
  · change e = s.1 at hxy
    change (twoColourGraph c a b).Reachable e.1 s.1.1
    rw [hxy]
  · exact hxy.elim
  · change f = t.1 at hxy
    change (twoColourGraph c a b).Reachable t.1.1 f.1
    rw [hxy]
  · exact hxy.elim


theorem edge_reachable_iff (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (e f : PairEdge c a b) :
    (physicalGraph c a b).Reachable (edgeNode c a b e) (edgeNode c a b f) ↔
      (twoColourGraph c a b).Reachable e.1 f.1 := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    have hmap : ∀ x y, Relation.ReflTransGen (physicalGraph c a b).Adj x y →
        (twoColourGraph c a b).Reachable (readEdge c a b hF hc x).1
          (readEdge c a b hF hc y).1 := by
      intro x y hxy
      induction hxy with
      | refl => exact Reachable.refl _
      | tail _ hadj ih => exact ih.trans (readEdge_adj_reachable c a b hF hc hadj)
    exact hmap _ _ h
  · intro h
    rw [reachable_iff_reflTransGen] at h
    have hmap : ∀ g, Relation.ReflTransGen (twoColourGraph c a b).Adj e.1 g →
        ∀ hg : c g = a ∨ c g = b,
        (physicalGraph c a b).Reachable (edgeNode c a b e) (edgeNode c a b ⟨g, hg⟩) := by
      intro g heg
      induction heg with
      | refl => intro hg; exact Reachable.refl _
      | @tail g j hpath hadj ih =>
        intro hj
        obtain ⟨_, hg, _, v, hvg, hvj⟩ := twoColourGraph_adj.1 hadj
        exact (ih hg).trans ((show (physicalGraph c a b).Adj
          (edgeNode c a b ⟨g, hg⟩) (internal c a b v) from hvg).reachable.trans
          (show (physicalGraph c a b).Adj (internal c a b v)
            (edgeNode c a b ⟨j, hj⟩) from hvj).reachable)
    exact hmap _ h f.2


export KempeClawFree.MultipoleKempe.MultipolePaths (componentSet)

theorem chain_mem_iff_reachable {S : Set F.Edge} (hS : IsChain c a b S)
    {e : F.Edge} (he : e ∈ S) (f : F.Edge) :
    f ∈ S ↔ (twoColourGraph c a b).Reachable e f := by
  obtain ⟨seed, _, rfl⟩ := hS
  exact ⟨fun hf => he.symm.trans hf, fun hef => he.trans hef⟩


theorem componentSet_iff_reachable (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    {S : Set F.Edge} (hS : IsChain c a b S) (e : PairEdge c a b) (he : e.1 ∈ S)
    (x : Node c a b) :
    x ∈ componentSet c a b S ↔
      (physicalGraph c a b).Reachable (edgeNode c a b e) x := by
  rcases x with v | (f | t)
  · constructor
    · rintro ⟨f, hf, hvf⟩
      let fp : PairEdge c a b := ⟨f, IsChainOf.colour hS hf⟩
      exact ((edge_reachable_iff c a b hF hc e fp).2
        ((chain_mem_iff_reachable c a b hS he f).1 hf)).trans
        (show (physicalGraph c a b).Adj (edgeNode c a b fp) (internal c a b v)
          from hvf).reachable
    · intro hr
      let f := readEdge c a b hF hc (.inl v)
      have hf : F.Incident v f.1 := (existsUnique_incident hF hc v a).choose_spec.1.1
      have hrf := hr.trans (show (physicalGraph c a b).Adj
        (internal c a b v) (edgeNode c a b f) from hf).reachable
      exact ⟨f.1, (chain_mem_iff_reachable c a b hS he f.1).2
        ((edge_reachable_iff c a b hF hc e f).1 hrf), hf⟩
  · exact (chain_mem_iff_reachable c a b hS he f.1).trans
      (edge_reachable_iff c a b hF hc e f).symm
  · have hadj : (physicalGraph c a b).Adj (edgeNode c a b t.1) (terminal c a b t) := rfl
    change t.1.1 ∈ S ↔ _
    rw [chain_mem_iff_reachable c a b hS he t.1.1,
      ← edge_reachable_iff c a b hF hc e t.1]
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩


theorem degree_one_iff_terminal (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) (x : Node c a b) :
    ((physicalGraph c a b).neighborSet x).ncard = 1 ↔
      ∃ t : Terminal c a b, x = terminal c a b t := by
  rcases x with v | (e | t)
  · have hd := internal_degree c a b hF hc hab v
    dsimp only [internal] at hd
    rw [hd]
    simp [terminal]
  · have hd := edge_degree c a b hF e
    dsimp only [edgeNode] at hd
    rw [hd]
    simp [terminal]
  · exact ⟨fun _ => ⟨t, rfl⟩, fun _ => terminal_degree c a b t⟩


theorem degree_le_two (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) (x : Node c a b) :
    ((physicalGraph c a b).neighborSet x).ncard ≤ 2 := by
  rcases x with v | (e | t)
  · exact (internal_degree c a b hF hc hab v).le
  · exact (edge_degree c a b hF e).le
  · exact (terminal_degree c a b t).le.trans (by decide)


/-- Every chain containing a dangling edge is a physical path, with exactly two
dangling edges. Its support includes every subdivision vertex and internal vertex. -/
theorem chain_spanning_path (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) {S : Set F.Edge} (hS : IsChain c a b S)
    (s : Terminal c a b) (hs : s.1.1 ∈ S) :
    ∃ (t : Terminal c a b)
      (p : (physicalGraph c a b).Walk (terminal c a b s) (terminal c a b t)),
      s ≠ t ∧ p.IsPath ∧
      (∀ x, x ∈ p.support ↔ x ∈ componentSet c a b S) ∧
      (∀ e, e ∈ S → (F.IsDangling e ↔ e = s.1.1 ∨ e = t.1.1)) := by
  classical
  obtain ⟨v, p, hp, hne, hsupp, hends⟩ := exists_spanning_path_of_degree_one
    (degree_le_two c a b hF hc hab) (terminal c a b s) (terminal_degree c a b s)
  have hvdeg := (hends v p.end_mem_support).2 (Or.inr rfl)
  obtain ⟨t, rfl⟩ := (degree_one_iff_terminal c a b hF hc hab v).1 hvdeg
  have hadj : (physicalGraph c a b).Adj (edgeNode c a b s.1) (terminal c a b s) := rfl
  have hsupport : ∀ x, x ∈ p.support ↔ x ∈ componentSet c a b S := by
    intro x
    rw [hsupp, componentSet_iff_reachable c a b hF hc hS s.1 hs]
    exact ⟨fun h => hadj.reachable.trans h, fun h => hadj.symm.reachable.trans h⟩
  refine ⟨t, p, fun h => hne (congrArg (terminal c a b) h), hp, hsupport, ?_⟩
  intro e he
  constructor
  · intro hd
    let u : Terminal c a b := ⟨⟨e, IsChainOf.colour hS he⟩, hd⟩
    have hu : terminal c a b u ∈ p.support := (hsupport _).2 he
    have hue := (hends _ hu).1 (terminal_degree c a b u)
    rcases hue with hue | hue
    · left
      exact congrArg (fun x : Terminal c a b => x.1.1) (Sum.inr.inj (Sum.inr.inj hue))
    · right
      exact congrArg (fun x : Terminal c a b => x.1.1) (Sum.inr.inj (Sum.inr.inj hue))
  · rintro (rfl | rfl)
    · exact s.2
    · exact t.2


/-- Specifying two distinct dangling edges of a chain specifies its path endpoints. -/
theorem chain_path_between (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) {S : Set F.Edge} (hS : IsChain c a b S)
    (s t : Terminal c a b) (hs : s.1.1 ∈ S) (ht : t.1.1 ∈ S) (hst : s ≠ t) :
    ∃ p : (physicalGraph c a b).Walk (terminal c a b s) (terminal c a b t),
      p.IsPath ∧ (∀ x, x ∈ p.support ↔ x ∈ componentSet c a b S) := by
  obtain ⟨t', p, _, hp, hsupp, hends⟩ := chain_spanning_path c a b hF hc hab hS s hs
  rcases (hends t.1.1 ht).1 t.2 with heq | heq
  · exact (hst (Subtype.ext (Subtype.ext heq.symm))).elim
  · have htt' : t = t' := Subtype.ext (Subtype.ext heq)
    subst t'
    exact ⟨p, hp, hsupp⟩


/-- A chain with no dangling edge is a physical cycle. Parallel source edges keep
their distinct subdivision nodes, so a digon is represented by a four-cycle. -/
theorem chain_spanning_cycle (hF : F.IsOfDegree k) (hc : F.IsColouring k c)
    (hab : a ≠ b) {S : Set F.Edge} (hS : IsChain c a b S)
    (hn : ∀ e ∈ S, ¬ F.IsDangling e) :
    ∃ (e : PairEdge c a b)
      (p : (physicalGraph c a b).Walk (edgeNode c a b e) (edgeNode c a b e)),
      p.IsCycle ∧ (∀ x, x ∈ p.support ↔ x ∈ componentSet c a b S) := by
  classical
  obtain ⟨e, hec, hcomp⟩ := hS
  have he : e ∈ S := hcomp ▸ Reachable.refl e
  have hS : IsChain c a b S := ⟨e, hec, hcomp⟩
  let ep : PairEdge c a b := ⟨e, hec⟩
  obtain ⟨p, hp, hsupport⟩ := exists_spanning_cycle_of_component_degree_two
    (edgeNode c a b ep) (by
      intro x hx
      have hxs := (componentSet_iff_reachable c a b hF hc hS ep he x).2 hx
      rcases x with v | (f | t)
      · exact internal_degree c a b hF hc hab v
      · exact edge_degree c a b hF f
      · exact (hn t.1.1 hxs t.2).elim)
  exact ⟨ep, p, hp, fun x => (hsupport x).trans
    (componentSet_iff_reachable c a b hF hc hS ep he x).symm⟩


end KempeClawFreeProofs.MultipolePaths

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.MultipoleKempe.MultipolePaths
export KempeClawFreeProofs.MultipolePaths (internal_adj_edge edge_adj_terminal terminal_neighborSet terminal_degree internal_neighborSet internal_degree edge_neighborSet_dangling edge_neighborSet_internal edge_degree source_reachable_of_incident readEdge_adj_reachable edge_reachable_iff chain_mem_iff_reachable componentSet_iff_reachable degree_one_iff_terminal degree_le_two chain_spanning_path chain_path_between chain_spanning_cycle)
end KempeClawFree.MultipoleKempe.MultipolePaths
