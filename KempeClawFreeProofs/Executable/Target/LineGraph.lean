import KempeClawFreeProofs.Executable.Target.Incidence
import KempeClawFreeProofs.Executable.SimpleGraph
import KempeClawFreeProofs.LineGraph
import KempeClawFreeProofs.IsoMoves

namespace KempeClawFreeProofs.Executable.Target.LineGraph

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.KempeChanges

theorem pairs_mem {α : Type} {xs : List α} (hn : xs.Nodup) {a b : α}
    (h : (a, b) ∈ pairs xs) : a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, he⟩ | h
    · cases he
      exact ⟨by simp, by simp [hy], fun hxy => hn'.1 (hxy ▸ hy)⟩
    · obtain ⟨ha, hb, hab⟩ := ih hn'.2 h
      exact ⟨by simp [ha], by simp [hb], hab⟩

theorem pairs_mem_or {α : Type} {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) :
    (a, b) ∈ pairs xs ∨ (b, a) ∈ pairs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · have hb' : b ∈ xs := hb.resolve_left (Ne.symm hab)
      exact .inl (by simp [pairs, hb'])
    · rcases hb with rfl | hb
      · exact .inr (by simp [pairs, ha])
      · rcases ih ha hb with h | h
        · exact .inl (List.mem_append_right _ h)
        · exact .inr (List.mem_append_right _ h)

theorem pairs_symm_nodup {α : Type} {xs : List α} (hn : xs.Nodup) :
    ((pairs xs).map (fun p => s(p.1, p.2))).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [pairs, List.map_append, List.map_map, Function.comp_def]
    apply List.nodup_append.mpr
    refine ⟨hn'.2.map (fun _ _ h => Sym2.congr_right.mp h), ih hn'.2, ?_⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨b,c⟩, hbc, heq⟩ := List.mem_map.mp hv
    obtain ⟨hb, hc, _⟩ := pairs_mem hn'.2 hbc
    have hxm : x ∈ s(b,c) := by
      rw [heq, ← huv]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hxm with rfl | rfl
    · exact hn'.1 hb
    · exact hn'.1 hc

def edgeList (G : GraphData) : List (Fin G.m × Fin G.m) :=
  (List.finRange G.n).flatMap fun v => pairs ((incidence G).get v)

theorem incident_iff_mem (G : GraphData) (v : Fin G.n) (e : Fin G.m) :
    (graphMultipole G).Incident v e ↔ v ∈ G.edgeSymm e := by
  simp [Multipole.Incident, GraphData.edgeSymm, eq_comm]

theorem common_host_unique (G : GraphData) (hG : G.Simple) {e f : Fin G.m}
    (hef : e ≠ f) {v w : Fin G.n}
    (hve : (graphMultipole G).Incident v e) (hvf : (graphMultipole G).Incident v f)
    (hwe : (graphMultipole G).Incident w e) (hwf : (graphMultipole G).Incident w f) : v = w := by
  by_contra hvw
  have he : G.edgeSymm e = s(v,w) := (Sym2.mem_and_mem_iff hvw).mp
    ⟨(incident_iff_mem G v e).mp hve, (incident_iff_mem G w e).mp hwe⟩
  have hf : G.edgeSymm f = s(v,w) := (Sym2.mem_and_mem_iff hvw).mp
    ⟨(incident_iff_mem G v f).mp hvf, (incident_iff_mem G w f).mp hwf⟩
  exact hef (hG.2 (he.trans hf.symm))

theorem edgeList_symm_nodup (G : GraphData) (hG : G.Simple) :
    ((edgeList G).map (fun p => s(p.1,p.2))).Nodup := by
  unfold edgeList
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => pairs_symm_nodup (Incidence.nodup G v), ?_⟩
  apply (List.nodup_finRange G.n).imp
  intro v w hvw t htv htw
  obtain ⟨⟨e,f⟩, hef, he⟩ := List.mem_map.mp htv
  obtain ⟨⟨g,h⟩, hgh, hh⟩ := List.mem_map.mp htw
  obtain ⟨hve,hvf,hne⟩ := pairs_mem (Incidence.nodup G v) hef
  obtain ⟨hwg,hwh,_⟩ := pairs_mem (Incidence.nodup G w) hgh
  have hs : s(e,f) = s(g,h) := he.trans hh.symm
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hvw (common_host_unique G hG hne
      ((Incidence.mem_iff G v _).mp hve) ((Incidence.mem_iff G v _).mp hvf)
      ((Incidence.mem_iff G w _).mp hwg) ((Incidence.mem_iff G w _).mp hwh))
  · exact hvw (common_host_unique G hG hne
      ((Incidence.mem_iff G v _).mp hve) ((Incidence.mem_iff G v _).mp hvf)
      ((Incidence.mem_iff G w _).mp hwh) ((Incidence.mem_iff G w _).mp hwg))

theorem table_ends (G : GraphData) (i : Fin (lineGraph G).m) :
    (lineGraph G).ends.get i = (edgeList G).get i :=
  KempeClawFree.Executable.Target.graphOfList_ends _ _ i

theorem simple (G : GraphData) (hG : G.Simple) : (lineGraph G).Simple := by
  constructor
  · intro i
    rw [table_ends]
    have hi := List.get_mem (edgeList G) i
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hi
    exact (pairs_mem (Incidence.nodup G v) hv).2.2
  · intro i j hij
    change Fin (edgeList G).length at i j
    apply Fin.ext
    have hi : i.val < ((edgeList G).map (fun p => s(p.1,p.2))).length := by
      simpa only [List.length_map] using (i.isLt : i.val < (edgeList G).length)
    have hj : j.val < ((edgeList G).map (fun p => s(p.1,p.2))).length := by
      simpa only [List.length_map] using (j.isLt : j.val < (edgeList G).length)
    apply (edgeList_symm_nodup G hG).getElem_inj_iff.mp
      (show ((edgeList G).map (fun p => s(p.1,p.2)))[i.val]'hi =
        ((edgeList G).map (fun p => s(p.1,p.2)))[j.val]'hj from ?_)
    simp only [GraphData.edgeSymm] at hij
    rw [table_ends G i, table_ends G j] at hij
    change (s(((edgeList G).get i).1, ((edgeList G).get i).2) : Sym2 (Fin G.m)) =
      s(((edgeList G).get j).1, ((edgeList G).get j).2) at hij
    simpa only [List.getElem_map, List.get_eq_getElem] using hij

theorem adj_iff (G : GraphData) (e f : Fin G.m) :
    (lineGraph G).graph.Adj e f ↔
      e ≠ f ∧ ∃ v, (graphMultipole G).Incident v e ∧ (graphMultipole G).Incident v f := by
  constructor
  · rintro ⟨hne, i, hi | hi⟩
    · rw [table_ends] at hi
      have hm : (e,f) ∈ edgeList G := hi ▸ List.get_mem _ i
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hm
      obtain ⟨he,hf,_⟩ := pairs_mem (Incidence.nodup G v) hv
      exact ⟨hne, v, (Incidence.mem_iff G v e).mp he, (Incidence.mem_iff G v f).mp hf⟩
    · rw [table_ends] at hi
      have hm : (f,e) ∈ edgeList G := hi ▸ List.get_mem _ i
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hm
      obtain ⟨hf,he,_⟩ := pairs_mem (Incidence.nodup G v) hv
      exact ⟨hne, v, (Incidence.mem_iff G v e).mp he, (Incidence.mem_iff G v f).mp hf⟩
  · rintro ⟨hne, v, he, hf⟩
    have hm := pairs_mem_or ((Incidence.mem_iff G v e).mpr he)
      ((Incidence.mem_iff G v f).mpr hf) hne
    rcases hm with hm | hm
    · have hl : (e,f) ∈ edgeList G := List.mem_flatMap.mpr ⟨v, List.mem_finRange _, hm⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
      exact ⟨hne, i, .inl ((table_ends G i).trans hi)⟩
    · have hl : (f,e) ∈ edgeList G := List.mem_flatMap.mpr ⟨v, List.mem_finRange _, hm⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
      exact ⟨hne, i, .inr ((table_ends G i).trans hi)⟩

noncomputable def iso (G : GraphData) (hG : G.Simple) :
    (lineGraph G).graph ≃g G.graph.lineGraph where
  toEquiv := KempeClawFreeProofs.Executable.GraphData.edgeEquiv G hG
  map_rel_iff' := by
    intro e f
    change Fin G.m at e f
    change G.graph.lineGraph.Adj
      (KempeClawFreeProofs.Executable.GraphData.edgeEquiv G hG e)
      (KempeClawFreeProofs.Executable.GraphData.edgeEquiv G hG f) ↔
        (lineGraph G).graph.Adj e f
    rw [SimpleGraph.lineGraph_adj_iff_exists, adj_iff G]
    refine and_congr (KempeClawFreeProofs.Executable.GraphData.edgeEquiv G hG).injective.ne_iff ?_
    apply exists_congr
    intro v
    change (v ∈ G.edgeSymm e ∧ v ∈ G.edgeSymm f) ↔ _
    exact and_congr (incident_iff_mem G v e).symm (incident_iff_mem G v f).symm

section ColouringTransport

variable {V W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W} {k : Nat}

def pullback (ψ : H ≃g H') (c : H'.Coloring (Fin k)) : H.Coloring (Fin k) :=
  c.comap ψ.toHom

@[simp] theorem pullback_apply (ψ : H ≃g H') (c : H'.Coloring (Fin k)) (v : V) :
    pullback ψ c v = c (ψ v) := rfl

@[simp] theorem pullback_inverse (ψ : H ≃g H') (c : H'.Coloring (Fin k)) :
    pullback ψ.symm (pullback ψ c) = c := by
  apply DFunLike.ext
  intro v
  exact congrArg c (ψ.apply_symm_apply v)

theorem pullback_move (ψ : H ≃g H') {c d : H'.Coloring (Fin k)}
    (h : IsKempeChange H' c d) : IsKempeChange H (pullback ψ c) (pullback ψ d) := by
  obtain ⟨a,b,S,hab,hS,hd⟩ := h
  refine ⟨a,b,ψ ⁻¹' S,hab,?_,?_⟩
  · exact (IsoMoves.isChainOf_preimage_iff ψ c a b S).2 hS
  · change (⇑d) ∘ ψ = swapOn ((⇑c) ∘ ψ) a b (ψ ⁻¹' S)
    rw [IsoMoves.swapOn_preimage, hd]

theorem pullback_move_iff (ψ : H ≃g H') (c d : H'.Coloring (Fin k)) :
    IsKempeChange H (pullback ψ c) (pullback ψ d) ↔ IsKempeChange H' c d := by
  constructor
  · intro h
    simpa only [pullback_inverse] using pullback_move ψ.symm h
  · exact pullback_move ψ

theorem pullback_reachable (ψ : H ≃g H') {c d : H'.Coloring (Fin k)}
    (h : KempeEquivalent H' c d) :
    KempeEquivalent H (pullback ψ c) (pullback ψ d) :=
  h.lift (pullback ψ) (fun _ _ h => pullback_move ψ h)

theorem pullback_reachable_iff (ψ : H ≃g H') (c d : H'.Coloring (Fin k)) :
    KempeEquivalent H (pullback ψ c) (pullback ψ d) ↔ KempeEquivalent H' c d := by
  constructor
  · intro h
    simpa only [pullback_inverse] using pullback_reachable ψ.symm h
  · exact pullback_reachable ψ

end ColouringTransport

noncomputable def colouring (G : GraphData) (hG : G.Simple) {k : Nat}
    (c : G.graph.lineGraph.Coloring (Fin k)) : (lineGraph G).graph.Coloring (Fin k) :=
  pullback (iso G hG) c

@[simp] theorem colouring_apply (G : GraphData) (hG : G.Simple) {k : Nat}
    (c : G.graph.lineGraph.Coloring (Fin k)) (e : Fin G.m) :
    colouring G hG c e = c (KempeClawFreeProofs.Executable.GraphData.edgeEquiv G hG e) := rfl

theorem change_iff (G : GraphData) (hG : G.Simple) {k : Nat}
    (c d : G.graph.lineGraph.Coloring (Fin k)) :
    IsKempeChange (lineGraph G).graph (colouring G hG c) (colouring G hG d) ↔
      KempeClawFree.EdgeKempeChanges.IsEdgeKempeChange G.graph c d :=
  (pullback_move_iff (iso G hG) c d).trans
    (KempeClawFreeProofs.LineGraph.change_transfer G.graph k c d).symm

theorem reachable_iff (G : GraphData) (hG : G.Simple) {k : Nat}
    (c d : G.graph.lineGraph.Coloring (Fin k)) :
    KempeEquivalent (lineGraph G).graph (colouring G hG c) (colouring G hG d) ↔
      KempeClawFree.EdgeKempeChanges.EdgeKempeEquivalent G.graph c d :=
  (pullback_reachable_iff (iso G hG) c d).trans
    (KempeClawFreeProofs.LineGraph.transfer G.graph k c d)

end KempeClawFreeProofs.Executable.Target.LineGraph
