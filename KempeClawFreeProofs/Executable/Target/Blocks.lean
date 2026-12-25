import KempeClawFreeProofs.Executable.Target.Incidence
import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.SimpleGraph
import Mathlib.Logic.Equiv.Fin.Basic

namespace KempeClawFreeProofs.Executable.Target

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles

namespace Blocks

variable (G : GraphData) {k : Nat} (hk : 0 < k) (hdeg : (graphMultipole G).IsOfDegree k)

theorem numbering_get (v : Fin G.n) (i : Fin k) :
    (Incidence.numbering G hdeg v i).val =
      ((incidence G).get v).get (Fin.cast (Incidence.length_eq G hdeg v).symm i) := rfl

theorem numbering_rank (v : Fin G.n) (e : Fin G.m)
    (he : (graphMultipole G).Incident v e) :
    (Incidence.numbering G hdeg v (rank G (incidence G) k hk v e)).val = e := by
  have hm := (Incidence.mem_iff G v e).mpr he
  have hi : ((incidence G).get v).idxOf e < k := by
    rw [← Incidence.length_eq G hdeg v]
    exact List.idxOf_lt_length_of_mem hm
  rw [numbering_get]
  simp only [rank, Nat.mod_eq_of_lt hi]
  exact List.idxOf_get _

def vertexEquiv : Fin (G.n * (k + (k - 1))) ≃
    KempeClawFree.RegularBlocks.Blocks.Vertex (graphMultipole G) k :=
  (finProdFinEquiv (m := G.n) (n := k + (k - 1))).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)

@[simp] theorem leftVertex_eq (v : Fin G.n) (i : Fin k) :
    vertexEquiv G (leftVertex v i) = (v, Sum.inl i) := by
  have h : leftVertex v i = finProdFinEquiv (v, Fin.castAdd (k-1) i) := by
    apply Fin.ext
    simp [leftVertex, blockVertex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp [vertexEquiv]

@[simp] theorem rightVertex_eq (v : Fin G.n) (j : Fin (k-1)) :
    vertexEquiv G (rightVertex v j) = (v, Sum.inr j) := by
  have h : rightVertex v j = finProdFinEquiv (v, Fin.natAdd k j) := by
    apply Fin.ext
    simp [rightVertex, blockVertex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp [vertexEquiv]

theorem rank_numbering (v : Fin G.n) (i : Fin k) :
    rank G (incidence G) k hk v (Incidence.numbering G hdeg v i).val = i := by
  apply (Incidence.numbering G hdeg v).injective
  apply Subtype.ext
  exact numbering_rank G hk hdeg v _ (Incidence.numbering G hdeg v i).property

include hdeg in
theorem ends_ne (e : Fin G.m) : (G.ends.get e).1 ≠ (G.ends.get e).2 := by
  intro h
  exact hdeg.1 e (G.ends.get e).1 (by simp [h])

theorem incident_ends (e : Fin G.m) (v w : Fin G.n) (hne : v ≠ w)
    (hv : (graphMultipole G).Incident v e) (hw : (graphMultipole G).Incident w e) :
    G.ends.get e = (v,w) ∨ G.ends.get e = (w,v) := by
  change (_ = v ∨ some _ = some v) at hv
  change (_ = w ∨ some _ = some w) at hw
  simp only [Option.some.injEq] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact (hne (hv.symm.trans hw)).elim
  · exact Or.inl (Prod.ext hv hw)
  · exact Or.inr (Prod.ext hw hv)
  · exact (hne (hv.symm.trans hw)).elim

theorem tag_complete (t : BlockTag G k) : t ∈ blockTags G k := by
  rcases t with ⟨v,i,j⟩ | e
  · simp [blockTags]
  · simp [blockTags]

theorem tag_adj (t : BlockTag G k) :
    (KempeClawFree.RegularBlocks.Blocks.blocks (graphMultipole G) (Incidence.numbering G hdeg)).Adj
      (vertexEquiv G (blockEnds G k hk (incidence G) t).1)
      (vertexEquiv G (blockEnds G k hk (incidence G) t).2) := by
  rcases t with ⟨v,i,j⟩ | e
  · simp only [blockEnds, leftVertex_eq, rightVertex_eq]
    exact rfl
  · simp only [blockEnds, leftVertex_eq]
    exact ⟨ends_ne G hdeg e,
      (numbering_rank G hk hdeg _ e (Or.inl rfl)).trans
        (numbering_rank G hk hdeg _ e (Or.inr rfl)).symm⟩

theorem exists_tag (x y : KempeClawFree.RegularBlocks.Blocks.Vertex (graphMultipole G) k)
    (h : (KempeClawFree.RegularBlocks.Blocks.blocks (graphMultipole G)
      (Incidence.numbering G hdeg)).Adj x y) :
    ∃ t : BlockTag G k,
      (vertexEquiv G (blockEnds G k hk (incidence G) t).1 = x ∧
        vertexEquiv G (blockEnds G k hk (incidence G) t).2 = y) ∨
      (vertexEquiv G (blockEnds G k hk (incidence G) t).1 = y ∧
        vertexEquiv G (blockEnds G k hk (incidence G) t).2 = x) := by
  rcases x with ⟨v,i | j⟩ <;> rcases y with ⟨w,i' | j'⟩
  · obtain ⟨hne,he⟩ := h
    let e := (Incidence.numbering G hdeg v i).val
    have hv : (graphMultipole G).Incident v e := (Incidence.numbering G hdeg v i).property
    have hw : (graphMultipole G).Incident w e := by
      change (graphMultipole G).Incident w (Incidence.numbering G hdeg v i).val
      rw [he]
      exact (Incidence.numbering G hdeg w i').property
    refine ⟨.inr e, ?_⟩
    have ri : rank G (incidence G) k hk v e = i := rank_numbering G hk hdeg v i
    have rj : rank G (incidence G) k hk w e = i' := by
      change rank G (incidence G) k hk w (Incidence.numbering G hdeg v i).val = i'
      rw [he]
      exact rank_numbering G hk hdeg w i'
    rcases incident_ends G e v w hne hv hw with hp | hp
    · left
      simp [blockEnds, hp, ri, rj]
    · right
      simp [blockEnds, hp, ri, rj]
  · have hvw : v = w := h
    subst w
    exact ⟨.inl (v,i,j'), Or.inl (by simp [blockEnds])⟩
  · have hvw : v = w := h
    subst w
    exact ⟨.inl (v,i',j), Or.inr (by simp [blockEnds])⟩
  · exact h.elim

theorem graphOfList_adj (n : Nat) (es : List (Fin n × Fin n)) (v w : Fin n) :
    (graphOfList n es).graph.Adj v w ↔
      v ≠ w ∧ ((v,w) ∈ es ∨ (w,v) ∈ es) := by
  constructor
  · rintro ⟨hne,e,he | he⟩
    · exact ⟨hne, Or.inl (List.mem_iff_get.mpr ⟨e, (graphOfList_ends n es e).symm.trans he⟩)⟩
    · exact ⟨hne, Or.inr (List.mem_iff_get.mpr ⟨e, (graphOfList_ends n es e).symm.trans he⟩)⟩
  · rintro ⟨hne,he | he⟩
    · obtain ⟨e,he⟩ := List.mem_iff_get.mp he
      exact ⟨hne,e,Or.inl ((graphOfList_ends n es e).trans he)⟩
    · obtain ⟨e,he⟩ := List.mem_iff_get.mp he
      exact ⟨hne,e,Or.inr ((graphOfList_ends n es e).trans he)⟩

def graphIso : (blocks G k hk).graph ≃g
    KempeClawFree.RegularBlocks.Blocks.blocks (graphMultipole G) (Incidence.numbering G hdeg) where
  toEquiv := vertexEquiv G
  map_rel_iff' := by
    intro x y
    change Fin (G.n * (k + (k - 1))) at x y
    constructor
    · intro h
      obtain ⟨t, ht | ht⟩ := exists_tag G hk hdeg _ _ h
      · apply (graphOfList_adj _ _ x y).mpr
        refine ⟨fun hxy => h.ne (congrArg (vertexEquiv G) hxy), Or.inl ?_⟩
        apply List.mem_map.mpr
        refine ⟨t, tag_complete G t, ?_⟩
        exact Prod.ext ((vertexEquiv G).injective ht.1) ((vertexEquiv G).injective ht.2)
      · apply (graphOfList_adj _ _ x y).mpr
        refine ⟨fun hxy => h.ne (congrArg (vertexEquiv G) hxy), Or.inr ?_⟩
        apply List.mem_map.mpr
        refine ⟨t, tag_complete G t, ?_⟩
        exact Prod.ext ((vertexEquiv G).injective ht.1) ((vertexEquiv G).injective ht.2)
    · intro h
      rcases (graphOfList_adj _ _ x y).mp h with ⟨_, he | he⟩
      · obtain ⟨t,_,ht⟩ := List.mem_map.mp he
        have hh := tag_adj G hk hdeg t
        rw [ht] at hh
        exact hh
      · obtain ⟨t,_,ht⟩ := List.mem_map.mp he
        have hh := tag_adj G hk hdeg t
        rw [ht] at hh
        exact hh.symm

def readVertex (v : KempeClawFree.RegularBlocks.Blocks.Vertex (graphMultipole G) k) : Option (Fin G.m) :=
  match v.2 with
  | .inl i => some (Incidence.numbering G hdeg v.1 i).val
  | .inr _ => none

theorem read_link_first (e : Fin G.m) :
    readVertex G hdeg (vertexEquiv G (blockEnds G k hk (incidence G) (.inr e)).1) = some e := by
  change readVertex G hdeg (vertexEquiv G (leftVertex (G.ends.get e).1
    (rank G (incidence G) k hk (G.ends.get e).1 e))) = some e
  rw [leftVertex_eq]
  exact congrArg some (numbering_rank G hk hdeg _ e (Or.inl rfl))

theorem read_link_second (e : Fin G.m) :
    readVertex G hdeg (vertexEquiv G (blockEnds G k hk (incidence G) (.inr e)).2) = some e := by
  change readVertex G hdeg (vertexEquiv G (leftVertex (G.ends.get e).2
    (rank G (incidence G) k hk (G.ends.get e).2 e))) = some e
  rw [leftVertex_eq]
  exact congrArg some (numbering_rank G hk hdeg _ e (Or.inr rfl))

include hdeg in
theorem tag_pair_injective : Function.Injective (fun t : BlockTag G k =>
    s((blockEnds G k hk (incidence G) t).1, (blockEnds G k hk (incidence G) t).2)) := by
  intro t u h
  have hm := congrArg (Sym2.map (vertexEquiv G (k := k))) h
  simp only [Sym2.map_mk, Sym2.eq_iff] at hm
  rcases t with ⟨v,i,j⟩ | e <;> rcases u with ⟨w,i',j'⟩ | f
  · simp only [blockEnds, leftVertex_eq, rightVertex_eq, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      and_false, or_false] at hm
    obtain ⟨⟨rfl,rfl⟩,⟨_,rfl⟩⟩ := hm
    rfl
  · simp [blockEnds] at hm
  · simp [blockEnds] at hm
  · apply congrArg Sum.inr
    rcases hm with ⟨ha,_⟩ | ⟨ha,_⟩
    · have hr := congrArg (readVertex G hdeg) ha
      rw [read_link_first, read_link_first] at hr
      exact Option.some.inj hr
    · have hr := congrArg (readVertex G hdeg) ha
      rw [read_link_first, read_link_second] at hr
      exact Option.some.inj hr

theorem tags_eq : blockTags G k =
    ((List.finRange G.n).product ((List.finRange k).product (List.finRange (k-1)))).map Sum.inl ++
      (List.finRange G.m).map Sum.inr := by
  simp [blockTags, List.product, List.map_flatMap, List.map_map, Function.comp_def]

theorem tags_nodup : (blockTags G k).Nodup := by
  rw [tags_eq]
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact ((List.nodup_finRange G.n).product
      ((List.nodup_finRange k).product (List.nodup_finRange (k-1)))).map Sum.inl_injective
  · exact (List.nodup_finRange G.m).map Sum.inr_injective
  · intro x hx y hy hxy
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    exact Sum.inl_ne_inr (ha.trans (hxy.trans hb.symm))

def tagAt (e : Fin (blocks G k hk).m) : BlockTag G k :=
  (blockTags G k).get (Fin.cast (by simp [blocks, graphOfList]) e)

theorem tagAt_injective : Function.Injective (tagAt G hk) := by
  intro e f h
  have hh := (List.nodup_iff_injective_get.mp (tags_nodup G (k := k))) h
  exact Fin.ext (congrArg (fun z : Fin (blockTags G k).length => z.val) hh)

theorem table_ends (e : Fin (blocks G k hk).m) :
    (blocks G k hk).ends.get e = blockEnds G k hk (incidence G) (tagAt G hk e) := by
  calc _ = ((blockTags G k).map (blockEnds G k hk (incidence G))).get e :=
      graphOfList_ends _ _ e
    _ = _ := by
      change ((blockTags G k).map (blockEnds G k hk (incidence G)))[e.val] = _
      rw [List.getElem_map]
      rfl

include hdeg in
theorem simple : (blocks G k hk).Simple := by
  constructor
  · intro e he
    have ha := tag_adj G hk hdeg (tagAt G hk e)
    rw [← table_ends] at ha
    exact ha.ne (congrArg (vertexEquiv G) he)
  · intro e f hef
    apply tagAt_injective G hk
    apply tag_pair_injective G hk hdeg
    change s((blocks G k hk).ends.get e |>.1, (blocks G k hk).ends.get e |>.2) =
      s((blocks G k hk).ends.get f |>.1, (blocks G k hk).ends.get f |>.2) at hef
    simp only [table_ends] at hef
    exact hef

noncomputable def edgeEquiv : Fin (blocks G k hk).m ≃
    (KempeClawFree.RegularBlocks.Blocks.blocks (graphMultipole G) (Incidence.numbering G hdeg)).edgeSet :=
  (KempeClawFreeProofs.Executable.GraphData.edgeEquiv _ (simple G hk hdeg)).trans
    (graphIso G hk hdeg).mapEdgeSet

theorem edgeEquiv_val (e : Fin (blocks G k hk).m) :
    (edgeEquiv G hk hdeg e).val =
      s(vertexEquiv G (blockEnds G k hk (incidence G) (tagAt G hk e)).1,
        vertexEquiv G (blockEnds G k hk (incidence G) (tagAt G hk e)).2) := by
  change Sym2.map (vertexEquiv G (k := k))
    s(((blocks G k hk).ends.get e).1, ((blocks G k hk).ends.get e).2) = _
  rw [table_ends]
  rfl

theorem residue_lookup (c : Vector (Fin k) G.m) (v : Fin G.n) (i : Fin k) (j : Fin (k-1)) :
    blockColour G k hk (incidence G) c (.inl (v,i,j)) =
      c.get (Incidence.numbering G hdeg v (KempeClawFree.RegularBlocks.Blocks.residue i j)).val := by
  have hi : (i.val + j.val + 1) % k < ((incidence G).get v).length := by
    rw [Incidence.length_eq G hdeg v]
    exact Nat.mod_lt _ hk
  dsimp only [blockColour]
  rw [List.getElem?_eq_getElem hi]
  rw [numbering_get]
  congr 1

theorem tag_colour (c : Vector (Fin k) G.m) (t : BlockTag G k) :
    blockColour G k hk (incidence G) c t =
      KempeClawFree.RegularBlocks.Blocks.liftPair (Incidence.numbering G hdeg) c.get
        (vertexEquiv G (blockEnds G k hk (incidence G) t).1)
        (vertexEquiv G (blockEnds G k hk (incidence G) t).2) := by
  rcases t with ⟨v,i,j⟩ | e
  · rw [residue_lookup G hk hdeg c v i j]
    simp only [blockEnds, leftVertex_eq, rightVertex_eq,
      KempeClawFree.RegularBlocks.Blocks.liftPair]
  · simp only [blockColour, blockEnds, leftVertex_eq, KempeClawFree.RegularBlocks.Blocks.liftPair]
    rw [numbering_rank G hk hdeg _ e (Or.inl rfl),
      numbering_rank G hk hdeg _ e (Or.inr rfl)]
    simp

theorem colours_get (c : Vector (Fin k) G.m) (e : Fin (blocks G k hk).m) :
    (blockColours G k hk c).get e =
      KempeClawFree.RegularBlocks.Blocks.liftSym (Incidence.numbering G hdeg) c.get
        (edgeEquiv G hk hdeg e).val := by
  calc _ = blockColour G k hk (incidence G) c (tagAt G hk e) := by
        change (Vector.ofFn _).get e = _
        rw [KempeClawFree.Executable.Target.vector_get_ofFn, listVector_get]
        rfl
    _ = _ := by
      rw [edgeEquiv_val]
      exact tag_colour G hk hdeg c (tagAt G hk e)

end Blocks

end KempeClawFreeProofs.Executable.Target
