import KempeClawFree.RegularBlocks
import KempeClawFreeProofs.Blocks
import KempeClawFreeProofs.Protected.ChainTools

/-! # A Target Chain Projects to at Most One Source Chain

The coloring of the blocks is arbitrary. Internal block edges are compressed to the
source edge of color `a` at that block; consecutive images may be equal.
-/

namespace KempeClawFreeProofs.BlocksProjection

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
open KempeClawFreeProofs.Blocks KempeClawFreeProofs.Protected.ChainTools SimpleGraph
open KempeClawFree.EdgeKempeChanges (EdgeColouring IsEdgeKempeChain)

variable {G : Multipole} {k : ℕ}
variable (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e}) (hG : IsRegular G k)

export KempeClawFree.RegularBlocks.BlocksProjection (link)

theorem readG_link (ψ : EdgeColouring (blocks G num) k) (e : G.Edge) :
    readG G num hG ψ e = ψ (link num hG e) := rfl

theorem link_incident (e : G.Edge) (x : Vertex G k)
    (hx : x ∈ (link num hG e : Sym2 (Vertex G k))) : G.Incident x.1 e := by
  unfold link outerEdge at hx
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · simpa only [outer, Equiv.apply_symm_apply] using
      (otherEnd_spec hG (G.ends e).1 e).2

/-- An image has a color in the pair and is incident with every source block touched. -/
def Projects (ψ : EdgeColouring (blocks G num) k) (a b : Fin k)
    (ε : (blocks G num).edgeSet) (e : G.Edge) : Prop :=
  (readG G num hG ψ e = a ∨ readG G num hG ψ e = b) ∧
    ∀ x ∈ (ε : Sym2 (Vertex G k)), G.Incident x.1 e

theorem projects_link (ψ : EdgeColouring (blocks G num) k) (a b : Fin k)
    (e : G.Edge) (he : ψ (link num hG e) = a ∨ ψ (link num hG e) = b) :
    Projects num hG ψ a b (link num hG e) e :=
  ⟨he, link_incident num hG e⟩

theorem exists_projects (ψ : EdgeColouring (blocks G num) k) (a b : Fin k)
    (ε : (blocks G num).edgeSet) (hε : ψ ε = a ∨ ψ ε = b) :
    ∃ e, Projects num hG ψ a b ε e := by
  obtain ⟨z, hz⟩ := ε
  induction z using Sym2.ind with
  | mk x y =>
    have hadj : (blocks G num).Adj x y := (mem_edgeSet _).1 hz
    rcases x with ⟨g, i | j⟩ <;> rcases y with ⟨g', i' | j'⟩
    · have heq : (⟨s((g, .inl i), (g', .inl i')), hz⟩ : (blocks G num).edgeSet) =
          outerEdge num hG g i := by
        apply Subtype.ext
        change s((g, .inl i), (g', .inl i')) = s((g, .inl i), outer num hG g i)
        rw [eq_outer num hG hadj]
      refine ⟨(num g i).1, ?_, ?_⟩
      · rw [readG_eq num hG ψ (num g i).2]
        have hidx : (num g).symm ⟨(num g i).1, (num g i).2⟩ = i :=
          (num g).symm_apply_apply i
        rw [hidx, ← heq]
        exact hε
      · refine Sym2.forall_mem_pair.2 ⟨(num g i).2, ?_⟩
        rw [hadj.2]
        exact (num g' i').2
    · obtain rfl : g = g' := hadj
      obtain ⟨e, ⟨he, hce⟩, _⟩ :=
        existsUnique_incident hG.1 (isColouring_readG num hG ψ) g a
      exact ⟨e, Or.inl hce, Sym2.ball.2 ⟨he, he⟩⟩
    · obtain rfl : g = g' := hadj
      obtain ⟨e, ⟨he, hce⟩, _⟩ :=
        existsUnique_incident hG.1 (isColouring_readG num hG ψ) g a
      exact ⟨e, Or.inl hce, Sym2.ball.2 ⟨he, he⟩⟩
    · exact hadj.elim

theorem projects_reachable_of_common (ψ : EdgeColouring (blocks G num) k) (a b : Fin k)
    {ε δ : (blocks G num).edgeSet} {e f : G.Edge}
    (he : Projects num hG ψ a b ε e) (hf : Projects num hG ψ a b δ f)
    (x : Vertex G k) (hxε : x ∈ (ε : Sym2 (Vertex G k)))
    (hxδ : x ∈ (δ : Sym2 (Vertex G k))) :
    (twoColourGraph (readG G num hG ψ) a b).Reachable e f := by
  by_cases hef : e = f
  · exact hef ▸ Reachable.refl _
  · exact (twoColourGraph_adj.2
      ⟨hef, he.1, hf.1, x.1, he.2 x hxε, hf.2 x hxδ⟩).reachable

/-- Reflexive reachability, rather than adjacency, survives compression. -/
theorem projects_reachable (ψ : EdgeColouring (blocks G num) k) (a b : Fin k)
    {ε δ : (blocks G num).edgeSet} {e f : G.Edge}
    (he : Projects num hG ψ a b ε e) (hf : Projects num hG ψ a b δ f)
    (h : (twoColour (blocks G num).lineGraph (⇑ψ) a b).Reachable ε δ) :
    (twoColourGraph (readG G num hG ψ) a b).Reachable e f := by
  rw [reachable_iff_reflTransGen] at h
  have haux : ∀ δ, Relation.ReflTransGen
      (twoColour (blocks G num).lineGraph (⇑ψ) a b).Adj ε δ →
      ∀ f, Projects num hG ψ a b δ f →
        (twoColourGraph (readG G num hG ψ) a b).Reachable e f := by
    intro δ hpath
    induction hpath with
    | refl =>
      intro f hf
      obtain ⟨x, hx⟩ := KempeClawFreeProofs.LineGraph.exists_mem ε
      exact projects_reachable_of_common num hG ψ a b he hf x hx hx
    | @tail δ η hpath hadj ih =>
      intro f hf
      obtain ⟨d, hd⟩ := exists_projects num hG ψ a b δ hadj.2.1
      obtain ⟨_, x, hxδ, hxη⟩ := lineGraph_adj_iff_exists.1 hadj.1
      exact (ih d hd).trans
        (projects_reachable_of_common num hG ψ a b hd hf x hxδ hxη)
  exact haux δ h f hf

/--
Proves part of Lemma 5.4 (`lem:blocks`) of the paper.
-/
theorem difference_eq_link_preimage (ψ ψ' : EdgeColouring (blocks G num) k)
    (a b : Fin k) (hab : a ≠ b) (S : Set (blocks G num).edgeSet)
    (hS : IsEdgeKempeChain (blocks G num) ψ a b S)
    (hswap : ⇑ψ' = KempeClawFree.EdgeKempeChanges.swapOn (blocks G num) (⇑ψ) a b S) :
    difference (readG G num hG ψ) (readG G num hG ψ') =
      {e | link num hG e ∈ S} := by
  have hchain := (isEdgeKempeChain_iff ψ a b S).1 hS
  ext e
  change ψ (link num hG e) ≠ ψ' (link num hG e) ↔ _
  rw [hswap]
  by_cases he : link num hG e ∈ S
  · rw [KempeClawFree.EdgeKempeChanges.swapOn, ite_eq_left he]
    have hc := IsChainOf.colour hchain he
    rcases hc with hc | hc
    · simp [hc, hab, he]
    · simp [hc, hab.symm, he]
  · simp [KempeClawFree.EdgeKempeChanges.swapOn, he]

/--
Proves part of Lemma 5.4 (`lem:blocks`) of the paper.
A change on one chain of the block graph either leaves the coloring that is read back unchanged or
exchanges the same pair of colors on exactly one chain of `G`.
-/
theorem readG_swap_chain (ψ ψ' : EdgeColouring (blocks G num) k)
    (a b : Fin k) (hab : a ≠ b) (S : Set (blocks G num).edgeSet)
    (hS : IsEdgeKempeChain (blocks G num) ψ a b S)
    (hswap : ⇑ψ' = KempeClawFree.EdgeKempeChanges.swapOn (blocks G num) (⇑ψ) a b S) :
    readG G num hG ψ' = readG G num hG ψ ∨
      (IsChain (readG G num hG ψ) a b {e | link num hG e ∈ S} ∧
        readG G num hG ψ' = KempeClawFree.KempeChanges.swapOn
          (readG G num hG ψ) a b {e | link num hG e ∈ S}) := by
  classical
  have hrel := pRelated_readG_of_swapOn num hG ψ ψ' hswap
  have hdiff := difference_eq_link_preimage num hG ψ ψ' a b hab S hS hswap
  by_cases heq : readG G num hG ψ' = readG G num hG ψ
  · exact Or.inl heq
  right
  have hex : ∃ e, readG G num hG ψ e ≠ readG G num hG ψ' e := by
    by_contra h
    apply heq
    funext e
    exact (not_exists.mp h e |> not_not.mp).symm
  obtain ⟨e, he⟩ := hex
  have heS : link num hG e ∈ S := by
    change e ∈ {e | link num hG e ∈ S}
    rw [← hdiff]
    exact he
  have hchain := (isEdgeKempeChain_iff ψ a b S).1 hS
  have hclosed := difference_closed (isColouring_readG num hG ψ)
    (isColouring_readG num hG ψ') hrel
  rw [hdiff] at hclosed
  refine ⟨KempeClawFreeProofs.Cut.isChain_of_isClosed hclosed heS ?_, ?_⟩
  · intro f hf
    have hr : (twoColour (blocks G num).lineGraph (⇑ψ) a b).Reachable
        (link num hG e) (link num hG f) := by
      obtain ⟨seed, _, hcomp⟩ := hchain
      rw [hcomp] at heS hf
      exact heS.symm.trans hf
    exact projects_reachable num hG ψ a b
      (projects_link num hG ψ a b e (IsChainOf.colour hchain heS))
      (projects_link num hG ψ a b f (IsChainOf.colour hchain hf))
      hr
  · simpa only [hdiff] using difference_swap hrel

end KempeClawFreeProofs.BlocksProjection
