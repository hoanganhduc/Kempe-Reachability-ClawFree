import KempeClawFreeProofs.Blocks
import KempeClawFreeProofs.Kempe

/-!
# Lifting the Moves of `G` to `B(G)`

`lem:blocks`(c), forward direction: if `φ ∼_G φ'` for colorings `φ` and `φ'` of a multigraph
`G` with a numbering of the edges at every vertex, then `\overline{φ} ∼_{B(G)} \overline{φ'}`.

It suffices to lift one move. Let `φ'` be obtained from `φ` by the exchange of `{a, b}` on a
Kempe chain `Y`. Every edge of `B(G)` *reads* one edge of `G`: the edge `a^g_i b^g_{j+1}` of the
copy `Q_g` reads `e_m(g)`, where `m` is the residue of `i + j + 1`, and a link edge reads its
edge of `G`; the edge of `B(G)` has the color of the edge it reads under every lift, and every
end of it lies in the copy of an end of the edge it reads (`IsEdgeOf`). Let `W` be the set of
edges of `B(G)` colored `a` or `b` under `\overline{φ}` whose ends lie in copies `Q_g` of ends
`g` of edges of `Y`: these are the edges colored `a` or `b` of these copies and the link edges
of the edges of `Y`. An edge of `B(G)` lies in `W` exactly when the edge it reads lies in `Y`
(`mem_liftSet_iff`), because `Y` contains every edge colored `a` or `b` at an end of one of its
edges. Hence `\overline{φ'}` is the exchange of `a` and `b` on `W` (`coe_lift_swapOn`) and `W` is
closed (`isClosed_liftSet`), and `lem:closed-set`, applied in `B(G)`, gives the sequence of
edge-Kempe changes (`edgeKempeEquivalent_lift_of_isMove`, `edgeKempeEquivalent_lift`).

The regularity of `G` is not needed here: the lift is defined for every multipole with a
numbering of the edges at every vertex.
-/

namespace KempeClawFreeProofs.BlocksMoves

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Blocks KempeClawFreeProofs.Kempe
  SimpleGraph
open KempeClawFree.EdgeKempeChanges (EdgeColouring EdgeKempeEquivalent)

variable {k : ℕ} {G : Multipole} (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e})

/-! ## The Edge of `G` Read by an Edge of `B(G)` -/

/-- The edge `ε` of `B(G)` reads the edge `e` of `G`: under every lift, `ε` has the color of
`e`, and every end of `ε` lies in the copy of an end of `e`. -/
def IsEdgeOf (ε : (blocks G num).edgeSet) (e : G.Edge) : Prop :=
  (∀ ψ : G.Edge → Fin k, liftSym num ψ ε.1 = ψ e) ∧
    ∀ x ∈ (ε : Sym2 (Vertex G k)), G.Incident x.1 e

/-- The edge `a^g_i b^g_{j+1}` of the copy `Q_g` reads `e_m(g)`, where `m` is the residue of
`i + j + 1`: under every lift it has the color of `e_m(g)`. -/
theorem isEdgeOf_inner (g : G.Vertex) (i : Fin k) (j : Fin (k - 1)) :
    IsEdgeOf num ⟨s((g, .inl i), (g, .inr j)), (mem_edgeSet _).2 rfl⟩ (num g (residue i j)).1 :=
  ⟨fun _ => rfl, Sym2.ball.2 ⟨(num g _).2, (num g _).2⟩⟩

/-- The link edge of `e_i(g)` reads `e_i(g)`: under every lift it has the color of `e_i(g)`,
and its ends lie in the copies of the two ends of `e_i(g)`. -/
theorem isEdgeOf_outer {g g' : G.Vertex} {i i' : Fin k}
    (h : (blocks G num).Adj (g, .inl i) (g', .inl i')) :
    IsEdgeOf num ⟨s((g, .inl i), (g', .inl i')), h⟩ (num g i).1 := by
  refine ⟨fun ψ => ?_, Sym2.ball.2 ⟨(num g i).2, ?_⟩⟩
  · simp only [liftSym, Sym2.lift_mk, liftPair]
    exact ite_eq_left h.2
  · have h' := (num g' i').2
    rw [← h.2] at h'
    exact h'

/-- Every edge of `B(G)` is an edge `a^g_i b^g_{j+1}` of a copy or a link edge, so it reads an
edge of `G`. -/
theorem exists_isEdgeOf (ε : (blocks G num).edgeSet) : ∃ e, IsEdgeOf num ε e := by
  obtain ⟨z, hz⟩ := ε
  induction z using Sym2.ind with
  | mk x y =>
    have hadj : (blocks G num).Adj x y := (mem_edgeSet _).1 hz
    rcases x with ⟨g, i | j⟩ <;> rcases y with ⟨g', i' | j'⟩
    · exact ⟨_, isEdgeOf_outer num hadj⟩
    · obtain rfl : g = g' := hadj
      exact ⟨_, isEdgeOf_inner num g i j'⟩
    · obtain rfl : g = g' := hadj
      have heq : (⟨s((g, .inr j), (g, .inl i')), hz⟩ : (blocks G num).edgeSet) =
          ⟨s((g, .inl i'), (g, .inr j)), (mem_edgeSet _).2 rfl⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [heq]
      exact ⟨_, isEdgeOf_inner num g i' j⟩
    · exact (not_adj_inr_inr num hadj).elim

/-! ## The Set `W` -/

/-- `g` is an end of an edge of `Y`. -/
def Touches (Y : Set G.Edge) (g : G.Vertex) : Prop := ∃ e ∈ Y, G.Incident g e

/-- The set `W` of `lem:blocks`(c): the edges of `B(G)` colored `a` or `b` under `\overline{φ}`
whose ends lie in the copies `Q_g` of the ends `g` of the edges of `Y`. -/
def liftSet (φ : G.Edge → Fin k) (a b : Fin k) (Y : Set G.Edge) : Set (blocks G num).edgeSet :=
  {ε | (liftSym num φ ε.1 = a ∨ liftSym num φ ε.1 = b) ∧
    ∀ x ∈ (ε : Sym2 (Vertex G k)), Touches Y x.1}

theorem mem_liftSet {φ : G.Edge → Fin k} {a b : Fin k} {Y : Set G.Edge}
    {ε : (blocks G num).edgeSet} :
    ε ∈ liftSet num φ a b Y ↔ (liftSym num φ ε.1 = a ∨ liftSym num φ ε.1 = b) ∧
      ∀ x ∈ (ε : Sym2 (Vertex G k)), Touches Y x.1 :=
  Iff.rfl

/-- An edge colored `a` or `b` at an end of an edge of the Kempe chain `Y` lies in `Y`. -/
theorem mem_of_touches {φ : G.Edge → Fin k} {a b : Fin k} {Y : Set G.Edge} (hY : IsChain φ a b Y)
    {g : G.Vertex} (hg : Touches Y g) {e : G.Edge} (he : G.Incident g e)
    (hab : φ e = a ∨ φ e = b) : e ∈ Y := by
  obtain ⟨e', he'Y, he'⟩ := hg
  rcases eq_or_ne e e' with rfl | hne
  · exact he'Y
  · exact IsChainOf.mem_of_adj hY he'Y
      (twoColourGraph_adj.2 ⟨hne.symm, IsChainOf.colour hY he'Y, hab, g, he', he⟩)

/-- An edge of `B(G)` lies in `W` exactly when the edge of `G` that it reads lies in `Y`. -/
theorem mem_liftSet_iff {φ : G.Edge → Fin k} {a b : Fin k} {Y : Set G.Edge}
    (hY : IsChain φ a b Y) {ε : (blocks G num).edgeSet} {e : G.Edge} (hε : IsEdgeOf num ε e) :
    ε ∈ liftSet num φ a b Y ↔ e ∈ Y := by
  rw [mem_liftSet, hε.1 φ]
  constructor
  · rintro ⟨hab, htouch⟩
    obtain ⟨x, hx⟩ := LineGraph.exists_mem ε
    exact mem_of_touches hY (htouch x hx) (hε.2 x hx) hab
  · exact fun heY => ⟨IsChainOf.colour hY heY, fun x hx => ⟨e, heY, hε.2 x hx⟩⟩

/-! ## `lem:blocks`(c): The Forward Lift -/

/-- `\overline{φ'}` is obtained from `\overline{φ}` by the exchange of `a` and `b` on `W`, when
`φ'` is obtained from `φ` by the exchange of `a` and `b` on the Kempe chain `Y`. -/
theorem coe_lift_swapOn {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) {a b : Fin k}
    {Y : Set G.Edge} (hY : IsChain φ a b Y) (hφ' : G.IsColouring k (swapOn φ a b Y)) :
    ⇑(lift G num hφ') = swapOn ⇑(lift G num hφ) a b (liftSet num φ a b Y) := by
  funext ε
  obtain ⟨e, hε⟩ := exists_isEdgeOf num ε
  rw [lift_apply, hε.1]
  by_cases heY : e ∈ Y
  · rw [swapOn_of_mem heY, swapOn_of_mem ((mem_liftSet_iff num hY hε).2 heY), lift_apply, hε.1]
  · rw [swapOn_of_notMem heY,
      swapOn_of_notMem (fun h => heY ((mem_liftSet_iff num hY hε).1 h)), lift_apply, hε.1]

/-- `W` is closed: an edge colored `a` or `b` with an end on an edge of `W` reads an edge of
`G` colored `a` or `b` at an end of an edge of `Y`, which lies in `Y`. -/
theorem isClosed_liftSet {φ : G.Edge → Fin k} (hφ : G.IsColouring k φ) {a b : Fin k}
    {Y : Set G.Edge} (hY : IsChain φ a b Y) :
    IsClosed (blocks G num).lineGraph ⇑(lift G num hφ) a b (liftSet num φ a b Y) := by
  refine ⟨fun ε hε => by rw [lift_apply]; exact hε.1, fun ε hε ε' hadj => ?_⟩
  obtain ⟨e, he⟩ := exists_isEdgeOf num ε
  obtain ⟨e', he'⟩ := exists_isEdgeOf num ε'
  obtain ⟨-, v, hvε, hvε'⟩ := lineGraph_adj_iff_exists.1 hadj.1
  have hab' : φ e' = a ∨ φ e' = b := by
    have h := hadj.2.2
    rwa [lift_apply, he'.1] at h
  exact (mem_liftSet_iff num hY he').2
    (mem_of_touches hY ⟨e, (mem_liftSet_iff num hY he).1 hε, he.2 v hvε⟩ (he'.2 v hvε') hab')

/-- `lem:blocks`(c) for one move: if `φ'` is obtained from `φ` by a move of `G`, then
`\overline{φ'}` is obtained from `\overline{φ}` by a sequence of edge-Kempe changes of `B(G)`. -/
theorem edgeKempeEquivalent_lift_of_isMove {φ φ' : G.Edge → Fin k} (hφ : G.IsColouring k φ)
    (hφ' : G.IsColouring k φ') (h : IsMove φ φ') :
    EdgeKempeEquivalent (blocks G num) (lift G num hφ) (lift G num hφ') := by
  obtain ⟨a, b, Y, -, hY, rfl⟩ := h
  exact edgeKempeEquivalent_of_isClosed (Set.toFinite _) (isClosed_liftSet num hφ hY) _
    (coe_lift_swapOn num hφ hY hφ')

/-- `lem:blocks`(c): if `φ ∼_G φ'`, then `\overline{φ} ∼_{B(G)} \overline{φ'}`. -/
theorem edgeKempeEquivalent_lift {φ φ' : G.Edge → Fin k} (hφ : G.IsColouring k φ)
    (hφ' : G.IsColouring k φ') (h : MoveEquiv φ φ') :
    EdgeKempeEquivalent (blocks G num) (lift G num hφ) (lift G num hφ') := by
  unfold MoveEquiv at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hc hmove ih =>
    exact Relation.ReflTransGen.trans (ih (MoveEquiv.isColouring hφ hc))
      (edgeKempeEquivalent_lift_of_isMove num (MoveEquiv.isColouring hφ hc) hφ' hmove)

end KempeClawFreeProofs.BlocksMoves
