import KempeClawFreeProofs.Source.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Slottings of Constraint Graphs

A *slotting* of a constraint graph `X` (`Slotting X`) numbers the three edges at every vertex `v`
by the slots `0`, `1` and `2`, so that the edge at slot `j` of `v` has the weight
`slotWeight (X.vertexType v) j`; in particular, slot `0` holds the edge of weight `2` at every AND
vertex. Every connected cubic AND/OR constraint graph has a slotting (`Slotting.ofCubicAndOr`),
and conversely a connected constraint graph with a slotting is cubic AND/OR
(`Slotting.isCubicAndOr`).

The interface, for a slotting `s` of `X`:
* `s.edgeAt v j` is the edge at slot `j` of `v`, with `s.edgeAt_mem`, `s.edgeAt_injective` and
  `s.weight_edgeAt`; `s.slotOf v e hv` is the slot of the edge `e` at its end `v`, with
  `s.edgeAt_slotOf`, `s.slotOf_edgeAt` and `s.existsUnique_slot`;
* `s.localState x v` is the local state of the orientation `x` at `v`: bit `j` is `1` exactly when
  the edge at slot `j` of `v` is directed towards `v` (`s.localState_eq_true_iff`);
* `s.inflow_eq` writes the inflow at `v` as a sum over the slots, `s.two_le_inflow_iff` says
  that the inflow at `v` is at least `2` exactly when the local state at `v` is legal, and
  `s.isLegal_iff` says that an orientation is a legal configuration exactly when its local state
  at every vertex is legal.
-/

namespace KempeClawFreeProofs.Source

open KempeClawFree.ConstraintLogic

/-- Every edge has an end. -/
theorem exists_mem_sym2 {α : Type*} (z : Sym2 α) : ∃ a, a ∈ z :=
  Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) z

/-- An orientation is determined by its heads. -/
theorem orientation_ext {X : ConstraintGraph} {x y : X.Orientation} (h : x.head = y.head) :
    x = y := by
  cases x
  cases y
  cases h
  rfl

/-- A slotting of the constraint graph `X`: a numbering of the three edges at every vertex by the
slots, such that the edge at slot `j` of `v` has the weight `slotWeight (X.vertexType v) j`. -/
structure Slotting (X : ConstraintGraph) where
  /-- The edges at `v`, numbered by the slots. -/
  slot : (v : X.V) → Slot ≃ X.edgesAt v
  /-- The weight of the edge at slot `j` of `v` is read from the type of `v`. -/
  weight_eq : ∀ v j, X.weight (slot v j).1 = slotWeight (X.vertexType v) j

namespace Slotting

variable {X : ConstraintGraph} (s : Slotting X)

/-! ### Edges and Slots -/

/-- The edge at slot `j` of `v`. -/
def edgeAt (v : X.V) (j : Slot) : X.graph.edgeSet :=
  (s.slot v j).1

theorem edgeAt_mem (v : X.V) (j : Slot) : v ∈ (s.edgeAt v j : Sym2 X.V) :=
  (s.slot v j).2

theorem edgeAt_injective (v : X.V) : Function.Injective (s.edgeAt v) :=
  fun _ _ h => (s.slot v).injective (Subtype.ext h)

theorem weight_edgeAt (v : X.V) (j : Slot) :
    X.weight (s.edgeAt v j) = slotWeight (X.vertexType v) j :=
  s.weight_eq v j

/-- The slot at `v` of an edge `e` with the end `v`. -/
def slotOf (v : X.V) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.V)) : Slot :=
  (s.slot v).symm ⟨e, hv⟩

theorem edgeAt_slotOf (v : X.V) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.V)) :
    s.edgeAt v (s.slotOf v e hv) = e :=
  congrArg Subtype.val ((s.slot v).apply_symm_apply ⟨e, hv⟩)

theorem slotOf_edgeAt (v : X.V) (j : Slot) (hv : v ∈ (s.edgeAt v j : Sym2 X.V)) :
    s.slotOf v (s.edgeAt v j) hv = j :=
  (s.slot v).symm_apply_apply j

/-- Every end of an edge has exactly one slot holding the edge. -/
theorem existsUnique_slot (v : X.V) (e : X.graph.edgeSet) (hv : v ∈ (e : Sym2 X.V)) :
    ∃! j, s.edgeAt v j = e :=
  ⟨s.slotOf v e hv, s.edgeAt_slotOf v e hv,
    fun _ hk => s.edgeAt_injective v (hk.trans (s.edgeAt_slotOf v e hv).symm)⟩

theorem card_edgesAt (s : Slotting X) (v : X.V) : Nat.card (X.edgesAt v) = 3 :=
  Nat.card_eq_of_equiv_fin (s.slot v).symm

/-! ### Local States and Inflow -/

/-- The local state of the orientation `x` at `v`: bit `j` is `1` exactly when the edge at slot
`j` of `v` is directed towards `v`. -/
noncomputable def localState (x : X.Orientation) (v : X.V) : State :=
  fun j => @decide (x.head (s.edgeAt v j) = v) (Classical.dec _)

theorem localState_eq_true_iff (x : X.Orientation) (v : X.V) (j : Slot) :
    s.localState x v j = true ↔ x.head (s.edgeAt v j) = v :=
  @decide_eq_true_iff _ (Classical.dec _)

theorem localState_eq_false_iff (x : X.Orientation) (v : X.V) (j : Slot) :
    s.localState x v j = false ↔ x.head (s.edgeAt v j) ≠ v :=
  @decide_eq_false_iff_not _ (Classical.dec _)

/-- The inflow at `v` is the sum, over the slots `j` whose edge is directed towards `v`, of the
weights read from the type of `v`. -/
theorem inflow_eq (x : X.Orientation) (v : X.V) :
    X.inflow x v = ∑ j, if s.localState x v j then slotWeight (X.vertexType v) j else 0 := by
  classical
  have hf : ∀ e : X.graph.edgeSet,
      (∑ᶠ (_ : x.head e = v), X.weight e) = if x.head e = v then X.weight e else 0 :=
    fun _ => finsum_eq_if
  have hsupp : Function.support (fun e : X.graph.edgeSet => ∑ᶠ (_ : x.head e = v), X.weight e) ⊆
      ↑(Finset.univ.map ⟨s.edgeAt v, s.edgeAt_injective v⟩) := by
    intro e he
    rw [Function.mem_support, hf] at he
    have hv : x.head e = v := by
      by_contra h
      exact he (ite_eq_right h)
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨s.slotOf v e (hv ▸ x.head_mem e), Finset.mem_univ _, ?_⟩)
    exact s.edgeAt_slotOf v e _
  unfold ConstraintGraph.inflow
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.Embedding.coeFn_mk, hf]
  by_cases h : x.head (s.edgeAt v j) = v
  · rw [ite_eq_left h, ite_eq_left ((s.localState_eq_true_iff x v j).mpr h), s.weight_edgeAt]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((s.localState_eq_true_iff x v j).mp h'))]

/-- The inflow at `v` is at least `2` exactly when the local state at `v` is legal. -/
theorem two_le_inflow_iff (x : X.Orientation) (v : X.V) :
    2 ≤ X.inflow x v ↔ IsLegalState (X.vertexType v) (s.localState x v) := by
  rw [s.inflow_eq, two_le_sum_iff_legal]

/-- An orientation is a legal configuration exactly when its local state at every vertex is
legal. -/
theorem isLegal_iff (x : X.Orientation) :
    X.IsLegal x ↔ ∀ v, IsLegalState (X.vertexType v) (s.localState x v) :=
  forall_congr' fun v => s.two_le_inflow_iff x v

/-! ### Slottings and Cubic AND/OR Constraint Graphs -/

/-- A connected constraint graph with a slotting is a cubic AND/OR constraint graph. -/
theorem isCubicAndOr (s : Slotting X) (hconn : X.graph.Connected) : X.IsCubicAndOr := by
  refine ⟨hconn, fun e => ?_, fun v => ⟨s.card_edgesAt v, fun hv e he => ?_, fun hv => ?_⟩⟩
  · obtain ⟨u, hu⟩ := exists_mem_sym2 (e : Sym2 X.V)
    rw [← s.edgeAt_slotOf u e hu, s.weight_edgeAt]
    exact slotWeight_eq_one_or_two _ _
  · rw [← s.edgeAt_slotOf v e he, s.weight_edgeAt, hv]
    rfl
  · have key : ∀ g : X.graph.edgeSet, g ∈ X.edgesAt v → X.weight g = 2 → g = s.edgeAt v 0 := by
      intro g hg hw
      obtain ⟨j, rfl⟩ : ∃ j, g = s.edgeAt v j := ⟨_, (s.edgeAt_slotOf v g hg).symm⟩
      rw [s.weight_edgeAt, hv, slotWeight_and_eq_two_iff] at hw
      rw [hw]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨e, he, hw⟩ ⟨f, hf, hw'⟩ => ?_⟩,
      ⟨⟨s.edgeAt v 0, s.edgeAt_mem v 0, by rw [s.weight_edgeAt, hv]; rfl⟩⟩⟩
    exact Subtype.ext ((key e he hw).trans (key f hf hw').symm)

/-- In a cubic AND/OR constraint graph, the edges at every vertex can be numbered so that their
weights are read from the type of the vertex. -/
theorem exists_slot_equiv (h : X.IsCubicAndOr) (v : X.V) :
    ∃ σ : Slot ≃ X.edgesAt v, ∀ j, X.weight (σ j).1 = slotWeight (X.vertexType v) j := by
  obtain ⟨hcard, hor, hand⟩ := h.2.2 v
  let e : X.edgesAt v ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  cases hv : X.vertexType v with
  | or => exact ⟨e.symm, fun j => hor hv _ (e.symm j).2⟩
  | and =>
    obtain ⟨hsub, ⟨⟨e₀, he₀⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp (hand hv)
    have huniq : ∀ f : X.edgesAt v, X.weight f.1 = 2 → f = ⟨e₀, he₀.1⟩ := by
      intro f hf
      have h1 : (⟨f.1, f.2, hf⟩ : {e // e ∈ X.edgesAt v ∧ X.weight e = 2}) = ⟨e₀, he₀⟩ :=
        hsub.elim _ _
      have h2 : f.1 = e₀ := congrArg Subtype.val h1
      exact Subtype.ext h2
    let j₀ : Fin 3 := e ⟨e₀, he₀.1⟩
    refine ⟨(Equiv.swap 0 j₀).trans e.symm, fun j => ?_⟩
    have hval : ∀ k, ((Equiv.swap 0 j₀).trans e.symm) k = e.symm (Equiv.swap 0 j₀ k) :=
      fun _ => rfl
    by_cases hj : j = 0
    · subst hj
      rw [hval, Equiv.swap_apply_left, Equiv.symm_apply_apply]
      exact he₀.2
    · have hne : X.weight (e.symm (Equiv.swap 0 j₀ j)).1 ≠ 2 := by
        intro h2
        have h' := huniq _ h2
        rw [Equiv.symm_apply_eq] at h'
        have h'' : Equiv.swap 0 j₀ j = Equiv.swap 0 j₀ 0 := by
          rw [Equiv.swap_apply_left]
          exact h'
        exact hj ((Equiv.swap 0 j₀).injective h'')
      rcases h.2.1 (e.symm (Equiv.swap 0 j₀ j)).1 with h1 | h2
      · rw [hval, h1]
        fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl
      · exact absurd h2 hne

/-- A slotting of a cubic AND/OR constraint graph. -/
noncomputable def ofCubicAndOr (h : X.IsCubicAndOr) : Slotting X where
  slot v := Classical.choose (exists_slot_equiv h v)
  weight_eq v := Classical.choose_spec (exists_slot_equiv h v)

end Slotting

end KempeClawFreeProofs.Source
