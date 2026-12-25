import KempeClawFreeProofs.Source.Slotted

/-!
# The Two Forms of a Source Graph

For a slotted graph `X`, the constraint graph `X.base` and the slotted form have the same vertices,
the same graph, the same vertex types and the same weights. This module identifies their
orientations and configurations:
* `X.toOrientation x` is the orientation with the inward bits `x.head (X.edgeAt v j) = v`, and
  `X.ofOrientation o` directs every edge towards the end whose bit is `true`; the two maps are
  inverse to each other and preserve legality;
* `X.configEquiv` is the resulting bijection of the legal configurations, and it carries legal
  reversals and reachability in both directions (`X.isLegalReversal_iff`, `X.reachable_iff`);
* `X.isCubicAndOr` says that `X.base` is a connected cubic AND/OR constraint graph, and
  `TaitGraph.taitColouring` reads the Tait coloring of a `TaitGraph` as a proper `3`-coloring of
  the line graph.
-/

namespace KempeClawFreeProofs.Source

open KempeClawFree.ConstraintLogic

/-- Reflexive transitive closures correspond along a bijection that carries the relations. -/
theorem reflTransGen_iff_of_equiv {α β : Type*} (e : α ≃ β) {r : α → α → Prop}
    {r' : β → β → Prop} (h : ∀ a b, r a b ↔ r' (e a) (e b)) (a b : α) :
    Relation.ReflTransGen r a b ↔ Relation.ReflTransGen r' (e a) (e b) := by
  constructor
  · intro hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ((h _ _).mp hbc)
  · intro hab
    have key : ∀ b', Relation.ReflTransGen r' (e a) b' →
        Relation.ReflTransGen r a (e.symm b') := by
      intro b' hb'
      induction hb' with
      | refl => simpa using Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ((h _ _).mpr (by simpa using hbc))
    simpa using key (e b) hab

namespace SlottedGraph

variable (X : SlottedGraph)

/-! ### Orientations -/

/-- The head of an edge is one of its two ends. -/
theorem head_eq_or_other (x : X.base.Orientation) {v : X.Vertex} (e : X.graph.edgeSet)
    (hv : v ∈ (e : Sym2 X.Vertex)) : x.head e = v ∨ x.head e = Sym2.Mem.other hv := by
  have h := x.head_mem e
  rw [← Sym2.other_spec hv, Sym2.mem_iff] at h
  exact h

/-- The inward bit of slot `j` of `v` read from the heads: `true` exactly when the edge at slot
`j` of `v` has the head `v`. -/
noncomputable def headBit (x : X.base.Orientation) (v : X.Vertex) (j : Slot) : Bool :=
  X.slotting.localState x v j

theorem headBit_eq_true_iff (x : X.base.Orientation) (v : X.Vertex) (j : Slot) :
    X.headBit x v j = true ↔ x.head (X.edgeAt v j) = v :=
  X.slotting.localState_eq_true_iff x v j

theorem headBit_eq_false_iff (x : X.base.Orientation) (v : X.Vertex) (j : Slot) :
    X.headBit x v j = false ↔ x.head (X.edgeAt v j) ≠ v :=
  X.slotting.localState_eq_false_iff x v j

/-- The bits read from the heads differ at the two ends of an edge. -/
theorem headBit_opposite (x : X.base.Orientation) {v : X.Vertex} {j : Slot} {w : X.Vertex}
    {k : Slot} (hvw : v ≠ w) (h : X.edgeAt v j = X.edgeAt w k) :
    X.headBit x v j ≠ X.headBit x w k := by
  have hw : w ∈ (X.edgeAt v j : Sym2 X.Vertex) := h ▸ X.edgeAt_incident w k
  have he : (X.edgeAt v j : Sym2 X.Vertex) = s(v, w) :=
    (Sym2.mem_and_mem_iff hvw).mp ⟨X.edgeAt_incident v j, hw⟩
  have hmem := x.head_mem (X.edgeAt v j)
  rw [he, Sym2.mem_iff] at hmem
  rcases hmem with hv | hw'
  · rw [(X.headBit_eq_true_iff x v j).mpr hv, (X.headBit_eq_false_iff x w k).mpr ?_]
    · decide
    · rw [← h, hv]
      exact hvw
  · rw [(X.headBit_eq_false_iff x v j).mpr ?_, (X.headBit_eq_true_iff x w k).mpr ?_]
    · decide
    · rw [← h]
      exact hw'
    · rw [hw']
      exact hvw.symm

/-- The orientation of the slotted form with the same heads. -/
noncomputable def toOrientation (x : X.base.Orientation) : Orientation X where
  inward := X.headBit x
  opposite _ _ _ _ hvw h := X.headBit_opposite x hvw h

theorem toOrientation_inward (x : X.base.Orientation) :
    (X.toOrientation x).inward = X.headBit x :=
  rfl

/-- Every edge has an end whose bit is `true`. -/
theorem exists_inward (o : Orientation X) (e : X.graph.edgeSet) :
    ∃ v, ∃ hv : v ∈ (e : Sym2 X.Vertex), o.inward v (X.slotOf v e hv) = true := by
  obtain ⟨u, hu⟩ := exists_mem_sym2 (e : Sym2 X.Vertex)
  have hw : Sym2.Mem.other hu ∈ (e : Sym2 X.Vertex) := Sym2.other_mem hu
  have hne : Sym2.Mem.other hu ≠ u := Sym2.other_ne (X.graph.not_isDiag_of_mem_edgeSet e.2) hu
  have hopp := o.opposite u (X.slotOf u e hu) (Sym2.Mem.other hu) (X.slotOf _ e hw) hne.symm
    ((X.edgeAt_slotOf u e hu).trans (X.edgeAt_slotOf _ e hw).symm)
  cases hb : o.inward u (X.slotOf u e hu)
  · refine ⟨Sym2.Mem.other hu, hw, ?_⟩
    rw [hb] at hopp
    cases hb' : o.inward (Sym2.Mem.other hu) (X.slotOf _ e hw)
    · exact absurd hb'.symm hopp
    · rfl
  · exact ⟨u, hu, hb⟩

/-- The orientation of the constraint graph that directs every edge towards the end whose bit
is `true`. -/
noncomputable def ofOrientation (o : Orientation X) : X.base.Orientation where
  head e := Classical.choose (X.exists_inward o e)
  head_mem e := by
    obtain ⟨hv, -⟩ := Classical.choose_spec (X.exists_inward o e)
    exact hv

theorem ofOrientation_spec (o : Orientation X) (e : X.graph.edgeSet) :
    ∃ hv : (X.ofOrientation o).head e ∈ (e : Sym2 X.Vertex),
      o.inward ((X.ofOrientation o).head e) (X.slotOf ((X.ofOrientation o).head e) e hv) =
        true :=
  Classical.choose_spec (X.exists_inward o e)

/-- The edge at slot `j` of `v` has the head `v` exactly when the bit of slot `j` of `v` is
`true`. -/
theorem ofOrientation_head_eq_iff (o : Orientation X) (v : X.Vertex) (j : Slot) :
    (X.ofOrientation o).head (X.edgeAt v j) = v ↔ o.inward v j = true := by
  obtain ⟨hu, hbit⟩ := X.ofOrientation_spec o (X.edgeAt v j)
  constructor
  · intro huv
    have key : ∀ (u : X.Vertex) (hu : u ∈ (X.edgeAt v j : Sym2 X.Vertex)), u = v →
        o.inward u (X.slotOf u (X.edgeAt v j) hu) = true → o.inward v j = true := by
      rintro u hu rfl hb
      rwa [X.slotOf_edgeAt] at hb
    exact key _ hu huv hbit
  · intro hb
    by_contra hne
    exact o.opposite _ _ v j hne (X.edgeAt_slotOf _ _ hu) (hbit.trans hb.symm)

theorem toOrientation_ofOrientation (o : Orientation X) :
    X.toOrientation (X.ofOrientation o) = o := by
  ext v j
  rw [toOrientation_inward]
  cases hb : o.inward v j
  · exact (X.headBit_eq_false_iff _ v j).mpr
      fun h => absurd (hb ▸ (X.ofOrientation_head_eq_iff o v j).mp h) Bool.false_ne_true
  · exact (X.headBit_eq_true_iff _ v j).mpr ((X.ofOrientation_head_eq_iff o v j).mpr hb)

theorem ofOrientation_toOrientation (x : X.base.Orientation) :
    X.ofOrientation (X.toOrientation x) = x := by
  apply orientation_ext
  funext e
  obtain ⟨hu, hbit⟩ := X.ofOrientation_spec (X.toOrientation x) e
  rw [toOrientation_inward, X.headBit_eq_true_iff, X.edgeAt_slotOf] at hbit
  exact hbit.symm

/-! ### Legal Configurations -/

/-- Legality is the same in the two forms. -/
theorem isLegal_toOrientation_iff (x : X.base.Orientation) :
    IsLegal X (X.toOrientation x) ↔ X.base.IsLegal x :=
  forall_congr' fun v => by
    rw [X.slotting.inflow_eq]
    rfl

/-- The bijection between the legal configurations of the two forms. -/
noncomputable def configEquiv : X.base.LegalConfiguration ≃ Configuration X where
  toFun x := ⟨X.toOrientation x.1, (X.isLegal_toOrientation_iff x.1).mpr x.2⟩
  invFun o := Subtype.mk (p := X.base.IsLegal) (X.ofOrientation o.1)
    ((X.isLegal_toOrientation_iff _).mp (by rw [X.toOrientation_ofOrientation]; exact o.2))
  left_inv x := Subtype.ext (X.ofOrientation_toOrientation x.1)
  right_inv o := Subtype.ext (X.toOrientation_ofOrientation o.1)

theorem configEquiv_apply_val (x : X.base.LegalConfiguration) :
    (X.configEquiv x).1 = X.toOrientation x.1 :=
  rfl

/-- Legal reversals are the same in the two forms. -/
theorem isLegalReversal_iff (x y : X.base.LegalConfiguration) :
    X.base.IsLegalReversal x y ↔ IsLegalReversal X (X.configEquiv x) (X.configEquiv y) := by
  constructor
  · rintro ⟨e, hne, hfix⟩
    refine ⟨e, fun v j hvj => ?_, fun v j hvj => ?_⟩
    · subst hvj
      rw [configEquiv_apply_val, configEquiv_apply_val, toOrientation_inward,
        toOrientation_inward]
      have hv := X.edgeAt_incident v j
      have hwv : Sym2.Mem.other hv ≠ v :=
        Sym2.other_ne (X.graph.not_isDiag_of_mem_edgeSet (X.edgeAt v j).2) hv
      rcases X.head_eq_or_other x.1 (X.edgeAt v j) hv with hx | hx <;>
        rcases X.head_eq_or_other y.1 (X.edgeAt v j) hv with hy | hy
      · exact absurd (hy.trans hx.symm) hne
      · rw [(X.headBit_eq_true_iff x.1 v j).mpr hx,
          (X.headBit_eq_false_iff y.1 v j).mpr (by rw [hy]; exact hwv)]
        rfl
      · rw [(X.headBit_eq_false_iff x.1 v j).mpr (by rw [hx]; exact hwv),
          (X.headBit_eq_true_iff y.1 v j).mpr hy]
        rfl
      · exact absurd (hy.trans hx.symm) hne
    · rw [configEquiv_apply_val, configEquiv_apply_val, toOrientation_inward,
        toOrientation_inward]
      cases hb : X.headBit x.1 v j
      · exact (X.headBit_eq_false_iff y.1 v j).mpr
          (by rw [hfix _ hvj]; exact (X.headBit_eq_false_iff x.1 v j).mp hb)
      · exact (X.headBit_eq_true_iff y.1 v j).mpr
          (by rw [hfix _ hvj]; exact (X.headBit_eq_true_iff x.1 v j).mp hb)
  · rintro ⟨e, hflip, hfix⟩
    have key : ∀ (z : X.base.LegalConfiguration) (f : X.graph.edgeSet),
        (X.configEquiv z).1.inward (z.1.head f) (X.slotOf _ f (z.1.head_mem f)) = true := by
      intro z f
      rw [configEquiv_apply_val, toOrientation_inward, X.headBit_eq_true_iff, X.edgeAt_slotOf]
    refine ⟨e, fun h => ?_, fun f hfe => ?_⟩
    · have hy := hflip _ _ (X.edgeAt_slotOf _ e (x.1.head_mem e))
      rw [key x e] at hy
      have hy' := key y e
      have hhead : y.1.head e = x.1.head e := h
      simp only [hhead] at hy'
      rw [hy'] at hy
      exact Bool.false_ne_true hy.symm
    · have hj : X.edgeAt (x.1.head f) (X.slotOf (x.1.head f) f (x.1.head_mem f)) ≠ e := by
        rw [X.edgeAt_slotOf _ f (x.1.head_mem f)]
        exact hfe
      have hy := hfix _ _ hj
      rw [key x f, configEquiv_apply_val, toOrientation_inward, X.headBit_eq_true_iff,
        X.edgeAt_slotOf] at hy
      exact hy

/-- Reachability is the same in the two forms. -/
theorem reachable_iff (x y : X.base.LegalConfiguration) :
    X.base.Reachable x y ↔ NCLReachable X (X.configEquiv x) (X.configEquiv y) :=
  reflTransGen_iff_of_equiv X.configEquiv (X.isLegalReversal_iff) x y

/-! ### The Constraint Graph of a Slotted Graph -/

/-- The constraint graph of a slotted graph is a connected cubic AND/OR constraint graph. -/
theorem isCubicAndOr : X.base.IsCubicAndOr :=
  X.slotting.isCubicAndOr X.connected

end SlottedGraph

/-- The Tait coloring of a `TaitGraph` as a proper `3`-coloring of the line graph. -/
def TaitGraph.taitColouring (X : TaitGraph) : X.base.TaitColouring :=
  SimpleGraph.Coloring.mk X.tait fun {e f} hef => by
    obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    obtain ⟨j, hj, -⟩ := X.toSlottedGraph.existsUnique_slot v e hve
    obtain ⟨k, hk, -⟩ := X.toSlottedGraph.existsUnique_slot v f hvf
    have hjk : j ≠ k := by
      rintro rfl
      exact hne (hj.symm.trans hk)
    rw [← hj, ← hk]
    exact X.tait_proper v j k hjk

end KempeClawFreeProofs.Source
