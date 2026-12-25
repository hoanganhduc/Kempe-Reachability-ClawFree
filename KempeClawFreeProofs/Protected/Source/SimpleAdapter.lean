import KempeClawFreeProofs.Source.Bridge
import KempeClawFreeProofs.Protected.Source

/-! # Named Incidences for Ordinary Simple Sources -/

namespace KempeClawFreeProofs.Protected.Source.SimpleAdapter

open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Source (Slot SlottedGraph Slotting IsLegalState)

noncomputable section

def slotted (X : ConstraintGraph) (hX : X.IsCubicAndOr) : SlottedGraph :=
  ⟨X, hX.1, Slotting.ofCubicAndOr hX⟩

namespace Slotted

variable (X : SlottedGraph)

def first (e : X.graph.edgeSet) : X.Vertex :=
  Classical.choose (KempeClawFreeProofs.Source.exists_mem_sym2 (e : Sym2 X.Vertex))

theorem first_mem (e : X.graph.edgeSet) : first X e ∈ (e : Sym2 X.Vertex) :=
  Classical.choose_spec (KempeClawFreeProofs.Source.exists_mem_sym2 (e : Sym2 X.Vertex))

def last (e : X.graph.edgeSet) : X.Vertex := Sym2.Mem.other (first_mem X e)

theorem last_mem (e : X.graph.edgeSet) : last X e ∈ (e : Sym2 X.Vertex) :=
  Sym2.other_mem (first_mem X e)

theorem first_ne_last (e : X.graph.edgeSet) : first X e ≠ last X e :=
  (Sym2.other_ne (X.graph.not_isDiag_of_mem_edgeSet e.2) (first_mem X e)).symm

def endV (e : X.graph.edgeSet) : Bool → X.Vertex
  | false => first X e
  | true => last X e

theorem end_mem (e : X.graph.edgeSet) (b : Bool) : endV X e b ∈ (e : Sym2 X.Vertex) := by
  cases b
  · exact first_mem X e
  · exact last_mem X e

theorem end_injective (e : X.graph.edgeSet) : Function.Injective (endV X e) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (first_ne_last X e h).elim
  · exact (first_ne_last X e h.symm).elim
  · rfl

theorem exists_end (e : X.graph.edgeSet) (v : X.Vertex) (hv : v ∈ (e : Sym2 X.Vertex)) :
    ∃ b, endV X e b = v := by
  rw [← Sym2.other_spec (first_mem X e), Sym2.mem_iff] at hv
  rcases hv with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

def incidenceFun (p : X.graph.edgeSet × Bool) : X.Vertex × Slot :=
  (endV X p.1 p.2, X.slotOf _ p.1 (end_mem X p.1 p.2))

theorem incidenceFun_bijective : Function.Bijective (incidenceFun X) := by
  constructor
  · rintro ⟨e, b⟩ ⟨f, c⟩ h
    have he : e = f := by
      have hh := congrArg (fun p => X.edgeAt p.1 p.2) h
      simpa [incidenceFun, X.edgeAt_slotOf] using hh
    subst f
    exact Prod.ext rfl (end_injective X e (congrArg Prod.fst h))
  · rintro ⟨v, j⟩
    obtain ⟨b, hb⟩ := exists_end X (X.edgeAt v j) v (X.edgeAt_incident v j)
    refine ⟨(X.edgeAt v j, b), ?_⟩
    apply Prod.ext hb
    simp only [incidenceFun]
    simp only [hb, X.slotOf_edgeAt]

def incidence : (X.graph.edgeSet × Bool) ≃ (X.Vertex × Slot) :=
  Equiv.ofBijective (incidenceFun X) (incidenceFun_bijective X)

abbrev graph : Graph where
  V := X.Vertex
  E := X.graph.edgeSet
  instFintypeV := inferInstance
  instFintypeE := Fintype.ofFinite _
  vertexType := X.kind
  incidence := incidence X
  weight_compatible e := by
    change KempeClawFreeProofs.Source.slotWeight (X.kind (endV X e false))
      (X.slotOf _ e (end_mem X e false)) =
      KempeClawFreeProofs.Source.slotWeight (X.kind (endV X e true))
        (X.slotOf _ e (end_mem X e true))
    rw [← X.weight_edgeAt, ← X.weight_edgeAt, X.edgeAt_slotOf, X.edgeAt_slotOf]

@[simp] theorem graph_endV (e : X.graph.edgeSet) (b : Bool) :
    (graph X).endV e b = endV X e b := rfl

@[simp] theorem graph_edgeAt (v : X.Vertex) (j : Slot) :
    (graph X).edgeAt v j = X.edgeAt v j := by
  obtain ⟨e, b, hv, hs⟩ := (graph X).exists_end v j
  subst v
  subst j
  rw [Graph.edgeAt_endSlot]
  exact (X.edgeAt_slotOf _ e (end_mem X e b)).symm

theorem loopless : (graph X).Loopless := first_ne_last X

theorem underlying_eq : (graph X).underlying = X.graph := by
  ext v w
  constructor
  · rintro ⟨_, e, h | h⟩
    · have he : (e : Sym2 X.Vertex) = s(v, w) := by
        rw [← Sym2.other_spec (first_mem X e)]
        exact congrArg₂ (fun a b => s(a, b)) h.1 h.2
      simpa [he] using e.2
    · have he : (e : Sym2 X.Vertex) = s(w, v) := by
        rw [← Sym2.other_spec (first_mem X e)]
        exact congrArg₂ (fun a b => s(a, b)) h.1 h.2
      exact (show X.graph.Adj w v by simpa [he] using e.2).symm
  · intro h
    let e : X.graph.edgeSet := ⟨s(v, w), h⟩
    have hm : first X e = v ∨ first X e = w := by
      exact Sym2.mem_iff.mp (first_mem X e)
    refine ⟨h.ne, e, ?_⟩
    have hn := first_ne_last X e
    have hm' : last X e = v ∨ last X e = w := by
      exact Sym2.mem_iff.mp (last_mem X e)
    rcases hm with hf | hf <;> rcases hm' with hl | hl
    · exact (hn (hf.trans hl.symm)).elim
    · exact Or.inl ⟨hf, hl⟩
    · exact Or.inr ⟨hf, hl⟩
    · exact (hn (hf.trans hl.symm)).elim

theorem connected : (graph X).Connected := by
  unfold Graph.Connected
  rw [underlying_eq]
  exact X.connected

def toBits (o : KempeClawFreeProofs.Source.Orientation X) : (graph X).Orientation :=
  fun e => o.inward (endV X e true) (X.slotOf _ e (end_mem X e true))

theorem toBits_end (o : KempeClawFreeProofs.Source.Orientation X)
    (e : X.graph.edgeSet) (b : Bool) :
    decide (toBits X o e = b) =
      o.inward (endV X e b) (X.slotOf _ e (end_mem X e b)) := by
  cases b
  · have h := o.opposite_eq_not (first_ne_last X e)
      ((X.edgeAt_slotOf _ e (end_mem X e false)).trans
        (X.edgeAt_slotOf _ e (end_mem X e true)).symm)
    change _ = o.inward (first X e) _
    rw [h]
    change decide (toBits X o e = false) = !(toBits X o e)
    cases toBits X o e <;> rfl
  · change decide (toBits X o e = true) = toBits X o e
    cases toBits X o e <;> rfl

@[simp] theorem localState_toBits (o : KempeClawFreeProofs.Source.Orientation X)
    (v : X.Vertex) : (graph X).localState (toBits X o) v = o.inward v := by
  funext j
  obtain ⟨e, b, hv, hs⟩ := (graph X).exists_end v j
  subst v
  subst j
  rw [Graph.localState_end]
  exact toBits_end X o e b

def fromBits (o : (graph X).Orientation) : KempeClawFreeProofs.Source.Orientation X where
  inward := (graph X).localState o
  opposite v j w k hvw he := by
    have he' : (graph X).edgeAt v j = (graph X).edgeAt w k := by simpa using he
    have hb : (graph X).endAt v j ≠ (graph X).endAt w k := by
      intro hh
      apply hvw
      have h := (graph X).endV_edgeAt_endAt v j
      rw [he', hh, Graph.endV_edgeAt_endAt] at h
      exact h.symm
    simp only [Graph.localState, he']
    generalize o ((graph X).edgeAt w k) = a
    generalize (graph X).endAt v j = b at *
    generalize (graph X).endAt w k = c at *
    cases a <;> cases b <;> cases c <;> simp_all

def orientationEquiv : KempeClawFreeProofs.Source.Orientation X ≃ (graph X).Orientation where
  toFun := toBits X
  invFun := fromBits X
  left_inv o := KempeClawFreeProofs.Source.Orientation.ext (fun v j =>
    congrFun (localState_toBits X o v) j)
  right_inv o := by
    funext e
    change (graph X).localState o ((graph X).endV e true) ((graph X).endSlot e true) = o e
    rw [Graph.localState_end]
    simp

theorem legal_iff (o : KempeClawFreeProofs.Source.Orientation X) :
    KempeClawFreeProofs.Source.IsLegal X o ↔ (graph X).IsLegal (toBits X o) := by
  rw [KempeClawFreeProofs.Source.isLegal_iff]
  change (∀ v, IsLegalState (X.kind v) (o.inward v)) ↔
    ∀ v, IsLegalState (X.kind v) ((graph X).localState (toBits X o) v)
  simp only [localState_toBits]

def configEquiv : KempeClawFreeProofs.Source.Configuration X ≃ (graph X).LegalConfiguration :=
  Equiv.subtypeEquiv (orientationEquiv X) (legal_iff X)

theorem reversal_iff (x y : KempeClawFreeProofs.Source.Configuration X) :
    KempeClawFreeProofs.Source.IsLegalReversal X x y ↔
      (graph X).IsLegalReversal (configEquiv X x) (configEquiv X y) := by
  constructor
  · rintro ⟨e, he, hf⟩
    exact ⟨e, he _ _ (X.edgeAt_slotOf _ e (end_mem X e true)),
      fun f hfe => hf _ _ (by rw [X.edgeAt_slotOf]; exact hfe)⟩
  · rintro ⟨e, he, hf⟩
    change toBits X y.1 e = !(toBits X x.1 e) at he
    change ∀ f, f ≠ e → toBits X y.1 f = toBits X x.1 f at hf
    refine ⟨e, ?_, ?_⟩
    · intro v j hvj
      rw [← localState_toBits X y.1 v, ← localState_toBits X x.1 v]
      simp only [Graph.localState, graph_edgeAt, hvj, he]
      generalize toBits X x.1 e = a
      generalize (graph X).endAt v j = b
      cases a <;> cases b <;> decide
    · intro v j hvj
      rw [← localState_toBits X y.1 v, ← localState_toBits X x.1 v]
      simp only [Graph.localState, graph_edgeAt, hf _ hvj]

theorem weight_eq (e : X.graph.edgeSet) : (graph X).weight e = X.base.weight e := by
  change KempeClawFreeProofs.Source.slotWeight (X.kind (endV X e false))
    (X.slotOf _ e (end_mem X e false)) = X.base.weight e
  rw [← X.weight_edgeAt, X.edgeAt_slotOf]

theorem head_toBits (x : X.base.Orientation) (e : X.graph.edgeSet) :
    (graph X).head (toBits X (X.toOrientation x)) e = x.head e := by
  by_cases h : x.head e = last X e
  · have hb : toBits X (X.toOrientation x) e = true :=
      (X.headBit_eq_true_iff x _ _).mpr (by rw [X.edgeAt_slotOf]; exact h)
    change endV X e (toBits X (X.toOrientation x) e) = x.head e
    rw [hb]
    exact h.symm
  · have hb : toBits X (X.toOrientation x) e = false :=
      (X.headBit_eq_false_iff x _ _).mpr (by rw [X.edgeAt_slotOf]; exact h)
    rcases X.head_eq_or_other x e (first_mem X e) with hx | hx
    · change endV X e (toBits X (X.toOrientation x) e) = x.head e
      rw [hb]
      exact hx.symm
    · exact (h hx).elim

end Slotted

variable (X : ConstraintGraph) (hX : X.IsCubicAndOr)

def graph : Graph := Slotted.graph (slotted X hX)

def configEquiv : X.LegalConfiguration ≃ (graph X hX).LegalConfiguration :=
  (slotted X hX).configEquiv.trans (Slotted.configEquiv (slotted X hX))

theorem reachable_iff (x y : X.LegalConfiguration) :
    X.Reachable x y ↔ (graph X hX).Reachable (configEquiv X hX x) (configEquiv X hX y) := by
  exact ((slotted X hX).reachable_iff x y).trans <| KempeClawFreeProofs.Source.reflTransGen_iff_of_equiv
    (Slotted.configEquiv (slotted X hX)) (Slotted.reversal_iff (slotted X hX)) _ _

theorem loopless : (graph X hX).Loopless := Slotted.loopless _

theorem connected : (graph X hX).Connected := Slotted.connected _

theorem card_vertex : Nat.card (graph X hX).V = Nat.card X.V := rfl

/-- The ordinary underlying graph, weights, and heads are preserved exactly. -/
theorem underlying_eq : (graph X hX).underlying = X.graph := Slotted.underlying_eq _

theorem weight_eq (e : X.graph.edgeSet) : (graph X hX).weight e = X.weight e :=
  Slotted.weight_eq (slotted X hX) e

theorem head_eq (x : X.LegalConfiguration) (e : X.graph.edgeSet) :
    (graph X hX).head (configEquiv X hX x).1 e = x.1.head e :=
  Slotted.head_toBits (slotted X hX) x.1 e

theorem isLegalReversal_iff (x y : X.LegalConfiguration) :
    X.IsLegalReversal x y ↔
      (graph X hX).IsLegalReversal (configEquiv X hX x) (configEquiv X hX y) :=
  ((slotted X hX).isLegalReversal_iff x y).trans (Slotted.reversal_iff _ _ _)

end
end KempeClawFreeProofs.Protected.Source.SimpleAdapter
