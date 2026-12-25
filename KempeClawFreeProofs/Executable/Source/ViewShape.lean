import KempeClawFreeProofs.Executable.Source.View
import KempeClawFreeProofs.Protected.Source.TaitShape

namespace KempeClawFreeProofs.Executable.SourceView

open KempeClawFree.Executable
open KempeClawFree.ProtectedSource

variable {G : Graph} [DecidableEq G.V] [DecidableEq G.E] (D : SourceView G)

theorem loopless (hG : G.Loopless) : (D.data.graph (valid D)).Loopless := by
  intro e he
  apply hG (D.edges.equiv e)
  have hh := congrArg D.vertices.equiv he
  simpa [Graph.endV,SlottedSourceData.graph,data_incidence] using hh

theorem card_vertex : Nat.card (D.data.graph (valid D)).V = Nat.card G.V := by
  exact Nat.card_congr D.vertices.equiv

theorem card_edge : Nat.card (D.data.graph (valid D)).E = Nat.card G.E := by
  exact Nat.card_congr D.edges.equiv


theorem data_edgeAt (v : Fin D.data.n) (j : Slot) :
    (D.data.graph (valid D)).edgeAt v j =
      D.edges.equiv.symm (G.edgeAt (D.vertices.equiv v) j) := by
  exact congrArg Prod.fst (data_incidenceInv D (v,j))

def tait (τ : G.TaitColouring) : (D.data.graph (valid D)).TaitColouring where
  colour e := τ (D.edges.equiv e)
  proper v := by
    intro j l he
    apply τ.proper (D.vertices.equiv v)
    simpa only [data_edgeAt, Equiv.apply_symm_apply] using he

theorem isProtected (hG : G.Protected) : (D.data.graph (valid D)).Protected := by
  intro x hx v hv hb
  let y : G.Orientation := fun e => x (D.edges.equiv.symm e)
  have hy : G.IsLegal y := (legal_data_iff D y).mp (by simpa [y] using hx)
  have hs (j : Slot) : (D.data.graph (valid D)).localState x v j =
      G.localState y (D.vertices.equiv v) j := by simpa [y] using localState_data D y v j
  apply hG y hy (D.vertices.equiv v)
  · exact (data_kind D v).symm.trans hv
  · exact ⟨(hs 0).symm.trans hb.1,(hs 2).symm.trans hb.2⟩

theorem connected (hG : G.Connected) : (D.data.graph (valid D)).Connected := by
  have step {v w : G.V} (h : G.underlying.Adj v w) :
      (D.data.graph (valid D)).underlying.Adj (D.vertices.equiv.symm v) (D.vertices.equiv.symm w) := by
    obtain ⟨hne,e,h | h⟩ := h
    · refine ⟨fun h => hne (D.vertices.equiv.symm.injective h),D.edges.equiv.symm e,Or.inl ?_⟩
      constructor <;> simpa [Graph.endV,SlottedSourceData.graph,data_incidence] using
        (show _ = _ from congrArg D.vertices.equiv.symm (by first | exact h.1 | exact h.2))
    · refine ⟨fun h => hne (D.vertices.equiv.symm.injective h),D.edges.equiv.symm e,Or.inr ?_⟩
      constructor <;> simpa [Graph.endV,SlottedSourceData.graph,data_incidence] using
        (show _ = _ from congrArg D.vertices.equiv.symm (by first | exact h.1 | exact h.2))
  have hconn : G.underlying.Connected := hG
  obtain ⟨v₀⟩ := hconn.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨D.vertices.equiv.symm v₀, ?_⟩
  intro v
  have h := (SimpleGraph.reachable_iff_reflTransGen v₀ (D.vertices.equiv v)).mp
    (hconn v₀ (D.vertices.equiv v))
  have out : (D.data.graph (valid D)).underlying.Reachable
      (D.vertices.equiv.symm v₀) (D.vertices.equiv.symm (D.vertices.equiv v)) := by
    generalize hw : D.vertices.equiv v = w at h ⊢
    clear hw
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hs ih => exact ih.trans (SimpleGraph.Adj.reachable (step hs))
  simpa using out

end KempeClawFreeProofs.Executable.SourceView

namespace KempeClawFree.Executable.SourceView
export KempeClawFreeProofs.Executable.SourceView (loopless card_vertex card_edge data_edgeAt tait isProtected connected)
end KempeClawFree.Executable.SourceView
