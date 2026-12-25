import KempeClawFreeProofs.Protected.Source.Choice.TaitStages

/-!
# Connectedness and the Order Bound of the Tait Preprocessing

As in `Protected/Source/TaitShape.lean`, but for a given coloring `χ` of the light edges. The computable
construction in `Executable/` uses this form.
-/

namespace KempeClawFreeProofs.Protected.Source.TaitChoice

open KempeClawFreeProofs.Protected.Source.Tait (QVertex qPort qInc qUp qNbr q_core)

variable (X : Graph) (χ : (KempeClawFree.SourcePreprocessing.Tait.lightGraph X).Coloring KempeClawFree.ProtectedSource.Colour) (P : PortPairing X χ)

theorem edge_reachable (G : Graph) (e : G.E) :
    G.underlying.Reachable (G.endV e false) (G.endV e true) := by
  by_cases h : G.endV e false = G.endV e true
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

theorem old_edge_reachable (e : X.E) :
    (tGraph X χ P).underlying.Reachable (oldV X χ P (X.endV e false))
      (oldV X χ P (X.endV e true)) := by
  by_cases hm : Mismatch X χ e
  · let e' : MismatchEdge X χ := ⟨e, hm⟩
    have h0 : (tGraph X χ P).underlying.Reachable (oldV X χ P (X.endV e false))
        (newV X χ P (e', false)) := by
      simpa [Graph.endV, tIncidence, tIncFun, oldE, hm, e'] using
        edge_reachable (tGraph X χ P) (oldE X χ P e)
    have h1 : (tGraph X χ P).underlying.Reachable (newV X χ P (e', false))
        (newV X χ P (e', true)) := by
      simpa [Graph.endV, tIncidence, tIncFun, pathE] using
        edge_reachable (tGraph X χ P) (pathE X χ P e' false)
    have h2 : (tGraph X χ P).underlying.Reachable (newV X χ P (e', true))
        (oldV X χ P (X.endV e true)) := by
      simpa [Graph.endV, tIncidence, tIncFun, pathE, e'] using
        edge_reachable (tGraph X χ P) (pathE X χ P e' true)
    exact h0.trans (h1.trans h2)
  · simpa [Graph.endV, tIncidence, tIncFun, oldE, hm] using
      edge_reachable (tGraph X χ P) (oldE X χ P e)

theorem connected_tGraph (hX : X.Connected) : (tGraph X χ P).Connected := by
  have hconn : X.underlying.Connected := hX
  obtain ⟨v₀⟩ := hconn.nonempty
  have hold : ∀ v w, X.underlying.Adj v w →
      (tGraph X χ P).underlying.Reachable (oldV X χ P v) (oldV X χ P w) := by
    intro v w h
    obtain ⟨_, e, h | h⟩ := h
    · have hr := old_edge_reachable X χ P e
      rwa [h.1, h.2] at hr
    · have hr := (old_edge_reachable X χ P e).symm
      rwa [h.1, h.2] at hr
  have hreach : ∀ v, (tGraph X χ P).underlying.Reachable (oldV X χ P v₀) (oldV X χ P v) := by
    intro v
    have h := (SimpleGraph.reachable_iff_reflTransGen v₀ v).mp (hconn v₀ v)
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hstep ih => exact ih.trans (hold _ _ hstep)
  have hnew : ∀ g, (tGraph X χ P).underlying.Reachable (oldV X χ P v₀) (newV X χ P g) := by
    rintro ⟨e, b⟩
    cases b
    · have hr : (tGraph X χ P).underlying.Reachable (oldV X χ P (X.endV e.1 false))
          (newV X χ P (e, false)) := by
        simpa [Graph.endV, tIncidence, tIncFun, oldE, e.2] using
          edge_reachable (tGraph X χ P) (oldE X χ P e.1)
      exact (hreach _).trans hr
    · have hr : (tGraph X χ P).underlying.Reachable (newV X χ P (e, true))
          (oldV X χ P (X.endV e.1 true)) := by
        simpa [Graph.endV, tIncidence, tIncFun, pathE] using
          edge_reachable (tGraph X χ P) (pathE X χ P e true)
      exact (hreach _).trans hr.symm
  have hcore : ∀ c q, (tGraph X χ P).underlying.Reachable (oldV X χ P v₀) (coreV X χ P c q) := by
    intro c q
    have hp : (tGraph X χ P).underlying.Reachable (newV X χ P (P.equiv.symm (c, true)))
        (coreV X χ P c .L) := by
      simpa [Graph.endV, tIncidence, tIncFun, portE, qPort] using
        edge_reachable (tGraph X χ P) (portE X χ P (P.equiv.symm (c, true)))
    have hL := (hnew (P.equiv.symm (c, true))).trans hp
    have hLT : (tGraph X χ P).underlying.Reachable (coreV X χ P c .L) (coreV X χ P c .T) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X χ P) (coreE X χ P c 0)
    have hTR : (tGraph X χ P).underlying.Reachable (coreV X χ P c .T) (coreV X χ P c .R) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X χ P) (coreE X χ P c 1)
    have hBL : (tGraph X χ P).underlying.Reachable (coreV X χ P c .B) (coreV X χ P c .L) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X χ P) (coreE X χ P c 3)
    cases q
    · exact hL
    · exact hL.trans hLT
    · exact hL.trans (hLT.trans hTR)
    · exact hL.trans hBL.symm
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨oldV X χ P v₀, ?_⟩
  rintro (v | (g | ⟨c, q⟩))
  · exact hreach v
  · exact hnew g
  · exact hcore c q

theorem card_vertex : Nat.card (tGraph X χ P).V = Nat.card X.V + 6 * Nat.card (MismatchEdge X χ) := by
  have hc := PortPairing.card_core X χ P
  have hq : Fintype.card QVertex = 4 := by decide
  simp only [Nat.card_eq_fintype_card] at hc ⊢
  change Fintype.card (TVertex X χ P) = _
  simp only [TVertex, Port, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hq]
  omega

theorem card_vertex_le : Nat.card (tGraph X χ P).V ≤ 10 * Nat.card X.V := by
  have hm : Nat.card (MismatchEdge X χ) ≤ Nat.card X.E := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun e : MismatchEdge X χ => e.1) Subtype.val_injective
  have he := X.two_mul_card_edge
  rw [card_vertex]
  omega

end KempeClawFreeProofs.Protected.Source.TaitChoice
