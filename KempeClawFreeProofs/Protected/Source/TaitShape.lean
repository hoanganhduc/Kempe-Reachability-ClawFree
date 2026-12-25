import KempeClawFreeProofs.Protected.Source.TaitStages

/-! # Connectedness and the Order Bound of the Tait Preprocessing -/

namespace KempeClawFreeProofs.Protected.Source.Tait

variable (X : Graph) (P : PortPairing X)

theorem edge_reachable (G : Graph) (e : G.E) :
    G.underlying.Reachable (G.endV e false) (G.endV e true) := by
  by_cases h : G.endV e false = G.endV e true
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

theorem old_edge_reachable (e : X.E) :
    (tGraph X P).underlying.Reachable (oldV X P (X.endV e false))
      (oldV X P (X.endV e true)) := by
  by_cases hm : Mismatch X e
  · let e' : MismatchEdge X := ⟨e, hm⟩
    have h0 : (tGraph X P).underlying.Reachable (oldV X P (X.endV e false))
        (newV X P (e', false)) := by
      simpa [Graph.endV, tIncidence, tIncFun, oldE, hm, e'] using
        edge_reachable (tGraph X P) (oldE X P e)
    have h1 : (tGraph X P).underlying.Reachable (newV X P (e', false))
        (newV X P (e', true)) := by
      simpa [Graph.endV, tIncidence, tIncFun, pathE] using
        edge_reachable (tGraph X P) (pathE X P e' false)
    have h2 : (tGraph X P).underlying.Reachable (newV X P (e', true))
        (oldV X P (X.endV e true)) := by
      simpa [Graph.endV, tIncidence, tIncFun, pathE, e'] using
        edge_reachable (tGraph X P) (pathE X P e' true)
    exact h0.trans (h1.trans h2)
  · simpa [Graph.endV, tIncidence, tIncFun, oldE, hm] using
      edge_reachable (tGraph X P) (oldE X P e)

theorem connected_tGraph (hX : X.Connected) : (tGraph X P).Connected := by
  have hconn : X.underlying.Connected := hX
  obtain ⟨v₀⟩ := hconn.nonempty
  have hold : ∀ v w, X.underlying.Adj v w →
      (tGraph X P).underlying.Reachable (oldV X P v) (oldV X P w) := by
    intro v w h
    obtain ⟨_, e, h | h⟩ := h
    · have hr := old_edge_reachable X P e
      rwa [h.1, h.2] at hr
    · have hr := (old_edge_reachable X P e).symm
      rwa [h.1, h.2] at hr
  have hreach : ∀ v, (tGraph X P).underlying.Reachable (oldV X P v₀) (oldV X P v) := by
    intro v
    have h := (SimpleGraph.reachable_iff_reflTransGen v₀ v).mp (hconn v₀ v)
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hstep ih => exact ih.trans (hold _ _ hstep)
  have hnew : ∀ g, (tGraph X P).underlying.Reachable (oldV X P v₀) (newV X P g) := by
    rintro ⟨e, b⟩
    cases b
    · have hr : (tGraph X P).underlying.Reachable (oldV X P (X.endV e.1 false))
          (newV X P (e, false)) := by
        simpa [Graph.endV, tIncidence, tIncFun, oldE, e.2] using
          edge_reachable (tGraph X P) (oldE X P e.1)
      exact (hreach _).trans hr
    · have hr : (tGraph X P).underlying.Reachable (newV X P (e, true))
          (oldV X P (X.endV e.1 true)) := by
        simpa [Graph.endV, tIncidence, tIncFun, pathE] using
          edge_reachable (tGraph X P) (pathE X P e true)
      exact (hreach _).trans hr.symm
  have hcore : ∀ c q, (tGraph X P).underlying.Reachable (oldV X P v₀) (coreV X P c q) := by
    intro c q
    have hp : (tGraph X P).underlying.Reachable (newV X P (P.equiv.symm (c, true)))
        (coreV X P c .L) := by
      simpa [Graph.endV, tIncidence, tIncFun, portE, qPort] using
        edge_reachable (tGraph X P) (portE X P (P.equiv.symm (c, true)))
    have hL := (hnew (P.equiv.symm (c, true))).trans hp
    have hLT : (tGraph X P).underlying.Reachable (coreV X P c .L) (coreV X P c .T) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X P) (coreE X P c 0)
    have hTR : (tGraph X P).underlying.Reachable (coreV X P c .T) (coreV X P c .R) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X P) (coreE X P c 1)
    have hBL : (tGraph X P).underlying.Reachable (coreV X P c .B) (coreV X P c .L) := by
      simpa [Graph.endV, tIncidence, tIncFun, coreE, qInc] using
        edge_reachable (tGraph X P) (coreE X P c 3)
    cases q
    · exact hL
    · exact hL.trans hLT
    · exact hL.trans (hLT.trans hTR)
    · exact hL.trans hBL.symm
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨oldV X P v₀, ?_⟩
  rintro (v | (g | ⟨c, q⟩))
  · exact hreach v
  · exact hnew g
  · exact hcore c q

theorem card_vertex : Nat.card (tGraph X P).V = Nat.card X.V + 6 * Nat.card (MismatchEdge X) := by
  have hc := PortPairing.card_core X P
  have hq : Fintype.card QVertex = 4 := by decide
  simp only [Nat.card_eq_fintype_card] at hc ⊢
  change Fintype.card (TVertex X P) = _
  simp only [TVertex, Port, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hq]
  omega

theorem card_vertex_le : Nat.card (tGraph X P).V ≤ 10 * Nat.card X.V := by
  have hm : Nat.card (MismatchEdge X) ≤ Nat.card X.E := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun e : MismatchEdge X => e.1) Subtype.val_injective
  have he := X.two_mul_card_edge
  rw [card_vertex]
  omega

end KempeClawFreeProofs.Protected.Source.Tait
