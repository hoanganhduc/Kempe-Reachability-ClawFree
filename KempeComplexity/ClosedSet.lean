import KempeClawFreeProofs.Kempe

/-!
# `lem:closed-set` for the Kempe changes of a simple graph

The exchange of two colors `a` and `b` on a finite closed set (a set of vertices colored `a` or
`b` that contains, with each vertex, its neighbors colored `a` or `b`) is a sequence of Kempe
changes (`kempeEquivalent_of_isClosed`). Conversely, one Kempe change is the exchange on one closed
set, its chain (`exists_isClosed_of_isKempeChange`).

The proof follows `KempeClawFreeProofs.Kempe.edgeKempeEquivalent_of_isClosed`, the same lemma for
edge-colorings, with the vertices in place of the edges.
-/

open KempeClawFree.KempeChanges KempeClawFree.MultipoleKempe.Kempe SimpleGraph

namespace KempeComplexity

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The Kempe chains of the paper are the chains `IsChainOf` of `KempeClawFree.MultipoleKempe`. -/
theorem isKempeChain_iff (c : G.Coloring (Fin k)) (a b : Fin k) (S : Set V) :
    IsKempeChain G c a b S ↔ IsChainOf G ⇑c a b S :=
  Iff.rfl

/-- The proper `k`-coloring obtained from `c` by exchanging `a` and `b` on a closed set. -/
noncomputable def swapColoring (c : G.Coloring (Fin k)) (a b : Fin k) (W : Set V)
    (hW : IsClosed G ⇑c a b W) : G.Coloring (Fin k) :=
  Coloring.mk (swapOn ⇑c a b W)
    (fun {u v} huv => hW.isProper_swapOn (fun _ _ h => c.valid h) u v huv)

theorem coe_swapColoring (c : G.Coloring (Fin k)) (a b : Fin k) (W : Set V)
    (hW : IsClosed G ⇑c a b W) : ⇑(swapColoring c a b W hW) = swapOn ⇑c a b W :=
  rfl

/-- **`lem:closed-set`**: if `W` is a finite closed set of `c` and `d` exchanges `a` and `b` on
`W`, then `d` is obtained from `c` by a sequence of Kempe changes. -/
theorem kempeEquivalent_of_isClosed {c : G.Coloring (Fin k)} {a b : Fin k} {W : Set V}
    (hfin : W.Finite) (hW : IsClosed G ⇑c a b W) (d : G.Coloring (Fin k))
    (hd : ⇑d = swapOn ⇑c a b W) : KempeEquivalent G c d := by
  rcases eq_or_ne a b with rfl | hab
  · rw [swapOn_self] at hd
    rw [RelHom.ext (congrFun hd)]
    exact Relation.ReflTransGen.refl
  suffices key : ∀ n, ∀ (c : G.Coloring (Fin k)) (W : Set V), W.Finite → W.ncard ≤ n →
      IsClosed G ⇑c a b W → ∀ d : G.Coloring (Fin k), ⇑d = swapOn ⇑c a b W →
      KempeEquivalent G c d from
    key _ c W hfin le_rfl hW d hd
  intro n
  induction n with
  | zero =>
    intro c W hfin hn hW d hd
    obtain rfl : W = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hn)
    rw [swapOn_empty] at hd
    rw [RelHom.ext (congrFun hd)]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro c W hfin hn hW d hd
    rcases W.eq_empty_or_nonempty with rfl | ⟨v₀, h₀⟩
    · rw [swapOn_empty] at hd
      rw [RelHom.ext (congrFun hd)]
      exact Relation.ReflTransGen.refl
    · set S : Set V := {v | (twoColour G ⇑c a b).Reachable v₀ v} with hSdef
      have hS : IsChainOf G ⇑c a b S := ⟨v₀, hW.1 v₀ h₀, hSdef⟩
      have hSW : S ⊆ W := hW.chain_subset h₀
      have h₀S : v₀ ∈ S := Reachable.refl v₀
      have hlt := ncard_diff_lt hfin h₀ h₀S
      have hchange : IsKempeChange G c (swapColoring c a b S hS.isClosed) :=
        ⟨a, b, S, hab, (isKempeChain_iff c a b S).2 hS, rfl⟩
      refine Relation.ReflTransGen.head hchange
        (ih (swapColoring c a b S hS.isClosed) (W \ S) hfin.sdiff (by omega)
          (isClosed_swapOn (hW.diff hS) S) d ?_)
      rw [hd, coe_swapColoring, swapOn_swapOn_diff hSW]

/-- One Kempe change is the exchange of two distinct colors on a closed set. -/
theorem exists_isClosed_of_isKempeChange {c d : G.Coloring (Fin k)} (h : IsKempeChange G c d) :
    ∃ a b W, a ≠ b ∧ IsClosed G ⇑c a b W ∧ ⇑d = swapOn ⇑c a b W := by
  obtain ⟨a, b, S, hab, hS, hd⟩ := h
  exact ⟨a, b, S, hab, ((isKempeChain_iff c a b S).1 hS).isClosed, hd⟩

/-- On a finite graph, Kempe equivalence is the reflexive transitive closure of the exchanges on
closed sets (an exchange of a color with itself changes nothing). -/
theorem kempeEquivalent_iff_closed [Finite V] (c d : G.Coloring (Fin k)) :
    KempeEquivalent G c d ↔ Relation.ReflTransGen
      (fun c d : G.Coloring (Fin k) =>
        ∃ a b W, IsClosed G ⇑c a b W ∧ ⇑d = swapOn ⇑c a b W) c d := by
  constructor
  · intro h
    unfold KempeEquivalent at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨a, b, W, -, hW, hd⟩ := exists_isClosed_of_isKempeChange hstep
      exact ih.tail ⟨a, b, W, hW, hd⟩
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨a, b, W, hW, hd⟩ := hstep
      exact ih.trans (kempeEquivalent_of_isClosed (Set.toFinite W) hW _ hd)

end KempeComplexity
