import KempeClawFreeProofs.ClosureMoves

/-! # Projection of a Chain of the Doubled Multipole to One Copy -/

namespace KempeClawFreeProofs.Closure

open KempeClawFree.Multipoles KempeClawFree.KempeChanges
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe

/--
Proves part of Lemma 5.3 (`lem:diagonal-closure`) of the paper.
Every same-pair neighbor at an internal vertex remains in the embedding preimage.
-/
theorem restrict_chain_union (F : Multipole) {k : ℕ} (j : Fin 2)
    {c : (double F).Edge → Fin k} {a b : Fin k}
    {Y : Set (double F).Edge} (hY : IsChain c a b Y) :
    IsClosed (shareGraph F) (pr F j c) a b {e | (iota F j).emap e ∈ Y} ∧
      pr F j (swapOn c a b Y) = swapOn (pr F j c) a b {e | (iota F j).emap e ∈ Y} := by
  refine ⟨isClosed_of_forall ?_ ?_, ?_⟩
  · intro e he
    exact IsChainOf.colour hY he
  · intro e he v hve f hvf hne hf
    apply IsChainOf.mem_of_adj hY he
    apply twoColourGraph_adj.mpr
    refine ⟨fun h => hne ((iota F j).emap_injective h).symm, IsChainOf.colour hY he,
      hf, (iota F j).vmap v, ((iota F j).incident_iff v e).mp hve,
      ((iota F j).incident_iff v f).mp hvf⟩
  · classical
    rfl

end KempeClawFreeProofs.Closure
