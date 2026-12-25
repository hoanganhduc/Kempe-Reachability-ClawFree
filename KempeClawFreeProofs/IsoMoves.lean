import KempeClawFreeProofs.Glue
import KempeClawFreeProofs.Kempe

/-!
# Moves Along an Isomorphism

An isomorphism `Θ` of multipoles carries colorings, Kempe chains and exchanges from one multipole to
the other (`sec:iso`). For an isomorphism `θ : Iso F F'` and a coloring `c` of `F'`, the transport
`θ.restrict c` colors every edge of `F` as its image; the coloring `Θ_* c` of the paper, for a
coloring `c` of `F`, is `θ.symm.restrict c`.

The bijection of the edges is an isomorphism between the two-color adjacencies of `θ.restrict c`
and of `c` (`twoColourIso`, `shareIso`), so the Kempe chains of `θ.restrict c` are the preimages of
those of `c` (`isChain_restrict_iff`), and the exchange on a preimage is the transport of the
exchange (`swapOn_restrict`).
-/

namespace KempeClawFreeProofs.IsoMoves

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe

/-! ## Chains Along a Graph Isomorphism -/

section Core

variable {E E' : Type*} {k : ℕ} {H : SimpleGraph E} {H' : SimpleGraph E'} (ψ : H ≃g H')

/-- The two-color subgraphs of `c ∘ ψ` and of `c` correspond along `ψ`. -/
def twoColourIso (c : E' → Fin k) (a b : Fin k) :
    twoColour H (c ∘ ψ) a b ≃g twoColour H' c a b where
  toEquiv := ψ.toEquiv
  map_rel_iff' := by
    intro e f
    exact and_congr ψ.map_rel_iff Iff.rfl

@[simp] theorem twoColourIso_apply (c : E' → Fin k) (a b : Fin k) (e : E) :
    twoColourIso ψ c a b e = ψ e := rfl

/-- The chains of `c ∘ ψ` are the preimages of the chains of `c`. -/
theorem isChainOf_preimage_iff (c : E' → Fin k) (a b : Fin k) (S : Set E') :
    IsChainOf H (c ∘ ψ) a b (ψ ⁻¹' S) ↔ IsChainOf H' c a b S := by
  constructor
  · rintro ⟨e₀, h₀, hS⟩
    refine ⟨ψ e₀, h₀, Set.ext fun e => ?_⟩
    have h1 : ψ.symm e ∈ ψ ⁻¹' S ↔ e ∈ S := by
      rw [Set.mem_preimage, RelIso.apply_symm_apply]
    rw [← h1, hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← SimpleGraph.Iso.reachable_iff (φ := twoColourIso ψ c a b), twoColourIso_apply,
      twoColourIso_apply, RelIso.apply_symm_apply]
  · rintro ⟨e₀, h₀, hS⟩
    refine ⟨ψ.symm e₀, ?_, Set.ext fun e => ?_⟩
    · show c (ψ (ψ.symm e₀)) = a ∨ c (ψ (ψ.symm e₀)) = b
      rwa [RelIso.apply_symm_apply]
    · rw [Set.mem_preimage, hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ← SimpleGraph.Iso.reachable_iff (φ := twoColourIso ψ c a b), twoColourIso_apply,
        twoColourIso_apply, RelIso.apply_symm_apply]

/-- The exchange of `a` and `b` on the preimage of `S` is the exchange on `S`, carried along
`ψ`. -/
theorem swapOn_preimage (c : E' → Fin k) (a b : Fin k) (S : Set E') :
    swapOn (c ∘ ψ) a b (ψ ⁻¹' S) = swapOn c a b S ∘ ψ := by
  funext e
  by_cases h : ψ e ∈ S
  · rw [Function.comp_apply, swapOn_of_mem h, swapOn_of_mem (show e ∈ ψ ⁻¹' S from h),
      Function.comp_apply]
  · rw [Function.comp_apply, swapOn_of_notMem h, swapOn_of_notMem (show e ∉ ψ ⁻¹' S from h),
      Function.comp_apply]

end Core

/-! ## Multipoles -/

variable {F F' : Multipole} {k : ℕ} (θ : Iso F F')

/-- The bijection of the edges of an isomorphism is an isomorphism of the adjacencies of the
edges: two edges of `F` have a common vertex exactly when their images have one. -/
def shareIso : shareGraph F ≃g shareGraph F' where
  toEquiv := θ.edgeEquiv
  map_rel_iff' := by
    intro e f
    show (θ.edgeEquiv e ≠ θ.edgeEquiv f ∧
        ∃ v, F'.Incident v (θ.edgeEquiv e) ∧ F'.Incident v (θ.edgeEquiv f)) ↔
      (e ≠ f ∧ ∃ v, F.Incident v e ∧ F.Incident v f)
    refine and_congr θ.edgeEquiv.injective.ne_iff ?_
    rw [θ.vertexEquiv.surjective.exists]
    exact exists_congr fun v => and_congr (θ.incident_iff v e).symm (θ.incident_iff v f).symm

/-- The Kempe chains of the transport `θ.restrict c` are the preimages of the Kempe chains of
`c`. -/
theorem isChain_restrict_iff (c : F'.Edge → Fin k) (a b : Fin k) (S : Set F'.Edge) :
    IsChain (θ.restrict c) a b (θ.edgeEquiv ⁻¹' S) ↔ IsChain c a b S :=
  isChainOf_preimage_iff (shareIso θ) c a b S

/-- The exchange of `a` and `b` on the preimage of `S` is the transport of the exchange on
`S`. -/
theorem swapOn_restrict (c : F'.Edge → Fin k) (a b : Fin k) (S : Set F'.Edge) :
    swapOn (θ.restrict c) a b (θ.edgeEquiv ⁻¹' S) = θ.restrict (swapOn c a b S) :=
  swapOn_preimage (shareIso θ) c a b S

end KempeClawFreeProofs.IsoMoves
