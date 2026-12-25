import KempeClawFreeProofs.Adding.SeriesGlueRetained

/-! # The Exact Pairing of Expanded Component Terminals -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

variable {ι J : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (P : PairData A J)

abbrev expandedFamily : ι → Multipole := fun i => SeriesExpansion (A i) (n i)

def expandedTerminal (e : Edge A) : Edge (expandedFamily n) :=
  ⟨e.1, SeriesExpansion.terminal (n := n e.1) e.2⟩

def expandedBase (e : Edge (expandedFamily n)) : Edge A := ⟨e.1, e.2.1⟩

omit [Fintype ι] in
@[simp] theorem expandedBase_terminal (e : Edge A) :
    expandedBase n (expandedTerminal n e) = e := by cases e; rfl

def expandedPairs : PairData (expandedFamily n) J where
  d j := expandedTerminal n (P.d j)
  r j := expandedTerminal n (P.r j)
  d_isDangling j := (SeriesExpansion.terminal_isDangling _).mpr (P.d_isDangling j)
  r_isDangling j := (SeriesExpansion.terminal_isDangling _).mpr (P.r_isDangling j)
  fst_ne j := P.fst_ne j
  d_injective _ _ h := P.d_injective (by simpa using congrArg (expandedBase n) h)
  r_injective _ _ h := P.r_injective (by simpa using congrArg (expandedBase n) h)
  d_ne_r j j' h := P.d_ne_r j j' (by simpa using congrArg (expandedBase n) h)

namespace ExactPairs

variable {J' : Type} {A' : ι → Multipole} {k : ℕ}
  {Dl : ∀ i, DigonCover (A' i) (A i) k} {P' : PairData A' J'}
  {n P} (C : ExactPairs Dl P' P) (W : ∀ i, SeriesWitness (Dl i) (n i))

noncomputable def localMap : Edge (expandedFamily n) ≃ Edge (retainedFamily Dl) :=
  mapEdge (Equiv.refl ι) (fun i => (W i).iso)

omit [Fintype ι] in
@[simp] theorem forget_localMap_terminal (e : Edge A) :
    forget Dl (localMap W (expandedTerminal n e)) = terminal W e := rfl

theorem localMap_dropped (j : SurvivingPair Dl P') :
    localMap W ((expandedPairs n P).d (C.pairEquiv j)) = C.retainedPairs.d j := by
  apply forget_injective Dl
  rw [C.forget_retained_d]
  exact C.dropped_terminal W j

theorem localMap_representative (j : SurvivingPair Dl P') :
    localMap W ((expandedPairs n P).r (C.pairEquiv j)) = C.retainedPairs.r j := by
  apply forget_injective Dl
  rw [C.forget_retained_r]
  exact C.representative_terminal W j

include C in
private theorem localMap_drop_iff (e r : Edge (expandedFamily n)) :
    (expandedPairs n P).toPairing.drop e = some r ↔
      C.retainedPairs.toPairing.drop (localMap W e) = some (localMap W r) := by
  rw [PairData.toPairing_drop, PairData.toPairing_drop,
    PairData.drop_eq_some_iff, PairData.drop_eq_some_iff]
  constructor
  · rintro ⟨j, hd, hr⟩
    let j' := C.pairEquiv.symm j
    refine ⟨j', ?_, ?_⟩
    · have hh := C.localMap_dropped W j'
      rw [Equiv.apply_symm_apply, hd] at hh
      exact hh.symm
    · have hh := C.localMap_representative W j'
      rw [Equiv.apply_symm_apply, hr] at hh
      exact hh.symm
  · rintro ⟨j', hd, hr⟩
    refine ⟨C.pairEquiv j', ?_, ?_⟩
    · exact (localMap W).injective ((C.localMap_dropped W j').trans hd)
    · exact (localMap W).injective ((C.localMap_representative W j').trans hr)

theorem carries_expanded : Carries (Equiv.refl ι) (fun i => (W i).iso)
    (expandedPairs n P).toPairing C.retainedPairs.toPairing := by
  intro e r
  exact or_congr (C.localMap_drop_iff W e r) (C.localMap_drop_iff W r e)

/-- The series expansions of the components glue to the glued graph without its added edges. Both
directions of the correspondence of the pairs are used. -/
noncomputable def expandedRetainedIso :
    Iso (glue (expandedPairs n P).toPairing) (DigonCover.ofGlue C.compatible).retained :=
  (glueIso (C.carries_expanded W)).trans C.retainedIso

end ExactPairs
end KempeClawFreeProofs.Adding.SeriesGlue
