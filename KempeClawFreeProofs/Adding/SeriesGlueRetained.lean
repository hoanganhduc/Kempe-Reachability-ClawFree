import KempeClawFreeProofs.Adding.SeriesGlueCompatibility

/-! # Gluing Commutes with Deletion of Exactly the Added Edges -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

variable {ι J' J : Type} [Fintype ι] {A' A : ι → Multipole} {k : ℕ}
  (Dl : ∀ i, DigonCover (A' i) (A i) k)

noncomputable abbrev retainedFamily : ι → Multipole := fun i => (Dl i).retained

def forget (e : Edge (retainedFamily Dl)) : Edge A' := ⟨e.1, e.2.val⟩

def retain (e : Edge A') (h : ¬ (Dl e.1).IsAdded e.2) : Edge (retainedFamily Dl) :=
  ⟨e.1, ⟨e.2, h⟩⟩

omit [Fintype ι] in
@[simp] theorem forget_retain (e : Edge A') (h : ¬ (Dl e.1).IsAdded e.2) :
    forget Dl (retain Dl e h) = e := by cases e; rfl

omit [Fintype ι] in
@[simp] theorem retain_forget (e : Edge (retainedFamily Dl)) :
    retain Dl (forget Dl e) e.2.property = e := by cases e; rfl

omit [Fintype ι] in
theorem forget_injective : Function.Injective (forget Dl) := by
  rintro ⟨i, ⟨e, he⟩⟩ ⟨j, ⟨f, hf⟩⟩ h
  cases h
  rfl

namespace ExactPairs

variable {Dl} {P' : PairData A' J'} {P : PairData A J} (C : ExactPairs Dl P' P)

/-- The surviving high-color pairs, now as pairs of retained edges. -/
noncomputable def retainedPairs : PairData (retainedFamily Dl) (SurvivingPair Dl P') where
  d j := retain Dl (P'.d j.1) j.2
  r j := retain Dl (P'.r j.1) (C.representative_not_added j)
  d_isDangling j := P'.d_isDangling j.1
  r_isDangling j := P'.r_isDangling j.1
  fst_ne j := P'.fst_ne j.1
  d_injective := by
    intro j j' h
    apply Subtype.ext
    apply P'.d_injective
    simpa only [forget_retain] using congrArg (forget Dl) h
  r_injective := by
    intro j j' h
    apply Subtype.ext
    apply P'.r_injective
    simpa only [forget_retain] using congrArg (forget Dl) h
  d_ne_r := by
    intro j j' h
    apply P'.d_ne_r j.1 j'.1
    simpa only [forget_retain] using congrArg (forget Dl) h

@[simp] theorem forget_retained_d (j : SurvivingPair Dl P') :
    forget Dl (C.retainedPairs.d j) = P'.d j.1 := by simp [retainedPairs]

@[simp] theorem forget_retained_r (j : SurvivingPair Dl P') :
    forget Dl (C.retainedPairs.r j) = P'.r j.1 := by simp [retainedPairs]

theorem retained_drop_iff (e r : Edge (retainedFamily Dl)) :
    C.retainedPairs.toPairing.drop e = some r ↔
      P'.toPairing.drop (forget Dl e) = some (forget Dl r) := by
  rw [PairData.toPairing_drop, PairData.toPairing_drop,
    PairData.drop_eq_some_iff, PairData.drop_eq_some_iff]
  constructor
  · rintro ⟨j, hd, hr⟩
    refine ⟨j.1, ?_, ?_⟩
    · exact (C.forget_retained_d j).symm.trans (congrArg (forget Dl) hd)
    · exact (C.forget_retained_r j).symm.trans (congrArg (forget Dl) hr)
  · rintro ⟨j, hd, hr⟩
    have ha : ¬ (Dl (P'.d j).1).IsAdded (P'.d j).2 := by
      rw [hd]
      exact e.2.property
    refine ⟨⟨j, ha⟩, ?_, ?_⟩
    · apply forget_injective Dl
      rw [C.forget_retained_d]
      exact hd
    · apply forget_injective Dl
      rw [C.forget_retained_r]
      exact hr

theorem retained_kept_iff (e : Edge (retainedFamily Dl)) :
    C.retainedPairs.toPairing.Kept e ↔ P'.toPairing.Kept (forget Dl e) := by
  rw [PairData.kept_iff, PairData.kept_iff]
  constructor
  · intro h j hj
    have ha : ¬ (Dl (P'.d j).1).IsAdded (P'.d j).2 := by
      rw [hj]
      exact e.2.property
    apply h ⟨j, ha⟩
    apply forget_injective Dl
    rw [C.forget_retained_d]
    exact hj
  · intro h j hj
    apply h j.1
    exact (C.forget_retained_d j).symm.trans (congrArg (forget Dl) hj)

theorem retained_partner (e : Edge (retainedFamily Dl)) :
    (C.retainedPairs.toPairing.partner e).map (forget Dl) =
      P'.toPairing.partner (forget Dl e) := by
  cases hp : C.retainedPairs.toPairing.partner e with
  | none =>
    rw [Option.map_none]
    symm
    apply P'.toPairing.partner_eq_none_iff.mpr
    intro f hf
    have ha : ¬ (Dl f.1).IsAdded f.2 :=
      fun h => e.2.property ((C.compatible _ _ hf).2.2.1.mp h)
    have hh := (C.retained_drop_iff (retain Dl f ha) e).mpr (by simpa using hf)
    have hh' := C.retainedPairs.toPairing.partner_eq_some_iff.mpr hh
    rw [hp] at hh'
    cases hh'
  | some f =>
    rw [Option.map_some]
    symm
    apply P'.toPairing.partner_eq_some_iff.mpr
    exact (C.retained_drop_iff f e).mp
      (C.retainedPairs.toPairing.partner_eq_some_iff.mp hp)

noncomputable def retainedEdgeEquiv : (glue C.retainedPairs.toPairing).Edge ≃
    (DigonCover.ofGlue C.compatible).retained.Edge where
  toFun e := ⟨⟨forget Dl e.1, (C.retained_kept_iff e.1).mp e.2⟩, e.1.2.property⟩
  invFun e := ⟨retain Dl e.1.1 e.2, (C.retained_kept_iff _).mpr e.1.2⟩
  left_inv e := by
    apply Subtype.ext
    exact retain_forget Dl e.1
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact forget_retain Dl e.1.1 e.2

theorem retained_ends (e : (glue C.retainedPairs.toPairing).Edge) :
    (glue C.retainedPairs.toPairing).ends e =
      (DigonCover.ofGlue C.compatible).retained.ends (C.retainedEdgeEquiv e) := by
  change (firstEnd e.1, (C.retainedPairs.toPairing.partner e.1).elim (secondEnd e.1)
      (fun f => some (firstEnd f))) =
    (firstEnd (forget Dl e.1), (P'.toPairing.partner (forget Dl e.1)).elim
      (secondEnd (forget Dl e.1)) (fun f => some (firstEnd f)))
  have hp := C.retained_partner e.1
  cases he : C.retainedPairs.toPairing.partner e.1 with
  | none =>
    rw [he, Option.map_none] at hp
    rw [← hp]
    rfl
  | some f =>
    rw [he, Option.map_some] at hp
    rw [← hp]
    rfl

/-- The glue of the components without their added edges is the glued multipole without its added
edges. The isomorphism is the identity on the vertices. -/
noncomputable def retainedIso : Iso (glue C.retainedPairs.toPairing)
    (DigonCover.ofGlue C.compatible).retained where
  vertexEquiv := Equiv.refl _
  edgeEquiv := C.retainedEdgeEquiv
  incident_iff v e := by
    change ((glue C.retainedPairs.toPairing).ends e).1 = v ∨
      ((glue C.retainedPairs.toPairing).ends e).2 = some v ↔ _
    rw [C.retained_ends]
    rfl
  isDangling_iff e := by
    change ((glue C.retainedPairs.toPairing).ends e).2 = none ↔ _
    rw [C.retained_ends]
    rfl

end ExactPairs
end KempeClawFreeProofs.Adding.SeriesGlue
