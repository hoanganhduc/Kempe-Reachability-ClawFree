import KempeClawFree.DigonSeries
import KempeClawFreeProofs.Adding.SeriesChains

/-! # The Remaining Low-Color Components Are Individual Physical Digons -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ}

theorem digon_eq_of_common_parallel (d d' : Digon F n) (b b' : Bool)
    {v : (SeriesExpansion F n).Vertex}
    (h : (SeriesExpansion F n).Incident v (parallel F n d.1 d.2 b))
    (h' : (SeriesExpansion F n).Incident v (parallel F n d'.1 d'.2 b')) : d = d' := by
  rcases (incident_parallel _ _ _ _).mp h with h | h <;>
    rcases (incident_parallel _ _ _ _).mp h' with h' | h' <;>
    exact congrArg Prod.fst (Sum.inr.inj (h.symm.trans h'))

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (digon_eq_of_common_parallel)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem exists_parallel_of_isParallel {x : (SeriesExpansion F n).Edge} (hx : IsParallel x) :
    ∃ (d : Digon F n) (b : Bool), x = parallel F n d.1 d.2 b := by
  rcases x with ⟨e, i | ⟨i, b⟩⟩
  · exact False.elim hx
  · exact ⟨⟨e, i⟩, b, rfl⟩

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (exists_parallel_of_isParallel)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

private theorem otherTwo_outside (a b x : Fin 3) (hab : a ≠ b)
    (hx : ¬ (x = a ∨ x = b)) :
    ((otherTwoD x).1 = a ∨ (otherTwoD x).1 = b) ∧
      ((otherTwoD x).2 = a ∨ (otherTwoD x).2 = b) := by
  revert a b x; decide

theorem parallel_colour_of_outside {c : F.Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    (d : Digon F n) (hx : ¬ (c d.1 = a ∨ c d.1 = b)) (t : Bool) :
    seriesLift c (parallel F n d.1 d.2 t) = a ∨
      seriesLift c (parallel F n d.1 d.2 t) = b := by
  cases t
  · exact (otherTwo_outside a b (c d.1) hab hx).1
  · exact (otherTwo_outside a b (c d.1) hab hx).2

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (parallel_colour_of_outside)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

/- The two parallel edges of a digon. -/
export KempeClawFree.DigonSeries.Adding.SeriesWitness (parallelPair)

theorem parallelPair_eq (d : SeriesExpansion.Digon F n) : W.parallelPair d =
    {(W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 false)).val,
     (W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 true)).val} := by
  ext e
  simp only [parallelPair, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht⟩; cases t <;> simp_all
  · rintro (h | h)
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (parallelPair_eq)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem parallelPair_ne (d : SeriesExpansion.Digon F n) :
    (W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 false)).val ≠
      (W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 true)).val := by
  intro h
  exact SeriesExpansion.parallel_ne d.1 d.2 (W.iso.edgeEquiv.injective (Subtype.ext h))

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (parallelPair_ne)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem parallelPair_colour (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) (d : SeriesExpansion.Digon F n) (hd : ¬ (c d.1 = a ∨ c d.1 = b))
    {e : F'.Edge} (he : e ∈ W.parallelPair d) :
    D.lift hk c e = a.castLE hk ∨ D.lift hk c e = b.castLE hk := by
  obtain ⟨t, rfl⟩ := he
  rw [W.lift_eq_seriesLift]
  exact (SeriesExpansion.parallel_colour_of_outside hab d hd t).imp
    (congrArg (Fin.castLE hk)) (congrArg (Fin.castLE hk))

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (parallelPair_colour)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem isClosed_parallelPair (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) (d : SeriesExpansion.Digon F n) (hd : ¬ (c d.1 = a ∨ c d.1 = b)) :
    IsClosed (shareGraph F') (D.lift hk c) (a.castLE hk) (b.castLE hk) (W.parallelPair d) := by
  refine isClosed_of_forall (fun _ he => W.parallelPair_colour hk hab d hd he) ?_
  intro e he v hve f hvf hne hf
  obtain ⟨t, rfl⟩ := he
  let p := SeriesExpansion.parallel F n d.1 d.2 t
  have hp : D.IsParallel (W.iso.edgeEquiv p).val := (W.parallel_iff p).mpr trivial
  have hv := D.vertex_eq_of_isParallel hve hp
  have haf := D.not_isAdded_of_mem_pair hk c hf
  have hof : D.overEdge f = d.1 := by
    rw [D.digon_of_nonadded hv hvf haf, W.overEdge_eq]
    rfl
  have hpf : D.IsParallel f := by
    by_contra hn
    rw [D.lift_of_not_added_not_parallel hk c haf hn, hof] at hf
    exact hd (hf.imp (fun h => Fin.castLE_injective hk h) (fun h => Fin.castLE_injective hk h))
  let f' : D.retained.Edge := ⟨f, haf⟩
  let q := W.iso.edgeEquiv.symm f'
  have hq : (W.iso.edgeEquiv q).val = f := congrArg Subtype.val
    (W.iso.edgeEquiv.apply_symm_apply f')
  obtain ⟨d', t', hq'⟩ := SeriesExpansion.exists_parallel_of_isParallel
    ((W.parallel_iff q).mp (hq ▸ hpf))
  have hincp : (SeriesExpansion F n).Incident (W.iso.vertexEquiv.symm v) p := by
    apply (W.iso.incident_iff _ _).mpr
    change F'.Incident (W.iso.vertexEquiv (W.iso.vertexEquiv.symm v)) _
    rw [W.iso.vertexEquiv.apply_symm_apply]
    exact hve
  have hincq : (SeriesExpansion F n).Incident (W.iso.vertexEquiv.symm v) q := by
    apply (W.iso.incident_iff _ _).mpr
    change F'.Incident (W.iso.vertexEquiv (W.iso.vertexEquiv.symm v)) _
    rw [W.iso.vertexEquiv.apply_symm_apply, hq]
    exact hvf
  rw [hq'] at hincq
  have hdd := SeriesExpansion.digon_eq_of_common_parallel d d' t t' hincp hincq
  subst d'
  exact ⟨t', by rw [← hq']; exact hq⟩

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (isClosed_parallelPair)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut SimpleGraph
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem isChain_parallelPair (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) (d : SeriesExpansion.Digon F n) (hd : ¬ (c d.1 = a ∨ c d.1 = b)) :
    IsChain (D.lift hk c) (a.castLE hk) (b.castLE hk) (W.parallelPair d) := by
  have hcl := W.isClosed_parallelPair hk hab d hd
  let p := SeriesExpansion.parallel F n d.1 d.2 false
  have hp : (W.iso.edgeEquiv p).val ∈ W.parallelPair d := ⟨false, rfl⟩
  refine isChain_of_isClosed hcl hp ?_
  rintro e ⟨t, rfl⟩
  cases t
  · exact .refl _
  · apply SimpleGraph.Adj.reachable
    apply twoColourGraph_adj.mpr
    refine ⟨W.parallelPair_ne d, hcl.1 _ hp, hcl.1 _ ⟨true, rfl⟩,
      W.iso.vertexEquiv (.inr (d, false)), ?_, ?_⟩
    · exact (W.iso.incident_iff _ _).mp
        ((SeriesExpansion.incident_parallel _ _ _ _).mpr (Or.inl rfl))
    · exact (W.iso.incident_iff _ _).mp
        ((SeriesExpansion.incident_parallel _ _ _ _).mpr (Or.inl rfl))

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (isChain_parallelPair)
end KempeClawFree.DigonSeries.Adding.SeriesWitness
