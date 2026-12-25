import KempeClawFreeProofs.Adding.SeriesModel
import KempeClawFreeProofs.Adding.GateCover

/-! # Exact Correspondence of the Pairs Surviving Deletion of Added Edges -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ}

def terminal (e : F.Edge) : (SeriesExpansion F n).Edge :=
  segment F n e ⟨n e, Nat.lt_succ_self _⟩

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (terminal)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem terminal_isDangling (e : F.Edge) :
    (SeriesExpansion F n).IsDangling (terminal (n := n) e) ↔ F.IsDangling e := by
  simp [terminal, segment, Multipole.IsDangling, ends, after]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (terminal_isDangling)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem dangling_eq_terminal (e : (SeriesExpansion F n).Edge)
    (he : (SeriesExpansion F n).IsDangling e) : e = terminal (overEdge e) := by
  rcases e with ⟨e, i | ⟨i, b⟩⟩
  · have hi : i.val = n e := by
      by_contra hne
      have hlt : i.val < n e := by omega
      change after F n e i = none at he
      simp [after, hlt] at he
    exact congrArg (fun j => segment F n e j) (Fin.ext hi)
  · change (some (Sum.inr (⟨e, i⟩, true)) : Option (SeriesExpansion F n).Vertex) = none at he
    cases he

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (dangling_eq_terminal)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesExpansion
variable {F : Multipole} {n : F.Edge → ℕ}

theorem dangling_over_injective {e f : (SeriesExpansion F n).Edge}
    (he : (SeriesExpansion F n).IsDangling e) (hf : (SeriesExpansion F n).IsDangling f)
    (h : overEdge e = overEdge f) : e = f := by
  rw [dangling_eq_terminal e he, dangling_eq_terminal f hf, h]

end SeriesExpansion
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesExpansion
export KempeClawFreeProofs.Adding.SeriesExpansion (dangling_over_injective)
end KempeClawFree.DigonSeries.Adding.SeriesExpansion

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

noncomputable def terminal (e : F.Edge) : F'.Edge :=
  (W.iso.edgeEquiv (SeriesExpansion.terminal (n := n) e)).val

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (terminal)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem terminal_not_added (e : F.Edge) : ¬ D.IsAdded (W.terminal e) :=
  (W.iso.edgeEquiv (SeriesExpansion.terminal (n := n) e)).property

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (terminal_not_added)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

@[simp] theorem terminal_over (e : F.Edge) : D.overEdge (W.terminal e) = e :=
  W.overEdge_eq (SeriesExpansion.terminal e)

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (terminal_over)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem terminal_isDangling (e : F.Edge) : F'.IsDangling (W.terminal e) ↔ F.IsDangling e :=
  (W.iso.isDangling_iff (SeriesExpansion.terminal e)).symm.trans
    (SeriesExpansion.terminal_isDangling e)

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (terminal_isDangling)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesWitness
variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

theorem terminal_eq (e : F'.Edge) (ha : ¬ D.IsAdded e) (hd : F'.IsDangling e) :
    W.terminal (D.overEdge e) = e := by
  let a : D.retained.Edge := ⟨e, ha⟩
  let f := W.iso.edgeEquiv.symm a
  have hf : (SeriesExpansion F n).IsDangling f :=
    (W.iso.isDangling_iff f).mpr (by
      rw [show W.iso.edgeEquiv f = a from W.iso.edgeEquiv.apply_symm_apply a]
      exact hd)
  have heq := SeriesExpansion.dangling_eq_terminal f hf
  have hov : SeriesExpansion.overEdge f = D.overEdge e := by
    simpa [f, a] using (W.overEdge_eq f).symm
  rw [hov] at heq
  have hi := congrArg (fun z => (W.iso.edgeEquiv z).val) heq
  simpa [f, a, terminal] using hi.symm

end SeriesWitness
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.SeriesWitness
export KempeClawFreeProofs.Adding.SeriesWitness (terminal_eq)
end KempeClawFree.DigonSeries.Adding.SeriesWitness

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Gates
open scoped Classical
namespace SeriesGlue

variable {ι J' J : Type} [Fintype ι] {A' A : ι → Multipole} {k : ℕ}
  (Dl : ∀ i, DigonCover (A' i) (A i) k) (P' : PairData A' J') (P : PairData A J)

abbrev SurvivingPair := {j : J' // ¬ (Dl (P'.d j).1).IsAdded (P'.d j).2}

def baseEdge (e : Edge A') : Edge A := ⟨e.1, (Dl e.1).overEdge e.2⟩

/-- Every surviving pair corresponds to exactly one cubic pair, with both named
ends commuting. This strengthens the one-way `DigonCover.PairCompat` condition. -/
structure ExactPairs where
  compatible : DigonCover.PairCompat Dl P'.toPairing P.toPairing
  pairEquiv : SurvivingPair Dl P' ≃ J
  dropped_eq : ∀ j, baseEdge Dl (P'.d j.1) = P.d (pairEquiv j)
  representative_eq : ∀ j, baseEdge Dl (P'.r j.1) = P.r (pairEquiv j)

variable {Dl P' P}

namespace ExactPairs

variable (C : ExactPairs Dl P' P)

include C in
theorem representative_not_added (j : SurvivingPair Dl P') :
    ¬ (Dl (P'.r j.1).1).IsAdded (P'.r j.1).2 :=
  fun h => j.2 ((C.compatible _ _ (P'.drop_d j.1)).2.2.1.mpr h)

include C in
theorem every_base_pair (j : J) : ∃ j' : SurvivingPair Dl P',
    baseEdge Dl (P'.d j'.1) = P.d j ∧ baseEdge Dl (P'.r j'.1) = P.r j := by
  refine ⟨C.pairEquiv.symm j, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using C.dropped_eq (C.pairEquiv.symm j)
  · simpa only [Equiv.apply_symm_apply] using C.representative_eq (C.pairEquiv.symm j)

variable {n : ∀ i, (A i).Edge → ℕ} (W : ∀ i, SeriesWitness (Dl i) (n i))

noncomputable def terminal (e : Edge A) : Edge A' := ⟨e.1, (W e.1).terminal e.2⟩

omit [Fintype ι] in
@[simp] theorem over_terminal (e : Edge A) : baseEdge Dl (terminal W e) = e := by
  rcases e with ⟨i, e⟩
  simp [baseEdge, terminal]

omit [Fintype ι] in
theorem terminal_not_added (e : Edge A) :
    ¬ (Dl (terminal W e).1).IsAdded (terminal W e).2 := (W e.1).terminal_not_added e.2

omit [Fintype ι] in
theorem terminal_over_eq (e : Edge A') (ha : ¬ (Dl e.1).IsAdded e.2)
    (hd : (A' e.1).IsDangling e.2) : terminal W (baseEdge Dl e) = e := by
  rcases e with ⟨i, e⟩
  exact congrArg (Sigma.mk i) ((W i).terminal_eq e ha hd)

theorem dropped_terminal (j : SurvivingPair Dl P') :
    terminal W (P.d (C.pairEquiv j)) = P'.d j.1 := by
  rw [← C.dropped_eq]
  exact terminal_over_eq W _ j.2 (P'.d_isDangling j.1)

theorem representative_terminal (j : SurvivingPair Dl P') :
    terminal W (P.r (C.pairEquiv j)) = P'.r j.1 := by
  rw [← C.representative_eq]
  exact terminal_over_eq W _ (C.representative_not_added j) (P'.r_isDangling j.1)

include C in
/-- The full pairing correspondence on terminals, in both directions. -/
theorem drop_terminal_iff (e r : Edge A) :
    P'.toPairing.drop (terminal W e) = some (terminal W r) ↔
      P.toPairing.drop e = some r := by
  constructor
  · intro h
    obtain ⟨j', hjd, hjr⟩ := P'.drop_eq_some_iff.mp h
    let j : SurvivingPair Dl P' := ⟨j', by
      rw [hjd]
      exact terminal_not_added W e⟩
    refine P.drop_eq_some_iff.mpr ⟨C.pairEquiv j, ?_, ?_⟩
    · rw [← C.dropped_eq j, hjd, over_terminal]
    · rw [← C.representative_eq j, hjr, over_terminal]
  · intro h
    obtain ⟨j, hjd, hjr⟩ := P.drop_eq_some_iff.mp h
    let j' := C.pairEquiv.symm j
    have hd : terminal W e = P'.d j'.1 := by
      rw [← hjd, ← C.pairEquiv.apply_symm_apply j]
      exact C.dropped_terminal W j'
    have hr : terminal W r = P'.r j'.1 := by
      rw [← hjr, ← C.pairEquiv.apply_symm_apply j]
      exact C.representative_terminal W j'
    rw [hd, hr]
    exact P'.drop_d j'.1

end ExactPairs
end SeriesGlue
end KempeClawFreeProofs.Adding
