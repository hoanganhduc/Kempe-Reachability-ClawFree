import KempeClawFree.MultipoleOperations
import KempeClawFree.MultipoleKempe
import Mathlib.Tactic.FinCases

/-!
# Closing a Multipole

The construction joins two copies of every dangling edge into a cross edge.
The embeddings and diagonal coloring are fixed by this construction.
-/


/- Definitions re-exported in `KempeClawFreeProofs/Closure.lean`. -/

namespace KempeClawFree.MultipoleClosure.Closure

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue

variable (F : Multipole) {k : ℕ}

instance : DecidablePred F.IsDangling := fun e => inferInstanceAs (Decidable ((F.ends e).2 = none))

theorem zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide

abbrev copies : Fin 2 → Multipole := fun _ => F

def doubleDrop (e : Edge (copies F)) : Option (Edge (copies F)) :=
  if e.1 = 1 ∧ F.IsDangling e.2 then some ⟨0, e.2⟩ else none

theorem doubleDrop_eq_some_iff {e r : Edge (copies F)} :
    doubleDrop F e = some r ↔ e.1 = 1 ∧ F.IsDangling e.2 ∧ r = ⟨0, e.2⟩ := by
  unfold doubleDrop
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun hr => ⟨h.1, h.2, hr.symm⟩, fun hr => hr.2.2.symm⟩
  · simp only [false_iff]
    exact fun hr => h ⟨hr.1, hr.2.1⟩

theorem doubleDrop_eq_none_iff {e : Edge (copies F)} :
    doubleDrop F e = none ↔ ¬ (e.1 = 1 ∧ F.IsDangling e.2) := by
  unfold doubleDrop
  split_ifs with h <;> simp [h]

def pairing : Pairing (copies F) where
  drop := doubleDrop F
  dropped_isDangling _ _ h := ((doubleDrop_eq_some_iff F).1 h).2.1
  rep_isDangling e r h := by
    obtain ⟨-, hd, rfl⟩ := (doubleDrop_eq_some_iff F).1 h
    exact hd
  rep_ne e r h := by
    obtain ⟨h1, -, rfl⟩ := (doubleDrop_eq_some_iff F).1 h
    show e.1 ≠ 0
    rw [h1]
    decide
  rep_kept e r h := by
    obtain ⟨-, -, rfl⟩ := (doubleDrop_eq_some_iff F).1 h
    exact (doubleDrop_eq_none_iff F).2 fun h' => zero_ne_one_fin2 h'.1
  drop_injective e e' r h h' := by
    obtain ⟨h1, -, rfl⟩ := (doubleDrop_eq_some_iff F).1 h
    obtain ⟨h1', -, h2⟩ := (doubleDrop_eq_some_iff F).1 h'
    obtain ⟨i, f⟩ := e
    obtain ⟨i', f'⟩ := e'
    dsimp only at h1 h1' h2
    subst h1 h1'
    rw [sigma_mk_inj h2]

noncomputable abbrev double : Multipole := glue (pairing F)

noncomputable def iota (j : Fin 2) : Embedding F (double F) := (pairing F).emb j

noncomputable def pr (j : Fin 2) (φ : (double F).Edge → Fin k) : F.Edge → Fin k :=
  (iota F j).restrict φ

def diag (c : F.Edge → Fin k) : (double F).Edge → Fin k := (pairing F).colouring fun _ => c

end KempeClawFree.MultipoleClosure.Closure


/- Definitions re-exported in `KempeClawFreeProofs/ClosureMoves.lean`. -/

namespace KempeClawFree.MultipoleClosure.ClosureMoves

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe
  KempeClawFree.MultipoleClosure.Closure

variable (F : Multipole) {k : ℕ}

noncomputable def doubleSet (Y : Set F.Edge) : Set (double F).Edge :=
  (iota F 0).emap '' Y ∪ (iota F 1).emap '' Y

end KempeClawFree.MultipoleClosure.ClosureMoves
