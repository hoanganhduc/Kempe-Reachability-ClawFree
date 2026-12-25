import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import KempeClawFree.MultipoleOperations
import KempeClawFree.InvertingComponent

/-!
# Negators

The chain of inverting components defining the degree-k negator, its ordered connectors, and its residual edges.
-/

open KempeClawFree.MultipoleOperations
namespace KempeClawFree.Negators.Negator

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole Finset

variable (k : ℕ)

abbrev Vertex : Type := (Fin (k - 2) × Vtx) ⊕ Fin (k - 3)

def mult : Fin (k - 2) × Cls → ℕ
  | (j, .b) => if j.val = 0 then 1 else 0
  | (j, x) => multiplicity k (j.val + 1) x

def secondEnd (j : Fin (k - 2)) : Cls → Option (Vertex k)
  | .a => if h : j.val = 0 then none else some (Sum.inr ⟨j.val - 1, by have := j.2; omega⟩)
  | .c => if h : j.val + 1 < k - 2 then some (Sum.inr ⟨j.val, by omega⟩) else none
  | .d => if h : j.val + 1 < k - 2 then some (Sum.inl (⟨j.val + 1, h⟩, .B)) else none
  | x => (classEnds x).2.map (fun v => Sum.inl (j, v))

abbrev negator : Multipole where
  Vertex := Vertex k
  Edge := Σ p : Fin (k - 2) × Cls, Fin (mult k p)
  ends e := (Sum.inl (e.1.1, (classEnds e.1.2).1), secondEnd k e.1.1 e.1.2)

def AtVtx (v : Vtx) (x : Cls) : Prop := (classEnds x).1 = v ∨ (classEnds x).2 = some v

instance (v : Vtx) : DecidablePred (AtVtx v) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance (v : Vertex k) : DecidablePred ((negator k).Incident v) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred (negator k).IsDangling :=
  fun _ => inferInstanceAs (Decidable (_ = _))

variable {k}

theorem edge_ext {e e' : (negator k).Edge} (h₁ : e.1 = e'.1) (h₂ : e.2.val = e'.2.val) : e = e' :=
  Sigma.ext h₁ ((Fin.heq_ext_iff (by rw [h₁])).2 h₂)

theorem isDangling_iff (e : (negator k).Edge) :
    (negator k).IsDangling e ↔
      (e.1.2 = .a ∧ e.1.1.val = 0) ∨ e.1.2 = .b ∨ (e.1.2 = .c ∧ e.1.1.val + 1 = k - 2) ∨
        (e.1.2 = .d ∧ e.1.1.val + 1 = k - 2) ∨ e.1.2 = .e := by
  rcases e with ⟨⟨j, x⟩, m⟩
  simp only [Multipole.IsDangling, negator]
  cases x <;> simp only [secondEnd, classEnds, Option.map_some, Option.map_none, reduceCtorEq,
    false_and, true_and, or_false, false_or, or_self]
  case a => split_ifs <;> simp_all
  case c =>
    split_ifs with h
    · simp only [false_iff]; omega
    · simp only [true_iff]; omega
  case d =>
    split_ifs with h
    · simp only [false_iff]; omega
    · simp only [true_iff]; omega

def dEdge (j : Fin (k - 2)) : (negator k).Edge :=
  ⟨(j, .d), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩

def inputA (hk : 3 ≤ k) : (negator k).Edge :=
  ⟨(⟨0, by omega⟩, .a), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩

def inputB (hk : 3 ≤ k) : (negator k).Edge := ⟨(⟨0, by omega⟩, .b), ⟨0, by simp [mult]⟩⟩

def outputC (hk : 3 ≤ k) : (negator k).Edge :=
  ⟨(⟨k - 3, by omega⟩, .c), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]; omega⟩⟩

def outputD (hk : 3 ≤ k) : (negator k).Edge := dEdge ⟨k - 3, by omega⟩

def residual (j : Fin (k - 2)) : (negator k).Edge :=
  ⟨(j, .e), ⟨0, by simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩

def danglingEdge (hk : 3 ≤ k) : Fin 4 ⊕ Fin (k - 2) → (negator k).Edge :=
  Sum.elim ![inputA hk, inputB hk, outputC hk, outputD hk] residual

theorem danglingEdge_injective (hk : 3 ≤ k) : Function.Injective (danglingEdge hk) := by
  rintro (i | j) (i' | j') h <;>
    simp only [danglingEdge, Sum.elim_inl, Sum.elim_inr] at h
  · fin_cases i <;> fin_cases i' <;>
      simp_all [inputA, inputB, outputC, outputD, dEdge, Sigma.mk.injEq]
  · fin_cases i <;> simp [inputA, inputB, outputC, outputD, dEdge, residual, Sigma.mk.injEq] at h
  · fin_cases i' <;> simp [inputA, inputB, outputC, outputD, dEdge, residual, Sigma.mk.injEq] at h
  · simp only [residual, Sigma.mk.injEq, Prod.mk.injEq, and_true] at h
    rw [h.1]

theorem isDangling_iff_exists (hk : 3 ≤ k) (e : (negator k).Edge) :
    (negator k).IsDangling e ↔ ∃ d, danglingEdge hk d = e := by
  constructor
  · intro he
    rcases e with ⟨⟨j, x⟩, m⟩
    rw [isDangling_iff] at he
    simp only at he
    rcases he with ⟨rfl, hj⟩ | rfl | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | rfl
    · refine ⟨Sum.inl 0, edge_ext ?_ ?_⟩
      · simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, inputA, Prod.mk.injEq,
          Fin.ext_iff, and_true]
        omega
      · have hm : m.val < j.val + 1 := m.isLt
        simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, inputA]
        omega
    · have hj : j.val = 0 := by
        by_contra hj
        have hm := m.isLt
        simp [mult, hj] at hm
      refine ⟨Sum.inl 1, edge_ext ?_ ?_⟩
      · simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, inputB,
          Prod.mk.injEq, Fin.ext_iff, and_true]
        omega
      · have hm : m.val < if j.val = 0 then 1 else 0 := m.isLt
        rw [ite_eq_left hj] at hm
        simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, inputB]
        omega
    · refine ⟨Sum.inl 2, edge_ext ?_ ?_⟩
      · simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, outputC,
          Prod.mk.injEq, Fin.ext_iff, and_true]
        omega
      · have hm : m.val < k - 1 - (j.val + 1) := m.isLt
        simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, outputC]
        omega
    · refine ⟨Sum.inl 3, edge_ext ?_ ?_⟩
      · simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, outputD, dEdge, Prod.mk.injEq,
          Fin.ext_iff, and_true]
        omega
      · have hm : m.val < 1 := m.isLt
        simp only [danglingEdge, Sum.elim_inl, Matrix.cons_val, outputD, dEdge]
        omega
    · refine ⟨Sum.inr j, edge_ext rfl ?_⟩
      have hm : m.val < 1 := m.isLt
      simp only [danglingEdge, Sum.elim_inr, residual]
      omega
  · rintro ⟨d, rfl⟩
    rw [isDangling_iff]
    rcases d with i | j
    · fin_cases i <;> simp [danglingEdge, inputA, inputB, outputC, outputD, dEdge] <;> omega
    · simp [danglingEdge, residual]

theorem mult_eq (j : Fin (k - 2)) (x : Cls) (h : ¬ (x = .b ∧ j.val ≠ 0)) :
    multiplicity k (j.val + 1) x = mult k (j, x) := by
  cases x <;> simp_all [mult, KempeClawFree.InvertingComponent.multiplicity]

def emap (j : Fin (k - 2)) (e : (H k (j.val + 1)).Edge) : (negator k).Edge :=
  if h : e.1 = .b ∧ j.val ≠ 0 then dEdge ⟨j.val - 1, by have := j.2; omega⟩
  else ⟨(j, e.1), Fin.cast (mult_eq j e.1 h) e.2⟩

def unequalConnector (hk : 3 ≤ k) (col : (negator k).Edge → Fin k) :
    (negator k).Edge × (negator k).Edge :=
  if col (inputA hk) = col (inputB hk) then (outputC hk, outputD hk) else (inputA hk, inputB hk)

end KempeClawFree.Negators.Negator

