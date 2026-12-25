import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import KempeClawFree.Negators
import KempeClawFree.MultipoleKempe

/-!
# Cubic Negators

The explicit three-color extension, connector-reversing symmetry, and physical bichromatic path predicates for the cubic negator.
-/

open KempeClawFree.Negators
open KempeClawFree.MultipoleKempe
namespace KempeClawFree.CubicNegators.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator

theorem mult_eq_one (p : Fin (3 - 2) × Cls) : mult 3 p = 1 := by
  obtain ⟨j, x⟩ := p
  obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; omega)
  cases x <;> rfl

def vtx (w : Vtx) : (negator 3).Vertex := Sum.inl (⟨0, by decide⟩, w)

def edge (x : Cls) : (negator 3).Edge :=
  ⟨(⟨0, by decide⟩, x), ⟨0, by rw [mult_eq_one]; exact Nat.one_pos⟩⟩

theorem exists_eq_vtx (v : (negator 3).Vertex) : ∃ w, v = vtx w := by
  rcases v with ⟨j, w⟩ | i
  · obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; omega)
    exact ⟨w, rfl⟩
  · exact i.elim0

theorem exists_eq_edge (e : (negator 3).Edge) : ∃ x, e = edge x :=
  ⟨e.1.2, edge_ext (Prod.ext (Fin.ext (by have := e.1.1.2; show e.1.1.val = 0; omega)) rfl)
    (by have := e.2.2; have := mult_eq_one e.1; show e.2.val = 0; omega)⟩

def edgesAt : Vtx → Cls × Cls × Cls
  | .B => (.t, .u, .b)
  | .D => (.u, .v, .d)
  | .L => (.t, .o, .s)
  | .R => (.v, .p, .q)
  | .M => (.o, .e, .p)
  | .C => (.s, .r, .c)
  | .A => (.r, .q, .a)

def third (x y : Fin 3) : Fin 3 := -(x + y)

def missing (a b c d : Fin 3) : Fin 3 := if a = b then third c d else third a b

def w3Cls (a b c d : Fin 3) : Cls → Fin 3
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .t => if b = d then missing a b c d else d
  | .v => if b = d then missing a b c d else b
  | .u => if b = d then third b (missing a b c d) else third b d
  | .s => if a = c then missing a b c d else a
  | .q => if a = c then missing a b c d else c
  | .r => if a = c then third a (missing a b c d) else third a c
  | .o => third (if b = d then missing a b c d else d) (if a = c then missing a b c d else a)
  | .p => third (if b = d then missing a b c d else b) (if a = c then missing a b c d else c)
  | .e => missing a b c d

def w3Colouring (a b c d : Fin 3) (e : (negator 3).Edge) : Fin 3 := w3Cls a b c d e.1.2

def firstPath (a c : Fin 3) : List Cls :=
  if a = c then [.a, .r, .c] else [.a, .q, .p, .o, .s, .c]

def secondPath (a c : Fin 3) : List Cls :=
  if a = c then [.b, .t, .o, .p, .v, .d] else [.b, .u, .d]

def rhoVtx : Vtx → Vtx
  | .B => .D
  | .D => .B
  | .L => .R
  | .R => .L
  | .A => .C
  | .C => .A
  | .M => .M

def rhoCls : Cls → Cls
  | .t => .v
  | .v => .t
  | .o => .p
  | .p => .o
  | .q => .s
  | .s => .q
  | .a => .c
  | .c => .a
  | .b => .d
  | .d => .b
  | .u => .u
  | .r => .r
  | .e => .e

def rhoVertex : (negator 3).Vertex → (negator 3).Vertex
  | Sum.inl (j, w) => Sum.inl (j, rhoVtx w)
  | Sum.inr i => Sum.inr i

def rhoEdge (e : (negator 3).Edge) : (negator 3).Edge := edge (rhoCls e.1.2)

@[simp] theorem rhoVertex_vtx (w : Vtx) : rhoVertex (vtx w) = vtx (rhoVtx w) := rfl

@[simp] theorem rhoEdge_edge (x : Cls) : rhoEdge (edge x) = edge (rhoCls x) := rfl

theorem rhoVtx_involutive : Function.Involutive rhoVtx := by
  intro w; cases w <;> rfl

theorem rhoCls_involutive : Function.Involutive rhoCls := by
  intro x; cases x <;> rfl

theorem rhoVertex_involutive : Function.Involutive rhoVertex := by
  intro v
  obtain ⟨w, rfl⟩ := exists_eq_vtx v
  rw [rhoVertex_vtx, rhoVertex_vtx, rhoVtx_involutive]

theorem rhoEdge_involutive : Function.Involutive rhoEdge := by
  intro e
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  rw [rhoEdge_edge, rhoEdge_edge, rhoCls_involutive]

theorem incident_rhoVertex_rhoEdge_iff (v : (negator 3).Vertex) (e : (negator 3).Edge) :
    (negator 3).Incident (rhoVertex v) (rhoEdge e) ↔ (negator 3).Incident v e := by
  obtain ⟨w, rfl⟩ := exists_eq_vtx v
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  revert w x; decide

theorem isDangling_rhoEdge_iff (e : (negator 3).Edge) :
    (negator 3).IsDangling (rhoEdge e) ↔ (negator 3).IsDangling e := by
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  revert x; decide

def rhoIso : Iso (negator 3) (negator 3) where
  vertexEquiv := rhoVertex_involutive.toPerm
  edgeEquiv := rhoEdge_involutive.toPerm
  incident_iff v e := (incident_rhoVertex_rhoEdge_iff v e).symm
  isDangling_iff e := (isDangling_rhoEdge_iff e).symm

end KempeClawFree.CubicNegators.Three


namespace KempeClawFree.CubicNegators.Three

set_option maxRecDepth 10000

set_option synthInstance.maxSize 4096

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.Negators.Negator

open KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe SimpleGraph

def PairAdj (a b c d x y : Fin 3) (u₀ v₀ : Cls) : Prop :=
  u₀ ≠ v₀ ∧ (w3Cls a b c d u₀ = x ∨ w3Cls a b c d u₀ = y) ∧
    (w3Cls a b c d v₀ = x ∨ w3Cls a b c d v₀ = y) ∧
    ∃ w : Vtx, AtVtx w u₀ ∧ AtVtx w v₀

instance pairAdjDecidable (a b c d x y : Fin 3) : DecidableRel (PairAdj a b c d x y) := by
  unfold PairAdj
  infer_instance

def HasPhysicalPath (col : (negator 3).Edge → Fin 3) (x y : Fin 3)
    (S : Set (negator 3).Edge) (s₀ t₀ : Cls) : Prop :=
  ∃ (hs : col (edge s₀) = x ∨ col (edge s₀) = y)
    (ht : col (edge t₀) = x ∨ col (edge t₀) = y)
    (ds : (negator 3).IsDangling (edge s₀)) (dt : (negator 3).IsDangling (edge t₀))
    (p : (MultipolePaths.physicalGraph col x y).Walk
      (MultipolePaths.terminal col x y ⟨⟨edge s₀, hs⟩, ds⟩)
      (MultipolePaths.terminal col x y ⟨⟨edge t₀, ht⟩, dt⟩)),
      p.IsPath ∧ ∀ v, v ∈ p.support ↔ v ∈ MultipolePaths.componentSet col x y S

end KempeClawFree.CubicNegators.Three


namespace KempeClawFree.CubicNegators.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.Negators.Negator

open KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe SimpleGraph

set_option maxRecDepth 10000

set_option synthInstance.maxSize 4096

def classList : List Cls := [.u, .t, .v, .o, .p, .q, .s, .r, .a, .b, .c, .d, .e]

def followPair (a b c d x y : Fin 3) : ℕ → Option Cls → Cls → List Cls
  | 0, _, u₀ => [u₀]
  | n + 1, previous, u₀ => u₀ ::
      match classList.find? (fun v₀ => decide (PairAdj a b c d x y u₀ v₀ ∧ some v₀ ≠ previous)) with
      | none => []
      | some v₀ => followPair a b c d x y n (some u₀) v₀

def danglingPath (a b c d x y : Fin 3) (s₀ : Cls) : List Cls :=
  followPair a b c d x y 12 none s₀

def DanglingClass (s₀ : Cls) : Prop := s₀ = .a ∨ s₀ = .b ∨ s₀ = .c ∨ s₀ = .d ∨ s₀ = .e

instance danglingClassDecidable (s₀ : Cls) : Decidable (DanglingClass s₀) := by
  unfold DanglingClass
  infer_instance

def equalConnector (a b : Fin 3) : List Cls := if a = b then [.a, .b] else [.c, .d]

def unequalConnector (a b : Fin 3) : List Cls := if a = b then [.c, .d] else [.a, .b]

def DanglingPair (a b c d x y : Fin 3) (s₀ t₀ : Cls) : Prop :=
  s₀ ≠ t₀ ∧
  ((missing a b c d ≠ x ∧ missing a b c d ≠ y ∧
      s₀ ∈ unequalConnector a b ∧ t₀ ∈ unequalConnector a b) ∨
    ((missing a b c d = x ∨ missing a b c d = y) ∧
      ((s₀ = .e ∧ t₀ ∈ unequalConnector a b ∧
          (w3Cls a b c d t₀ = x ∨ w3Cls a b c d t₀ = y)) ∨
        (t₀ = .e ∧ s₀ ∈ unequalConnector a b ∧
          (w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y)) ∨
        (s₀ ∈ equalConnector a b ∧ t₀ ∈ equalConnector a b ∧
          (w3Cls a b c d s₀ = x ∨ w3Cls a b c d s₀ = y)))))

instance danglingPairDecidable (a b c d x y : Fin 3) (s₀ t₀ : Cls) :
    Decidable (DanglingPair a b c d x y s₀ t₀) := by
  unfold DanglingPair
  infer_instance

end KempeClawFree.CubicNegators.Three

