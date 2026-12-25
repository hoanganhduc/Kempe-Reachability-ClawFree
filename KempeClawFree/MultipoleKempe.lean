import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import KempeClawFree.MultipoleOperations
import KempeClawFree.KempeChanges
import KempeClawFree.EdgeKempeChanges

/-!
# Kempe Components of Multipoles

Kempe chains and moves of a multipole, and the incidence subdivision `physicalGraph`, in which the
chains are paths or cycles (`KempeClawFreeProofs.MultipolePaths`).
-/

open KempeClawFree.MultipoleOperations
namespace KempeClawFree.MultipoleKempe.Kempe

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFree.MultipoleOperations.Multipole SimpleGraph

section Core

variable {E : Type*} {k : ℕ}

def twoColour (H : SimpleGraph E) (c : E → Fin k) (a b : Fin k) : SimpleGraph E where
  Adj e f := H.Adj e f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b)
  symm := ⟨fun _ _ ⟨h, he, hf⟩ => ⟨h.symm, hf, he⟩⟩
  loopless := ⟨fun e h => H.loopless.irrefl e h.1⟩

def IsChainOf (H : SimpleGraph E) (c : E → Fin k) (a b : Fin k) (S : Set E) : Prop :=
  ∃ e₀, (c e₀ = a ∨ c e₀ = b) ∧ S = {e | (twoColour H c a b).Reachable e₀ e}

def IsClosed (H : SimpleGraph E) (c : E → Fin k) (a b : Fin k) (W : Set E) : Prop :=
  (∀ e ∈ W, c e = a ∨ c e = b) ∧ ∀ e ∈ W, ∀ f, (twoColour H c a b).Adj e f → f ∈ W

def IsProper (H : SimpleGraph E) (c : E → Fin k) : Prop := ∀ e f, H.Adj e f → c e ≠ c f

end Core

section Multipole

variable {F : Multipole} {k : ℕ}

def shareGraph (F : Multipole) : SimpleGraph F.Edge where
  Adj e f := e ≠ f ∧ ∃ v, F.Incident v e ∧ F.Incident v f
  symm := ⟨fun _ _ ⟨h, v, he, hf⟩ => ⟨h.symm, v, hf, he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev twoColourGraph (c : F.Edge → Fin k) (a b : Fin k) : SimpleGraph F.Edge :=
  twoColour (shareGraph F) c a b

abbrev IsChain (c : F.Edge → Fin k) (a b : Fin k) (S : Set F.Edge) : Prop :=
  IsChainOf (shareGraph F) c a b S

def IsMove (c c' : F.Edge → Fin k) : Prop :=
  ∃ a b S, a ≠ b ∧ IsChain c a b S ∧ c' = swapOn c a b S

def MoveEquiv : (F.Edge → Fin k) → (F.Edge → Fin k) → Prop :=
  Relation.ReflTransGen IsMove

end Multipole

end KempeClawFree.MultipoleKempe.Kempe


namespace KempeClawFree.MultipoleKempe.MultipolePaths

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe

open SimpleGraph

variable {F : Multipole} {k : ℕ} (c : F.Edge → Fin k) (a b : Fin k)

abbrev PairEdge := {e : F.Edge // c e = a ∨ c e = b}

abbrev Terminal := {e : PairEdge c a b // F.IsDangling e.1}

abbrev Node := F.Vertex ⊕ (PairEdge c a b ⊕ Terminal c a b)

def internal (v : F.Vertex) : Node c a b := .inl v

def edgeNode (e : PairEdge c a b) : Node c a b := .inr (.inl e)

def terminal (e : Terminal c a b) : Node c a b := .inr (.inr e)

def Adj : Node c a b → Node c a b → Prop
  | .inl v, .inr (.inl e) => F.Incident v e.1
  | .inr (.inl e), .inl v => F.Incident v e.1
  | .inr (.inl e), .inr (.inr f) => e = f.1
  | .inr (.inr f), .inr (.inl e) => e = f.1
  | _, _ => False

def physicalGraph : SimpleGraph (Node c a b) where
  Adj := Adj c a b
  symm := ⟨by rintro (v | (e | t)) (w | (f | s)) <;> simp [Adj]⟩
  loopless := ⟨by rintro (v | (e | t)) <;> simp [Adj]⟩

noncomputable def readEdge (hF : F.IsOfDegree k) (hc : F.IsColouring k c) :
    Node c a b → PairEdge c a b
  | .inl v => ⟨(existsUnique_incident hF hc v a).choose,
      Or.inl (existsUnique_incident hF hc v a).choose_spec.1.2⟩
  | .inr (.inl e) => e
  | .inr (.inr t) => t.1

def componentSet (S : Set F.Edge) : Set (Node c a b) := Set.ofPred fun
  | .inl v => ∃ e ∈ S, F.Incident v e
  | .inr (.inl e) => e.1 ∈ S
  | .inr (.inr t) => t.1.1 ∈ S

end KempeClawFree.MultipoleKempe.MultipolePaths


namespace KempeClawFree.MultipoleKempe.Protected.ChainTools

open KempeClawFree.Multipoles KempeClawFree.KempeChanges

open KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe 

variable {F : Multipole} {k : ℕ}

def difference (c d : F.Edge → Fin k) : Set F.Edge := {e | c e ≠ d e}

end KempeClawFree.MultipoleKempe.Protected.ChainTools
