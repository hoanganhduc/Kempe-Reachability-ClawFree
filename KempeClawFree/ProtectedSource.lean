import KempeClawFree.ConstraintLogic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# Protected Constraint Sources

A source has distinct edge identities and a bijection from its two incidences per edge
to three numbered slots per vertex. Legality is ordinary AND/OR inflow legality.
Protection restricts the orientations that can occur globally at designated OR pairs;
it does not change legality or the reversal rule. Parallel edges remain distinct.
The reduction data contain explicit maps and elementary simulations.
-/

namespace KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic

abbrev Slot : Type := Fin 3

def slotWeight : VertexType → Slot → ℕ
  | .or, _ => 2
  | .and, 0 => 2
  | .and, 1 | .and, 2 => 1

abbrev State : Type := Slot → Bool

def IsLegalState : VertexType → State → Prop
  | .or, β => β 0 = true ∨ β 1 = true ∨ β 2 = true
  | .and, β => β 0 = true ∨ (β 1 = true ∧ β 2 = true)

abbrev Colour : Type := Fin 3

noncomputable def third (a b : Colour) : Colour :=
  Classical.choose (Fin.exists_ne_and_ne_of_two_lt a b (by omega))

structure Graph where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  vertexType : V → VertexType
  incidence : (E × Bool) ≃ (V × Slot)
  weight_compatible : ∀ e,
    slotWeight (vertexType (incidence (e, false)).1) (incidence (e, false)).2 =
      slotWeight (vertexType (incidence (e, true)).1) (incidence (e, true)).2

attribute [instance] Graph.instFintypeV Graph.instFintypeE

namespace Graph

variable (X : Graph)

noncomputable instance : DecidableEq X.V := Classical.decEq _
noncomputable instance : DecidableEq X.E := Classical.decEq _

/-- The vertex incident with the named end of an edge. -/
def endV (e : X.E) (b : Bool) : X.V := (X.incidence (e, b)).1

/-- The slot occupied by the named end of an edge. -/
def endSlot (e : X.E) (b : Bool) : Slot := (X.incidence (e, b)).2

/-- The edge at a slot. Different slots may hold the same edge only at a loop. -/
def edgeAt (v : X.V) (j : Slot) : X.E := (X.incidence.symm (v, j)).1

/-- Which of the two incidences occupies a slot. -/
def endAt (v : X.V) (j : Slot) : Bool := (X.incidence.symm (v, j)).2

theorem incidence_end (e : X.E) (b : Bool) :
    X.incidence (e, b) = (X.endV e b, X.endSlot e b) := rfl

@[simp] theorem edgeAt_endSlot (e : X.E) (b : Bool) :
    X.edgeAt (X.endV e b) (X.endSlot e b) = e :=
  congrArg Prod.fst (X.incidence.symm_apply_apply (e, b))

@[simp] theorem endAt_endSlot (e : X.E) (b : Bool) :
    X.endAt (X.endV e b) (X.endSlot e b) = b :=
  congrArg Prod.snd (X.incidence.symm_apply_apply (e, b))

@[simp] theorem endV_edgeAt_endAt (v : X.V) (j : Slot) :
    X.endV (X.edgeAt v j) (X.endAt v j) = v :=
  congrArg Prod.fst (X.incidence.apply_symm_apply (v, j))

@[simp] theorem endSlot_edgeAt_endAt (v : X.V) (j : Slot) :
    X.endSlot (X.edgeAt v j) (X.endAt v j) = j :=
  congrArg Prod.snd (X.incidence.apply_symm_apply (v, j))

/-- A vertex and slot determine the full named incidence. -/
theorem end_inj {e f : X.E} {b c : Bool}
    (hv : X.endV e b = X.endV f c) (hs : X.endSlot e b = X.endSlot f c) :
    e = f ∧ b = c := by
  have h : X.incidence (e, b) = X.incidence (f, c) := Prod.ext hv hs
  have h' := X.incidence.injective h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- Every vertex-slot pair is occupied by an incidence. -/
theorem exists_end (v : X.V) (j : Slot) :
    ∃ e b, X.endV e b = v ∧ X.endSlot e b = j :=
  ⟨X.edgeAt v j, X.endAt v j, X.endV_edgeAt_endAt v j,
    X.endSlot_edgeAt_endAt v j⟩

/-- The source has no loops; this does not prohibit parallel edges. -/
def Loopless : Prop := ∀ e, X.endV e false ≠ X.endV e true

theorem endV_injective (hX : X.Loopless) (e : X.E) :
    Function.Injective (X.endV e) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (hX e h).elim
  · exact (hX e h.symm).elim
  · rfl

theorem edgeAt_injective (hX : X.Loopless) (v : X.V) :
    Function.Injective (X.edgeAt v) := by
  intro j l he
  have hv : X.endV (X.edgeAt v l) (X.endAt v j) =
      X.endV (X.edgeAt v l) (X.endAt v l) := by
    rw [← he, X.endV_edgeAt_endAt, he, X.endV_edgeAt_endAt]
  have hb := X.endV_injective hX (X.edgeAt v l) hv
  have hs := X.endSlot_edgeAt_endAt v j
  rw [he, hb, X.endSlot_edgeAt_endAt] at hs
  exact hs.symm

/-- The handshaking identity counts edges with multiplicity, including loops. -/
theorem two_mul_card_edge : 2 * Nat.card X.E = 3 * Nat.card X.V := by
  have h := Fintype.card_congr X.incidence
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  simp only [Nat.card_eq_fintype_card]
  omega

/-- The edge weight, read from either incidence. -/
def weight (e : X.E) : ℕ :=
  slotWeight (X.vertexType (X.endV e false)) (X.endSlot e false)

theorem weight_end (e : X.E) (b : Bool) :
    X.weight e = slotWeight (X.vertexType (X.endV e b)) (X.endSlot e b) := by
  cases b
  · rfl
  · exact X.weight_compatible e

@[simp] theorem weight_edgeAt (v : X.V) (j : Slot) :
    X.weight (X.edgeAt v j) = slotWeight (X.vertexType v) j := by
  rw [X.weight_end (X.edgeAt v j) (X.endAt v j), X.endV_edgeAt_endAt,
    X.endSlot_edgeAt_endAt]

/-- The simple adjacency graph used only to state connectedness. -/
def underlying : SimpleGraph X.V where
  Adj v w := v ≠ w ∧ ∃ e, (X.endV e false = v ∧ X.endV e true = w) ∨
    (X.endV e false = w ∧ X.endV e true = v)
  symm := ⟨by
    intro v w h
    obtain ⟨hne, e, h | h⟩ := h
    · exact ⟨hne.symm, e, Or.inr h⟩
    · exact ⟨hne.symm, e, Or.inl h⟩⟩
  loopless := ⟨by
    intro v h
    exact h.1 rfl⟩

def Connected : Prop := X.underlying.Connected

/-- An orientation selects the head incidence of each separately named edge. -/
abbrev Orientation := X.E → Bool

def head (x : X.Orientation) (e : X.E) : X.V := X.endV e (x e)

/-- The inward bits at a vertex. A loop contributes one true and one false bit. -/
def localState (x : X.Orientation) (v : X.V) : State :=
  fun j => decide (x (X.edgeAt v j) = X.endAt v j)

@[simp] theorem localState_eq_true_iff (x : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j = true ↔ x (X.edgeAt v j) = X.endAt v j := by
  simp [localState]

@[simp] theorem localState_end (x : X.Orientation) (e : X.E) (b : Bool) :
    X.localState x (X.endV e b) (X.endSlot e b) = decide (x e = b) := by
  simp [localState]

theorem localState_opposite (x : X.Orientation) (e : X.E) :
    X.localState x (X.endV e false) (X.endSlot e false) =
      !X.localState x (X.endV e true) (X.endSlot e true) := by
  rw [X.localState_end, X.localState_end]
  cases x e <;> decide

/-- Ordinary weighted inflow, written as a sum over the three incidences. -/
def inflow (x : X.Orientation) (v : X.V) : ℕ :=
  ∑ j : Slot, if X.localState x v j then slotWeight (X.vertexType v) j else 0

/-- Ordinary AND/OR legality, without a protection restriction. -/
def IsLegal (x : X.Orientation) : Prop :=
  ∀ v, IsLegalState (X.vertexType v) (X.localState x v)

abbrev LegalConfiguration := {x : X.Orientation // X.IsLegal x}

def IsLegalReversal (x y : X.LegalConfiguration) : Prop :=
  ∃ e, y.1 e = !(x.1 e) ∧ ∀ f, f ≠ e → y.1 f = x.1 f

def Reachable : X.LegalConfiguration → X.LegalConfiguration → Prop :=
  Relation.ReflTransGen X.IsLegalReversal

def Protected : Prop := ∀ x : X.Orientation, X.IsLegal x → ∀ v,
  X.vertexType v = .or → ¬ (X.localState x v 0 = true ∧ X.localState x v 2 = true)

structure TaitColouring where
  colour : X.E → Fin 3
  proper : ∀ v, Function.Injective (fun j => colour (X.edgeAt v j))

instance : CoeFun X.TaitColouring (fun _ => X.E → Fin 3) := ⟨TaitColouring.colour⟩

end Graph

structure Reduction (X Y : Graph) where
  up : X.LegalConfiguration → Y.LegalConfiguration
  down : Y.LegalConfiguration → X.LegalConfiguration
  forward : ∀ {x y}, X.IsLegalReversal x y → Y.Reachable (up x) (up y)
  backward : ∀ {x y}, Y.IsLegalReversal x y → X.Reachable (down x) (down y)
  recover : ∀ x, X.Reachable x (down (up x))

namespace Graph
variable (X : Graph)

theorem localState_eq_iff (x y : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j = X.localState y v j ↔ x (X.edgeAt v j) = y (X.edgeAt v j) := by
  unfold localState
  cases x (X.edgeAt v j) <;> cases y (X.edgeAt v j) <;> cases X.endAt v j <;> decide

theorem localState_ne_iff (x y : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j ≠ X.localState y v j ↔ x (X.edgeAt v j) ≠ y (X.edgeAt v j) :=
  not_congr (X.localState_eq_iff x y v j)

theorem orientation_ext {x y : X.Orientation}
    (h : ∀ v j, X.localState x v j = X.localState y v j) : x = y := by
  funext e
  have he := (X.localState_eq_iff x y (X.endV e false) (X.endSlot e false)).1
    (h (X.endV e false) (X.endSlot e false))
  simpa using he

theorem localState_eq_of_edge_eq {x y : X.Orientation} (v : X.V)
    (h : ∀ j, x (X.edgeAt v j) = y (X.edgeAt v j)) :
    X.localState x v = X.localState y v :=
  funext fun j => (X.localState_eq_iff x y v j).2 (h j)

/-- Every changed slot at a vertex is the same slot. -/
def LocalChangeUnique (x y : X.Orientation) : Prop := ∀ v j l,
  X.localState x v j ≠ X.localState y v j →
  X.localState x v l ≠ X.localState y v l → j = l

noncomputable def mix (x y : X.Orientation) (S : Finset X.E) : X.Orientation :=
  fun e => if e ∈ S then y e else x e

theorem mix_localState_eq (x y : X.Orientation) (h : X.LocalChangeUnique x y)
    (S : Finset X.E) (v : X.V) :
    X.localState (X.mix x y S) v = X.localState x v ∨
      X.localState (X.mix x y S) v = X.localState y v := by
  classical
  by_cases hex : ∃ j, x (X.edgeAt v j) ≠ y (X.edgeAt v j) ∧ X.edgeAt v j ∈ S
  · obtain ⟨j₀, hj₀, hj₀S⟩ := hex
    right
    apply X.localState_eq_of_edge_eq
    intro j
    by_cases he : X.edgeAt v j ∈ S
    · simp [mix, he]
    · have hsame : x (X.edgeAt v j) = y (X.edgeAt v j) := by
        by_contra hne
        have hj : j = j₀ := h v j j₀
          ((X.localState_ne_iff x y v j).2 hne)
          ((X.localState_ne_iff x y v j₀).2 hj₀)
        exact he (hj ▸ hj₀S)
      simp [mix, he, hsame]
  · left
    apply X.localState_eq_of_edge_eq
    intro j
    by_cases he : X.edgeAt v j ∈ S
    · have hsame : x (X.edgeAt v j) = y (X.edgeAt v j) := by
        by_contra hne
        exact hex ⟨j, hne, he⟩
      simp [mix, he, hsame]
    · simp [mix, he]

theorem mix_isLegal (x y : X.LegalConfiguration) (h : X.LocalChangeUnique x.1 y.1)
    (S : Finset X.E) : X.IsLegal (X.mix x.1 y.1 S) := by
  intro v
  rcases X.mix_localState_eq x.1 y.1 h S v with hv | hv
  · rw [hv]
    exact x.2 v
  · rw [hv]
    exact y.2 v

noncomputable def mixedConfiguration (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (S : Finset X.E) : X.LegalConfiguration :=
  ⟨X.mix x.1 y.1 S, X.mix_isLegal x y h S⟩


end Graph

end KempeClawFree.ProtectedSource
