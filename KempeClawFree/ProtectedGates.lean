import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import KempeClawFree.MultipoleOperations
import KempeClawFree.Negators
import KempeClawFree.ProtectedSource

/-!
# Gates for Protected Constraint Graphs

The OR gate and the AND gate of `def:gates`, with their ordered slots, residual edges and polarity
vectors. Both are glued from negators and stars along pairs of dangling edges (`Gates.PairData`).
The OR gate is defined in the namespace `Gates`; the AND gate and the definitions for both types of
vertices are in `Protected.Gates`, where the two edges of slot 0 of the OR gate are exchanged
(`orCoord`).
-/

open KempeClawFree.MultipoleOperations
open KempeClawFree.Negators
namespace KempeClawFree.ProtectedGates.Gates

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator KempeClawFree.ProtectedSource
  Finset

section PairData

variable {ι : Type} {F : ι → Multipole} {J : Type}

structure PairData (F : ι → Multipole) (J : Type) where
  /-- The dropped edge of the pair `j`. -/
  d : J → Edge F
  /-- The edge naming the pair `j`. -/
  r : J → Edge F
  d_isDangling : ∀ j, (F (d j).1).IsDangling (d j).2
  r_isDangling : ∀ j, (F (r j).1).IsDangling (r j).2
  fst_ne : ∀ j, (d j).1 ≠ (r j).1
  d_injective : Function.Injective d
  r_injective : Function.Injective r
  d_ne_r : ∀ j j', d j ≠ r j'

namespace PairData

variable (P : PairData F J)

open Classical in
/-- The edge naming the pair of `e`: `r j` when `e = d j`. -/
noncomputable def drop (e : Edge F) : Option (Edge F) :=
  if h : ∃ j, P.d j = e then some (P.r h.choose) else none

theorem drop_eq_some_iff {e x : Edge F} : P.drop e = some x ↔ ∃ j, P.d j = e ∧ P.r j = x := by
  unfold drop
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨h.choose, h.choose_spec, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [P.d_injective (h.choose_spec.trans hj.symm)]
  · simp only [false_iff, not_exists, not_and]
    exact fun j hj _ => h ⟨j, hj⟩

theorem drop_eq_none_iff {e : Edge F} : P.drop e = none ↔ ∀ j, P.d j ≠ e := by
  unfold drop
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact fun j hj => h ⟨j, hj⟩

theorem drop_d (j : J) : P.drop (P.d j) = some (P.r j) := P.drop_eq_some_iff.2 ⟨j, rfl, rfl⟩

noncomputable def toPairing : Pairing F where
  drop := P.drop
  dropped_isDangling e r h := by
    obtain ⟨j, rfl, -⟩ := P.drop_eq_some_iff.1 h
    exact P.d_isDangling j
  rep_isDangling e r h := by
    obtain ⟨j, -, rfl⟩ := P.drop_eq_some_iff.1 h
    exact P.r_isDangling j
  rep_ne e r h := by
    obtain ⟨j, rfl, rfl⟩ := P.drop_eq_some_iff.1 h
    exact P.fst_ne j
  rep_kept e r h := by
    obtain ⟨j, -, rfl⟩ := P.drop_eq_some_iff.1 h
    exact P.drop_eq_none_iff.2 fun j' => P.d_ne_r j' j
  drop_injective e e' r h h' := by
    obtain ⟨j, rfl, rfl⟩ := P.drop_eq_some_iff.1 h
    obtain ⟨j', rfl, hj'⟩ := P.drop_eq_some_iff.1 h'
    rw [P.r_injective hj']

theorem toPairing_drop (e : Edge F) : P.toPairing.drop e = P.drop e := rfl

theorem kept_iff (e : Edge F) : P.toPairing.Kept e ↔ ∀ j, P.d j ≠ e := P.drop_eq_none_iff

theorem partner_eq_none_iff (x : Edge F) : P.toPairing.partner x = none ↔ ∀ j, P.r j ≠ x := by
  rw [Pairing.partner_eq_none_iff]
  constructor
  · intro h j hj
    exact h (P.d j) (by rw [toPairing_drop, P.drop_d, hj])
  · intro h e he
    obtain ⟨j, -, hj⟩ := P.drop_eq_some_iff.1 he
    exact h j hj

variable [Fintype ι]

theorem emb_emap_val_of_not {i : ι} {e : (F i).Edge} (h : ∀ j, P.d j ≠ ⟨i, e⟩) :
    ((P.toPairing.emb i).emap e).1 = ⟨i, e⟩ :=
  P.toPairing.emb_emap_of_kept ((P.kept_iff _).2 h)

theorem isDangling_emb_emap {i : ι} {e : (F i).Edge} (he : (F i).IsDangling e)
    (hd : ∀ j, P.d j ≠ ⟨i, e⟩) (hr : ∀ j, P.r j ≠ ⟨i, e⟩) :
    (glue P.toPairing).IsDangling ((P.toPairing.emb i).emap e) := by
  have hkept : P.toPairing.Kept ⟨i, e⟩ := (P.kept_iff _).2 hd
  have h1 : (P.toPairing.emb i).emap e = ⟨⟨i, e⟩, hkept⟩ :=
    Subtype.ext (P.emb_emap_val_of_not hd)
  rw [h1, P.toPairing.isDangling_glue_iff]
  exact ⟨he, (P.partner_eq_none_iff _).2 hr⟩

end PairData

end PairData

variable {k : ℕ}

def input (hk : 3 ≤ k) : Bool → (negator k).Edge
  | false => inputA hk
  | true => inputB hk

def output (hk : 3 ≤ k) : Bool → (negator k).Edge
  | false => outputC hk
  | true => outputD hk

theorem inputA_eq (hk : 3 ≤ k) : inputA hk = danglingEdge hk (Sum.inl 0) := rfl

theorem inputB_eq (hk : 3 ≤ k) : inputB hk = danglingEdge hk (Sum.inl 1) := rfl

theorem outputC_eq (hk : 3 ≤ k) : outputC hk = danglingEdge hk (Sum.inl 2) := rfl

theorem outputD_eq (hk : 3 ≤ k) : outputD hk = danglingEdge hk (Sum.inl 3) := rfl

theorem input_eq (hk : 3 ≤ k) (b : Bool) :
    input hk b = danglingEdge hk (Sum.inl (bif b then 1 else 0)) := by
  cases b <;> rfl

theorem output_eq (hk : 3 ≤ k) (b : Bool) :
    output hk b = danglingEdge hk (Sum.inl (bif b then 3 else 2)) := by
  cases b <;> rfl

theorem residual_eq (hk : 3 ≤ k) (m : Fin (k - 2)) :
    residual m = danglingEdge hk (Sum.inr m) := rfl

theorem danglingEdge_eq_iff (hk : 3 ≤ k) {x y : Fin 4 ⊕ Fin (k - 2)} :
    danglingEdge hk x = danglingEdge hk y ↔ x = y :=
  (danglingEdge_injective hk).eq_iff

theorem input_injective (hk : 3 ≤ k) : Function.Injective (input hk) := by
  intro b b' h
  rw [input_eq, input_eq, danglingEdge_eq_iff hk] at h
  cases b <;> cases b' <;> simp_all

theorem output_injective (hk : 3 ≤ k) : Function.Injective (output hk) := by
  intro b b' h
  rw [output_eq, output_eq, danglingEdge_eq_iff hk] at h
  cases b <;> cases b' <;> simp_all

theorem inputA_ne_inputB (hk : 3 ≤ k) : inputA hk ≠ inputB hk :=
  (input_injective hk).ne Bool.false_ne_true

theorem residual_injective (hk : 3 ≤ k) : Function.Injective (residual (k := k)) := by
  intro m m' h
  rw [residual_eq hk, residual_eq hk, danglingEdge_eq_iff hk] at h
  exact Sum.inr.inj h

theorem input_ne_output (hk : 3 ≤ k) (b b' : Bool) : input hk b ≠ output hk b' := by
  rw [input_eq, output_eq, Ne, danglingEdge_eq_iff hk]
  cases b <;> cases b' <;> exact fun h => absurd (Sum.inl.inj h) (by decide)

theorem input_ne_residual (hk : 3 ≤ k) (b : Bool) (m : Fin (k - 2)) :
    input hk b ≠ residual m := by
  rw [input_eq, residual_eq hk, Ne, danglingEdge_eq_iff hk]
  exact Sum.inl_ne_inr

theorem output_ne_residual (hk : 3 ≤ k) (b : Bool) (m : Fin (k - 2)) :
    output hk b ≠ residual m := by
  rw [output_eq, residual_eq hk, Ne, danglingEdge_eq_iff hk]
  exact Sum.inl_ne_inr

theorem isDangling_input (hk : 3 ≤ k) (b : Bool) : (negator k).IsDangling (input hk b) :=
  (isDangling_iff_exists hk _).2 ⟨_, (input_eq hk b).symm⟩

theorem isDangling_output (hk : 3 ≤ k) (b : Bool) : (negator k).IsDangling (output hk b) :=
  (isDangling_iff_exists hk _).2 ⟨_, (output_eq hk b).symm⟩

theorem isDangling_residual (hk : 3 ≤ k) (m : Fin (k - 2)) :
    (negator k).IsDangling (residual m) :=
  (isDangling_iff_exists hk _).2 ⟨_, (residual_eq hk m).symm⟩

abbrev star (k : ℕ) : Multipole where
  Vertex := Unit
  Edge := Bool ⊕ Fin (k - 2)
  ends _ := ((), none)

theorem star_isDangling (e : (star k).Edge) : (star k).IsDangling e := rfl

def triMult (k : ℕ) : Fin 3 ⊕ Fin 3 → ℕ
  | .inl _ => 1
  | .inr _ => k - 2

def triEnds : Fin 3 ⊕ Fin 3 → Fin 3 × Option (Fin 3)
  | .inl j => (j, some (j + 1))
  | .inr j => (j, none)

abbrev triangle (k : ℕ) : Multipole where
  Vertex := Fin 3
  Edge := Σ x : Fin 3 ⊕ Fin 3, Fin (triMult k x)
  ends e := triEnds e.1

def side (j : Fin 3) : (triangle k).Edge := ⟨.inl j, ⟨0, by simp [triMult]⟩⟩

def pendant (j : Fin 3) (m : Fin (k - 2)) : (triangle k).Edge := ⟨.inr j, m⟩

theorem isDangling_pendant (j : Fin 3) (m : Fin (k - 2)) :
    (triangle k).IsDangling (pendant j m) := rfl

theorem pendant_inj {j j' : Fin 3} {m m' : Fin (k - 2)} (h : pendant j m = pendant j' m') :
    j = j' ∧ m = m' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Sum.inr.inj h1
  exact ⟨rfl, eq_of_heq h2⟩

def AtS (j : Fin 3) (x : Fin 3 ⊕ Fin 3) : Prop := (triEnds x).1 = j ∨ (triEnds x).2 = some j

instance (j : Fin 3) : DecidablePred (AtS j) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

abbrev OrIdx : Type := Fin 3 ⊕ Unit

abbrev orFamily (k : ℕ) : OrIdx → Multipole
  | .inl _ => negator k
  | .inr _ => star k

section OrGate

variable (hk : 3 ≤ k)

def orDrop : Fin 2 ⊕ Bool → Edge (orFamily k)
  | .inl i => ⟨.inl i.succ, inputA hk⟩
  | .inr b => ⟨.inr (), .inl b⟩

def orName : Fin 2 ⊕ Bool → Edge (orFamily k)
  | .inl i => ⟨.inl i.castSucc, inputB hk⟩
  | .inr false => ⟨.inl 0, inputA hk⟩
  | .inr true => ⟨.inl 2, inputB hk⟩

def orPairs : PairData (orFamily k) (Fin 2 ⊕ Bool) where
  d := orDrop hk
  r := orName hk
  d_isDangling := by
    rintro (i | b)
    · exact isDangling_input hk false
    · exact star_isDangling _
  r_isDangling := by
    rintro (i | b)
    · exact isDangling_input hk true
    · cases b
      · exact isDangling_input hk false
      · exact isDangling_input hk true
  fst_ne := by
    rintro (i | b)
    · simp [orDrop, orName, Fin.ext_iff]
    · cases b <;> exact Sum.inr_ne_inl
  d_injective := by
    rintro (i | b) (i' | b') h
    · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
      rw [Fin.succ_inj.1 (Sum.inl.inj h1)]
    · exact (Sum.inl_ne_inr (congrArg Sigma.fst h)).elim
    · exact (Sum.inr_ne_inl (congrArg Sigma.fst h)).elim
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      rw [Sum.inl.inj (eq_of_heq h2)]
  r_injective := by
    rintro (i | b) (i' | b') h
    · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
      rw [Fin.castSucc_inj.1 (Sum.inl.inj h1)]
    · cases b'
      · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
        exact absurd (eq_of_heq h2) (inputA_ne_inputB hk).symm
      · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
        have := congrArg Fin.val (Sum.inl.inj h1)
        simp at this
        omega
    · cases b
      · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
        exact absurd (eq_of_heq h2) (inputA_ne_inputB hk)
      · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
        have := congrArg Fin.val (Sum.inl.inj h1)
        simp at this
        omega
    · cases b <;> cases b'
      · rfl
      · exact absurd (Sum.inl.inj (congrArg Sigma.fst h)) (by decide)
      · exact absurd (Sum.inl.inj (congrArg Sigma.fst h)) (by decide)
      · rfl
  d_ne_r := by
    rintro (i | b) (i' | b') h
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact inputA_ne_inputB hk (eq_of_heq h2)
    · cases b'
      · exact Fin.succ_ne_zero i (Sum.inl.inj (congrArg Sigma.fst h))
      · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
        exact inputA_ne_inputB hk (eq_of_heq h2)
    · exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · cases b' <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)

noncomputable abbrev orGate : Multipole := glue (orPairs hk).toPairing

noncomputable def orNegEmb (j : Fin 3) : Embedding (negator k) (orGate hk) :=
  (orPairs hk).toPairing.emb (.inl j)

noncomputable def orSlot (j : Fin 3) (b : Bool) : (orGate hk).Edge :=
  (orNegEmb hk j).emap (output hk b)

noncomputable def orResidualT (m : Fin (k - 2)) : (orGate hk).Edge :=
  ((orPairs hk).toPairing.emb (.inr ())).emap (.inr m)

theorem orDrop_ne_output (j : Fin 3) (b : Bool) (p : Fin 2 ⊕ Bool) :
    orDrop hk p ≠ ⟨.inl j, output hk b⟩ := by
  rcases p with i | b'
  · intro h
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
    exact input_ne_output hk false b (eq_of_heq h2)
  · exact Sum.inr_ne_inl ∘ congrArg Sigma.fst

theorem orName_ne_output (j : Fin 3) (b : Bool) (p : Fin 2 ⊕ Bool) :
    orName hk p ≠ ⟨.inl j, output hk b⟩ := by
  rcases p with i | b'
  · intro h
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
    exact input_ne_output hk true b (eq_of_heq h2)
  · cases b' <;> intro h
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact input_ne_output hk false b (eq_of_heq h2)
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact input_ne_output hk true b (eq_of_heq h2)

theorem orSlot_val (j : Fin 3) (b : Bool) : (orSlot hk j b).1 = ⟨.inl j, output hk b⟩ :=
  (orPairs hk).emb_emap_val_of_not (orDrop_ne_output hk j b)

theorem isDangling_orSlot (j : Fin 3) (b : Bool) : (orGate hk).IsDangling (orSlot hk j b) :=
  (orPairs hk).isDangling_emb_emap (isDangling_output hk b) (orDrop_ne_output hk j b)
    (orName_ne_output hk j b)

theorem orSlot_inj {j j' : Fin 3} {b b' : Bool} (h : orSlot hk j b = orSlot hk j' b') :
    j = j' ∧ b = b' := by
  have h' := congrArg Subtype.val h
  rw [orSlot_val, orSlot_val] at h'
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
  obtain rfl := Sum.inl.inj h1
  exact ⟨rfl, output_injective hk (eq_of_heq h2)⟩

end OrGate

end KempeClawFree.ProtectedGates.Gates


namespace KempeClawFree.ProtectedGates.Protected.Gates

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic
  KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator
  KempeClawFree.ProtectedSource KempeClawFree.ProtectedGates.Gates Finset

variable {k : ℕ}

abbrev AndIdx : Type := Fin 2 ⊕ Fin 3

abbrev andFamily (k : ℕ) : AndIdx → Multipole
  | .inl _ => negator k
  | .inr _ => star k

section AndGate

variable (hk : 3 ≤ k)

def andDrop : Fin 3 ⊕ Fin (k - 2) → Edge (andFamily k)
  | .inl j => ⟨.inr j, .inl false⟩
  | .inr m => ⟨.inr 1, .inr m⟩

def andName : Fin 3 ⊕ Fin (k - 2) → Edge (andFamily k)
  | .inl 0 => ⟨.inl 0, inputA hk⟩
  | .inl 1 => ⟨.inl 0, outputD hk⟩
  | .inl 2 => ⟨.inl 1, inputB hk⟩
  | .inr m => ⟨.inl 1, residual m⟩

def andPairs : PairData (andFamily k) (Fin 3 ⊕ Fin (k - 2)) where
  d := andDrop
  r := andName hk
  d_isDangling := by
    rintro (j | m) <;> exact star_isDangling _
  r_isDangling := by
    rintro (j | m)
    · fin_cases j
      · exact isDangling_input hk false
      · exact isDangling_output hk true
      · exact isDangling_input hk true
    · exact isDangling_residual hk m
  fst_ne := by
    rintro (j | m)
    · fin_cases j <;> exact Sum.inr_ne_inl
    · exact Sum.inr_ne_inl
  d_injective := by
    rintro (j | m) (j' | m') h
    · obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 h
      exact congrArg Sum.inl (Sum.inr.inj h1)
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact (Sum.inl_ne_inr (eq_of_heq h2)).elim
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact (Sum.inr_ne_inl (eq_of_heq h2)).elim
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact congrArg Sum.inr (Sum.inr.inj (eq_of_heq h2))
  r_injective := by
    rintro (j | m) (j' | m') h
    · fin_cases j <;> fin_cases j' <;>
        simp [andName, Sigma.mk.injEq, inputA_eq, inputB_eq, outputD_eq,
          danglingEdge_eq_iff hk] at h ⊢
    · fin_cases j <;>
        simp [andName, Sigma.mk.injEq, inputA_eq, inputB_eq, outputD_eq,
          residual_eq hk, danglingEdge_eq_iff hk] at h
    · fin_cases j' <;>
        simp [andName, Sigma.mk.injEq, inputA_eq, inputB_eq, outputD_eq,
          residual_eq hk, danglingEdge_eq_iff hk] at h
    · obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
      exact congrArg Sum.inr (residual_injective hk (eq_of_heq h2))
  d_ne_r := by
    rintro (j | m) (j' | m') h
    · fin_cases j' <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · fin_cases j' <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · exact Sum.inr_ne_inl (congrArg Sigma.fst h)

noncomputable abbrev andGate : Multipole := glue (andPairs hk).toPairing

noncomputable def andNegEmb (j : Fin 2) : Embedding (negator k) (andGate hk) :=
  (andPairs hk).toPairing.emb (.inl j)

noncomputable def andStarEmb (j : Fin 3) : Embedding (star k) (andGate hk) :=
  (andPairs hk).toPairing.emb (.inr j)

def andSlotEdge : Slot → Bool → Edge (andFamily k)
  | 0, false => ⟨.inr 0, .inl true⟩
  | 0, true => ⟨.inl 0, inputB hk⟩
  | 1, false => ⟨.inr 1, .inl true⟩
  | 1, true => ⟨.inl 0, outputC hk⟩
  | 2, false => ⟨.inl 1, outputC hk⟩
  | 2, true => ⟨.inl 1, outputD hk⟩

noncomputable def andSlot (j : Slot) (b : Bool) : (andGate hk).Edge :=
  ((andPairs hk).toPairing.emb (andSlotEdge hk j b).1).emap (andSlotEdge hk j b).2

noncomputable def andResidual0 (m : Fin (k - 2)) : (andGate hk).Edge :=
  (andStarEmb hk 0).emap (.inr m)

theorem andDrop_ne_slot (j : Slot) (b : Bool) (p : Fin 3 ⊕ Fin (k - 2)) :
    andDrop p ≠ andSlotEdge hk j b := by
  rcases p with i | m
  · fin_cases i <;> fin_cases j <;> cases b <;>
      simp [andDrop, andSlotEdge, Sigma.mk.injEq]
  · fin_cases j <;> cases b <;> simp [andDrop, andSlotEdge, Sigma.mk.injEq]

theorem andName_ne_slot (j : Slot) (b : Bool) (p : Fin 3 ⊕ Fin (k - 2)) :
    andName hk p ≠ andSlotEdge hk j b := by
  rcases p with i | m
  · fin_cases i <;> fin_cases j <;> cases b <;>
      simp [andName, andSlotEdge, Sigma.mk.injEq, inputA_eq, inputB_eq,
        outputC_eq, outputD_eq, danglingEdge_eq_iff hk]
  · fin_cases j <;> cases b <;>
      simp [andName, andSlotEdge, Sigma.mk.injEq, inputB_eq,
        outputC_eq, outputD_eq, residual_eq hk, danglingEdge_eq_iff hk]

theorem andSlot_val (j : Slot) (b : Bool) :
    (andSlot hk j b).1 = andSlotEdge hk j b :=
  (andPairs hk).emb_emap_val_of_not (andDrop_ne_slot hk j b)

theorem isDangling_andSlot (j : Slot) (b : Bool) :
    (andGate hk).IsDangling (andSlot hk j b) :=
  (andPairs hk).isDangling_emb_emap
    (i := (andSlotEdge hk j b).1) (e := (andSlotEdge hk j b).2)
    (by
      fin_cases j <;> cases b
      · exact star_isDangling _
      · exact isDangling_input hk true
      · exact star_isDangling _
      · exact isDangling_output hk false
      · exact isDangling_output hk false
      · exact isDangling_output hk true)
    (andDrop_ne_slot hk j b) (andName_ne_slot hk j b)

theorem andSlotEdge_inj {j j' : Slot} {b b' : Bool}
    (h : andSlotEdge hk j b = andSlotEdge hk j' b') : j = j' ∧ b = b' := by
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    simp [andSlotEdge, Sigma.mk.injEq, inputB_eq, outputC_eq, outputD_eq,
      danglingEdge_eq_iff hk] at h ⊢

theorem andSlot_inj {j j' : Slot} {b b' : Bool}
    (h : andSlot hk j b = andSlot hk j' b') : j = j' ∧ b = b' := by
  have h' := congrArg Subtype.val h
  rw [andSlot_val, andSlot_val] at h'
  exact andSlotEdge_inj hk h'

end AndGate

section Uniform

variable (hk : 3 ≤ k)

def orCoord (j : Slot) (b : Bool) : Bool := if j = 0 then !b else b

theorem orCoord_injective (j : Slot) : Function.Injective (orCoord j) := by
  intro b b' h
  by_cases hj : j = 0 <;> simpa [orCoord, hj] using h

noncomputable def gate : VertexType → Multipole
  | .or => KempeClawFree.ProtectedGates.Gates.orGate hk
  | .and => andGate hk

noncomputable def slot : (t : VertexType) → Slot → Bool → (gate hk t).Edge
  | .or, j, b => KempeClawFree.ProtectedGates.Gates.orSlot hk j (orCoord j b)
  | .and, j, b => andSlot hk j b

noncomputable def gateDangling : (t : VertexType) → (gate hk t).Edge
  | .or => KempeClawFree.ProtectedGates.Gates.orResidualT hk ⟨0, by omega⟩
  | .and => andResidual0 hk ⟨0, by omega⟩

theorem isDangling_slot (t : VertexType) (j : Slot) (b : Bool) :
    (gate hk t).IsDangling (slot hk t j b) := by
  cases t
  · exact isDangling_andSlot hk j b
  · exact KempeClawFree.ProtectedGates.Gates.isDangling_orSlot hk j (orCoord j b)

theorem slot_inj {t : VertexType} {j j' : Slot} {b b' : Bool}
    (h : slot hk t j b = slot hk t j' b') : j = j' ∧ b = b' := by
  cases t
  · exact andSlot_inj hk h
  · obtain ⟨rfl, hb⟩ := KempeClawFree.ProtectedGates.Gates.orSlot_inj hk h
    exact ⟨rfl, orCoord_injective j hb⟩

/-- Polarity bit of `sec:gates`: `p_OR = (0,0,0)` and `p_AND = (1,1,0)`, so the AND gate is inverted
at slots 0 and 1. -/
def pBit (t : VertexType) (j : Slot) : Bool := decide (t = .and ∧ (j = 0 ∨ j = 1))

def gamma : VertexType → Slot → Colour
  | .or, 0 => 1
  | .or, 1 => 0
  | .or, 2 => 0
  | .and, 0 => 1
  | .and, 1 => 0
  | .and, 2 => 1

noncomputable def slotBit (t : VertexType) (j : Slot) (c : (gate hk t).Edge → Fin k) : Bool :=
  xor (decide (c (slot hk t j false) = c (slot hk t j true))) (pBit t j)

noncomputable def gateState (t : VertexType) (c : (gate hk t).Edge → Fin k) : State :=
  fun j => slotBit hk t j c

end Uniform

end KempeClawFree.ProtectedGates.Protected.Gates
