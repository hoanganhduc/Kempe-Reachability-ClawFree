import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import KempeClawFree.ProtectedGates
import KempeClawFree.ProtectedSource

/-!
# Networks for Protected Constraint Graphs

The network has a separate wire for every edge of the source. Its gluing records both endpoint
orders and the triangle attachments.
-/

open KempeClawFree.ProtectedGates
namespace KempeClawFree.ProtectedNetworks.Protected.Network

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator KempeClawFree.ProtectedSource
  KempeClawFree.ProtectedGates.Protected.Gates Finset

open KempeClawFree.ProtectedGates.Gates (PairData input output input_injective output_injective input_ne_output input_ne_residual output_ne_residual isDangling_input isDangling_output isDangling_residual residual_injective triangle pendant pendant_inj isDangling_pendant side)

structure Input where
  X : KempeClawFree.ProtectedSource.Graph
  loopless : X.Loopless
  isProtected : X.Protected

namespace Input

variable (I : Input)

abbrev endV (f : I.X.E) (b : Bool) : I.X.V := I.X.endV f b

abbrev endSlot (f : I.X.E) (b : Bool) : Slot := I.X.endSlot f b

theorem end_inj {f f' : I.X.E} {b b' : Bool}
    (hv : I.endV f b = I.endV f' b') (hs : I.endSlot f b = I.endSlot f' b') :
    f = f' ∧ b = b' := I.X.end_inj hv hs

noncomputable def wireLength (f : I.X.E) : ℕ :=
  if pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
      = pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) then 3 else 2

theorem two_le_wireLength (f : I.X.E) : 2 ≤ I.wireLength f := by
  unfold wireLength
  split_ifs <;> omega

noncomputable def endNeg (f : I.X.E) : Bool → Fin (I.wireLength f)
  | false => ⟨0, by have := I.two_le_wireLength f; omega⟩
  | true => ⟨I.wireLength f - 1, by have := I.two_le_wireLength f; omega⟩

abbrev Idx : Type := (I.X.V ⊕ I.X.V) ⊕ Σ f : I.X.E, Fin (I.wireLength f)

abbrev gateIdx (z : I.X.V) : I.Idx := .inl (.inl z)

abbrev triIdx (z : I.X.V) : I.Idx := .inl (.inr z)

abbrev wire (f : I.X.E) (i : Fin (I.wireLength f)) : I.Idx := .inr ⟨f, i⟩

theorem wire_fst {f f' : I.X.E} {i : Fin (I.wireLength f)}
    {i' : Fin (I.wireLength f')} (h : I.wire f i = I.wire f' i') : f = f' := by
  have h' : (⟨f, i⟩ : Σ f : I.X.E, Fin (I.wireLength f)) = ⟨f', i'⟩ := Sum.inr.inj h
  exact congrArg Sigma.fst h'

theorem wire_snd {f : I.X.E} {i i' : Fin (I.wireLength f)}
    (h : I.wire f i = I.wire f i') : i = i' := by
  have h' : (⟨f, i⟩ : Σ f : I.X.E, Fin (I.wireLength f)) = ⟨f, i'⟩ := Sum.inr.inj h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h').2

abbrev WirePair (k : ℕ) (f : I.X.E) : Type :=
  (Fin (I.wireLength f - 1) × Bool) ⊕ ((Bool × Bool) ⊕ (Bool × Fin (k - 2)))

abbrev PairIdx (k : ℕ) : Type := Σ f : I.X.E, I.WirePair k f

variable {k : ℕ} (hk : 3 ≤ k)

noncomputable abbrev comp : I.Idx → Multipole
  | .inl (.inl z) => gate hk (I.X.vertexType z)
  | .inl (.inr _) => triangle k
  | .inr _ => negator k

def endConnector : Bool → Bool → (negator k).Edge
  | false => input hk
  | true => output hk

noncomputable def netDrop : I.PairIdx k → Edge (I.comp hk)
  | ⟨f, .inl (i, b)⟩ => ⟨I.wire f ⟨i.val + 1, by omega⟩, input hk b⟩
  | ⟨f, .inr (.inl (e, b))⟩ => ⟨I.wire f (I.endNeg f e), endConnector hk e b⟩
  | ⟨f, .inr (.inr (e, m))⟩ => ⟨I.wire f (I.endNeg f e), residual m⟩

noncomputable def netName : I.PairIdx k → Edge (I.comp hk)
  | ⟨f, .inl (i, b)⟩ => ⟨I.wire f ⟨i.val, by omega⟩, output hk b⟩
  | ⟨f, .inr (.inl (e, b))⟩ =>
      ⟨I.gateIdx (I.endV f e), slot hk (I.X.vertexType (I.endV f e)) (I.endSlot f e) b⟩
  | ⟨f, .inr (.inr (e, m))⟩ => ⟨I.triIdx (I.endV f e), pendant (I.endSlot f e) m⟩

theorem wireEdge_inj {f f' : I.X.E} {i : Fin (I.wireLength f)}
    {i' : Fin (I.wireLength f')} {x x' : (negator k).Edge}
    (h : (⟨I.wire f i, x⟩ : Edge (I.comp hk)) = ⟨I.wire f' i', x'⟩) :
    f = f' ∧ i.val = i'.val ∧ x = x' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := I.wire_fst h1
  obtain rfl := I.wire_snd h1
  exact ⟨rfl, rfl, eq_of_heq h2⟩

theorem gateEdge_inj {z z' : I.X.V} {y : (gate hk (I.X.vertexType z)).Edge}
    {y' : (gate hk (I.X.vertexType z')).Edge}
    (h : (⟨I.gateIdx z, y⟩ : Edge (I.comp hk)) = ⟨I.gateIdx z', y'⟩) : z = z' ∧ HEq y y' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  exact ⟨Sum.inl.inj (Sum.inl.inj h1), h2⟩

theorem triEdge_inj {z z' : I.X.V} {y y' : (triangle k).Edge}
    (h : (⟨I.triIdx z, y⟩ : Edge (I.comp hk)) = ⟨I.triIdx z', y'⟩) : z = z' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  exact ⟨Sum.inr.inj (Sum.inl.inj h1), eq_of_heq h2⟩

theorem slot_heq_inj {z z' : I.X.V} {j j' : Slot} {b b' : Bool} (hz : z = z')
    (h : HEq (slot hk (I.X.vertexType z) j b) (slot hk (I.X.vertexType z') j' b')) :
    j = j' ∧ b = b' := by
  subst hz
  exact slot_inj hk (eq_of_heq h)

noncomputable def netPairs : PairData (I.comp hk) (I.PairIdx k) where
  d := I.netDrop hk
  r := I.netName hk
  d_isDangling := by
    rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
    · exact isDangling_input hk b
    · cases e
      · exact isDangling_input hk b
      · exact isDangling_output hk b
    · exact isDangling_residual hk m
  r_isDangling := by
    rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
    · exact isDangling_output hk b
    · exact isDangling_slot hk _ _ b
    · exact isDangling_pendant _ m
  fst_ne := by
    rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
    · intro h
      have := congrArg Fin.val (I.wire_snd h)
      simp at this
    · exact Sum.inr_ne_inl
    · exact Sum.inr_ne_inl
  d_injective := by
    rintro ⟨f, p⟩ ⟨f', p'⟩ h
    rcases p with ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩ <;> rcases p' with ⟨i', b'⟩ | ⟨e', b'⟩ | ⟨e', m'⟩ <;>
      obtain ⟨rfl, hi, hx⟩ := I.wireEdge_inj hk h
    · obtain rfl : i = i' := Fin.ext (by simpa using hi)
      rw [input_injective hk hx]
    · cases e'
      · simp [endNeg] at hi
      · exact absurd hx (input_ne_output hk b b')
    · exact absurd hx (input_ne_residual hk b m')
    · cases e
      · simp [endNeg] at hi
      · exact absurd hx.symm (input_ne_output hk b' b)
    · cases e <;> cases e'
      · rw [input_injective hk hx]
      · exact absurd hx (input_ne_output hk b b')
      · exact absurd hx.symm (input_ne_output hk b' b)
      · rw [output_injective hk hx]
    · cases e
      · exact absurd hx (input_ne_residual hk b m')
      · exact absurd hx (output_ne_residual hk b m')
    · exact absurd hx.symm (input_ne_residual hk b' m)
    · cases e'
      · exact absurd hx.symm (input_ne_residual hk b' m)
      · exact absurd hx.symm (output_ne_residual hk b' m)
    · cases e <;> cases e'
      · rw [residual_injective hk hx]
      · have h5 := I.two_le_wireLength f
        simp [endNeg] at hi
        omega
      · have h5 := I.two_le_wireLength f
        simp [endNeg] at hi
        omega
      · rw [residual_injective hk hx]
  r_injective := by
    rintro ⟨f, p⟩ ⟨f', p'⟩ h
    rcases p with ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩ <;> rcases p' with ⟨i', b'⟩ | ⟨e', b'⟩ | ⟨e', m'⟩
    · obtain ⟨rfl, hi, hx⟩ := I.wireEdge_inj hk h
      obtain rfl : i = i' := Fin.ext hi
      rw [output_injective hk hx]
    · exact (Sum.inr_ne_inl (congrArg Sigma.fst h)).elim
    · exact (Sum.inr_ne_inl (congrArg Sigma.fst h)).elim
    · exact (Sum.inl_ne_inr (congrArg Sigma.fst h)).elim
    · obtain ⟨hz, h2⟩ := I.gateEdge_inj hk h
      obtain ⟨hs, rfl⟩ := I.slot_heq_inj hk hz h2
      obtain ⟨rfl, rfl⟩ := I.end_inj hz hs
      rfl
    · exact absurd (Sum.inl.inj (congrArg Sigma.fst h)) Sum.inl_ne_inr
    · exact (Sum.inl_ne_inr (congrArg Sigma.fst h)).elim
    · exact absurd (Sum.inl.inj (congrArg Sigma.fst h)) Sum.inr_ne_inl
    · obtain ⟨hz, hy⟩ := I.triEdge_inj hk h
      obtain ⟨hs, rfl⟩ := pendant_inj hy
      obtain ⟨rfl, rfl⟩ := I.end_inj hz hs
      rfl
  d_ne_r := by
    rintro ⟨f, p⟩ ⟨f', p'⟩ h
    rcases p' with ⟨i', b'⟩ | ⟨e', b'⟩ | ⟨e', m'⟩
    · rcases p with ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩ <;> obtain ⟨rfl, hi, hx⟩ := I.wireEdge_inj hk h
      · exact input_ne_output hk b b' hx
      · cases e
        · exact input_ne_output hk b b' hx
        · have h5 := I.two_le_wireLength f
          have hi' := i'.2
          simp [endNeg] at hi
          omega
      · exact output_ne_residual hk b' m hx.symm
    · rcases p with ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩ <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)
    · rcases p with ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩ <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h)

noncomputable abbrev network : Multipole := glue (I.netPairs hk).toPairing

noncomputable def gateEmb (z : I.X.V) : Embedding (gate hk (I.X.vertexType z)) (I.network hk) :=
  (I.netPairs hk).toPairing.emb (I.gateIdx z)

noncomputable def triEmb (z : I.X.V) : Embedding (triangle k) (I.network hk) :=
  (I.netPairs hk).toPairing.emb (I.triIdx z)

noncomputable def wireEmb (f : I.X.E) (i : Fin (I.wireLength f)) :
    Embedding (negator k) (I.network hk) :=
  (I.netPairs hk).toPairing.emb (I.wire f i)

noncomputable def slotEdge (z : I.X.V) (j : Slot) (b : Bool) : (I.network hk).Edge :=
  (I.gateEmb hk z).emap (slot hk (I.X.vertexType z) j b)

noncomputable def pendantEdge (z : I.X.V) (j : Slot) (m : Fin (k - 2)) : (I.network hk).Edge :=
  (I.triEmb hk z).emap (pendant j m)

noncomputable def sideEdge (z : I.X.V) (j : Fin 3) : (I.network hk).Edge :=
  (I.triEmb hk z).emap (side j)

noncomputable def connector (f : I.X.E) (i : Fin (I.wireLength f + 1)) (b : Bool) :
    (I.network hk).Edge :=
  if h : i.val < I.wireLength f then (I.wireEmb hk f ⟨i.val, h⟩).emap (input hk b)
  else (I.wireEmb hk f (I.endNeg f true)).emap (output hk b)

end Input

end KempeClawFree.ProtectedNetworks.Protected.Network
