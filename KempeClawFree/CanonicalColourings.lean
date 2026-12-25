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
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto
import KempeClawFree.CubicNegators
import KempeClawFree.ProtectedNetworks
import KempeClawFree.NetworkProjection

/-!
# Canonical Colorings and Direct Transitions

Canonical protected-gate and network colorings, the five OR rows, and all nine direct gate transitions.
-/

open KempeClawFree.CubicNegators
open KempeClawFree.MultipoleKempe
open KempeClawFree.MultipoleOperations
open KempeClawFree.Negators
open KempeClawFree.NetworkProjection
open KempeClawFree.ProtectedGates
open KempeClawFree.ProtectedNetworks
open KempeClawFree.ProtectedNetworks.Protected
section
open KempeClawFree.ProtectedGates.Gates KempeClawFree.MultipoleOperations.Glue

namespace KempeClawFree.CanonicalColourings.Gates

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue

variable {ι : Type} [Fintype ι] {F F' : ι → Multipole} {J : Type} [Fintype J]

section CPartner

variable [DecidableEq (Edge F)] (pd : PairData F J)

def PairData.cpartner (r : Edge F) : Option (Edge F) :=
  if h : ∃ j, pd.r j = r then
    some (pd.d (Fintype.choose (fun j => pd.r j = r)
      (h.imp fun _ hj => ⟨hj, fun _j' hj' => pd.r_injective (hj'.trans hj.symm)⟩)))
  else none

omit [Fintype ι] in
theorem PairData.cpartner_eq_none_iff {r : Edge F} : (KempeClawFree.CanonicalColourings.Gates.PairData.cpartner pd) r = none ↔ ∀ j, pd.r j ≠ r := by
  unfold PairData.cpartner
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    simp only [false_iff]
    exact fun hcon => hcon j hj
  · simp only [true_iff]
    exact fun j hj => h ⟨j, hj⟩

omit [Fintype ι] in
theorem PairData.cpartner_eq_some_iff {r x : Edge F} :
    (KempeClawFree.CanonicalColourings.Gates.PairData.cpartner pd) r = some x ↔ ∃ j, pd.r j = r ∧ pd.d j = x := by
  unfold PairData.cpartner
  split_ifs with h
  · set j0 := Fintype.choose (fun j => pd.r j = r)
      (h.imp fun _ hj => ⟨hj, fun j' hj' => pd.r_injective (hj'.trans hj.symm)⟩) with hj0def
    have hj0 : pd.r j0 = r := Fintype.choose_spec (fun j => pd.r j = r) _
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨j0, hj0, rfl⟩
    · rintro ⟨j', hj', hx'⟩
      have hjj0 : j' = j0 := pd.r_injective (hj'.trans hj0.symm)
      rw [hjj0] at hx'
      exact hx'
  · simp only [false_iff]
    rintro ⟨j, hj, -⟩
    exact h ⟨j, hj⟩

omit [Fintype ι] in
theorem PairData.cpartner_eq_partner (r : Edge F) : (KempeClawFree.CanonicalColourings.Gates.PairData.cpartner pd) r = pd.toPairing.partner r := by
  rcases h : pd.toPairing.partner r with _ | x
  · rw [pd.toPairing.partner_eq_none_iff] at h
    exact (KempeClawFree.CanonicalColourings.Gates.PairData.cpartner_eq_none_iff pd).2
      (fun j hj => h (pd.d j) (by rw [pd.toPairing_drop, pd.drop_d, hj]))
  · have hd : pd.toPairing.drop x = some r := pd.toPairing.partner_eq_some_iff.1 h
    rw [pd.toPairing_drop] at hd
    obtain ⟨j, hj, hjr⟩ := pd.drop_eq_some_iff.1 hd
    exact (KempeClawFree.CanonicalColourings.Gates.PairData.cpartner_eq_some_iff pd).2 ⟨j, hjr, hj⟩

@[instance_reducible] def PairData.cKeptDecidable : DecidablePred pd.toPairing.Kept := fun e =>
  decidable_of_iff (∀ j, pd.d j ≠ e) (pd.kept_iff e).symm

end CPartner

end KempeClawFree.CanonicalColourings.Gates

namespace KempeClawFree.CanonicalColourings.Glue

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.ProtectedGates.Gates

variable {ι : Type} [Fintype ι] {F : ι → Multipole} {J : Type} [Fintype J]
  [DecidableEq (Edge F)] (pd : PairData F J)

def cglue : Multipole where
  Vertex := Vertex F
  Edge := {e : Edge F // pd.toPairing.Kept e}
  instFintypeEdge := @Subtype.fintype _ pd.toPairing.Kept (KempeClawFree.CanonicalColourings.Gates.PairData.cKeptDecidable pd) inferInstance
  ends r := (firstEnd r.1, ((KempeClawFree.CanonicalColourings.Gates.PairData.cpartner pd) r.1).elim (secondEnd r.1) fun e' => some (firstEnd e'))

theorem cglue_ends (r : (cglue pd).Edge) : (cglue pd).ends r = (glue pd.toPairing).ends r := by
  show (firstEnd r.1, ((KempeClawFree.CanonicalColourings.Gates.PairData.cpartner pd) r.1).elim (secondEnd r.1) fun e' => some (firstEnd e')) =
      (firstEnd r.1, (pd.toPairing.partner r.1).elim (secondEnd r.1) fun e' => some (firstEnd e'))
  rw [(KempeClawFree.CanonicalColourings.Gates.PairData.cpartner_eq_partner pd)]

def cglueIso : Multipole.Iso (cglue pd) (glue pd.toPairing) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  incident_iff v e := by
    show (cglue pd).Incident v e ↔ (glue pd.toPairing).Incident v e
    unfold Multipole.Incident
    exact iff_of_eq (congrArg (fun p => p.1 = v ∨ p.2 = some v) (cglue_ends pd e))
  isDangling_iff e := by
    show (cglue pd).IsDangling e ↔ (glue pd.toPairing).IsDangling e
    unfold Multipole.IsDangling
    exact iff_of_eq (congrArg (fun p => p.2 = none) (cglue_ends pd e))

end KempeClawFree.CanonicalColourings.Glue

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.ProtectedGates.Gates KempeClawFree.Negators.Negator

open KempeClawFree.ProtectedSource (Slot)

instance instDecidableEqOrFamilyEdge : ∀ i : OrIdx, DecidableEq (orFamily 3 i).Edge
  | .inl _ => inferInstance
  | .inr () => inferInstance

def corGate : Multipole := cglue (orPairs (le_rfl : 3 ≤ 3))

def corGateIso : Multipole.Iso corGate (orGate (le_rfl : 3 ≤ 3)) := cglueIso (orPairs le_rfl)

def corSlot (j : Slot) (b : Bool) : corGate.Edge :=
  ⟨⟨.inl j, output le_rfl b⟩, (orPairs le_rfl).kept_iff _ |>.2 (by revert j b; decide)⟩

def corGateDangling : corGate.Edge :=
  ⟨⟨(.inr () : OrIdx), Sum.inr (0 : Fin (3 - 2))⟩, (orPairs le_rfl).kept_iff _ |>.2 (by decide)⟩

instance instDecidableEqCorGateEdge : DecidableEq corGate.Edge :=
  show DecidableEq {e : Edge (orFamily 3) // (orPairs (le_rfl : 3 ≤ 3)).toPairing.Kept e} from
    inferInstance

end KempeClawFree.CanonicalColourings.Three

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator KempeClawFree.ProtectedGates.Gates

open KempeClawFree.ProtectedSource (Slot State IsLegalState)

def starColouring (x y z : Fin 3) : (KempeClawFree.ProtectedGates.Gates.star 3).Edge → Fin 3
  | .inl false => x
  | .inl true => y
  | .inr _ => z

end KempeClawFree.CanonicalColourings.Three

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Protected.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator KempeClawFree.ProtectedGates.Protected.Gates

open KempeClawFree.ProtectedSource (Slot State IsLegalState)

open KempeClawFree.ProtectedGates.Gates (OrIdx orFamily orPairs orNegEmb)

open KempeClawFree.CubicNegators.Three (third missing w3Colouring)
open KempeClawFree.CanonicalColourings.Three (starColouring)

def Allowed (t : VertexType) (β : State) : Prop :=
  IsLegalState t β ∧ (t = .or → ¬ (β 0 = true ∧ β 2 = true))

instance allowedDecidable (t : VertexType) (β : State) : Decidable (Allowed t β) := by
  unfold Allowed
  cases t <;> unfold IsLegalState <;> infer_instance

def slotSecond (t : VertexType) (j : Slot) (bit : Bool) : Fin 3 :=
  if bit = pBit t j then third j (gamma t j) else gamma t j

def slotColour (t : VertexType) (j : Slot) (bit : Bool) : Bool → Fin 3
  | false => gamma t j
  | true => slotSecond t j bit

def orRow : Bool → Bool → Bool → Fin 4 → Fin 3
  | false, false, true => ![2, 2, 2, 1]
  | false, true, true => ![2, 2, 0, 1]
  | false, true, false => ![2, 2, 0, 0]
  | true, true, false => ![1, 2, 0, 0]
  | true, false, false => ![1, 2, 2, 2]
  | _, _, _ => ![2, 2, 2, 1]

def orRing (β : State) : Fin 4 → Fin 3 := orRow (β 0) (β 1) (β 2)

def orOutput (β : State) (j : Slot) (b : Bool) : Fin 3 :=
  slotColour .or j (β j) (orCoord j b)

def orComp (β : State) : ∀ i : OrIdx, (orFamily 3 i).Edge → Fin 3
  | .inl j => w3Colouring (orRing β j.castSucc) (orRing β j.succ)
      (orOutput β j false) (orOutput β j true)
  | .inr _ => starColouring (orRing β 0) (orRing β 3) (third (orRing β 0) (orRing β 3))

def andD (β : State) : Fin 3 := if β 0 then 1 else 2

def andB1 (β : State) : Fin 3 := if β 2 then 0 else 1

def andR2 (β : State) : Fin 3 := if β 2 then 1 else 0

def andComp (β : State) : ∀ i : AndIdx, (andFamily 3 i).Edge → Fin 3
  | .inl 0 => w3Colouring 2 (slotSecond .and 0 (β 0)) (slotSecond .and 1 (β 1)) (andD β)
  | .inl 1 => w3Colouring (andD β) (andB1 β) 1 (slotSecond .and 2 (β 2))
  | .inr 0 => starColouring 2 1 0
  | .inr 1 => starColouring (andD β) 0
      (missing (andD β) (andB1 β) 1 (slotSecond .and 2 (β 2)))
  | .inr 2 => starColouring (andB1 β) (andR2 β) 2

variable (hk : 3 ≤ 3)

noncomputable def sigmaOr (β : State) : (KempeClawFree.ProtectedGates.Gates.orGate hk).Edge → Fin 3 :=
  (orPairs hk).toPairing.colouring (orComp β)

noncomputable def sigmaAnd (β : State) : (andGate hk).Edge → Fin 3 :=
  (andPairs hk).toPairing.colouring (andComp β)

noncomputable def sigma : (t : VertexType) → State → (gate hk t).Edge → Fin 3
  | .or => sigmaOr hk
  | .and => sigmaAnd hk

end KempeClawFree.CanonicalColourings.Protected.Three

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Protected.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.Negators.Negator KempeClawFree.ProtectedGates.Protected.Gates
  KempeClawFree.ProtectedNetworks.Protected.Network

open KempeClawFree.ProtectedGates.Gates (input output)

open KempeClawFree.ProtectedSource (Slot State IsLegalState)

open KempeClawFree.CubicNegators.Three (third missing w3Colouring secondPath)

variable (I : Input)

noncomputable def tauZ (τ : I.X.TaitColouring) (z : I.X.V) (j : Slot) : Fin 3 :=
  τ (I.X.edgeAt z j)

theorem tauZ_injective (τ : I.X.TaitColouring) (z : I.X.V) :
    Function.Injective (tauZ I τ z) := τ.proper z

theorem tauZ_bijective (τ : I.X.TaitColouring) (z : I.X.V) :
    Function.Bijective (tauZ I τ z) :=
  Finite.injective_iff_bijective.1 (tauZ_injective I τ z)

noncomputable def tauZPerm (τ : I.X.TaitColouring) (z : I.X.V) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (tauZ I τ z) (tauZ_bijective I τ z)

noncomputable def triComp (τ : I.X.TaitColouring) (z : I.X.V) : (KempeClawFree.ProtectedGates.Gates.triangle 3).Edge → Fin 3
  | ⟨.inl j, _⟩ => tauZ I τ z (j + 2)
  | ⟨.inr j, _⟩ => tauZ I τ z j

noncomputable def kappaFirst (τ : I.X.TaitColouring) (f : I.X.E)
    (i : Fin (I.wireLength f + 1)) : Fin 3 :=
  if i.val < I.wireLength f then tauZ I τ (I.endV f false) (gamma (I.X.vertexType (I.endV f false)) (I.endSlot f false))
  else tauZ I τ (I.endV f true) (gamma (I.X.vertexType (I.endV f true)) (I.endSlot f true))

noncomputable def kappaEqual (x : I.X.LegalConfiguration) (f : I.X.E)
    (i : Fin (I.wireLength f + 1)) : Bool :=
  xor (xor (I.X.localState x.1 (I.endV f false) (I.endSlot f false))
        (pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)))
    (decide (i.val % 2 = 1))

noncomputable def kappaSecond (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f + 1)) : Fin 3 :=
  if kappaEqual I x f i then kappaFirst I τ f i else third (τ f) (kappaFirst I τ f i)

noncomputable def wireComp (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f)) : (negator 3).Edge → Fin 3 :=
  w3Colouring (kappaFirst I τ f i.castSucc) (kappaSecond I τ x f i.castSucc)
    (kappaFirst I τ f i.succ) (kappaSecond I τ x f i.succ)

variable (hk : 3 ≤ 3)

noncomputable def netComp (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    ∀ i : I.Idx, (I.comp hk i).Edge → Fin 3
  | .inl (.inl z) =>
      fun e => tauZ I τ z (sigma hk (I.X.vertexType z) (I.X.localState x.1 z) e)
  | .inl (.inr z) => triComp I τ z
  | .inr ⟨f, i⟩ => wireComp I τ x f i

noncomputable def canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (I.network hk).Edge → Fin 3 :=
  (I.netPairs hk).toPairing.colouring (netComp I hk τ x)

end KempeClawFree.CanonicalColourings.Protected.Three

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Protected.DirectPaths

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue KempeClawFree.MultipoleKempe.Kempe
  KempeClawFree.ProtectedGates.Protected.Gates KempeClawFree.CanonicalColourings.Protected.Three
  KempeClawFree.MultipoleKempe.Protected.ChainTools

open KempeClawFree.ProtectedSource (Slot State)

instance andFamilyEdgeDecEq : ∀ i : AndIdx, DecidableEq (andFamily 3 i).Edge
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance andFamilyVertexDecEq : ∀ i : AndIdx, DecidableEq (andFamily 3 i).Vertex
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance orFamilyVertexDecEq : ∀ i : KempeClawFree.ProtectedGates.Gates.OrIdx,
    DecidableEq (KempeClawFree.ProtectedGates.Gates.orFamily 3 i).Vertex
  | .inl _ => inferInstance
  | .inr _ => inferInstance

def cAndGate : Multipole := cglue (andPairs (le_refl 3))

def cGate : VertexType → Multipole
  | .and => cAndGate
  | .or => KempeClawFree.CanonicalColourings.Three.corGate

def cGateIso : (t : VertexType) → Iso (cGate t) (gate (le_refl 3) t)
  | .and => cglueIso (andPairs (le_refl 3))
  | .or => KempeClawFree.CanonicalColourings.Three.corGateIso

instance cGateEdgeDecEq : (t : VertexType) → DecidableEq (cGate t).Edge
  | .and => show DecidableEq {e : Edge (andFamily 3) // (andPairs (le_refl 3)).toPairing.Kept e}
      from inferInstance
  | .or => KempeClawFree.CanonicalColourings.Three.instDecidableEqCorGateEdge

instance cGateVertexDecEq : (t : VertexType) → DecidableEq (cGate t).Vertex
  | .and => show DecidableEq (Vertex (andFamily 3)) from inferInstance
  | .or => show DecidableEq (Vertex (KempeClawFree.ProtectedGates.Gates.orFamily 3)) from inferInstance

def cSlot : (t : VertexType) → Slot → Bool → (cGate t).Edge
  | .and, j, b => ⟨andSlotEdge (le_refl 3) j b,
      (andPairs (le_refl 3)).kept_iff _ |>.2 (andDrop_ne_slot (le_refl 3) j b)⟩
  | .or, j, b => KempeClawFree.CanonicalColourings.Three.corSlot j (orCoord j b)

def cSigma : (t : VertexType) → State → (cGate t).Edge → Fin 3
  | .and, β, e => andComp β e.1.1 e.1.2
  | .or, β, e => orComp β e.1.1 e.1.2

def aNeg (i : Fin 2) (x : Cls) : cAndGate.Edge :=
  ⟨⟨.inl i, KempeClawFree.CubicNegators.Three.edge x⟩,
    (andPairs (le_refl 3)).kept_iff _ |>.2 (by
      rintro (j | m) h <;> exact Sum.inr_ne_inl (congrArg Sigma.fst h))⟩

def aR2 : cAndGate.Edge :=
  ⟨⟨.inr 2, .inl true⟩, (andPairs (le_refl 3)).kept_iff _ |>.2 (by decide)⟩

def oNeg (i : Fin 3) (x : Cls)
    (h : ∀ p, KempeClawFree.ProtectedGates.Gates.orDrop (le_refl 3) p ≠
      ⟨.inl i, KempeClawFree.CubicNegators.Three.edge x⟩) : KempeClawFree.CanonicalColourings.Three.corGate.Edge :=
  ⟨⟨.inl i, KempeClawFree.CubicNegators.Three.edge x⟩,
    (KempeClawFree.ProtectedGates.Gates.orPairs (le_refl 3)).kept_iff _ |>.2 h⟩

def oT : KempeClawFree.CanonicalColourings.Three.corGate.Edge :=
  KempeClawFree.CanonicalColourings.Three.corGateDangling

inductive Transition
  | or001_011 | or011_010 | or010_110 | or110_100
  | and011_111 | and100_110 | and101_111 | and100_101 | and110_111
  deriving DecidableEq

instance : Fintype Transition where
  elems := {.or001_011, .or011_010, .or010_110, .or110_100, .and011_111,
    .and100_110, .and101_111, .and100_101, .and110_111}
  complete r := by cases r <;> simp

def pairLeft (s : Slot) : Fin 3 := if s = 0 then 1 else 0

def pairRight (s : Slot) : Fin 3 := KempeClawFree.CubicNegators.Three.third s (pairLeft s)

namespace Transition

def kind : Transition → VertexType
  | .or001_011 | .or011_010 | .or010_110 | .or110_100 => .or
  | _ => .and

def before : Transition → State
  | .or001_011 => ![false,false,true]
  | .or011_010 => ![false,true,true]
  | .or010_110 => ![false,true,false]
  | .or110_100 => ![true,true,false]
  | .and011_111 => ![false,true,true]
  | .and100_110 | .and100_101 => ![true,false,false]
  | .and101_111 => ![true,false,true]
  | .and110_111 => ![true,true,false]

def after : Transition → State
  | .or001_011 => ![false,true,true]
  | .or011_010 => ![false,true,false]
  | .or010_110 | .and100_110 => ![true,true,false]
  | .or110_100 => ![true,false,false]
  | .and100_101 => ![true,false,true]
  | _ => ![true,true,true]

def slot : Transition → Slot
  | .or001_011 | .or110_100 | .and100_110 | .and101_111 => 1
  | .or011_010 | .and100_101 | .and110_111 => 2
  | _ => 0

def source (r : Transition) (reverse : Bool) : State := if reverse then r.after else r.before

def target (r : Transition) (reverse : Bool) : State := if reverse then r.before else r.after

def leftColour (r : Transition) : Fin 3 := pairLeft r.slot

def rightColour (r : Transition) : Fin 3 := pairRight r.slot

def tail : (r : Transition) → List (cGate r.kind).Edge
  | .or001_011 => [oNeg 1 .u (by decide), oNeg 1 .b (by decide),
      oNeg 2 .q (by decide), oNeg 2 .p (by decide), oNeg 2 .e (by decide)]
  | .or011_010 => [oNeg 2 .v (by decide), oNeg 2 .p (by decide),
      oNeg 2 .o (by decide), oNeg 2 .t (by decide), oNeg 2 .b (by decide), oT]
  | .or010_110 => [oNeg 0 .r (by decide), oNeg 0 .a (by decide), oT]
  | .or110_100 => [oNeg 1 .u (by decide), oNeg 1 .b (by decide),
      oNeg 2 .q (by decide), oNeg 2 .v (by decide), oNeg 2 .u (by decide),
      oNeg 2 .b (by decide), oT]
  | .and011_111 => [aNeg 0 .t, aNeg 0 .o, aNeg 0 .p, aNeg 0 .v, aNeg 0 .d,
      aNeg 1 .e, aNeg 1 .p, aNeg 1 .q, aNeg 1 .a]
  | .and100_110 | .and101_111 => [aNeg 0 .s, aNeg 0 .o, aNeg 0 .e]
  | .and100_101 | .and110_111 => [aNeg 1 .v, aNeg 1 .p, aNeg 1 .o,
      aNeg 1 .t, aNeg 1 .b, aR2]

def route (r : Transition) : List (cGate r.kind).Edge :=
  cSlot r.kind r.slot true :: r.tail

end Transition

def Follows {E : Type*} (R : E → E → Prop) : E → List E → Prop
  | _, [] => True
  | x, y :: ys => R x y ∧ Follows R y ys

instance decidableFollows {E : Type*} (R : E → E → Prop) [DecidableRel R] :
    (x : E) → (xs : List E) → Decidable (Follows R x xs)
  | _, [] => isTrue trivial
  | x, y :: ys => by
      change Decidable (R x y ∧ Follows R y ys)
      letI : Decidable (Follows R y ys) := decidableFollows R y ys
      infer_instance

instance cGateIncidentDecidable (t : VertexType) (v : (cGate t).Vertex)
    (e : (cGate t).Edge) : Decidable ((cGate t).Incident v e) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

instance cGateShareDecidable (t : VertexType) : DecidableRel (shareGraph (cGate t)).Adj :=
  fun e f => inferInstanceAs (Decidable (e ≠ f ∧ ∃ v, (cGate t).Incident v e ∧ (cGate t).Incident v f))

instance cGateTwoColourDecidable (t : VertexType) (c : (cGate t).Edge → Fin 3) (a b : Fin 3) :
    DecidableRel (twoColourGraph c a b).Adj :=
  fun e f => inferInstanceAs (Decidable
    ((shareGraph (cGate t)).Adj e f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b)))

structure Certificate (r : Transition) (rev : Bool) : Prop where
  before_allowed : Allowed r.kind (r.source rev)
  after_allowed : Allowed r.kind (r.target rev)
  colours_ne : r.leftColour ≠ r.rightColour
  related : PRelated r.leftColour r.rightColour (cSigma r.kind (r.source rev)) (cSigma r.kind (r.target rev))
  support : ∀ e, cSigma r.kind (r.source rev) e ≠ cSigma r.kind (r.target rev) e ↔ e ∈ r.route
  follows : Follows (twoColourGraph (cSigma r.kind (r.source rev)) r.leftColour r.rightColour).Adj
    (cSlot r.kind r.slot true) r.tail
  slots : ∀ j b, cSlot r.kind j b ∈ r.route ↔ j = r.slot ∧ b = true

instance relatedDecidable {F : Multipole} (a b : Fin 3) (c d : F.Edge → Fin 3) :
    Decidable (PRelated a b c d) := by
  unfold PRelated
  infer_instance

def IsTransition (t : VertexType) (s : Slot) (β β' : State) : Prop :=
  Allowed t β ∧ Allowed t β' ∧ β s ≠ β' s ∧ ∀ j, j ≠ s → β j = β' j

instance transitionDecidable (t : VertexType) (s : Slot) (β β' : State) :
    Decidable (IsTransition t s β β') := by
  unfold IsTransition
  infer_instance

end KempeClawFree.CanonicalColourings.Protected.DirectPaths

end


section
open KempeClawFree.CanonicalColourings.Glue

namespace KempeClawFree.CanonicalColourings.Protected.DirectPaths

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue KempeClawFree.MultipoleKempe.Kempe
  KempeClawFree.ProtectedGates.Protected.Gates KempeClawFree.CanonicalColourings.Protected.Three
  KempeClawFree.MultipoleKempe.Protected.ChainTools

open KempeClawFree.ProtectedSource (Slot State)

structure GateRoute (t : VertexType) (s : Slot) (β β' : State) : Prop where
  related : PRelated (pairLeft s) (pairRight s)
    (sigma (le_refl 3) t β) (sigma (le_refl 3) t β')
  chain : IsChain (sigma (le_refl 3) t β) (pairLeft s) (pairRight s)
    (difference (sigma (le_refl 3) t β) (sigma (le_refl 3) t β'))
  slots : ∀ j b, slot (le_refl 3) t j b ∈
    difference (sigma (le_refl 3) t β) (sigma (le_refl 3) t β') ↔ j = s ∧ b = true

end KempeClawFree.CanonicalColourings.Protected.DirectPaths

end

