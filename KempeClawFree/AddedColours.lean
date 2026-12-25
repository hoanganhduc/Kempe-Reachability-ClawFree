import KempeClawFree.DigonSeries
import KempeClawFree.Negators
import KempeClawFree.ProtectedGates
import KempeClawFree.ProtectedNetworks
import KempeClawFree.CanonicalColourings
import KempeClawFree.NetworkProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Added Colors and the Cubic Network

The added edges carry one fixed color from 3 through k minus one at every
internal vertex. The retained edges are explicitly tagged by their original
cubic edge and by their role in a digon. The prescribed lift uses only the
three original colors on these retained edges.
-/


/- Definitions re-exported in `KempeClawFreeProofs/Adding/ComponentCovers.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.ProtectedGates.Gates

variable {k : ℕ}

def starAdded : (KempeClawFree.ProtectedGates.Gates.star k).Edge → Prop
  | .inl _ => False
  | .inr m => m.val ≠ 0

def starColour : (KempeClawFree.ProtectedGates.Gates.star k).Edge → ℕ
  | .inl _ => 0
  | .inr m => m.val + 2

def starOver : (KempeClawFree.ProtectedGates.Gates.star k).Edge → (KempeClawFree.ProtectedGates.Gates.star 3).Edge
  | .inl b => .inl b
  | .inr _ => .inr ⟨0, by norm_num⟩

def triAdded : (triangle k).Edge → Prop
  | ⟨.inl _, _⟩ => False
  | ⟨.inr _, m⟩ => m.val ≠ 0

def triColour : (triangle k).Edge → ℕ
  | ⟨.inl _, _⟩ => 0
  | ⟨.inr _, m⟩ => m.val + 2

def triOver (e : (triangle k).Edge) : (triangle 3).Edge :=
  ⟨e.1, ⟨0, by rcases e with ⟨x | x, m⟩ <;> simp [triMult]⟩⟩

end KempeClawFree.AddedColours.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/NegatorAdded.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator Finset

variable {k : ℕ}

def IsAddedRaw (j : Fin (k - 2)) (x : Cls) (m : ℕ) : Prop :=
  match x with
  | .o | .q | .c => m ≠ 0
  | .u | .p | .s | .a => m ≠ 0 ∧ m ≠ j.val
  | .t | .v | .r | .e => j.val ≠ 0
  | .b | .d => False

def addedColourRaw (j : Fin (k - 2)) (x : Cls) (m : ℕ) : ℕ :=
  match x with
  | .o | .q | .c => j.val + m + 2
  | .u | .p | .s | .a => m + 2
  | .t | .v | .r | .e => j.val + 2
  | .b | .d => 0

def IsAdded (e : (negator k).Edge) : Prop := IsAddedRaw e.1.1 e.1.2 e.2.val

def addedColour (e : (negator k).Edge) : ℕ := addedColourRaw e.1.1 e.1.2 e.2.val

end KempeClawFree.AddedColours.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/NegatorDigon.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator Finset

variable {k : ℕ}

def overCls (J : Fin (k - 2)) (x : Cls) : Cls :=
  if J.val = 0 then x else if x = .u ∨ x = .d then .d else .c

def isParallelCls (J : Fin (k - 2)) (x : Cls) : Prop :=
  J.val ≠ 0 ∧ (x = .u ∨ x = .p ∨ x = .s ∨ x = .a)

instance (J : Fin (k - 2)) (x : Cls) : Decidable (isParallelCls J x) := by
  unfold isParallelCls; infer_instance

end KempeClawFree.AddedColours.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/NegatorCover.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator

variable {k : ℕ}

def clsEdge3 (x : Cls) : (negator 3).Edge :=
  ⟨(0, x), ⟨0, by cases x <;> simp [mult, KempeClawFree.InvertingComponent.multiplicity]⟩⟩

def digonCls (vtx : Vtx) : Cls := if vtx = .B ∨ vtx = .D then .d else .c

def negVertex : (negator k).Vertex → (negator 3).Vertex ⊕ (negator 3).Edge
  | .inl (J, vtx) => if J.val = 0 then .inl (.inl (0, vtx)) else .inr (clsEdge3 (digonCls vtx))
  | .inr _ => .inr (clsEdge3 .c)

end KempeClawFree.AddedColours.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesGlueIndices.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue

open scoped Classical

variable {ι : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

abbrev localCount (e : Edge A) : ℕ := n e.1 e.2

noncomputable def count (r : (glue p).Edge) : ℕ :=
  localCount n r.1 + (p.partner r.1).elim 0 (localCount n)

theorem count_none (r : (glue p).Edge) (h : p.partner r.1 = none) :
    count n p r = localCount n r.1 := by simp [count, h]

theorem count_some (r : (glue p).Edge) (e : Edge A) (h : p.partner r.1 = some e) :
    count n p r = localCount n r.1 + localCount n e := by simp [count, h]

abbrev LocalDigon := Σ e : Edge A, Fin (localCount n e)

abbrev GlobalDigon := Σ r : (glue p).Edge, Fin (count n p r)

noncomputable def digonToGlobal (d : LocalDigon n) : GlobalDigon n p :=
  match hd : p.drop d.1 with
  | none => ⟨⟨d.1, hd⟩, ⟨d.2.1, by
      have hi := d.2.2
      change d.2.1 < localCount n d.1 + _
      omega⟩⟩
  | some r => ⟨⟨r, p.rep_kept d.1 r hd⟩,
      ⟨localCount n r + localCount n d.1 - 1 - d.2.1, by
        have hc := count_some n p ⟨r, p.rep_kept d.1 r hd⟩ d.1
          (p.partner_eq_some_iff.mpr hd)
        change count n p ⟨r, _⟩ = localCount n r + localCount n d.1 at hc
        have hi := d.2.2
        omega⟩⟩

noncomputable def digonToLocal (d : GlobalDigon n p) : LocalDigon n :=
  if h : d.2.1 < localCount n d.1.1 then ⟨d.1.1, ⟨d.2.1, h⟩⟩
  else match hp : p.partner d.1.1 with
    | none => False.elim (by
        have hi := d.2.2
        have hc := count_none n p d.1 hp
        omega)
    | some e => ⟨e, ⟨count n p d.1 - 1 - d.2.1, by
        have hi := d.2.2
        have hc := count_some n p d.1 e hp
        omega⟩⟩

theorem digonToLocal_toGlobal (d : LocalDigon n) :
    digonToLocal n p (digonToGlobal n p d) = d := by
  rcases d with ⟨e, i⟩
  unfold digonToGlobal
  split
  · rename_i hd
    unfold digonToLocal
    split
    · rfl
    · rename_i hn
      exact (hn i.2).elim
  · rename_i r hd
    have hp := p.partner_eq_some_iff.mpr hd
    have hi := i.2
    unfold digonToLocal
    split
    · rename_i hn
      change localCount n r + localCount n e - 1 - i.1 < localCount n r at hn
      omega
    · split
      · rename_i hn
        change p.partner r = none at hn
        rw [hp] at hn
        cases hn
      · rename_i f hf
        change p.partner r = some f at hf
        have hfe : f = e := Option.some.inj (hf.symm.trans hp)
        subst f
        congr 1
        apply Fin.ext
        change count n p ⟨r, _⟩ - 1 - (localCount n r + localCount n e - 1 - i.1) = i.1
        have hc := count_some n p ⟨r, p.rep_kept e r hd⟩ e hp
        change count n p ⟨r, _⟩ = localCount n r + localCount n e at hc
        omega

theorem digonToGlobal_toLocal (d : GlobalDigon n p) :
    digonToGlobal n p (digonToLocal n p d) = d := by
  rcases d with ⟨r, i⟩
  unfold digonToLocal
  split
  · rename_i hi
    unfold digonToGlobal
    split
    · rfl
    · rename_i e he
      change p.drop r.1 = some e at he
      have hk : p.drop r.1 = none := r.2
      rw [hk] at he
      cases he
  · rename_i hi
    change ¬ i.1 < localCount n r.1 at hi
    split
    · rename_i hp
      change p.partner r.1 = none at hp
      have hc := count_none n p r hp
      have hlt := i.2
      omega
    · rename_i e hp
      have hd := p.partner_eq_some_iff.mp hp
      have hlt := i.2
      have hc := count_some n p r e hp
      unfold digonToGlobal
      split
      · rename_i hn
        change p.drop e = none at hn
        rw [hd] at hn
        cases hn
      · rename_i r' hr'
        change p.drop e = some r' at hr'
        have heq : r' = r.1 := Option.some.inj (hr'.symm.trans hd)
        subst r'
        congr 1
        apply Fin.ext
        change localCount n r.1 + localCount n e - 1 - (count n p r - 1 - i.1) = i.1
        omega

noncomputable def digonEquiv : LocalDigon n ≃ GlobalDigon n p where
  toFun := digonToGlobal n p
  invFun := digonToLocal n p
  left_inv := digonToLocal_toGlobal n p
  right_inv := digonToGlobal_toLocal n p

end KempeClawFree.AddedColours.Adding.SeriesGlue


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesNegator.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.MultipoleOperations.Multipole
  KempeClawFree.Negators.Negator

open scoped Classical

def negatorSeriesCount (k : ℕ) (e : (negator 3).Edge) : ℕ :=
  if e.1.2 = .c then 3 * (k - 3) else if e.1.2 = .d then k - 3 else 0

end KempeClawFree.AddedColours.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesCounts.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Adding

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Glue KempeClawFree.ProtectedGates.Gates
  KempeClawFree.Negators.Negator

def orLocalSeriesCount (k : ℕ) : ∀ i : OrIdx, (orFamily 3 i).Edge → ℕ
  | .inl _, e => negatorSeriesCount k e
  | .inr _, _ => 0

noncomputable def orSeriesCount (k : ℕ) : (orGate (le_refl 3)).Edge → ℕ :=
  SeriesGlue.count (orLocalSeriesCount k) (orPairs (le_refl 3)).toPairing

end KempeClawFree.AddedColours.Adding

namespace KempeClawFree.AddedColours.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.MultipoleOperations.Glue
  KempeClawFree.Negators.Negator KempeClawFree.ProtectedGates.Protected.Gates
  KempeClawFree.ProtectedNetworks.Protected.Network

open KempeClawFree.ProtectedSource

open KempeClawFree.AddedColours.Adding

def andLocalSeriesCount (k : ℕ) : ∀ i : AndIdx, (andFamily 3 i).Edge → ℕ
  | .inl _, e => negatorSeriesCount k e
  | .inr _, _ => 0

noncomputable def andSeriesCount (k : ℕ) : (andGate (le_refl 3)).Edge → ℕ :=
  KempeClawFree.AddedColours.Adding.SeriesGlue.count (andLocalSeriesCount k)
    (andPairs (le_refl 3)).toPairing

def andSlotSeriesCount (k : ℕ) : Slot → Bool → ℕ
  | 0, _ => 0
  | 1, false => 0
  | 1, true => 3 * (k - 3)
  | 2, false => 3 * (k - 3)
  | 2, true => k - 3

noncomputable def gateSeriesCount (k : ℕ) :
    (t : VertexType) → (gate (le_refl 3) t).Edge → ℕ
  | .and => andSeriesCount k
  | .or => orSeriesCount k

def slotSeriesCount (k : ℕ) : VertexType → Slot → Bool → ℕ
  | .and, j, b => andSlotSeriesCount k j b
  | .or, j, b => if orCoord j b then k - 3 else 3 * (k - 3)

noncomputable def networkLocalSeriesCount (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) :
    ∀ i : I.Idx, (I.comp (le_refl 3) i).Edge → ℕ
  | .inl (.inl z), e => gateSeriesCount k (I.X.vertexType z) e
  | .inl (.inr _), _ => 0
  | .inr _, e => negatorSeriesCount k e

noncomputable def seriesCount (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) :
    (I.network (le_refl 3)).Edge → ℕ :=
  KempeClawFree.AddedColours.Adding.SeriesGlue.count (networkLocalSeriesCount I k)
    (I.netPairs (le_refl 3)).toPairing

end KempeClawFree.AddedColours.Protected.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesPhysicalCounts.lean`. -/

open KempeClawFree.DigonSeries.Adding

namespace KempeClawFree.AddedColours.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.AddedColours.Adding
  KempeClawFree.MultipoleOperations.Glue KempeClawFree.ProtectedGates.Protected.Gates
  KempeClawFree.ProtectedNetworks.Protected.Network

open scoped Classical

def gateNegatorCount : VertexType → ℕ
  | .and => 2
  | .or => 3

noncomputable abbrev GatePhysicalDigon (k : ℕ) : VertexType → Type
  | .and => SeriesGlue.LocalDigon (andLocalSeriesCount k)
  | .or => SeriesGlue.LocalDigon (orLocalSeriesCount k)

noncomputable abbrev ComponentPhysicalDigon (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) : I.Idx → Type
  | .inl (.inl z) => GatePhysicalDigon k (I.X.vertexType z)
  | .inl (.inr _) => SeriesExpansion.Digon (KempeClawFree.ProtectedGates.Gates.triangle 3) (fun _ => 0)
  | .inr _ => SeriesExpansion.Digon (KempeClawFree.Negators.Negator.negator 3) (negatorSeriesCount k)

noncomputable abbrev PhysicalDigon (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) : Type :=
  Σ i : I.Idx, ComponentPhysicalDigon I k i

noncomputable def componentPhysicalDigonEquiv (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) :
    ∀ i, ComponentPhysicalDigon I k i ≃
      SeriesExpansion.Digon (I.comp (le_refl 3) i) (networkLocalSeriesCount I k i)
  | .inl (.inl z) => by
      change GatePhysicalDigon k (I.X.vertexType z) ≃
        SeriesExpansion.Digon (gate (le_refl 3) (I.X.vertexType z))
          (gateSeriesCount k (I.X.vertexType z))
      cases h : I.X.vertexType z
      · exact SeriesGlue.digonEquiv (andLocalSeriesCount k) (andPairs (le_refl 3)).toPairing
      · exact SeriesGlue.digonEquiv (orLocalSeriesCount k)
          (KempeClawFree.ProtectedGates.Gates.orPairs (le_refl 3)).toPairing
  | .inl (.inr _) => Equiv.refl _
  | .inr _ => Equiv.refl _

noncomputable instance componentPhysicalDigonFintype (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ)
    (i : I.Idx) : Fintype (ComponentPhysicalDigon I k i) :=
  Fintype.ofEquiv _ (componentPhysicalDigonEquiv I k i).symm

noncomputable def physicalDigonEquiv (I : KempeClawFree.ProtectedNetworks.Protected.Network.Input) (k : ℕ) :
    PhysicalDigon I k ≃ SeriesExpansion.Digon (I.network (le_refl 3)) (seriesCount I k) :=
  (Equiv.sigmaCongrRight (componentPhysicalDigonEquiv I k)).trans
    ((Equiv.sigmaAssoc (fun i e => Fin (networkLocalSeriesCount I k i e))).symm.trans
      (SeriesGlue.digonEquiv (networkLocalSeriesCount I k)
        (I.netPairs (le_refl 3)).toPairing))

end KempeClawFree.AddedColours.Protected.Adding

/- Definitions used in `KempeClawFreeProofs/Protected/AddingInterface.lean`. -/

namespace KempeClawFree.AddedColours

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic
open KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.Negators.Negator KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.DigonSeries.Adding
open scoped Classical

/-- The data of a `DigonCover`, without the proofs of its properties. -/
structure RawCoverData (F' F : Multipole) where
  IsAdded : F'.Edge → Prop
  addedColour : F'.Edge → ℕ
  overEdge : F'.Edge → F.Edge
  IsParallel : F'.Edge → Prop
  IsFirst : F'.Edge → Prop
  vertex : F'.Vertex → F.Vertex ⊕ F.Edge

/-- The data of the cover `D` are `R`. -/
def Matches {F' F : Multipole} {k : ℕ}
    (D : DigonCover F' F k) (R : RawCoverData F' F) : Prop :=
  D.IsAdded = R.IsAdded ∧ D.addedColour = R.addedColour ∧
  D.overEdge = R.overEdge ∧ D.IsParallel = R.IsParallel ∧
  D.IsFirst = R.IsFirst ∧ D.vertex = R.vertex

def negatorData (k : ℕ) : RawCoverData (negator k) (negator 3) where
  IsAdded := Adding.IsAdded
  addedColour := Adding.addedColour
  overEdge e := Adding.clsEdge3 (Adding.overCls e.1.1 e.1.2)
  IsParallel e := Adding.isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)
  IsFirst e := e.2.val = 0
  vertex := Adding.negVertex

def starData (k : ℕ) : RawCoverData
    (KempeClawFree.ProtectedGates.Gates.star k) (KempeClawFree.ProtectedGates.Gates.star 3) where
  IsAdded := Adding.starAdded
  addedColour := Adding.starColour
  overEdge := Adding.starOver
  IsParallel _ := False
  IsFirst _ := False
  vertex _ := .inl ()

def triangleData (k : ℕ) : RawCoverData
    (KempeClawFree.ProtectedGates.Gates.triangle k) (KempeClawFree.ProtectedGates.Gates.triangle 3) where
  IsAdded := Adding.triAdded
  addedColour := Adding.triColour
  overEdge := Adding.triOver
  IsParallel _ := False
  IsFirst _ := False
  vertex v := .inl v

/-- Gluing reads each kept edge through its representative in the component family. -/
noncomputable def glueData {ι : Type} [Fintype ι] {A' A : ι → Multipole}
    (R : ∀ i, RawCoverData (A' i) (A i)) (p' : Pairing A') (p : Pairing A) :
    RawCoverData (glue p') (glue p) where
  IsAdded e := (R e.val.1).IsAdded e.val.2
  addedColour e := (R e.val.1).addedColour e.val.2
  overEdge e := (p.emb e.val.1).emap ((R e.val.1).overEdge e.val.2)
  IsParallel e := (R e.val.1).IsParallel e.val.2
  IsFirst e := (R e.val.1).IsFirst e.val.2
  vertex v := Sum.map (p.emb v.1).vmap (p.emb v.1).emap ((R v.1).vertex v.2)

def orLocalData (k : ℕ) : ∀ i : KempeClawFree.ProtectedGates.Gates.OrIdx,
    RawCoverData (KempeClawFree.ProtectedGates.Gates.orFamily k i)
      (KempeClawFree.ProtectedGates.Gates.orFamily 3 i)
  | .inl _ => negatorData k
  | .inr _ => starData k

noncomputable def orData {k : ℕ} (hk : 3 ≤ k) : RawCoverData
    (KempeClawFree.ProtectedGates.Gates.orGate hk)
    (KempeClawFree.ProtectedGates.Gates.orGate (le_refl 3)) :=
  glueData (orLocalData k) (KempeClawFree.ProtectedGates.Gates.orPairs hk).toPairing
    (KempeClawFree.ProtectedGates.Gates.orPairs (le_refl 3)).toPairing

def andLocalData (k : ℕ) : ∀ i : KempeClawFree.ProtectedGates.Protected.Gates.AndIdx,
    RawCoverData (KempeClawFree.ProtectedGates.Protected.Gates.andFamily k i)
      (KempeClawFree.ProtectedGates.Protected.Gates.andFamily 3 i)
  | .inl _ => negatorData k
  | .inr _ => starData k

noncomputable def andData {k : ℕ} (hk : 3 ≤ k) : RawCoverData
    (KempeClawFree.ProtectedGates.Protected.Gates.andGate hk)
    (KempeClawFree.ProtectedGates.Protected.Gates.andGate (le_refl 3)) :=
  glueData (andLocalData k) (KempeClawFree.ProtectedGates.Protected.Gates.andPairs hk).toPairing
    (KempeClawFree.ProtectedGates.Protected.Gates.andPairs (le_refl 3)).toPairing

noncomputable def gateData {k : ℕ} (hk : 3 ≤ k) : ∀ t : VertexType,
    RawCoverData (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t)
      (KempeClawFree.ProtectedGates.Protected.Gates.gate (le_refl 3) t)
  | .and => andData hk
  | .or => orData hk

noncomputable def networkLocalData (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    ∀ i : I.Idx, RawCoverData (I.comp hk i) (I.comp (le_refl 3) i)
  | .inl (.inl z) => gateData hk (I.X.vertexType z)
  | .inl (.inr _) => triangleData k
  | .inr _ => negatorData k

noncomputable def networkData (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    RawCoverData (I.network hk) (I.network (le_refl 3)) :=
  glueData (networkLocalData I hk) (I.netPairs hk).toPairing
    (I.netPairs (le_refl 3)).toPairing

/-- The lift of the coloring `c` by the data `R`. The added color is taken modulo `k`, so that the
lift is defined for all data; it is below `k` when `R` are the data of a `DigonCover`. -/
noncomputable def rawLift {F' F : Multipole} {k : ℕ} (R : RawCoverData F' F)
    (hk : 3 ≤ k) (c : F.Edge → Fin 3) (e : F'.Edge) : Fin k :=
  if R.IsAdded e then ⟨R.addedColour e % k, Nat.mod_lt _ (by omega)⟩
  else if R.IsParallel e then
    (if R.IsFirst e then (otherTwoD (c (R.overEdge e))).1
      else (otherTwoD (c (R.overEdge e))).2).castLE hk
  else (c (R.overEdge e)).castLE hk

noncomputable def rawHat (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) : (I.network hk).Edge → Fin k :=
  rawLift (networkData I hk) hk (KempeClawFree.CanonicalColourings.Protected.Three.canonical I (le_refl 3) τ x)

noncomputable def rawLiftChain {F' F : Multipole} {k : ℕ} (R : RawCoverData F' F)
    (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) (Y : Set F.Edge) : Set F'.Edge :=
  {e | ¬ R.IsAdded e ∧ R.overEdge e ∈ Y ∧
    (rawLift R hk c e = a.castLE hk ∨ rawLift R hk c e = b.castLE hk)}

/-- The negators of the network: those of the gates and those of the wires. -/
abbrev NegatorOccurrence (I : Input) : Type :=
  (Σ z : I.X.V, Fin (Protected.Adding.gateNegatorCount (I.X.vertexType z))) ⊕
    (Σ f : I.X.E, Fin (I.wireLength f))

noncomputable def gateNegatorEmbedding {k : ℕ} (hk : 3 ≤ k) :
    (t : VertexType) → Fin (Protected.Adding.gateNegatorCount t) →
      Embedding (negator k) (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t)
  | .and, i => KempeClawFree.ProtectedGates.Protected.Gates.andNegEmb hk i
  | .or, i => KempeClawFree.ProtectedGates.Gates.orNegEmb hk i

noncomputable def occurrenceEmbedding (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    NegatorOccurrence I → Embedding (negator k) (I.network hk)
  | .inl ⟨z, i⟩ => (I.gateEmb hk z).comp (gateNegatorEmbedding hk (I.X.vertexType z) i)
  | .inr ⟨f, i⟩ => I.wireEmb hk f i

/-- The four connector edges and the residual edge belonging to the first component. -/
def IsNegatorInterface {k : ℕ} (hk : 3 ≤ k) (e : (negator k).Edge) : Prop :=
  e = inputA hk ∨ e = inputB hk ∨ e = outputC hk ∨ e = outputD hk ∨
    ∃ m : Fin (k - 2), m.val = 0 ∧ e = residual m

end KempeClawFree.AddedColours
