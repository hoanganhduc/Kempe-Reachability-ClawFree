import KempeComplexity.Reduction.Tait
import KempeComplexity.Reduction.ColoursTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append

/-!
# Polynomial time of the flat source preparation

The flat OR step (`fOR`, `fORx`) and the flat Tait step (`fTait`, `fTaitColours`, `fTaitX`) of
`KempeComplexity.Reduction.Source` and `KempeComplexity.Reduction.Tait` run in polynomial time on
multi-tape Turing machines, all numbers in unary. The OR gadget tables are fixed, so they are a
parameter of the certificates.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

/-! ## The OR step -/

theorem computableInPolyTime_fAndL : ComputableInPolyTime fAndL encFS (encList encUnary) := by
  have := computableInPolyTime_fKind
  polytime [fAndL, FlatS.n]

theorem computableInPolyTime_fOrL : ComputableInPolyTime fOrL encFS (encList encUnary) := by
  have := computableInPolyTime_fKind
  polytime [fOrL, FlatS.n]

/-- Codes of an old vertex with a slot and a port entry. -/
abbrev encOC : FlatS × ℕ × ℕ × (ℕ × ℕ) ↪ List Bool :=
  encProd encFS (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

/-- The new vertex of slot `j` of the OR gadget of old vertex `v` (part of `fOldInc`), with the
port entry given. -/
def fOrOff (r : FlatS × ℕ × ℕ × (ℕ × ℕ)) : ℕ :=
  (fAndL r.1).length + 13 * (fOrL r.1).idxOf r.2.1 + r.2.2.2.1

theorem computableInPolyTime_fOrOff : ComputableInPolyTime fOrOff encOC encUnary := by
  have hA := computableInPolyTime_fAndL
  have hO := computableInPolyTime_fOrL
  have h1 : ComputableInPolyTime (fun r : FlatS × ℕ × ℕ × (ℕ × ℕ) => (fAndL r.1).length) encOC
      encUnary := by polytime
  have h2 : ComputableInPolyTime (fun r : FlatS × ℕ × ℕ × (ℕ × ℕ) => (fOrL r.1).idxOf r.2.1) encOC
      encUnary := by polytime
  have h3 : ComputableInPolyTime (fun r : FlatS × ℕ × ℕ × (ℕ × ℕ) => r.2.2.2.1) encOC encUnary := by
    polytime
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' h1
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 13) h2)) h3

/-- `fOldInc` with the port entry given. -/
def fOldCell (r : FlatS × ℕ × ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
  if fKind r.1 r.2.1 then (fOrOff r, r.2.2.2.2) else ((fAndL r.1).idxOf r.2.1, r.2.2.1)

theorem computableInPolyTime_fOldCell : ComputableInPolyTime fOldCell encOC
    (encProd encUnary encUnary) := by
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fAndL
  have := computableInPolyTime_fOrOff
  polytime [fOldCell]

/-- `fOldInc` on one argument. -/
def fOldIncT (O : ORTables) (q : FlatS × ℕ × ℕ) : ℕ × ℕ := fOldInc O q.1 q.2.1 q.2.2

theorem fOldIncT_eq (O : ORTables) :
    fOldIncT O = fun q => fOldCell (q.1, q.2.1, q.2.2, O.port.getD q.2.2 (0, 0)) := rfl

theorem computableInPolyTime_fOldIncT (O : ORTables) :
    ComputableInPolyTime (fOldIncT O) (encProd encFS (encProd encUnary encUnary))
      (encProd encUnary encUnary) := by
  have := computableInPolyTime_fOldCell
  rw [fOldIncT_eq]
  polytime

/-- The incidences of the old edges after the OR step. -/
def fORIncA (O : ORTables) (S : FlatS) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range S.ends.length).map fun e =>
    (fOldIncT O (S, fEndV S e false, fEndSlot S e false), fOldIncT O (S, fEndV S e true, fEndSlot S e true))

theorem computableInPolyTime_fORIncA (O : ORTables) :
    ComputableInPolyTime (fORIncA O) encFS encPs := by
  have := computableInPolyTime_fOldIncT O
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  polytime [fORIncA, FlatS.ends]

/-- The incidences of the internal edges of OR gadget `o`, given the number `a` of AND vertices. -/
def fGad (O : ORTables) (q : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range 18).map fun e =>
    ((q.1 + 13 * q.2 + (O.inc0.getD e (0, 0)).1, (O.inc0.getD e (0, 0)).2),
      (q.1 + 13 * q.2 + (O.inc1.getD e (0, 0)).1, (O.inc1.getD e (0, 0)).2))

theorem computableInPolyTime_fGad (O : ORTables) :
    ComputableInPolyTime (fGad O) (encProd encUnary encUnary) encPs := by
  polytime [fGad]

theorem fORInc_eq (O : ORTables) :
    fORInc O = fun S => fORIncA O S ++
      (List.range (fOrL S).length).flatMap fun o => fGad O ((fAndL S).length, o) := rfl

theorem computableInPolyTime_fORInc (O : ORTables) :
    ComputableInPolyTime (fORInc O) encFS encPs := by
  have := computableInPolyTime_fORIncA O
  have := computableInPolyTime_fGad O
  have := computableInPolyTime_fAndL
  have := computableInPolyTime_fOrL
  rw [fORInc_eq]
  polytime

theorem computableInPolyTime_fORKinds (O : ORTables) :
    ComputableInPolyTime (fORKinds O) encFS (encList encBool) := by
  have := computableInPolyTime_fAndL
  have := computableInPolyTime_fOrL
  polytime [fORKinds]

/-- One slot of one vertex of the OR gadget of the `o`-th OR vertex, given the table cell. -/
def fORCell (r : FlatS × ℕ × (Bool × ℕ × Bool)) : ℕ × Bool :=
  if r.2.2.1 then (r.1.ends.length + 18 * r.2.1 + r.2.2.2.1, r.2.2.2.2)
  else fSlotAt r.1 ((fOrL r.1).getD r.2.1 0) r.2.2.2.1

theorem computableInPolyTime_fORCell :
    ComputableInPolyTime fORCell (encProd encFS (encProd encUnary (encProd encBool
      (encProd encUnary encBool)))) (encProd encUnary encBool) := by
  have := computableInPolyTime_fSlotAt
  have := computableInPolyTime_fOrL
  polytime [fORCell, FlatS.ends]

theorem fORSlotAt_eq (O : ORTables) :
    fORSlotAt O = fun S => (fAndL S).map (fun v => (List.range 3).map fun j => fSlotAt S v j) ++
      (List.range (fOrL S).length).flatMap fun o => (List.range 13).map fun q =>
        (List.range 3).map fun j => fORCell (S, o, (O.loc.getD q []).getD j (false, 0, false)) := rfl

theorem computableInPolyTime_fORSlotAt (O : ORTables) :
    ComputableInPolyTime (fORSlotAt O) encFS (encList (encList (encProd encUnary encBool))) := by
  have := computableInPolyTime_fAndL
  have := computableInPolyTime_fOrL
  have := computableInPolyTime_fSlotAt
  have := computableInPolyTime_fORCell
  rw [fORSlotAt_eq]
  polytime

/-- The number of vertices after the OR step. -/
def fORn (S : FlatS) : ℕ := (fAndL S).length + 13 * (fOrL S).length

theorem computableInPolyTime_fORn : ComputableInPolyTime fORn encFS encUnary := by
  have hA := computableInPolyTime_fAndL
  have hO := computableInPolyTime_fOrL
  have h1 : ComputableInPolyTime (fun S => (fAndL S).length) encFS encUnary := by polytime
  have h2 : ComputableInPolyTime (fun S => (fOrL S).length) encFS encUnary := by polytime
  exact ComputableInPolyTime.unary_add' h1
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 13) h2)

/-- The weight of an edge from the kinds and its first incidence. -/
def fWt (r : List Bool × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  if r.1.getD r.2.1.1 false then 1 else if r.2.1.2 = 0 then 1 else 0

theorem computableInPolyTime_fWt :
    ComputableInPolyTime fWt (encProd (encList encBool) (encProd (encProd encUnary encUnary)
      (encProd encUnary encUnary))) encUnary := by
  polytime [fWt]

theorem fOR_eq (O : ORTables) :
    fOR O = fun S => (fORn S, (fORInc O S).map (fun p => (p.1.1, p.2.1)), fORKinds O S,
      (fORInc O S).map (fun p => fWt (fORKinds O S, p)), (fORInc O S).map (fun p => (p.1.2, p.2.2)),
      fORSlotAt O S) := rfl

/-- **The flat OR step runs in polynomial time.** -/
theorem computableInPolyTime_fOR (O : ORTables) : ComputableInPolyTime (fOR O) encFS encFS := by
  have := computableInPolyTime_fORn
  have := computableInPolyTime_fORInc O
  have := computableInPolyTime_fORKinds O
  have := computableInPolyTime_fORSlotAt O
  have := computableInPolyTime_fWt
  rw [fOR_eq]
  polytime

/-- `fORRow` on one argument. -/
def fORRowT (O : ORTables) (q : (FlatS × List Bool) × ℕ) : List Bool := fORRow O q.1.1 q.1.2 q.2

theorem computableInPolyTime_fORRowT (O : ORTables) :
    ComputableInPolyTime (fORRowT O) (encProd (encProd encFS (encList encBool)) encUnary)
      (encList encBool) := by
  have := computableInPolyTime_fLocalBit_const 0
  have := computableInPolyTime_fLocalBit_const 2
  polytime [fORRowT, fORRow]

theorem fORx_eq (O : ORTables) :
    (fun q : FlatS × List Bool => fORx O q.1 q.2) =
      fun q => q.2 ++ (fOrL q.1).flatMap fun v => fORRowT O (q, v) := rfl

/-- **The flat lifted orientation of the OR step runs in polynomial time.** -/
theorem computableInPolyTime_fORx (O : ORTables) :
    ComputableInPolyTime (fun q : FlatS × List Bool => fORx O q.1 q.2)
      (encProd encFS (encList encBool)) (encList encBool) := by
  have := computableInPolyTime_fOrL
  have := computableInPolyTime_fORRowT O
  rw [fORx_eq]
  polytime

/-! ## The Tait step: greedy colors -/

theorem computableInPolyTime_fAvail :
    ComputableInPolyTime (fun q : ℕ × ℕ => fAvail q.1 q.2) (encProd encUnary encUnary) encUnary := by
  polytime [fAvail]

theorem fAvail_le (a b : ℕ) : fAvail a b ≤ 2 := by
  unfold fAvail
  split_ifs <;> omega

theorem computableInPolyTime_fOtherSlot : ComputableInPolyTime fOtherSlot encUnary encUnary := by
  polytime [fOtherSlot]

theorem computableInPolyTime_fNeighbour :
    ComputableInPolyTime (fun q : FlatS × ℕ × Bool => fNeighbour q.1 q.2.1 q.2.2)
      (encProd encFS (encProd encUnary encBool)) encUnary := by
  have := computableInPolyTime_fSlotAt
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fOtherSlot
  polytime [fNeighbour]

theorem fGreedyStep_le (S : FlatS) (acc : List ℕ) (e : ℕ) : fGreedyStep S acc e ≤ 2 := by
  unfold fGreedyStep
  split_ifs <;> simp [fAvail_le]

/-- **The greedy coloring runs in polynomial time.** -/
theorem computableInPolyTime_fGreedy : ComputableInPolyTime fGreedy encFS encCs := by
  have := computableInPolyTime_fNeighbour
  have := computableInPolyTime_fAvail
  have hstep : ComputableInPolyTime
      (fun p : (FlatS × List ℕ) × ℕ => p.1.2 ++ [fGreedyStep p.1.1 p.1.2 p.2])
      (encProd (encProd encFS encCs) encUnary) encCs := by
    polytime [fGreedyStep, FlatS.weights]
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (par := fun S => S)
    (list := fun S : FlatS => List.range S.ends.length) (init := fun _ => [])
    (step := fun S acc e => acc ++ [fGreedyStep S acc e]) ComputableInPolyTime.id'
    (by polytime [FlatS.ends]) (ComputableInPolyTime.const []) hstep (growth := fun _ => 5)
    (PolyBounded.const 5) (fun x state value _ => by
      show (encList encUnary (state ++ [fGreedyStep x state value])).length ≤
        (encList encUnary state).length + 5
      rw [length_encList_append_singleton]
      have := fGreedyStep_le x state value
      simp only [encUnary_apply, List.length_replicate]
      omega)

/-! ## The Tait step: colors at slots, ports and the pairing -/

/-- Codes of a flat source with a color list. -/
abbrev encSG : FlatS × List ℕ ↪ List Bool := encProd encFS encCs

theorem computableInPolyTime_fColourAt :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ × ℕ => fColourAt q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd encSG (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fAvail
  have := computableInPolyTime_fSlotAt
  polytime [fColourAt]

theorem computableInPolyTime_fIncColour :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ × Bool => fIncColour q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd encSG (encProd encUnary encBool)) encUnary := by
  have := computableInPolyTime_fColourAt
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  polytime [fIncColour]

theorem computableInPolyTime_fMismatch :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fMismatch q.1.1 q.1.2 q.2)
      (encProd encSG encUnary) encBool := by
  have := computableInPolyTime_fIncColour
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fIncColour q.1.1 q.1.2 q.2 false)
      (encProd encSG encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fIncColour q.1.1 q.1.2 q.2 true)
      (encProd encSG encUnary) encUnary := by polytime
  have hb := ComputableInPolyTime.unary_beq h1 h2
  show ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ =>
    !(fIncColour q.1.1 q.1.2 q.2 false == fIncColour q.1.1 q.1.2 q.2 true)) _ _
  polytime

theorem computableInPolyTime_fMis :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fMis q.1 q.2) encSG (encList encUnary) := by
  have := computableInPolyTime_fMismatch
  show ComputableInPolyTime (fun q : FlatS × List ℕ =>
    (List.range q.1.ends.length).filter fun e => fMismatch q.1 q.2 e) _ _
  polytime [FlatS.ends]

theorem computableInPolyTime_fPorts :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fPorts q.1 q.2) encSG
      (encList (encProd encUnary encBool)) := by
  have := computableInPolyTime_fMis
  polytime [fPorts]

theorem computableInPolyTime_fPortColour :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) => fPortColour q.1.1 q.1.2 q.2)
      (encProd encSG (encProd encUnary encBool)) encUnary := by
  have := computableInPolyTime_fIncColour
  polytime [fPortColour]

/-- The test of `fFibre`: whether a port has color `c`. -/
def fFibreP (r : ((FlatS × List ℕ) × ℕ) × (ℕ × Bool)) : Bool :=
  fPortColour r.1.1.1 r.1.1.2 r.2 == r.1.2

theorem computableInPolyTime_fFibreP :
    ComputableInPolyTime fFibreP (encProd (encProd encSG encUnary) (encProd encUnary encBool))
      encBool := by
  have hP := computableInPolyTime_fPortColour
  have h1 : ComputableInPolyTime (fun r : ((FlatS × List ℕ) × ℕ) × (ℕ × Bool) =>
      fPortColour r.1.1.1 r.1.1.2 r.2)
      (encProd (encProd encSG encUnary) (encProd encUnary encBool)) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun r : ((FlatS × List ℕ) × ℕ) × (ℕ × Bool) => r.1.2)
      (encProd (encProd encSG encUnary) (encProd encUnary encBool)) encUnary := by polytime
  exact ComputableInPolyTime.unary_beq h1 h2

theorem fFibre_eq' :
    (fun q : (FlatS × List ℕ) × ℕ => fFibre q.1.1 q.1.2 q.2) =
      fun q => (fPorts q.1.1 q.1.2).filter fun g => fFibreP (q, g) := rfl

theorem computableInPolyTime_fFibre :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fFibre q.1.1 q.1.2 q.2)
      (encProd encSG encUnary) (encList (encProd encUnary encBool)) := by
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fFibreP
  rw [fFibre_eq']
  polytime

theorem computableInPolyTime_fFibre_const (c : ℕ) :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fFibre q.1 q.2 c) encSG
      (encList (encProd encUnary encBool)) :=
  computableInPolyTime_fFibre.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const c))

theorem computableInPolyTime_fCores :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fCores q.1 q.2) encSG
      (encList (encProd encUnary encUnary)) := by
  have := computableInPolyTime_fFibre_const 0
  have := computableInPolyTime_fFibre_const 1
  have := computableInPolyTime_fFibre_const 2
  polytime [fCores]

/-- The rank of a port in its color fibre. -/
def fRank (q : (FlatS × List ℕ) × (ℕ × Bool)) : ℕ :=
  (fFibre q.1.1 q.1.2 (fPortColour q.1.1 q.1.2 q.2)).idxOf q.2

theorem computableInPolyTime_fRank :
    ComputableInPolyTime fRank (encProd encSG (encProd encUnary encBool)) encUnary := by
  have hF := computableInPolyTime_fFibre
  have hP := computableInPolyTime_fPortColour
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) =>
      fFibre q.1.1 q.1.2 (fPortColour q.1.1 q.1.2 q.2))
      (encProd encSG (encProd encUnary encBool)) (encList (encProd encUnary encBool)) :=
    hF.comp ((ComputableInPolyTime.fst encSG (encProd encUnary encBool)).prod hP)
  polytime [fRank]

theorem fEquiv_eq' :
    (fun q : (FlatS × List ℕ) × (ℕ × Bool) => fEquiv q.1.1 q.1.2 q.2) =
      fun q => ((fPortColour q.1.1 q.1.2 q.2, fRank q / 2), fRank q % 2 == 1) := rfl

theorem computableInPolyTime_fEquiv :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) => fEquiv q.1.1 q.1.2 q.2)
      (encProd encSG (encProd encUnary encBool))
      (encProd (encProd encUnary encUnary) encBool) := by
  have := computableInPolyTime_fRank
  have := computableInPolyTime_fPortColour
  rw [fEquiv_eq']
  polytime

theorem computableInPolyTime_fEquivSymm :
    ComputableInPolyTime
      (fun q : (FlatS × List ℕ) × ℕ × ℕ × Bool => fEquivSymm q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encSG (encProd encUnary (encProd encUnary encBool))) (encProd encUnary encBool) := by
  have := computableInPolyTime_fFibre
  polytime [fEquivSymm, bi]

/-! ## The Tait step: the new source -/

/-- Codes of a flat source with a color list and a port, and with a core and a number. -/
abbrev encSGP : (FlatS × List ℕ) × (ℕ × Bool) ↪ List Bool :=
  encProd encSG (encProd encUnary encBool)
abbrev encSGC : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ ↪ List Bool :=
  encProd encSG (encProd (encProd encUnary encUnary) encUnary)

def fVPortT (q : (FlatS × List ℕ) × (ℕ × Bool)) : ℕ := fVPort q.1.1 q.1.2 q.2
def fEPathT (q : (FlatS × List ℕ) × (ℕ × Bool)) : ℕ := fEPath q.1.1 q.1.2 q.2
def fEPortT (q : (FlatS × List ℕ) × (ℕ × Bool)) : ℕ := fEPort q.1.1 q.1.2 q.2
def fVCoreT (q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ) : ℕ := fVCore q.1.1 q.1.2 q.2.1 q.2.2
def fECoreT (q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ) : ℕ := fECore q.1.1 q.1.2 q.2.1 q.2.2

theorem computableInPolyTime_fVPortT : ComputableInPolyTime fVPortT encSGP encUnary := by
  have := computableInPolyTime_fPorts
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) => q.1.1.n) encSGP
      encUnary := by polytime [FlatS.n]
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) =>
      (fPorts q.1.1 q.1.2).idxOf q.2) encSGP encUnary := by polytime
  exact ComputableInPolyTime.unary_add' h1 h2

theorem computableInPolyTime_fEPathT : ComputableInPolyTime fEPathT encSGP encUnary := by
  have := computableInPolyTime_fPorts
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) => q.1.1.ends.length) encSGP
      encUnary := by polytime [FlatS.ends]
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) =>
      (fPorts q.1.1 q.1.2).idxOf q.2) encSGP encUnary := by polytime
  exact ComputableInPolyTime.unary_add' h1 h2

theorem computableInPolyTime_fEPortT : ComputableInPolyTime fEPortT encSGP encUnary := by
  have := computableInPolyTime_fPorts
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) => q.1.1.ends.length) encSGP
      encUnary := by polytime [FlatS.ends]
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) =>
      (fPorts q.1.1 q.1.2).length) encSGP encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × Bool) =>
      (fPorts q.1.1 q.1.2).idxOf q.2) encSGP encUnary := by polytime
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h1 h2) h3

theorem computableInPolyTime_fVCoreT : ComputableInPolyTime fVCoreT encSGC encUnary := by
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ => q.1.1.n) encSGC
      encUnary := by polytime [FlatS.n]
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ =>
      (fPorts q.1.1 q.1.2).length) encSGC encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ =>
      (fCores q.1.1 q.1.2).idxOf q.2.1) encSGC encUnary := by polytime
  have h4 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ => q.2.2) encSGC
      encUnary := by polytime
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' h1 h2)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) h3)) h4

theorem computableInPolyTime_fECoreT : ComputableInPolyTime fECoreT encSGC encUnary := by
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ => q.1.1.ends.length) encSGC
      encUnary := by polytime [FlatS.ends]
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ =>
      (fPorts q.1.1 q.1.2).length) encSGC encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ =>
      (fCores q.1.1 q.1.2).idxOf q.2.1) encSGC encUnary := by polytime
  have h4 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) × ℕ => q.2.2) encSGC
      encUnary := by polytime
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' h1
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h2))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) h3)) h4

/-- `fEquiv` and `fEquivSymm` on one argument. -/
def fEquivT (q : (FlatS × List ℕ) × (ℕ × Bool)) : (ℕ × ℕ) × Bool := fEquiv q.1.1 q.1.2 q.2
def fEquivSymmT (q : (FlatS × List ℕ) × ℕ × ℕ × Bool) : ℕ × Bool :=
  fEquivSymm q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2

/-- The slot of an old vertex after the Tait step. -/
def fTSlotOld (r : (FlatS × List ℕ) × ℕ × ℕ) : ℕ × Bool :=
  if fMismatch r.1.1 r.1.2 (fSlotAt r.1.1 r.2.1 r.2.2).1 then
    (if (fSlotAt r.1.1 r.2.1 r.2.2).2 then (fEPathT (r.1, ((fSlotAt r.1.1 r.2.1 r.2.2).1, true)), true)
      else ((fSlotAt r.1.1 r.2.1 r.2.2).1, false))
  else fSlotAt r.1.1 r.2.1 r.2.2

theorem computableInPolyTime_fTSlotOld :
    ComputableInPolyTime fTSlotOld (encProd encSG (encProd encUnary encUnary))
      (encProd encUnary encBool) := by
  have := computableInPolyTime_fMismatch
  have := computableInPolyTime_fSlotAt
  have := computableInPolyTime_fEPathT
  polytime [fTSlotOld]

theorem fTaitInc_eq :
    (fun q : FlatS × List ℕ => fTaitInc q.1 q.2) = fun q =>
      ((List.range q.1.ends.length).map fun e =>
        if fMismatch q.1 q.2 e then
          ((fEndV q.1 e false, fEndSlot q.1 e false), (fVPortT (q, (e, false)), 0))
        else ((fEndV q.1 e false, fEndSlot q.1 e false), (fEndV q.1 e true, fEndSlot q.1 e true))) ++
      ((fPorts q.1 q.2).map fun g =>
        if g.2 then ((fVPortT (q, (g.1, true)), 0), (fEndV q.1 g.1 true, fEndSlot q.1 g.1 true))
        else ((fVPortT (q, (g.1, false)), 1), (fVPortT (q, (g.1, true)), 1))) ++
      ((fPorts q.1 q.2).map fun g =>
        ((fVPortT (q, g), 2),
          (fVCoreT (q, (fEquivT (q, g)).1, if (fEquivT (q, g)).2 then 0 else 2), 0))) ++
      ((fCores q.1 q.2).flatMap fun c => qTab.map fun t =>
        ((fVCoreT (q, c, t.1.1), t.1.2), (fVCoreT (q, c, t.2.1), t.2.2))) := rfl

theorem computableInPolyTime_fTaitInc :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fTaitInc q.1 q.2) encSG encPs := by
  have := computableInPolyTime_fMismatch
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fVPortT
  have := computableInPolyTime_fVCoreT
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  have : ComputableInPolyTime fEquivT encSGP (encProd (encProd encUnary encUnary) encBool) :=
    computableInPolyTime_fEquiv
  rw [fTaitInc_eq]
  polytime [FlatS.ends]

theorem fTaitSlotAt_eq :
    (fun q : FlatS × List ℕ => fTaitSlotAt q.1 q.2) = fun q =>
      ((List.range q.1.n).map fun v => (List.range 3).map fun j => fTSlotOld (q, v, j)) ++
      ((fPorts q.1 q.2).map fun g =>
        [if g.2 then (fEPathT (q, (g.1, true)), false) else (g.1, true),
          (fEPathT (q, (g.1, false)), g.2), (fEPortT (q, g), false)]) ++
      ((fCores q.1 q.2).flatMap fun c =>
        [[(fEPortT (q, fEquivSymmT (q, c.1, c.2, true)), true), (fECoreT (q, c, 0), false),
            (fECoreT (q, c, 3), true)],
          [(fECoreT (q, c, 4), false), (fECoreT (q, c, 0), true), (fECoreT (q, c, 1), false)],
          [(fEPortT (q, fEquivSymmT (q, c.1, c.2, false)), true), (fECoreT (q, c, 2), false),
            (fECoreT (q, c, 1), true)],
          [(fECoreT (q, c, 4), true), (fECoreT (q, c, 2), true), (fECoreT (q, c, 3), false)]]) := rfl

theorem computableInPolyTime_fTaitSlotAt :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fTaitSlotAt q.1 q.2) encSG
      (encList (encList (encProd encUnary encBool))) := by
  have := computableInPolyTime_fTSlotOld
  have := computableInPolyTime_fEPathT
  have := computableInPolyTime_fEPortT
  have := computableInPolyTime_fECoreT
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  have : ComputableInPolyTime fEquivSymmT (encProd encSG (encProd encUnary (encProd encUnary encBool)))
      (encProd encUnary encBool) := computableInPolyTime_fEquivSymm
  rw [fTaitSlotAt_eq]
  polytime [FlatS.n]

theorem fTaitKinds_eq :
    (fun q : FlatS × List ℕ => fTaitKinds q.1 q.2) = fun q =>
      (List.range q.1.n).map (fun v => fKind q.1 v) ++ (fPorts q.1 q.2).map (fun _ => true) ++
        (fCores q.1 q.2).flatMap fun _ => [false, false, false, false] := rfl

theorem computableInPolyTime_fTaitKinds :
    ComputableInPolyTime (fun q : FlatS × List ℕ => fTaitKinds q.1 q.2) encSG (encList encBool) := by
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  rw [fTaitKinds_eq]
  polytime [FlatS.n]

/-- The number of vertices after the Tait step. -/
def fTaitN (q : FlatS × List ℕ) : ℕ :=
  q.1.n + (fPorts q.1 q.2).length + 4 * (fCores q.1 q.2).length

theorem computableInPolyTime_fTaitN : ComputableInPolyTime fTaitN encSG encUnary := by
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  have h1 : ComputableInPolyTime (fun q : FlatS × List ℕ => q.1.n) encSG encUnary := by
    polytime [FlatS.n]
  have h2 : ComputableInPolyTime (fun q : FlatS × List ℕ => (fPorts q.1 q.2).length) encSG
      encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : FlatS × List ℕ => (fCores q.1 q.2).length) encSG
      encUnary := by polytime
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h1 h2)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) h3)

/-- The Tait step from a flat source and its greedy colors. -/
def fTaitG (q : FlatS × List ℕ) : FlatS :=
  (fTaitN q, (fTaitInc q.1 q.2).map (fun p => (p.1.1, p.2.1)), fTaitKinds q.1 q.2,
    (fTaitInc q.1 q.2).map (fun p => fWt (fTaitKinds q.1 q.2, p)),
    (fTaitInc q.1 q.2).map (fun p => (p.1.2, p.2.2)), fTaitSlotAt q.1 q.2)

theorem computableInPolyTime_fTaitG : ComputableInPolyTime fTaitG encSG encFS := by
  have := computableInPolyTime_fTaitN
  have := computableInPolyTime_fTaitInc
  have := computableInPolyTime_fTaitKinds
  have := computableInPolyTime_fTaitSlotAt
  have := computableInPolyTime_fWt
  polytime [fTaitG]

theorem fTait_eq : fTait = fun S => fTaitG (S, fGreedy S) := rfl

/-- **The flat Tait step runs in polynomial time.** -/
theorem computableInPolyTime_fTait : ComputableInPolyTime fTait encFS encFS := by
  rw [fTait_eq]
  exact computableInPolyTime_fTaitG.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_fGreedy)

/-- The color of the path edge of the `false` side of a mismatched edge. -/
def fThirdT (q : (FlatS × List ℕ) × ℕ) : ℕ :=
  fAvail (fIncColour q.1.1 q.1.2 q.2 false) (fIncColour q.1.1 q.1.2 q.2 true)

theorem computableInPolyTime_fThirdT :
    ComputableInPolyTime fThirdT (encProd encSG encUnary) encUnary := by
  have := computableInPolyTime_fIncColour
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fIncColour q.1.1 q.1.2 q.2 false)
      (encProd encSG encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ => fIncColour q.1.1 q.1.2 q.2 true)
      (encProd encSG encUnary) encUnary := by polytime
  exact computableInPolyTime_fAvail.comp (h1.prod h2)

/-- The color of the port on the `true` side of a core. -/
def fCoreZ (q : (FlatS × List ℕ) × (ℕ × ℕ)) : ℕ :=
  fPortColour q.1.1 q.1.2 (fEquivSymm q.1.1 q.1.2 q.2.1 q.2.2 true)

theorem computableInPolyTime_fCoreZ :
    ComputableInPolyTime fCoreZ (encProd encSG (encProd encUnary encUnary)) encUnary := by
  have hE := computableInPolyTime_fEquivSymm
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ) × (ℕ × ℕ) =>
      fEquivSymm q.1.1 q.1.2 q.2.1 q.2.2 true) (encProd encSG (encProd encUnary encUnary))
      (encProd encUnary encBool) := by polytime
  exact computableInPolyTime_fPortColour.comp
    ((ComputableInPolyTime.fst encSG (encProd encUnary encUnary)).prod h1)

/-- The Tait coloring from a flat source and its greedy colors. -/
def fTaitColoursG (q : FlatS × List ℕ) : List ℕ :=
  ((List.range q.1.ends.length).map fun e => fIncColour q.1 q.2 e false) ++
  ((fPorts q.1 q.2).map fun g => if g.2 then fIncColour q.1 q.2 g.1 true else fThirdT (q, g.1)) ++
  ((fPorts q.1 q.2).map fun g => fPortColour q.1 q.2 g) ++
  ((fCores q.1 q.2).flatMap fun c =>
    [(fCoreZ (q, c) + 1) % 3, (fCoreZ (q, c) + 2) % 3, (fCoreZ (q, c) + 1) % 3,
      (fCoreZ (q, c) + 2) % 3, fCoreZ (q, c)])

theorem computableInPolyTime_fTaitColoursG : ComputableInPolyTime fTaitColoursG encSG encCs := by
  have := computableInPolyTime_fIncColour
  have := computableInPolyTime_fThirdT
  have := computableInPolyTime_fPortColour
  have := computableInPolyTime_fCoreZ
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  polytime [fTaitColoursG, FlatS.ends]

theorem fTaitColours_eq : fTaitColours = fun S => fTaitColoursG (S, fGreedy S) := rfl

/-- **The flat Tait coloring runs in polynomial time.** -/
theorem computableInPolyTime_fTaitColours : ComputableInPolyTime fTaitColours encFS encCs := by
  rw [fTaitColours_eq]
  exact computableInPolyTime_fTaitColoursG.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_fGreedy)

/-- The lifted orientation from a flat source, its greedy colors and an orientation. -/
def fTaitXG (q : (FlatS × List ℕ) × List Bool) : List Bool :=
  q.2 ++ (fPorts q.1.1 q.1.2).map (fun g => q.2.getD g.1 false) ++
    (fPorts q.1.1 q.1.2).map (fun _ => true) ++
    (fCores q.1.1 q.1.2).flatMap fun _ => [true, false, true, false, false]

theorem computableInPolyTime_fTaitXG :
    ComputableInPolyTime fTaitXG (encProd encSG (encList encBool)) (encList encBool) := by
  have := computableInPolyTime_fPorts
  have := computableInPolyTime_fCores
  polytime [fTaitXG]

theorem fTaitX_eq :
    (fun q : FlatS × List Bool => fTaitX q.1 q.2) = fun q => fTaitXG ((q.1, fGreedy q.1), q.2) := rfl

/-- **The flat lifted orientation of the Tait step runs in polynomial time.** -/
theorem computableInPolyTime_fTaitX :
    ComputableInPolyTime (fun q : FlatS × List Bool => fTaitX q.1 q.2)
      (encProd encFS (encList encBool)) (encList encBool) := by
  have := computableInPolyTime_fGreedy
  have hg : ComputableInPolyTime (fun q : FlatS × List Bool => ((q.1, fGreedy q.1), q.2))
      (encProd encFS (encList encBool)) (encProd encSG (encList encBool)) := by polytime
  rw [fTaitX_eq]
  exact computableInPolyTime_fTaitXG.comp hg

end KempeComplexity.Reduction
