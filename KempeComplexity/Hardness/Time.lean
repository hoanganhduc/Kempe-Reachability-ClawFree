import KempeComplexity.Hardness.QBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial time of the conversion

The conversion of an AND/OR NCL instance of cslib-frontier (binary numbers, `encAndOrNCL`) into a
flat slotted source with two orientations (unary numbers) runs in polynomial time. Numbers are read
in unary after capping them by the number of ports (`binary_min_unary'`); on valid instances the
caps change nothing.
-/

open Turing.MultiTapeTM Cslib.Encoding Cslib.Complexity Cslib.Complexity.NCL

namespace KempeComplexity.Hardness

open KempeComplexity.Reduction

/-! ## Reading an NCL instance -/

/-- The number of ports of an instance. -/
def portCount (I : AndOrNCL.Instance) : ℕ := (I.graph.vertices.flatMap Vertex.ports).length

/-- The port data of an instance, every number capped by the number of ports (weights by `3`). -/
def readPorts (I : AndOrNCL.Instance) : PortData :=
  I.graph.vertices.map fun v => v.ports.map fun p =>
    (min (portCount I) p.port.edge, p.port.dir, min 3 p.weight)

/-- The number of edges, capped by the number of ports. -/
def readM (I : AndOrNCL.Instance) : ℕ := min (portCount I) I.graph.edgeCount

/-- The seed: the vertex holding the port `(4, false)` (the output memory). -/
def seedOf (I : AndOrNCL.Instance) : ℕ := holder (readPorts I) 4 false

/-- **The conversion of an NCL instance**: the component of the output memory as a flat slotted
source, with the initial and target orientations. -/
def convert (I : AndOrNCL.Instance) : FlatS × List Bool × List Bool :=
  (fConv (readPorts I) (readM I) (seedOf I),
    fConvX (readPorts I) (readM I) (seedOf I) I.initial,
    fConvX (readPorts I) (readM I) (seedOf I) I.target)

/-- Codes of port data. -/
abbrev encPD : PortData ↪ List Bool := encList (encList (encProd encUnary (encProd encBool encUnary)))

theorem computableInPolyTime_portCount : ComputableInPolyTime portCount encAndOrNCL encUnary := by
  unfold portCount
  fun_prop

theorem computableInPolyTime_readPorts : ComputableInPolyTime readPorts encAndOrNCL encPD := by
  have := computableInPolyTime_portCount
  unfold readPorts
  fun_prop

theorem computableInPolyTime_readM : ComputableInPolyTime readM encAndOrNCL encUnary := by
  have := computableInPolyTime_portCount
  unfold readM
  fun_prop

/-! ## Ports -/

/-- `holds` on one argument. -/
def holdsT (q : PortData × ℕ × ℕ × Bool) : Bool := holds q.1 q.2.1 q.2.2.1 q.2.2.2

theorem computableInPolyTime_holdsT : ComputableInPolyTime holdsT
    (encProd encPD (encProd encUnary (encProd encUnary encBool))) encBool := by
  polytime [holdsT, holds]

/-- `holder` on one argument. -/
def holderT (q : PortData × ℕ × Bool) : ℕ := holder q.1 q.2.1 q.2.2

theorem holderT_eq : holderT = fun q =>
    ((List.range q.1.length).find? fun v => holdsT (q.1, v, q.2.1, q.2.2)).getD 0 := rfl

theorem computableInPolyTime_holderT : ComputableInPolyTime holderT
    (encProd encPD (encProd encUnary encBool)) encUnary := by
  have := computableInPolyTime_holdsT
  rw [holderT_eq]
  polytime

theorem computableInPolyTime_seedOf : ComputableInPolyTime seedOf encAndOrNCL encUnary := by
  have := computableInPolyTime_readPorts
  have := computableInPolyTime_holderT
  show ComputableInPolyTime (fun I => holderT (readPorts I, 4, false)) _ _
  polytime

/-! ## Slots and weights -/

def isOrVT (q : PortData × ℕ) : Bool := isOrV q.1 q.2

theorem computableInPolyTime_isOrVT : ComputableInPolyTime isOrVT (encProd encPD encUnary) encBool := by
  polytime [isOrVT, isOrV]

def slotPortsT (q : PortData × ℕ) : List (ℕ × Bool × ℕ) := slotPorts q.1 q.2

theorem slotPortsT_eq : slotPortsT = fun q => if isOrVT q then q.1.getD q.2 [] else
    (q.1.getD q.2 []).filter (fun p => p.2.2 == 2) ++ (q.1.getD q.2 []).filter (fun p => p.2.2 != 2) :=
  rfl

theorem computableInPolyTime_slotPortsT : ComputableInPolyTime slotPortsT (encProd encPD encUnary)
    (encList (encProd encUnary (encProd encBool encUnary))) := by
  have := computableInPolyTime_isOrVT
  rw [slotPortsT_eq]
  polytime

def slotOfT (q : PortData × ℕ × ℕ × Bool) : ℕ := slotOf q.1 q.2.1 q.2.2.1 q.2.2.2

theorem slotOfT_eq : slotOfT = fun q =>
    ((slotPortsT (q.1, q.2.1)).map fun p => (p.1, p.2.1)).idxOf (q.2.2.1, q.2.2.2) := rfl

theorem computableInPolyTime_slotOfT : ComputableInPolyTime slotOfT
    (encProd encPD (encProd encUnary (encProd encUnary encBool))) encUnary := by
  have := computableInPolyTime_slotPortsT
  rw [slotOfT_eq]
  polytime

def wtET (q : PortData × ℕ) : ℕ := wtE q.1 q.2

theorem wtET_eq : wtET = fun q =>
    ((slotPortsT (q.1, holderT (q.1, q.2, false))).getD
      (slotOfT (q.1, holderT (q.1, q.2, false), q.2, false)) (0, false, 0)).2.2 := rfl

theorem computableInPolyTime_wtET : ComputableInPolyTime wtET (encProd encPD encUnary) encUnary := by
  have := computableInPolyTime_slotPortsT
  have := computableInPolyTime_slotOfT
  have := computableInPolyTime_holderT
  rw [wtET_eq]
  polytime

/-! ## Marking -/

def nbrsT (q : PortData × ℕ) : List ℕ := nbrs q.1 q.2

theorem nbrsT_eq : nbrsT = fun q => (q.1.getD q.2 []).map fun p => holderT (q.1, p.1, !p.2.1) := rfl

theorem computableInPolyTime_nbrsT : ComputableInPolyTime nbrsT (encProd encPD encUnary)
    (encList encUnary) := by
  have := computableInPolyTime_holderT
  rw [nbrsT_eq]
  polytime

def markStepT (q : PortData × List Bool) : List Bool := markStep q.1 q.2

theorem markStepT_eq : markStepT = fun q => (List.range q.2.length).map fun v =>
    q.2.getD v false || (nbrsT (q.1, v)).any fun u => q.2.getD u false := rfl

theorem computableInPolyTime_markStepT : ComputableInPolyTime markStepT
    (encProd encPD (encList encBool)) (encList encBool) := by
  have := computableInPolyTime_nbrsT
  rw [markStepT_eq]
  polytime

def marksT (q : PortData × ℕ) : List Bool := marks q.1 q.2

theorem length_encList_bool (l : List Bool) : (encList encBool l).length = l.length * 3 := by
  rw [length_encList_of_forall encBool l (k := 1) (fun a _ => by simp [Cslib.Encoding.encBool_apply])]

theorem computableInPolyTime_marksT : ComputableInPolyTime marksT (encProd encPD encUnary)
    (encList encBool) := by
  have hstep : ComputableInPolyTime
      (fun p : (PortData × List Bool) × ℕ => markStep p.1.1 p.1.2)
      (encProd (encProd encPD (encList encBool)) encUnary) (encList encBool) :=
    computableInPolyTime_markStepT.comp (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.foldlWith_of_bounded_growth (par := fun q : PortData × ℕ => q.1)
    (list := fun q => List.range q.1.length) (init := fun q => marks0 q.1 q.2)
    (step := fun P M _ => markStep P M) (by polytime) (by polytime) (by polytime [marks0]) hstep
    (growth := fun _ => 0) (PolyBounded.const 0) (fun x state value _ => by
      show (encList encBool (markStep x.1 state)).length ≤ (encList encBool state).length + 0
      rw [length_encList_bool, length_encList_bool, length_markStep]
      omega)

/-! ## The conversion -/

def fVsT (q : PortData × ℕ) : List ℕ := fVs q.1 q.2

theorem fVsT_eq : fVsT = fun q => (List.range q.1.length).filter fun v =>
    (marksT q).getD v false := rfl

theorem computableInPolyTime_fVsT : ComputableInPolyTime fVsT (encProd encPD encUnary)
    (encList encUnary) := by
  have := computableInPolyTime_marksT
  rw [fVsT_eq]
  polytime

def fEsT (q : PortData × ℕ × ℕ) : List ℕ := fEs q.1 q.2.1 q.2.2

theorem fEsT_eq : fEsT = fun q => (List.range q.2.1).filter fun e =>
    (marksT (q.1, q.2.2)).getD (holderT (q.1, e, false)) false := rfl

theorem computableInPolyTime_fEsT : ComputableInPolyTime fEsT
    (encProd encPD (encProd encUnary encUnary)) (encList encUnary) := by
  have := computableInPolyTime_marksT
  have := computableInPolyTime_holderT
  rw [fEsT_eq]
  polytime

def fConvT (q : PortData × ℕ × ℕ) : FlatS := fConv q.1 q.2.1 q.2.2

theorem fConvT_eq : fConvT = fun q =>
    ((fVsT (q.1, q.2.2)).length,
      (fEsT q).map (fun e =>
        ((fVsT (q.1, q.2.2)).idxOf (holderT (q.1, e, false)),
          (fVsT (q.1, q.2.2)).idxOf (holderT (q.1, e, true)))),
      (fVsT (q.1, q.2.2)).map (fun v => isOrVT (q.1, v)),
      (fEsT q).map (fun e => wtET (q.1, e) - 1),
      (fEsT q).map (fun e =>
        (slotOfT (q.1, holderT (q.1, e, false), e, false), slotOfT (q.1, holderT (q.1, e, true), e, true))),
      (fVsT (q.1, q.2.2)).map (fun v => (slotPortsT (q.1, v)).map fun p => ((fEsT q).idxOf p.1, p.2.1))) :=
  rfl

theorem computableInPolyTime_fConvT : ComputableInPolyTime fConvT
    (encProd encPD (encProd encUnary encUnary)) encFS := by
  have := computableInPolyTime_fVsT
  have := computableInPolyTime_fEsT
  have := computableInPolyTime_holderT
  have := computableInPolyTime_isOrVT
  have := computableInPolyTime_wtET
  have := computableInPolyTime_slotOfT
  have := computableInPolyTime_slotPortsT
  rw [fConvT_eq]
  polytime

def fConvXT (q : (PortData × ℕ × ℕ) × List Bool) : List Bool := fConvX q.1.1 q.1.2.1 q.1.2.2 q.2

theorem fConvXT_eq : fConvXT = fun q => (fEsT q.1).map fun e => q.2.getD e false := rfl

theorem computableInPolyTime_fConvXT : ComputableInPolyTime fConvXT
    (encProd (encProd encPD (encProd encUnary encUnary)) (encList encBool)) (encList encBool) := by
  have := computableInPolyTime_fEsT
  rw [fConvXT_eq]
  polytime

theorem convert_eq : convert = fun I =>
    (fConvT (readPorts I, readM I, seedOf I),
      fConvXT ((readPorts I, readM I, seedOf I), I.initial),
      fConvXT ((readPorts I, readM I, seedOf I), I.target)) := rfl

/-- **The conversion runs in polynomial time.** -/
theorem computableInPolyTime_convert : ComputableInPolyTime convert encAndOrNCL encSXY := by
  have := computableInPolyTime_readPorts
  have := computableInPolyTime_readM
  have := computableInPolyTime_seedOf
  have := computableInPolyTime_fConvT
  have := computableInPolyTime_fConvXT
  rw [convert_eq]
  polytime

end KempeComplexity.Hardness
