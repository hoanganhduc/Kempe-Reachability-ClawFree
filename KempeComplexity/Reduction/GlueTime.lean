import KempeComplexity.Reduction.Network
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
# Polynomial time of flat gluing and of the flat network

The flat functions of `KempeComplexity.Reduction.Glue` and `KempeComplexity.Reduction.Network`
run in polynomial time on multi-tape Turing machines, all numbers in unary. The gadget tables are
fixed for a fixed number of colors, so they are parameters of the certificates.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

/-- Codes of lists of flat multipoles and of flat pairs. -/
abbrev encCsList : List (ℕ × List (ℕ × ℕ × Bool)) ↪ List Bool := encList encFM
abbrev encPs : List ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encList (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))

theorem computableInPolyTime_fOffset :
    ComputableInPolyTime (fun q : List (ℕ × List (ℕ × ℕ × Bool)) × ℕ => fOffset q.1 q.2)
      (encProd encCsList encUnary) encUnary := by
  unfold fOffset
  polytime

theorem computableInPolyTime_fKept :
    ComputableInPolyTime
      (fun q : List (ℕ × List (ℕ × ℕ × Bool)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => fKept q.1 q.2)
      (encProd encCsList encPs) (encList (encProd encUnary encUnary)) := by
  unfold fKept
  polytime

/-- `fEnd` without a `match`: the pair naming `l` is looked up with `isSome` and `getD`. -/
def fEnd' (cs : List (ℕ × List (ℕ × ℕ × Bool))) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) (l : ℕ × ℕ) :
    ℕ × ℕ × Bool :=
  if (ps.find? fun p => p.2 == l).isSome then
    (fOffset cs l.1 + ((cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)).1,
      fOffset cs ((ps.find? fun p => p.2 == l).getD ((0, 0), (0, 0))).1.1 +
        ((cs.getD ((ps.find? fun p => p.2 == l).getD ((0, 0), (0, 0))).1.1 (0, [])).2.getD
          ((ps.find? fun p => p.2 == l).getD ((0, 0), (0, 0))).1.2 (0, 0, false)).1, true)
  else
    (fOffset cs l.1 + ((cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)).1,
      if ((cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)).2.2 then
        fOffset cs l.1 + ((cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)).2.1 else 0,
      ((cs.getD l.1 (0, [])).2.getD l.2 (0, 0, false)).2.2)

theorem fEnd_eq_fEnd' : fEnd = fEnd' := by
  funext cs ps l
  unfold fEnd fEnd'
  cases h : ps.find? (fun p => p.2 == l) <;> rfl

theorem computableInPolyTime_fEnd :
    ComputableInPolyTime
      (fun q : (List (ℕ × List (ℕ × ℕ × Bool)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        fEnd q.1.1 q.1.2 q.2)
      (encProd (encProd encCsList encPs) (encProd encUnary encUnary))
      (encProd encUnary (encProd encUnary encBool)) := by
  have := computableInPolyTime_fOffset
  rw [fEnd_eq_fEnd']
  unfold fEnd'
  polytime

theorem computableInPolyTime_fGlue :
    ComputableInPolyTime
      (fun q : List (ℕ × List (ℕ × ℕ × Bool)) × List ((ℕ × ℕ) × (ℕ × ℕ)) => fGlue q.1 q.2)
      (encProd encCsList encPs) encFM := by
  have := computableInPolyTime_fKept
  have := computableInPolyTime_fEnd
  unfold fGlue
  polytime

/-! ## The flat network -/

/-- Codes of flat slotted sources. -/
abbrev encFS : FlatS ↪ List Bool :=
  encProd encUnary (encProd (encList (encProd encUnary encUnary)) (encProd (encList encBool)
    (encProd (encList encUnary) (encProd (encList (encProd encUnary encUnary))
      (encList (encList (encProd encUnary encBool)))))))

theorem computableInPolyTime_fEndV :
    ComputableInPolyTime (fun q : FlatS × ℕ × Bool => fEndV q.1 q.2.1 q.2.2)
      (encProd encFS (encProd encUnary encBool)) encUnary := by
  polytime [fEndV, FlatS.ends]

theorem computableInPolyTime_fEndSlot :
    ComputableInPolyTime (fun q : FlatS × ℕ × Bool => fEndSlot q.1 q.2.1 q.2.2)
      (encProd encFS (encProd encUnary encBool)) encUnary := by
  polytime [fEndSlot, FlatS.slots]

theorem computableInPolyTime_fKind :
    ComputableInPolyTime (fun q : FlatS × ℕ => fKind q.1 q.2) (encProd encFS encUnary) encBool := by
  polytime [fKind, FlatS.kinds]

theorem computableInPolyTime_fWl :
    ComputableInPolyTime (fun q : FlatS × ℕ => fWl q.1 q.2) (encProd encFS encUnary) encUnary := by
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fKind
  polytime [fWl, fPBit]

theorem computableInPolyTime_fWireOff :
    ComputableInPolyTime (fun q : FlatS × ℕ => fWireOff q.1 q.2) (encProd encFS encUnary)
      encUnary := by
  have := computableInPolyTime_fWl
  polytime [fWireOff, FlatS.n]

theorem computableInPolyTime_fComps (T : Tables) :
    ComputableInPolyTime (fComps T) encFS encCsList := by
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fWl
  polytime [fComps, FlatS.n, FlatS.ends]

/-- The slot-edge lookup of `fPairs`. -/
def fSlotIdx (T : Tables) (q : Bool × ℕ × ℕ) : ℕ :=
  ((if q.1 then T.slotOr else T.slotAnd).getD q.2.1 []).getD q.2.2 0

/-- The pendant-edge lookup of `fPairs`. -/
def fPendIdx (T : Tables) (q : ℕ × ℕ) : ℕ := (T.pendI.getD q.1 []).getD q.2 0

/-- The pairs inside the wire of edge `f`. -/
def fInnerPairs (T : Tables) (S : FlatS) (f : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range (fWl S f - 1)).flatMap fun i => [false, true].map fun b =>
    ((fWireOff S f + (i + 1), T.inI.getD (bi b) 0), (fWireOff S f + i, T.outI.getD (bi b) 0))

/-- The pairs joining the wire of edge `f` to the gates at its ends. -/
def fEndPairs (T : Tables) (S : FlatS) (f : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [false, true].flatMap fun e => [false, true].map fun b =>
    ((fWireOff S f + (if e then fWl S f - 1 else 0),
        if e then T.outI.getD (bi b) 0 else T.inI.getD (bi b) 0),
      (fEndV S f e, fSlotIdx T (fKind S (fEndV S f e), fEndSlot S f e, bi b)))

/-- The pairs joining the wire of edge `f` to the triangles at its ends. -/
def fResPairs (k : ℕ) (T : Tables) (S : FlatS) (f : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [false, true].flatMap fun e => (List.range (k - 2)).map fun m =>
    ((fWireOff S f + (if e then fWl S f - 1 else 0), T.resI.getD m 0),
      (S.n + fEndV S f e, fPendIdx T (fEndSlot S f e, m)))

theorem fPairs_eq (k : ℕ) (T : Tables) :
    fPairs k T = fun S => (List.range S.ends.length).flatMap fun f =>
      fInnerPairs T S f ++ (fEndPairs T S f ++ fResPairs k T S f) := rfl

theorem computableInPolyTime_fSlotIdx (T : Tables) :
    ComputableInPolyTime (fSlotIdx T) (encProd encBool (encProd encUnary encUnary)) encUnary := by
  polytime [fSlotIdx]

theorem computableInPolyTime_fPendIdx (T : Tables) :
    ComputableInPolyTime (fPendIdx T) (encProd encUnary encUnary) encUnary := by
  polytime [fPendIdx]

theorem computableInPolyTime_fInnerPairs (T : Tables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => fInnerPairs T q.1 q.2) (encProd encFS encUnary)
      encPs := by
  have := computableInPolyTime_fWl
  have := computableInPolyTime_fWireOff
  polytime [fInnerPairs, bi]

theorem computableInPolyTime_fEndPairs (T : Tables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => fEndPairs T q.1 q.2) (encProd encFS encUnary)
      encPs := by
  have := computableInPolyTime_fWl
  have := computableInPolyTime_fWireOff
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fSlotIdx T
  polytime [fEndPairs, bi]

theorem computableInPolyTime_fResPairs (k : ℕ) (T : Tables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => fResPairs k T q.1 q.2) (encProd encFS encUnary)
      encPs := by
  have := computableInPolyTime_fWl
  have := computableInPolyTime_fWireOff
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fPendIdx T
  polytime [fResPairs, FlatS.n]

theorem computableInPolyTime_fPairs (k : ℕ) (T : Tables) :
    ComputableInPolyTime (fPairs k T) encFS encPs := by
  have := computableInPolyTime_fInnerPairs T
  have := computableInPolyTime_fEndPairs T
  have := computableInPolyTime_fResPairs k T
  rw [fPairs_eq]
  polytime [FlatS.ends]

theorem computableInPolyTime_fNetwork (k : ℕ) (T : Tables) :
    ComputableInPolyTime (fNetwork k T) encFS encFM := by
  have := computableInPolyTime_fComps T
  have := computableInPolyTime_fPairs k T
  have := computableInPolyTime_fGlue
  polytime [fNetwork]

end KempeComplexity.Reduction
