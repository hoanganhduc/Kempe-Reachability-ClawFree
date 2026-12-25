import KempeComplexity.Reduction.Colours
import KempeComplexity.Reduction.GlueTime

/-!
# Polynomial time of the flat network colors

The flat colors of `KempeComplexity.Reduction.Colours` run in polynomial time on multi-tape
Turing machines, for fixed gadget and color tables.
-/

open Turing.MultiTapeTM Cslib.Encoding

namespace KempeComplexity.Reduction

/-- Codes of a flat source with a list of Tait colors and an orientation. -/
abbrev encSTX : FlatS × List ℕ × List Bool ↪ List Bool :=
  encProd encFS (encProd encCs (encList encBool))

theorem computableInPolyTime_fSlotAt :
    ComputableInPolyTime (fun q : FlatS × ℕ × ℕ => fSlotAt q.1 q.2.1 q.2.2)
      (encProd encFS (encProd encUnary encUnary)) (encProd encUnary encBool) := by
  polytime [fSlotAt, FlatS.slotAt]

theorem computableInPolyTime_fTau :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ × ℕ => fTau q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encFS encCs) (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fSlotAt
  polytime [fTau]

theorem computableInPolyTime_fLocalBit :
    ComputableInPolyTime (fun q : (FlatS × List Bool) × ℕ × ℕ => fLocalBit q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encFS (encList encBool)) (encProd encUnary encUnary)) encBool := by
  have := computableInPolyTime_fSlotAt
  polytime [fLocalBit]

theorem fStateCode_eq (S : FlatS) (x : List Bool) (v : ℕ) :
    fStateCode S x v = (if fLocalBit S x v 0 then 1 else 0) + (if fLocalBit S x v 1 then 2 else 0) +
      (if fLocalBit S x v 2 then 4 else 0) := by
  simp only [fStateCode, bi]
  split_ifs <;> rfl

theorem computableInPolyTime_fLocalBit_const (j : ℕ) :
    ComputableInPolyTime (fun q : (FlatS × List Bool) × ℕ => fLocalBit q.1.1 q.1.2 q.2 j)
      (encProd (encProd encFS (encList encBool)) encUnary) encBool := by
  have := computableInPolyTime_fSlotAt
  polytime [fLocalBit]

theorem computableInPolyTime_fStateCode :
    ComputableInPolyTime (fun q : (FlatS × List Bool) × ℕ => fStateCode q.1.1 q.1.2 q.2)
      (encProd (encProd encFS (encList encBool)) encUnary) encUnary := by
  have := computableInPolyTime_fLocalBit_const 0
  have := computableInPolyTime_fLocalBit_const 1
  have := computableInPolyTime_fLocalBit_const 2
  simp only [fStateCode_eq]
  polytime

theorem computableInPolyTime_fGamma :
    ComputableInPolyTime (fun q : Bool × ℕ => fGamma q.1 q.2) (encProd encBool encUnary)
      encUnary := by
  polytime [fGamma]

theorem computableInPolyTime_fFirst :
    ComputableInPolyTime (fun q : (FlatS × List ℕ) × ℕ × ℕ => fFirst q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encFS encCs) (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fTau
  have := computableInPolyTime_fGamma
  have := computableInPolyTime_fWl
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fKind
  polytime [fFirst]

theorem computableInPolyTime_fEqual :
    ComputableInPolyTime (fun q : (FlatS × List Bool) × ℕ × ℕ => fEqual q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encFS (encList encBool)) (encProd encUnary encUnary)) encBool := by
  have := computableInPolyTime_fLocalBit
  have := computableInPolyTime_fEndV
  have := computableInPolyTime_fEndSlot
  have := computableInPolyTime_fKind
  polytime [fEqual, fPBit]

theorem computableInPolyTime_fThird :
    ComputableInPolyTime (fun q : ℕ × ℕ => fThird q.1 q.2) (encProd encUnary encUnary)
      encUnary := by
  polytime [fThird]

theorem computableInPolyTime_fSecond :
    ComputableInPolyTime
      (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ => fSecond q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encProd encSTX (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fEqual
  have := computableInPolyTime_fFirst
  have := computableInPolyTime_fThird
  polytime [fSecond]

theorem computableInPolyTime_fCompInfo :
    ComputableInPolyTime fCompInfo encFS (encList (encProd encUnary (encProd encUnary encUnary))) := by
  have := computableInPolyTime_fWl
  polytime [fCompInfo, FlatS.n, FlatS.ends]

/-- The three branches of `fCanon`. -/
def fCanonGate (C : ColourTables) (S : FlatS) (τ : List ℕ) (x : List Bool) (z ol : ℕ) : ℕ :=
  fTau S τ z (((if fKind S z then C.sOr else C.sAnd).getD (fStateCode S x z) []).getD ol 0)

def fCanonTri (C : ColourTables) (S : FlatS) (τ : List ℕ) (z ol : ℕ) : ℕ :=
  fTau S τ z (C.tri3.getD ol 0)

def fCanonWire (C : ColourTables) (S : FlatS) (τ : List ℕ) (x : List Bool) (f i ol : ℕ) : ℕ :=
  (C.w3.getD (27 * fFirst S τ f i + 9 * fSecond S τ x f i + 3 * fFirst S τ f (i + 1) +
    fSecond S τ x f (i + 1)) []).getD ol 0

theorem fCanon_eq (C : ColourTables) (S : FlatS) (τ : List ℕ) (x : List Bool) (l : ℕ × ℕ) :
    fCanon C S τ x l =
      if ((fCompInfo S).getD l.1 (0, 0, 0)).1 = 0 then
        fCanonGate C S τ x ((fCompInfo S).getD l.1 (0, 0, 0)).2.1 l.2
      else if ((fCompInfo S).getD l.1 (0, 0, 0)).1 = 1 then
        fCanonTri C S τ ((fCompInfo S).getD l.1 (0, 0, 0)).2.1 l.2
      else fCanonWire C S τ x ((fCompInfo S).getD l.1 (0, 0, 0)).2.1
        ((fCompInfo S).getD l.1 (0, 0, 0)).2.2 l.2 := rfl

theorem computableInPolyTime_fCanonGate (C : ColourTables) :
    ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ =>
        fCanonGate C q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encProd encSTX (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fTau
  have := computableInPolyTime_fKind
  have := computableInPolyTime_fStateCode
  polytime [fCanonGate]

theorem computableInPolyTime_fCanonTri (C : ColourTables) :
    ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ =>
        fCanonTri C q.1.1 q.1.2.1 q.2.1 q.2.2)
      (encProd encSTX (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fTau
  polytime [fCanonTri]

/-- Codes of the arguments of `fCanonWire`. -/
abbrev encW : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encSTX (encProd encUnary (encProd encUnary encUnary))

/-- `fFirst` and `fSecond` on one tuple argument. -/
def fFirstT (q : (FlatS × List ℕ) × ℕ × ℕ) : ℕ := fFirst q.1.1 q.1.2 q.2.1 q.2.2

def fSecondT (q : (FlatS × List ℕ × List Bool) × ℕ × ℕ) : ℕ :=
  fSecond q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2

theorem computableInPolyTime_fFirstT :
    ComputableInPolyTime fFirstT (encProd (encProd encFS encCs) (encProd encUnary encUnary))
      encUnary := computableInPolyTime_fFirst

theorem computableInPolyTime_fSecondT :
    ComputableInPolyTime fSecondT (encProd encSTX (encProd encUnary encUnary)) encUnary :=
  computableInPolyTime_fSecond

/-- The index into the wire table of `fCanonWire`. -/
def fWireCode (q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ) : ℕ :=
  27 * fFirstT ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1)) + 9 * fSecondT (q.1, (q.2.1, q.2.2.1)) +
    3 * fFirstT ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1 + 1)) + fSecondT (q.1, (q.2.1, q.2.2.1 + 1))

theorem computableInPolyTime_fWireCode : ComputableInPolyTime fWireCode encW encUnary := by
  have hF := computableInPolyTime_fFirstT
  have hG := computableInPolyTime_fSecondT
  have h1 : ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ =>
      fFirstT ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1))) encW encUnary := by polytime
  have h2 : ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ =>
      fSecondT (q.1, (q.2.1, q.2.2.1))) encW encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ =>
      fFirstT ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1 + 1))) encW encUnary := by polytime
  have h4 : ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ =>
      fSecondT (q.1, (q.2.1, q.2.2.1 + 1))) encW encUnary := by polytime
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 27) h1)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) h2))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) h3)) h4

theorem computableInPolyTime_fCanonWire (C : ColourTables) :
    ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ × ℕ =>
        fCanonWire C q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2) encW encUnary := by
  have := computableInPolyTime_fWireCode
  show ComputableInPolyTime (fun q => (C.w3.getD (fWireCode q) []).getD q.2.2.2 0) encW encUnary
  polytime

theorem computableInPolyTime_fCanon (C : ColourTables) :
    ComputableInPolyTime (fun q : (FlatS × List ℕ × List Bool) × ℕ × ℕ =>
        fCanon C q.1.1 q.1.2.1 q.1.2.2 (q.2.1, q.2.2))
      (encProd encSTX (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_fCompInfo
  have := computableInPolyTime_fCanonGate C
  have := computableInPolyTime_fCanonTri C
  have := computableInPolyTime_fCanonWire C
  simp only [fCanon_eq]
  polytime

/-! ### Representatives and the color of a kept edge -/

/-- `fRep` without `Option.map`. -/
def fRep' (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) (l : ℕ × ℕ) : ℕ × ℕ :=
  if (ps.find? fun p => p.1 == l).isSome then
    ((ps.find? fun p => p.1 == l).getD ((0, 0), (0, 0))).2
  else l

theorem fRep_eq_fRep' : fRep = fRep' := by
  funext ps l
  unfold fRep fRep'
  cases ps.find? (fun p => p.1 == l) <;> rfl

theorem computableInPolyTime_fRep :
    ComputableInPolyTime (fun q : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => fRep q.1 q.2)
      (encProd encPs (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
  rw [fRep_eq_fRep']
  polytime [fRep']

theorem computableInPolyTime_fOther :
    ComputableInPolyTime (fun q : ℕ × Bool => fOther q.1 q.2) (encProd encUnary encBool)
      encUnary := by
  polytime [fOther]

/-- The selections of `fCover`, field by field. -/
def selAdded (C : ColourTables) (S : FlatS) (c : ℕ) : List Bool :=
  if c < S.n then (if fKind S c then C.cOr.added else C.cAnd.added)
  else if c < 2 * S.n then C.cTri.added else C.cNeg.added

def selAddedCol (C : ColourTables) (S : FlatS) (c : ℕ) : List ℕ :=
  if c < S.n then (if fKind S c then C.cOr.addedCol else C.cAnd.addedCol)
  else if c < 2 * S.n then C.cTri.addedCol else C.cNeg.addedCol

def selParallel (C : ColourTables) (S : FlatS) (c : ℕ) : List Bool :=
  if c < S.n then (if fKind S c then C.cOr.parallel else C.cAnd.parallel)
  else if c < 2 * S.n then C.cTri.parallel else C.cNeg.parallel

def selFirst (C : ColourTables) (S : FlatS) (c : ℕ) : List Bool :=
  if c < S.n then (if fKind S c then C.cOr.first else C.cAnd.first)
  else if c < 2 * S.n then C.cTri.first else C.cNeg.first

def selLower (C : ColourTables) (S : FlatS) (c : ℕ) : List ℕ :=
  if c < S.n then (if fKind S c then C.cOr.lower else C.cAnd.lower)
  else if c < 2 * S.n then C.cTri.lower else C.cNeg.lower

/-- `fCanon` on one tuple argument. -/
def fCanonT (C : ColourTables) (q : (FlatS × List ℕ × List Bool) × ℕ × ℕ) : ℕ :=
  fCanon C q.1.1 q.1.2.1 q.1.2.2 (q.2.1, q.2.2)

/-- `fRep` on one tuple argument. -/
def fRepT (q : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : ℕ × ℕ := fRep q.1 q.2

/-- `fColour` through the selections, on one tuple argument. -/
def fColourT (k : ℕ) (T3 : Tables) (C : ColourTables) (q : (FlatS × List ℕ × List Bool) × ℕ × ℕ) :
    ℕ :=
  if (selAdded C q.1.1 q.2.1).getD q.2.2 false then (selAddedCol C q.1.1 q.2.1).getD q.2.2 0 % k
  else if (selParallel C q.1.1 q.2.1).getD q.2.2 false then
    fOther (fCanonT C (q.1, fRepT (fPairs 3 T3 q.1.1, (q.2.1, (selLower C q.1.1 q.2.1).getD q.2.2 0))))
      ((selFirst C q.1.1 q.2.1).getD q.2.2 false)
  else fCanonT C (q.1, fRepT (fPairs 3 T3 q.1.1, (q.2.1, (selLower C q.1.1 q.2.1).getD q.2.2 0)))

theorem fColour_eq (k : ℕ) (T3 : Tables) (C : ColourTables) (S : FlatS) (τ : List ℕ)
    (x : List Bool) (l : ℕ × ℕ) : fColour k T3 C S τ x l = fColourT k T3 C ((S, τ, x), l) := by
  unfold fColour fColourT fCover selAdded selAddedCol selParallel selFirst selLower fCanonT fRepT
  split_ifs <;> rfl

theorem computableInPolyTime_selAdded (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => selAdded C q.1 q.2) (encProd encFS encUnary)
      (encList encBool) := by
  have := computableInPolyTime_fKind
  polytime [selAdded, FlatS.n]

theorem computableInPolyTime_selAddedCol (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => selAddedCol C q.1 q.2) (encProd encFS encUnary)
      encCs := by
  have := computableInPolyTime_fKind
  polytime [selAddedCol, FlatS.n]

theorem computableInPolyTime_selParallel (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => selParallel C q.1 q.2) (encProd encFS encUnary)
      (encList encBool) := by
  have := computableInPolyTime_fKind
  polytime [selParallel, FlatS.n]

theorem computableInPolyTime_selFirst (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => selFirst C q.1 q.2) (encProd encFS encUnary)
      (encList encBool) := by
  have := computableInPolyTime_fKind
  polytime [selFirst, FlatS.n]

theorem computableInPolyTime_selLower (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × ℕ => selLower C q.1 q.2) (encProd encFS encUnary)
      encCs := by
  have := computableInPolyTime_fKind
  polytime [selLower, FlatS.n]

theorem computableInPolyTime_fCanonT (C : ColourTables) :
    ComputableInPolyTime (fCanonT C) (encProd encSTX (encProd encUnary encUnary)) encUnary :=
  computableInPolyTime_fCanon C

theorem computableInPolyTime_fRepT :
    ComputableInPolyTime fRepT (encProd encPs (encProd encUnary encUnary))
      (encProd encUnary encUnary) := computableInPolyTime_fRep

theorem computableInPolyTime_fColourT (k : ℕ) (T3 : Tables) (C : ColourTables) :
    ComputableInPolyTime (fColourT k T3 C) (encProd encSTX (encProd encUnary encUnary)) encUnary := by
  have := computableInPolyTime_selAdded C
  have := computableInPolyTime_selAddedCol C
  have := computableInPolyTime_selParallel C
  have := computableInPolyTime_selFirst C
  have := computableInPolyTime_selLower C
  have := computableInPolyTime_fCanonT C
  have := computableInPolyTime_fRepT
  have := computableInPolyTime_fPairs 3 T3
  have := computableInPolyTime_fOther
  polytime [fColourT]

/-- `fKept` of the network, as a function of the flat source. -/
def fKeptNet (k : ℕ) (Tk : Tables) (S : FlatS) : List (ℕ × ℕ) := fKept (fComps Tk S) (fPairs k Tk S)

theorem computableInPolyTime_fKeptNet (k : ℕ) (Tk : Tables) :
    ComputableInPolyTime (fKeptNet k Tk) encFS (encList (encProd encUnary encUnary)) := by
  have hc := computableInPolyTime_fComps Tk
  have hp := computableInPolyTime_fPairs k Tk
  exact computableInPolyTime_fKept.comp (hc.prod hp)

theorem fNetworkColours_eq (k : ℕ) (Tk T3 : Tables) (C : ColourTables) (S : FlatS) (τ : List ℕ)
    (x : List Bool) :
    fNetworkColours k Tk T3 C S τ x = (fKeptNet k Tk S).map fun l => fColourT k T3 C ((S, τ, x), l) := by
  simp only [fNetworkColours, fKeptNet]
  congr 1
  funext l
  exact fColour_eq k T3 C S τ x l

theorem computableInPolyTime_fNetworkColours (k : ℕ) (Tk T3 : Tables) (C : ColourTables) :
    ComputableInPolyTime (fun q : FlatS × List ℕ × List Bool => fNetworkColours k Tk T3 C q.1 q.2.1 q.2.2)
      encSTX encCs := by
  have := computableInPolyTime_fKeptNet k Tk
  have := computableInPolyTime_fColourT k T3 C
  simp only [fNetworkColours_eq]
  polytime

end KempeComplexity.Reduction
