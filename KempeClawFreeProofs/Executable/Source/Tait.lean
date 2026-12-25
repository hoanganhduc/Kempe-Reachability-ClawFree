import KempeClawFreeProofs.Executable.Source.Pairing
import KempeClawFreeProofs.Executable.Source.View
import KempeClawFreeProofs.Protected.Source.Choice.TaitShape

namespace KempeClawFreeProofs.Executable.SourceTait
open KempeClawFree.Executable
open KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic
open KempeClawFreeProofs.Protected.Source
open TaitChoice
open Tait (QVertex qPort qInc qUp)
open KempeClawFree.Executable.Target (Enumeration)

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)
local notation "G" => X.graph hX
local notation "χ" => SourceLight.properColouring X hX
local notation "P" => SourcePairing.pairing X hX hloop

local instance coreDec : DecidableEq (P).Core := fun a b =>
  if hc : a.1 = b.1 then
    if hv : a.2.val = b.2.val then isTrue (by
      rcases a with ⟨c,a⟩
      rcases b with ⟨d,b⟩
      dsimp only at hc hv
      subst d
      have hab : a = b := Fin.ext hv
      subst b
      rfl)
    else isFalse (fun h => hv (congrArg (fun p : (P).Core => p.2.val) h))
  else isFalse (fun h => hc (congrArg (fun p : (P).Core => p.1) h))


def inc (p : TEdge G χ P × Bool) : TVertex G χ P × Slot :=
  letI : DecidablePred (Mismatch G χ) := SourcePairing.mismatchDec X hX hloop
  match p with
  | (.inl e, b) =>
      if h : Mismatch G χ e then
        if b then (newV G χ P (⟨e, h⟩, false), 0)
        else (oldV G χ P ((G).endV e false), (G).endSlot e false)
      else (oldV G χ P ((G).endV e b), (G).endSlot e b)
  | (.inr (.inl (e, false)), b) => (newV G χ P (e, b), 1)
  | (.inr (.inl (e, true)), false) => (newV G χ P (e, true), 0)
  | (.inr (.inl (e, true)), true) => (oldV G χ P ((G).endV e.1 true), (G).endSlot e.1 true)
  | (.inr (.inr (.inl g)), false) => (newV G χ P g, 2)
  | (.inr (.inr (.inl g)), true) =>
      (coreV G χ P ((P).equiv g).1 (qPort ((P).equiv g).2), 0)
  | (.inr (.inr (.inr (c, i))), b) => (coreV G χ P c (qInc i b).1, (qInc i b).2)

def slotAt (p : TVertex G χ P × Slot) : TEdge G χ P × Bool :=
  letI : DecidablePred (Mismatch G χ) := SourcePairing.mismatchDec X hX hloop
  match p with
  | (.inl v, j) =>
      if h : Mismatch G χ ((G).edgeAt v j) then
        if (G).endAt v j then (pathE G χ P ⟨(G).edgeAt v j, h⟩ true, true)
        else (oldE G χ P ((G).edgeAt v j), false)
      else (oldE G χ P ((G).edgeAt v j), (G).endAt v j)
  | (.inr (.inl (e, false)), 0) => (oldE G χ P e.1, true)
  | (.inr (.inl (e, true)), 0) => (pathE G χ P e true, false)
  | (.inr (.inl (e, b)), 1) => (pathE G χ P e false, b)
  | (.inr (.inl g), 2) => (portE G χ P g, false)
  | (.inr (.inr (c, .L)), 0) => (portE G χ P ((P).equiv.symm (c, true)), true)
  | (.inr (.inr (c, .L)), 1) => (coreE G χ P c 0, false)
  | (.inr (.inr (c, .L)), 2) => (coreE G χ P c 3, true)
  | (.inr (.inr (c, .T)), 0) => (coreE G χ P c 4, false)
  | (.inr (.inr (c, .T)), 1) => (coreE G χ P c 0, true)
  | (.inr (.inr (c, .T)), 2) => (coreE G χ P c 1, false)
  | (.inr (.inr (c, .R)), 0) => (portE G χ P ((P).equiv.symm (c, false)), true)
  | (.inr (.inr (c, .R)), 1) => (coreE G χ P c 2, false)
  | (.inr (.inr (c, .R)), 2) => (coreE G χ P c 1, true)
  | (.inr (.inr (c, .B)), 0) => (coreE G χ P c 4, true)
  | (.inr (.inr (c, .B)), 1) => (coreE G χ P c 2, true)
  | (.inr (.inr (c, .B)), 2) => (coreE G χ P c 3, false)

def qVertices : Enumeration QVertex :=
  Enumeration.ofList [.L,.T,.R,.B] (by intro q; cases q <;> simp)

def cores : Enumeration (P).Core :=
  SourcePairing.coreEnumeration (SourcePairing.ports X hX hloop) (SourcePairing.colour X hX)

def vertices : Enumeration (TVertex G χ P) :=
  letI : DecidableEq (P).Core := coreDec X hX hloop
  (Enumeration.fin X.n).sum ((SourcePairing.ports X hX hloop).sum
    ((cores X hX hloop).prod qVertices))

def edges : Enumeration (TEdge G χ P) :=
  letI : DecidableEq (P).Core := coreDec X hX hloop
  (Enumeration.fin X.m).sum ((SourcePairing.ports X hX hloop).sum
    ((SourcePairing.ports X hX hloop).sum ((cores X hX hloop).prod (Enumeration.fin 5))))

def kind : TVertex G χ P → VertexType
  | .inl v => X.kind.get v
  | .inr (.inl _) => .or
  | .inr (.inr _) => .and

theorem inc_eq (p : TEdge G χ P × Bool) : inc X hX hloop p = (tGraph G χ P).incidence p := by
  rcases p with ⟨e,b⟩
  rcases e with e | (⟨e,s⟩ | (g | ⟨c,i⟩))
  · change inc X hX hloop (.inl e,b) = tIncFun G χ P (.inl e,b)
    by_cases h : Mismatch G χ e <;> cases b <;> simp [inc,tIncFun,h]
  · cases s <;> cases b <;> rfl
  · cases b <;> rfl
  · rfl

theorem slotAt_eq (p : TVertex G χ P × Slot) :
    slotAt X hX hloop p = (tGraph G χ P).incidence.symm p := by
  rcases p with ⟨v,j⟩
  rcases v with v | (⟨e,b⟩ | ⟨c,q⟩)
  · change slotAt X hX hloop (.inl v,j) = tIncInv G χ P (.inl v,j)
    by_cases h : Mismatch G χ ((G).edgeAt v j) <;>
      cases hb : (G).endAt v j <;> simp [slotAt,tIncInv,h,hb]
  · fin_cases j <;> cases b <;> rfl
  · cases q <;> fin_cases j <;> rfl

@[macro_inline] abbrev view : SourceView (tGraph G χ P) where
  vertices := vertices X hX hloop
  edges := edges X hX hloop
  kind := kind X hX hloop
  kind_eq v := by rcases v with v | (g | ⟨c,q⟩) <;> rfl
  inc := inc X hX hloop
  inc_eq := inc_eq X hX hloop
  slotAt := slotAt X hX hloop
  slotAt_eq := slotAt_eq X hX hloop


def coreColour (c : (P).Core) (i : Fin 5) : Colour :=
  let z := SourcePairing.colour X hX ((P).equiv.symm (c,true))
  match i with
  | 0 | 2 => z + 1
  | 1 | 3 => z + 2
  | 4 => z

def edgeColour : TEdge G χ P → Colour
  | .inl e => SourceLight.incColour X (e,false)
  | .inr (.inl (e,false)) => SourceLight.thirdColor
      (SourceLight.incColour X (e.1,false)) (SourceLight.incColour X (e.1,true))
  | .inr (.inl (e,true)) => SourceLight.incColour X (e.1,true)
  | .inr (.inr (.inl g)) => SourcePairing.colour X hX g
  | .inr (.inr (.inr (c,i))) => coreColour X hX hloop c i

theorem edgeColour_eq (e : TEdge G χ P) :
    edgeColour X hX hloop e = TaitChoice.edgeColour G χ P e := by
  rcases e with e | (⟨e,b⟩ | (g | ⟨c,i⟩))
  · exact SourceLight.incColour_eq X hX hloop (e,false)
  · cases b
    · have hne : SourceLight.incColour X (e.1,false) ≠ SourceLight.incColour X (e.1,true) := by
        rw [SourceLight.incColour_eq X hX hloop,SourceLight.incColour_eq X hX hloop]
        exact e.2
      change SourceLight.thirdColor _ _ = third _ _
      rw [SourceLight.thirdColor_eq_third _ _ hne,
        SourceLight.incColour_eq X hX hloop,SourceLight.incColour_eq X hX hloop]
    · exact SourceLight.incColour_eq X hX hloop (e.1,true)
  · exact SourcePairing.colour_eq X hX hloop g
  · have he := SourcePairing.colour_eq X hX hloop ((P).equiv.symm (c,true))
    fin_cases i <;> simpa [edgeColour,coreColour,TaitChoice.edgeColour,
      TaitChoice.coreColour,TaitChoice.PortPairing.colour] using
      (show _ = _ from congrArg (fun z : Colour => z) he)

private def mismatchKey (e : MismatchEdge G χ) : Nat := e.1.val

private theorem mismatchKey_injective : Function.Injective (mismatchKey X hX) :=
  Fin.val_injective.comp Subtype.val_injective

private def coreKey (c : (P).Core) : Colour × Nat := (c.1,c.2.val)

private theorem coreKey_injective : Function.Injective (coreKey X hX hloop) := by
  rintro ⟨c,a⟩ ⟨d,b⟩ h
  have hc : c = d := congrArg Prod.fst h
  subst d
  have hv : a.val = b.val := congrArg Prod.snd h
  have he : a = b := Fin.ext hv
  subst b
  rfl

private def vertexKey : TVertex G χ P → Nat ⊕ ((Nat × Bool) ⊕ ((Colour × Nat) × QVertex)) :=
  fun v => match v with
  | .inl v => .inl v.val
  | .inr (.inl (e,b)) => .inr (.inl (e.1.val,b))
  | .inr (.inr (c,q)) => .inr (.inr ((c.1,c.2.val),q))

private theorem vertexKey_injective : Function.Injective (vertexKey X hX hloop) := by
  have hk : vertexKey X hX hloop =
      Sum.map Fin.val (Sum.map (Prod.map (mismatchKey X hX) id)
        (Prod.map (coreKey X hX hloop) id)) := by
    funext v
    rcases v with v | (⟨e,b⟩ | ⟨c,q⟩) <;> rfl
  rw [hk]
  exact Fin.val_injective.sumMap
    (((mismatchKey_injective X hX).prodMap Function.injective_id).sumMap
      ((coreKey_injective X hX hloop).prodMap Function.injective_id))

private def edgeKey : TEdge G χ P →
    Nat ⊕ ((Nat × Bool) ⊕ ((Nat × Bool) ⊕ ((Colour × Nat) × Fin 5))) :=
  fun e => match e with
  | .inl e => .inl e.val
  | .inr (.inl (e,b)) => .inr (.inl (e.1.val,b))
  | .inr (.inr (.inl (e,b))) => .inr (.inr (.inl (e.1.val,b)))
  | .inr (.inr (.inr (c,i))) => .inr (.inr (.inr ((c.1,c.2.val),i)))

private theorem edgeKey_injective : Function.Injective (edgeKey X hX hloop) := by
  have hk : edgeKey X hX hloop =
      Sum.map Fin.val (Sum.map (Prod.map (mismatchKey X hX) id)
        (Sum.map (Prod.map (mismatchKey X hX) id) (Prod.map (coreKey X hX hloop) id))) := by
    funext e
    rcases e with e | (⟨e,b⟩ | (⟨e,b⟩ | ⟨c,i⟩)) <;> rfl
  rw [hk]
  exact Fin.val_injective.sumMap
    (((mismatchKey_injective X hX).prodMap Function.injective_id).sumMap
      (((mismatchKey_injective X hX).prodMap Function.injective_id).sumMap
        ((coreKey_injective X hX hloop).prodMap Function.injective_id)))

local instance vertexDec : DecidableEq (tGraph G χ P).V := fun a b =>
  if h : vertexKey X hX hloop a = vertexKey X hX hloop b then
    isTrue (vertexKey_injective X hX hloop h)
  else isFalse (fun he => h (congrArg (vertexKey X hX hloop) he))

local instance edgeDec : DecidableEq (tGraph G χ P).E := fun a b =>
  if h : edgeKey X hX hloop a = edgeKey X hX hloop b then
    isTrue (edgeKey_injective X hX hloop h)
  else isFalse (fun he => h (congrArg (edgeKey X hX hloop) he))

@[noinline] def data : SlottedSourceData :=
  let vs := vertices X hX hloop
  let es := edges X hX hloop
  @serializeSource (TVertex G χ P) (TEdge G χ P) (vertexDec X hX hloop) (edgeDec X hX hloop)
    vs es (kind X hX hloop) (inc X hX hloop) (slotAt X hX hloop)

theorem data_eq_view : data X hX hloop =
    @SourceView.data (tGraph G χ P) (vertexDec X hX hloop) (edgeDec X hX hloop)
      (view X hX hloop) := rfl

@[noinline] def compile : PreparedSourceData :=
  let es := edges X hX hloop
  let E := @Enumeration.equiv (TEdge G χ P) (edgeDec X hX hloop) es
  { source := data X hX hloop
    tait := Vector.ofFn fun e => edgeColour X hX hloop (E e) }

def encode (x : X.toGraphData.Orientation) :
    (compile X hX hloop).source.toGraphData.Orientation :=
  let es := edges X hX hloop
  let E := @Enumeration.equiv (TEdge G χ P) (edgeDec X hX hloop) es
  let lifted := TaitChoice.up G χ P x.get
  Vector.ofFn fun e => lifted (E e)

end KempeClawFreeProofs.Executable.SourceTait
