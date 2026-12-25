import KempeClawFree.AddedColours
import KempeClawFree.CanonicalColourings
import KempeClawFree.ConstraintLogic
import KempeClawFree.KempeChanges
import KempeClawFree.MultipoleOperations
import KempeClawFree.Multipoles
import KempeClawFree.ProtectedSource
import KempeClawFree.SourcePreprocessing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# The Reduction on Numbered Graphs

Graphs with numbered vertices and edges, parts of the preprocessing of the source graph (the
replacement of the OR vertices, the greedy coloring of the edges of weight 1 and the pairing of the
ports), and the tables of the target graph: the network, two joined copies of it, the bipartite
blocks and the line graph, with the coloring that encodes a configuration.
The Tait construction on numbered graphs and the whole preprocessing are defined in
`KempeClawFreeProofs/Executable/Source`. That these tables give the graphs and colorings of the
reduction is proved in `KempeClawFreeProofs/Executable`; the running time is treated in
`KempeComplexity/Reduction`.
-/

section ExecutablePart0

namespace KempeClawFree.Executable

structure GraphData where
  n : Nat
  m : Nat
  ends : Vector (Fin n × Fin n) m

structure SourceData extends GraphData where
  kind : Vector ConstraintLogic.VertexType n
  weight : Vector (Fin 2) m

structure MultipoleData where
  n : Nat
  m : Nat
  ends : Vector (Fin n × Option (Fin n)) m

abbrev GraphData.Assignment (G : GraphData) (k : Nat) := Vector (Fin k) G.n

abbrev GraphData.Orientation (G : GraphData) := Vector Bool G.m

def SourceData.edgeWeight (X : SourceData) (e : Fin X.m) : Nat :=
  1 + (X.weight.get e).val

end KempeClawFree.Executable

end ExecutablePart0

section ExecutablePart1

namespace KempeClawFree.Executable

structure SlottedSourceData extends SourceData where
  slots : Vector (Fin 3 × Fin 3) m
  slotAt : Vector (Vector (Fin m × Bool) 3) n

namespace SlottedSourceData

def incidence (X : SlottedSourceData) (p : Fin X.m × Bool) : Fin X.n × Fin 3 :=
  if p.2 then ((X.ends.get p.1).2, (X.slots.get p.1).2)
  else ((X.ends.get p.1).1, (X.slots.get p.1).1)

def incidenceInv (X : SlottedSourceData) (p : Fin X.n × Fin 3) : Fin X.m × Bool :=
  (X.slotAt.get p.1).get p.2

def Valid (X : SlottedSourceData) : Prop :=
  (∀ p, X.incidenceInv (X.incidence p) = p) ∧
  (∀ p, X.incidence (X.incidenceInv p) = p) ∧
  ∀ p, ProtectedSource.slotWeight (X.kind.get (X.incidence p).1)
    (X.incidence p).2 = X.toSourceData.edgeWeight p.1

abbrev graph (X : SlottedSourceData) (h : X.Valid) : ProtectedSource.Graph where
  V := Fin X.n
  E := Fin X.m
  vertexType := X.kind.get
  incidence := ⟨X.incidence, X.incidenceInv, h.1, h.2.1⟩
  weight_compatible e := (h.2.2 (e, false)).trans (h.2.2 (e, true)).symm

end SlottedSourceData

structure PreparedSourceData where
  source : SlottedSourceData
  tait : Vector (Fin 3) source.m

end KempeClawFree.Executable

end ExecutablePart1

section ExecutablePart2

namespace KempeClawFree.Executable.SourceLight

open KempeClawFree.ProtectedSource

def available (a b : Option Colour) : Colour :=
  if a != some 0 && b != some 0 then 0
  else if a != some 1 && b != some 1 then 1 else 2

def thirdColor (a b : Colour) : Colour := available (some a) (some b)

def otherSlot : Slot → Slot
  | 0 => 0
  | 1 => 2
  | 2 => 1

def neighbour (X : SlottedSourceData) (e : Fin X.m) (b : Bool) : Fin X.m :=
  let p := X.incidence (e,b)
  (X.incidenceInv (p.1,otherSlot p.2)).1

/-- Increasing edge identifiers determine the greedy ordering. Each light edge
consults its two local adjacency slots, including only previously colored edges. -/
def greedy (X : SlottedSourceData) (e : Fin X.m) : Colour :=
  if (X.weight.get e).val = 0 then
    let a := neighbour X e false
    let b := neighbour X e true
    available (if _h : a.val < e.val then some (greedy X a) else none)
      (if _h : b.val < e.val then some (greedy X b) else none)
  else 0
termination_by e.val

def colourAt (X : SlottedSourceData) (v : Fin X.n) (j : Slot) : Colour :=
  match X.kind.get v with
  | .or => j
  | .and =>
    if j = 0 then thirdColor (greedy X (X.incidenceInv (v,1)).1)
      (greedy X (X.incidenceInv (v,2)).1)
    else greedy X (X.incidenceInv (v,j)).1

def incColour (X : SlottedSourceData) (p : Fin X.m × Bool) : Colour :=
  let q := X.incidence p
  colourAt X q.1 q.2

def mismatch (X : SlottedSourceData) (e : Fin X.m) : Bool :=
  incColour X (e,false) != incColour X (e,true)

def portColour (X : SlottedSourceData) (p : Fin X.m × Bool) : Colour :=
  incColour X (p.1,!p.2)

end KempeClawFree.Executable.SourceLight

end ExecutablePart2

section ExecutablePart3

namespace KempeClawFree.Executable.Target

open KempeClawFree.Multipoles

abbrev multipole (F : MultipoleData) : Multipole where
  Vertex := Fin F.n
  Edge := Fin F.m
  ends := F.ends.get

abbrev graphMultipole (G : GraphData) : Multipole where
  Vertex := Fin G.n
  Edge := Fin G.m
  ends e := ((G.ends.get e).1, some (G.ends.get e).2)

def listVector {α : Type} (xs : List α) : Vector α xs.length :=
  ⟨xs.toArray, by simp⟩

@[simp] theorem listVector_get {α : Type} (xs : List α) (i : Fin xs.length) :
    (listVector xs).get i = xs.get i := by
  change xs.toArray[i.val] = xs[i.val]
  simp

def graphOfList (n : Nat) (es : List (Fin n × Fin n)) : GraphData where
  n := n
  m := es.length
  ends := listVector es

@[simp] theorem graphOfList_ends (n : Nat) (es : List (Fin n × Fin n))
    (e : Fin (graphOfList n es).m) : (graphOfList n es).ends.get e = es.get e :=
  listVector_get es e

/-- Buckets are filled in one traversal of increasing edge identifiers. -/
def incidence (G : GraphData) : Vector (List (Fin G.m)) G.n :=
  let rev := (List.finRange G.m).foldl (fun buckets e =>
    let p := G.ends.get e
    let buckets := buckets.set p.1 (e :: buckets.get p.1)
    if p.1 = p.2 then buckets else buckets.set p.2 (e :: buckets.get p.2))
    (Vector.replicate G.n [])
  rev.map List.reverse

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

def lineGraph (G : GraphData) : GraphData :=
  let buckets := incidence G
  graphOfList G.m ((List.finRange G.n).flatMap (fun v => pairs (buckets.get v)))

/-- Two internal copies are retained; a dangling pair has one representative. -/
def doubleTags (F : MultipoleData) : List (Fin 2 × Fin F.m) :=
  (List.finRange F.m).flatMap fun e =>
    match (F.ends.get e).2 with
    | none => [(0, e)]
    | some _ => [(0, e), (1, e)]

def copyVertex {n : Nat} (b : Fin 2) (v : Fin n) : Fin (2 * n) :=
  ⟨b.val * n + v.val, by
    calc b.val * n + v.val < b.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (b.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 * n := Nat.mul_le_mul_right _ b.isLt⟩

def doubleEnds (F : MultipoleData) (t : Fin 2 × Fin F.m) :
    Fin (2 * F.n) × Fin (2 * F.n) :=
  let p := F.ends.get t.2
  (copyVertex t.1 p.1,
    match p.2 with
    | none => copyVertex (1 - t.1) p.1
    | some v => copyVertex t.1 v)

def double (F : MultipoleData) : GraphData :=
  graphOfList (2 * F.n) ((doubleTags F).map (doubleEnds F))

def doubleColours (F : MultipoleData) {k : Nat} (c : Vector (Fin k) F.m) :
    Vector (Fin k) (double F).m :=
  let tags := listVector (doubleTags F)
  Vector.ofFn fun e => c.get (tags.get (Fin.cast (by simp [double, graphOfList]) e)).2

abbrev BlockTag (G : GraphData) (k : Nat) :=
  (Fin G.n × Fin k × Fin (k - 1)) ⊕ Fin G.m

def blockTags (G : GraphData) (k : Nat) : List (BlockTag G k) :=
  ((List.finRange G.n).flatMap fun v =>
    (List.finRange k).flatMap fun i =>
      (List.finRange (k - 1)).map fun j => Sum.inl (v, i, j)) ++
    (List.finRange G.m).map Sum.inr

def blockVertex {n k : Nat} (v : Fin n) (i : Fin (k + (k - 1))) :
    Fin (n * (k + (k - 1))) :=
  ⟨v.val * (k + (k - 1)) + i.val, by
    calc v.val * (k + (k - 1)) + i.val < v.val * (k + (k - 1)) + (k + (k - 1)) :=
      Nat.add_lt_add_left i.isLt _
    _ = (v.val + 1) * (k + (k - 1)) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * (k + (k - 1)) := Nat.mul_le_mul_right _ v.isLt⟩

def leftVertex {n k : Nat} (v : Fin n) (i : Fin k) : Fin (n * (k + (k - 1))) :=
  blockVertex v (Fin.castAdd (k - 1) i)

def rightVertex {n k : Nat} (v : Fin n) (j : Fin (k - 1)) :
    Fin (n * (k + (k - 1))) :=
  blockVertex v (Fin.natAdd k j)

def rank (G : GraphData) (buckets : Vector (List (Fin G.m)) G.n)
    (k : Nat) (hk : 0 < k) (v : Fin G.n) (e : Fin G.m) : Fin k :=
  ⟨(buckets.get v).idxOf e % k, Nat.mod_lt _ hk⟩

def blockEnds (G : GraphData) (k : Nat) (hk : 0 < k)
    (buckets : Vector (List (Fin G.m)) G.n) : BlockTag G k →
    Fin (G.n * (k + (k - 1))) × Fin (G.n * (k + (k - 1)))
  | .inl (v, i, j) => (leftVertex v i, rightVertex v j)
  | .inr e =>
    let p := G.ends.get e
    (leftVertex p.1 (rank G buckets k hk p.1 e),
      leftVertex p.2 (rank G buckets k hk p.2 e))

def blocks (G : GraphData) (k : Nat) (hk : 0 < k) : GraphData :=
  let buckets := incidence G
  graphOfList (G.n * (k + (k - 1)))
    ((blockTags G k).map (blockEnds G k hk buckets))

def blockColour (G : GraphData) (k : Nat) (hk : 0 < k)
    (buckets : Vector (List (Fin G.m)) G.n) (c : Vector (Fin k) G.m) :
    BlockTag G k → Fin k
  | .inl (v, i, j) =>
    match (buckets.get v)[(i.val + j.val + 1) % k]? with
    | some e => c.get e
    | none => ⟨0, hk⟩
  | .inr e => c.get e

def blockColours (G : GraphData) (k : Nat) (hk : 0 < k)
    (c : Vector (Fin k) G.m) : Vector (Fin k) (blocks G k hk).m :=
  let buckets := incidence G
  let tags := listVector (blockTags G k)
  Vector.ofFn fun e => blockColour G k hk buckets c
    (tags.get (Fin.cast (by simp [blocks, graphOfList]) e))

end KempeClawFree.Executable.Target

end ExecutablePart3

section ExecutablePart4

namespace KempeClawFree.Executable.Target

theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

structure Enumeration (α : Type) where
  values : List α
  nodup : values.Nodup
  complete : ∀ x, x ∈ values

namespace Enumeration

variable {α β : Type}

def equiv [DecidableEq α] (A : Enumeration α) : Fin A.values.length ≃ α :=
  List.Nodup.getEquivOfForallMemList A.values A.nodup A.complete

def ofList [DecidableEq α] (xs : List α) (h : ∀ x, x ∈ xs) : Enumeration α where
  values := xs.dedup
  nodup := List.nodup_dedup xs
  complete x := List.mem_dedup.mpr (h x)

@[instance_reducible] def fintype [DecidableEq α] (A : Enumeration α) : Fintype α where
  elems := A.values.toFinset
  complete x := List.mem_toFinset.mpr (A.complete x)

def fin (n : Nat) : Enumeration (Fin n) where
  values := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

def unit : Enumeration Unit := ofList [()] (by intro x; cases x; simp)

def bool : Enumeration Bool := ofList [false, true] (by intro x; cases x <;> simp)

def sum [DecidableEq α] [DecidableEq β] (A : Enumeration α) (B : Enumeration β) :
    Enumeration (α ⊕ β) :=
  ofList (A.values.map Sum.inl ++ B.values.map Sum.inr) (by
    intro x
    cases x with
    | inl x => simp [A.complete x]
    | inr x => simp [B.complete x])

def prod [DecidableEq α] [DecidableEq β] (A : Enumeration α) (B : Enumeration β) :
    Enumeration (α × β) :=
  ofList (A.values.flatMap fun a => B.values.map fun b => (a, b)) (by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a, A.complete a, List.mem_map.mpr ⟨b, B.complete b, rfl⟩⟩)

def sigma {β : α → Type} [DecidableEq α] [∀ a, DecidableEq (β a)]
    (A : Enumeration α) (B : ∀ a, Enumeration (β a)) : Enumeration (Sigma β) :=
  ofList (A.values.flatMap fun a => (B a).values.map (Sigma.mk a)) (by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a, A.complete a, List.mem_map.mpr ⟨b, (B a).complete b, rfl⟩⟩)

def subtype (A : Enumeration α) (p : α → Prop) [DecidablePred p] : Enumeration {x // p x} where
  values := (A.values.filter p).attach.map fun x => (⟨x.val, by simpa using (List.mem_filter.mp x.property).2⟩ : {x // p x})
  nodup := by
    apply List.Nodup.map
    · intro a b h
      exact Subtype.ext (congrArg (fun y : {x // p x} => y.val) h)
    · exact (A.nodup.filter p).attach
  complete x := by
    apply List.mem_map.mpr
    have hx : x.val ∈ A.values.filter p := List.mem_filter.mpr ⟨A.complete _, decide_eq_true x.property⟩
    exact ⟨⟨x.val, hx⟩, List.mem_attach _ _, rfl⟩

end Enumeration


def serializeMultipole {V E : Type} [DecidableEq V] [DecidableEq E]
    (vertices : Enumeration V) (edges : Enumeration E) (ends : E → V × Option V) : MultipoleData where
  n := vertices.values.length
  m := edges.values.length
  ends := Vector.ofFn fun i =>
    let p := ends (edges.equiv i)
    (vertices.equiv.symm p.1, p.2.map vertices.equiv.symm)

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole

/-- Tables carry their own enumeration and endpoint computation. -/
structure MultipoleView (F : Multipole) where
  vertices : Enumeration F.Vertex
  edges : Enumeration F.Edge
  ends : F.Edge → F.Vertex × Option F.Vertex
  ends_eq : ∀ e, ends e = F.ends e

namespace MultipoleView

variable {F : Multipole} [DecidableEq F.Vertex] [DecidableEq F.Edge]

@[macro_inline] abbrev data (D : MultipoleView F) : MultipoleData where
  n := D.vertices.values.length
  m := D.edges.values.length
  ends := Vector.ofFn fun i =>
    let p := D.ends (D.edges.equiv i)
    (D.vertices.equiv.symm p.1, p.2.map D.vertices.equiv.symm)

@[simp] theorem data_ends (D : MultipoleView F) (e : Fin D.data.m) :
    D.data.ends.get e =
      (D.vertices.equiv.symm (D.ends (D.edges.equiv e)).1,
        (D.ends (D.edges.equiv e)).2.map D.vertices.equiv.symm) :=
  vector_get_ofFn _ e

def iso (D : MultipoleView F) : Iso (multipole D.data) F where
  vertexEquiv := D.vertices.equiv
  edgeEquiv := D.edges.equiv
  incident_iff v e := by
    change Fin D.vertices.values.length at v
    change Fin D.edges.values.length at e
    change ((D.data.ends.get e).1 = v ∨ (D.data.ends.get e).2 = some v) ↔ _
    rw [data_ends, D.ends_eq]
    simp only
    rw [Equiv.symm_apply_eq]
    simp only [Option.map_eq_some_iff, Multipole.Incident]
    constructor
    · rintro (h | ⟨w, hw, hv⟩)
      · exact Or.inl h
      · exact Or.inr (by rw [Equiv.symm_apply_eq] at hv; simpa [hv] using hw)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨_, h, by simp⟩
  isDangling_iff e := by
    change Fin D.edges.values.length at e
    change (D.data.ends.get e).2 = none ↔ (F.ends (D.edges.equiv e)).2 = none
    rw [data_ends, D.ends_eq]
    simp

end MultipoleView

end KempeClawFree.Executable.Target

end ExecutablePart4

section ExecutablePart5

namespace KempeClawFree.Executable

open KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic
open Target (Enumeration)

structure SourceView (G : Graph) where
  vertices : Enumeration G.V
  edges : Enumeration G.E
  kind : G.V → VertexType
  kind_eq : ∀ v, kind v = G.vertexType v
  inc : G.E × Bool → G.V × Slot
  inc_eq : ∀ p, inc p = G.incidence p
  slotAt : G.V × Slot → G.E × Bool
  slotAt_eq : ∀ p, slotAt p = G.incidence.symm p

namespace SourceView

variable {G : Graph} [DecidableEq G.V] [DecidableEq G.E]

def bitWeight (K : VertexType) (j : Slot) : Fin 2 :=
  match K with
  | .or => 1
  | .and => if j = 0 then 1 else 0

@[macro_inline] abbrev data (D : SourceView G) : SlottedSourceData where
  n := D.vertices.values.length
  m := D.edges.values.length
  ends := Vector.ofFn fun e =>
    (D.vertices.equiv.symm (D.inc (D.edges.equiv e, false)).1,
     D.vertices.equiv.symm (D.inc (D.edges.equiv e, true)).1)
  kind := Vector.ofFn fun v => D.kind (D.vertices.equiv v)
  weight := Vector.ofFn fun e =>
    bitWeight (D.kind (D.inc (D.edges.equiv e, false)).1)
      (D.inc (D.edges.equiv e, false)).2
  slots := Vector.ofFn fun e =>
    ((D.inc (D.edges.equiv e, false)).2, (D.inc (D.edges.equiv e, true)).2)
  slotAt := Vector.ofFn fun v => Vector.ofFn fun j =>
    let p := D.slotAt (D.vertices.equiv v, j)
    (D.edges.equiv.symm p.1, p.2)

end SourceView

@[noinline] def serializeSource {V E : Type} [DecidableEq V] [DecidableEq E]
    (vertices : Enumeration V) (edges : Enumeration E)
    (kind : V → VertexType) (inc : E × Bool → V × Slot)
    (slotAt : V × Slot → E × Bool) : SlottedSourceData where
  n := vertices.values.length
  m := edges.values.length
  ends := Vector.ofFn fun e =>
    (vertices.equiv.symm (inc (edges.equiv e,false)).1,
     vertices.equiv.symm (inc (edges.equiv e,true)).1)
  kind := Vector.ofFn fun v => kind (vertices.equiv v)
  weight := Vector.ofFn fun e =>
    let p := inc (edges.equiv e,false)
    SourceView.bitWeight (kind p.1) p.2
  slots := Vector.ofFn fun e => ((inc (edges.equiv e,false)).2,(inc (edges.equiv e,true)).2)
  slotAt := Vector.ofFn fun v => Vector.ofFn fun j =>
    let p := slotAt (vertices.equiv v,j)
    (edges.equiv.symm p.1,p.2)

end KempeClawFree.Executable

end ExecutablePart5

section ExecutablePart6

namespace KempeClawFree.Executable.SourceOR

open KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic
open Target (Enumeration)
open KempeClawFree.SourcePreprocessing

variable {G : Graph} [DecidableEq G.V] [DecidableEq G.E] (D : SourceView G)

def andDec (v : G.V) : Decidable (G.vertexType v = .and) :=
  decidable_of_iff (D.kind v = .and) (by rw [D.kind_eq])

def orDec (v : G.V) : Decidable (G.vertexType v = .or) :=
  decidable_of_iff (D.kind v = .or) (by rw [D.kind_eq])

def andVertices : Enumeration (OR2009.AndVertex G) :=
  @Enumeration.subtype _ D.vertices (fun v => G.vertexType v = .and) (andDec D)

def orVertices : Enumeration (OR2009.OrVertex G) :=
  @Enumeration.subtype _ D.vertices (fun v => G.vertexType v = .or) (orDec D)

def vertices : Enumeration (OR2009.NewVertex G) :=
  (andVertices D).sum ((orVertices D).prod (Enumeration.fin 13))

def edges : Enumeration (OR2009.NewEdge G) :=
  D.edges.sum ((orVertices D).prod (Enumeration.fin 18))

def oldInc (v : G.V) (j : Slot) : OR2009.NewVertex G × Slot :=
  if h : D.kind v = .and then (.inl ⟨v, (D.kind_eq v).symm.trans h⟩, j)
  else (.inr (⟨v, by
      have hk := D.kind_eq v
      cases hh : D.kind v <;> simp_all⟩, (OR2009.inc (.inl j)).1),
    (OR2009.inc (.inl j)).2)

def inc : OR2009.NewEdge G × Bool → OR2009.NewVertex G × Slot
  | (.inl e, b) => oldInc D (D.inc (e,b)).1 (D.inc (e,b)).2
  | (.inr (v,e), b) => (.inr (v, (OR2009.inc (.inr (e,b))).1),
      (OR2009.inc (.inr (e,b))).2)

def slotAt : OR2009.NewVertex G × Slot → OR2009.NewEdge G × Bool
  | (.inl v, j) => (.inl (D.slotAt (v.1,j)).1, (D.slotAt (v.1,j)).2)
  | (.inr (v,q), j) => match OR2009.localAt q j with
    | .inl s => (.inl (D.slotAt (v.1,s)).1, (D.slotAt (v.1,s)).2)
    | .inr (e,b) => (.inr (v,e), b)

def kind : OR2009.NewVertex G → VertexType
  | .inl _ => .and
  | .inr (_,q) => OR2009.kind q

def assemble (x : G.Orientation) (z : OR2009.OrVertex G → OR2009.Interior) :
    (OR2009.graph G).Orientation
  | .inl e => x e
  | .inr (v,e) => OR2009.complete (z v) e

def boundary (x : G.Orientation) (v : G.V) (j : Slot) : Bool :=
  let p := D.slotAt (v,j)
  decide (x p.1 = p.2)

def canonicalInterior (x : G.Orientation) (v : OR2009.OrVertex G) : OR2009.Interior :=
  OR2009.canonical (boundary D x v.1)

end KempeClawFree.Executable.SourceOR

end ExecutablePart6

section ExecutablePart7

namespace KempeClawFree.Executable.SourcePairing

open Target (Enumeration)

variable {α : Type} [DecidableEq α]

def fibre (A : Enumeration α) (colour : α → Fin 3) (c : Fin 3) :
    Enumeration {a // colour a = c} := A.subtype fun a => colour a = c

abbrev Core (A : Enumeration α) (colour : α → Fin 3) :=
  Σ c : Fin 3, Fin ((fibre A colour c).values.length / 2)

def coreEnumeration (A : Enumeration α) (colour : α → Fin 3) : Enumeration (Core A colour) :=
  (Enumeration.fin 3).sigma fun c => Enumeration.fin ((fibre A colour c).values.length / 2)

def pairFin (n : Nat) (h : Even n) : Fin n ≃ (Fin (n / 2) × Bool) :=
  (finCongr (by have := Nat.two_mul_div_two_of_even h; omega : n = n / 2 * 2)).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv))

/-- Within each color fiber, consecutive enumerated ports form a pair. -/
def equiv (A : Enumeration α) (colour : α → Fin 3)
    (h : ∀ c, Even (fibre A colour c).values.length) :
    α ≃ (Core A colour × Bool) :=
  (Equiv.sigmaFiberEquiv colour).symm.trans
    ((Equiv.sigmaCongrRight fun c => (fibre A colour c).equiv.symm.trans
      (pairFin _ (h c))).trans (Equiv.sigmaProdDistrib _ Bool).symm)

theorem equiv_colour (A : Enumeration α) (colour : α → Fin 3)
    (h : ∀ c, Even (fibre A colour c).values.length) (a : α) :
    ((equiv A colour h a).1).1 = colour a := rfl

theorem inverse_colour (A : Enumeration α) (colour : α → Fin 3)
    (h : ∀ c, Even (fibre A colour c).values.length) (c : Core A colour) (b : Bool) :
    colour ((equiv A colour h).symm (c,b)) = c.1 := by
  have he := equiv_colour A colour h ((equiv A colour h).symm (c,b))
  simpa only [Equiv.apply_symm_apply] using he.symm

end KempeClawFree.Executable.SourcePairing

end ExecutablePart7

section ExecutablePart8

namespace KempeClawFree.Executable.SlottedSourceData

@[macro_inline] def view (X : SlottedSourceData) (hX : X.Valid) : SourceView (X.graph hX) where
  vertices := Target.Enumeration.fin X.n
  edges := Target.Enumeration.fin X.m
  kind := X.kind.get
  kind_eq _ := rfl
  inc := X.incidence
  inc_eq _ := rfl
  slotAt := X.incidenceInv
  slotAt_eq _ := rfl

end KempeClawFree.Executable.SlottedSourceData

end ExecutablePart8

section ExecutablePart9

namespace KempeClawFree.Executable.Target

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations
open KempeClawFree.MultipoleOperations.Glue KempeClawFree.ProtectedGates.Gates

variable {ι J : Type} [Fintype ι] [Fintype J] {F : ι → Multipole}

structure PairView (pd : PairData F J) where
  indices : Enumeration J
  drop : J → Edge F
  name : J → Edge F
  drop_eq : ∀ j, drop j = pd.d j
  name_eq : ∀ j, name j = pd.r j

/-- This boundary retains the finite lookup data without a semantic multipole index. -/
@[noinline, instance_reducible] def finiteKeptDecidable {α β : Type} [DecidableEq α]
    (indices : List β) (drop name : β → α) (p : α → Prop)
    (h : ∀ e, ((indices.find? fun j => decide (drop j = e)).map name = none) ↔ p e) :
    DecidablePred p :=
  fun e => decidable_of_iff _ (h e)

/-- The representative lookup closes over its finite index list once. -/
@[noinline] def finiteRepresentative {α β : Type} [DecidableEq α]
    (indices : List β) (drop name : β → α) (p : α → Prop)
    (h : ∀ e, p (((indices.find? fun j => decide (drop j = e)).map name).getD e)) :
    α → {r // p r} :=
  fun e => ⟨((indices.find? fun j => decide (drop j = e)).map name).getD e, h e⟩

namespace PairView

variable [DecidableEq J] [DecidableEq (Edge F)] {pd : PairData F J} (P : PairView pd)

@[macro_inline] def findMap (A : Enumeration J) (f g : J → Edge F) (e : Edge F) : Option (Edge F) :=
  (A.values.find? fun j => decide (f j = e)).map g

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem findMap_some_iff (A : Enumeration J) (f g : J → Edge F)
    (hf : Function.Injective f) (e r : Edge F) :
    findMap A f g e = some r ↔ ∃ j, f j = e ∧ g j = r := by
  unfold findMap
  constructor
  · intro h
    obtain ⟨j,hj,hr⟩ := Option.map_eq_some_iff.mp h
    have hjt : decide (f j = e) = true := List.find?_some (p := fun q : J => decide (f q = e)) hj
    exact ⟨j, of_decide_eq_true hjt, hr⟩
  · rintro ⟨j,hj,hr⟩
    cases hfind : A.values.find? (fun q => decide (f q = e)) with
    | none =>
      have hnot := (List.find?_eq_none.mp hfind) j (A.complete j)
      exact (hnot (by simpa using hj)).elim
    | some q =>
      have hqt : decide (f q = e) = true := List.find?_some (p := fun q : J => decide (f q = e)) hfind
      have hq : f q = e := of_decide_eq_true hqt
      have hqj : q = j := hf (hq.trans hj.symm)
      simp [hqj, hr]

@[macro_inline] def lookupDrop (e : Edge F) : Option (Edge F) :=
  findMap P.indices P.drop P.name e

@[macro_inline] def lookupPartner (e : Edge F) : Option (Edge F) :=
  findMap P.indices P.name P.drop e

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem lookupDrop_eq_some_iff {e r : Edge F} :
    P.lookupDrop e = some r ↔ ∃ j, pd.d j = e ∧ pd.r j = r := by
  change findMap P.indices P.drop P.name e = some r ↔ _
  have hi : Function.Injective P.drop := by
    intro a b h
    apply pd.d_injective
    simpa only [P.drop_eq] using h
  have hh := findMap_some_iff P.indices P.drop P.name hi e r
  simpa only [P.drop_eq, P.name_eq] using hh

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem lookupPartner_eq_some_iff {e r : Edge F} :
    P.lookupPartner e = some r ↔ ∃ j, pd.r j = e ∧ pd.d j = r := by
  change findMap P.indices P.name P.drop e = some r ↔ _
  have hi : Function.Injective P.name := by
    intro a b h
    apply pd.r_injective
    simpa only [P.name_eq] using h
  have hh := findMap_some_iff P.indices P.name P.drop hi e r
  simpa only [P.drop_eq, P.name_eq] using hh

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem lookupDrop_eq (e : Edge F) : P.lookupDrop e = pd.toPairing.drop e := by
  cases hd : pd.toPairing.drop e with
  | none =>
    cases hc : P.lookupDrop e with
    | none => rfl
    | some r =>
      have he := pd.drop_eq_some_iff.mpr (P.lookupDrop_eq_some_iff.mp hc)
      have : pd.toPairing.drop e = some r := he
      rw [hd] at this
      cases this
  | some r =>
    exact P.lookupDrop_eq_some_iff.mpr (pd.drop_eq_some_iff.mp hd)

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem lookupPartner_eq (e : Edge F) : P.lookupPartner e = pd.toPairing.partner e := by
  cases hn : P.lookupPartner e with
  | none =>
    symm
    apply pd.toPairing.partner_eq_none_iff.mpr
    intro r hr
    obtain ⟨j,hj,hje⟩ := pd.drop_eq_some_iff.mp hr
    have hsome : P.lookupPartner e = some (pd.d j) :=
      P.lookupPartner_eq_some_iff.mpr ⟨j,hje,rfl⟩
    rw [hn] at hsome
    cases hsome
  | some r =>
    symm
    apply pd.toPairing.partner_eq_some_iff.mpr
    obtain ⟨j,hj,hjr⟩ := P.lookupPartner_eq_some_iff.mp hn
    exact pd.drop_eq_some_iff.mpr ⟨j,hjr,hj⟩

@[macro_inline, instance_reducible] def keptDecidable : DecidablePred pd.toPairing.Kept :=
  finiteKeptDecidable P.indices.values P.drop P.name pd.toPairing.Kept (by
    intro e
    change P.lookupDrop e = none ↔ _
    rw [P.lookupDrop_eq]
    rfl)

@[macro_inline] def representative (e : Edge F) : {r // pd.toPairing.Kept r} :=
  ⟨(P.lookupDrop e).getD e, by
    rw [P.lookupDrop_eq]
    exact pd.toPairing.kept_rep e⟩

@[macro_inline] def cachedRepresentative : Edge F → {r // pd.toPairing.Kept r} :=
  finiteRepresentative P.indices.values P.drop P.name pd.toPairing.Kept (by
    intro e
    change pd.toPairing.Kept ((P.lookupDrop e).getD e)
    rw [P.lookupDrop_eq]
    exact pd.toPairing.kept_rep e)

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem cachedRepresentative_eq (e : Edge F) :
    P.cachedRepresentative e = P.representative e := rfl

end PairView

variable [DecidableEq J] [DecidableEq ι] [∀ i, DecidableEq (F i).Vertex]
  [∀ i, DecidableEq (F i).Edge]

/-- Retained edges keep their original component and parallel-edge tags. -/
@[macro_inline] def glueView (A : Enumeration ι) (D : ∀ i, MultipoleView (F i))
    (pd : PairData F J) (P : PairView pd) : MultipoleView (glue pd.toPairing) := by
  letI := P.keptDecidable
  exact {
    vertices := A.sigma fun i => (D i).vertices
    edges := (A.sigma fun i => (D i).edges).subtype pd.toPairing.Kept
    ends := fun r =>
      let p := (D r.val.1).ends r.val.2
      (⟨r.val.1, p.1⟩,
        (P.lookupPartner r.val).elim (p.2.map (Sigma.mk r.val.1))
          fun e => some ⟨e.1, ((D e.1).ends e.2).1⟩)
    ends_eq := by
      intro r
      simp only [(D _).ends_eq, P.lookupPartner_eq]
      rfl }

end KempeClawFree.Executable.Target

end ExecutablePart9

section ExecutablePart10

namespace KempeClawFree.Executable.Target

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFree.Negators.Negator
open KempeClawFree.MultipoleOperations.Glue KempeClawFree.ProtectedGates.Gates
open KempeClawFree.ConstraintLogic KempeClawFree.ProtectedSource

namespace Gadgets

def vtx : Enumeration Vtx :=
  Enumeration.ofList [.B, .D, .M, .L, .R, .A, .C] (by intro x; cases x <;> simp)

def cls : Enumeration Cls :=
  Enumeration.ofList [.u, .t, .v, .o, .p, .q, .s, .r, .a, .b, .c, .d, .e]
    (by intro x; cases x <;> simp)

def negatorView (k : Nat) : MultipoleView (negator k) where
  vertices := ((Enumeration.fin (k - 2)).prod vtx).sum (Enumeration.fin (k - 3))
  edges := ((Enumeration.fin (k - 2)).prod cls).sigma fun p => Enumeration.fin (mult k p)
  ends := (negator k).ends
  ends_eq _ := rfl

def starView (k : Nat) : MultipoleView (KempeClawFree.ProtectedGates.Gates.star k) where
  vertices := Enumeration.unit
  edges := Enumeration.bool.sum (Enumeration.fin (k - 2))
  ends := (KempeClawFree.ProtectedGates.Gates.star k).ends
  ends_eq _ := rfl

def triangleView (k : Nat) : MultipoleView (triangle k) where
  vertices := Enumeration.fin 3
  edges := ((Enumeration.fin 3).sum (Enumeration.fin 3)).sigma fun x =>
    Enumeration.fin (triMult k x)
  ends := (triangle k).ends
  ends_eq _ := rfl

instance andVertexDecEq (k : Nat) :
    ∀ i : KempeClawFree.ProtectedGates.Protected.Gates.AndIdx,
      DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.andFamily k i).Vertex
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance andEdgeDecEq (k : Nat) :
    ∀ i : KempeClawFree.ProtectedGates.Protected.Gates.AndIdx,
      DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.andFamily k i).Edge
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance orVertexDecEq (k : Nat) : ∀ i : OrIdx, DecidableEq (orFamily k i).Vertex
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance orEdgeDecEq (k : Nat) : ∀ i : OrIdx, DecidableEq (orFamily k i).Edge
  | .inl _ => inferInstance
  | .inr _ => inferInstance

def andPairView {k : Nat} (hk : 3 ≤ k) :
    PairView (KempeClawFree.ProtectedGates.Protected.Gates.andPairs hk) where
  indices := (Enumeration.fin 3).sum (Enumeration.fin (k - 2))
  drop := KempeClawFree.ProtectedGates.Protected.Gates.andDrop
  name := KempeClawFree.ProtectedGates.Protected.Gates.andName hk
  drop_eq _ := rfl
  name_eq _ := rfl

def orPairView {k : Nat} (hk : 3 ≤ k) : PairView (orPairs hk) where
  indices := (Enumeration.fin 2).sum Enumeration.bool
  drop := orDrop hk
  name := orName hk
  drop_eq _ := rfl
  name_eq _ := rfl

def andView {k : Nat} (hk : 3 ≤ k) :
    MultipoleView (KempeClawFree.ProtectedGates.Protected.Gates.andGate hk) :=
  glueView ((Enumeration.fin 2).sum (Enumeration.fin 3))
    (fun i => match i with
      | .inl _ => negatorView k
      | .inr _ => starView k)
    (KempeClawFree.ProtectedGates.Protected.Gates.andPairs hk) (andPairView hk)

def orView {k : Nat} (hk : 3 ≤ k) : MultipoleView (orGate hk) :=
  glueView ((Enumeration.fin 3).sum Enumeration.unit)
    (fun i => match i with
      | .inl _ => negatorView k
      | .inr _ => starView k)
    (orPairs hk) (orPairView hk)

def gateView {k : Nat} (hk : 3 ≤ k) :
    (t : VertexType) → MultipoleView (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t)
  | .and => andView hk
  | .or => orView hk

instance gateVertexDecEq {k : Nat} (hk : 3 ≤ k) (t : VertexType) :
    DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t).Vertex :=
  match t with
  | .and => inferInstanceAs (DecidableEq (Vertex (KempeClawFree.ProtectedGates.Protected.Gates.andFamily k)))
  | .or => inferInstanceAs (DecidableEq (Vertex (orFamily k)))

instance gateEdgeDecEq {k : Nat} (hk : 3 ≤ k) (t : VertexType) :
    DecidableEq (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t).Edge :=
  match t with
  | .and => inferInstanceAs (DecidableEq {e : Edge (KempeClawFree.ProtectedGates.Protected.Gates.andFamily k) //
      (KempeClawFree.ProtectedGates.Protected.Gates.andPairs hk).toPairing.Kept e})
  | .or => inferInstanceAs (DecidableEq {e : Edge (orFamily k) // (orPairs hk).toPairing.Kept e})

def slot {k : Nat} (hk : 3 ≤ k) : (t : VertexType) → Slot → Bool →
    (KempeClawFree.ProtectedGates.Protected.Gates.gate hk t).Edge
  | .and, j, b => (andPairView hk).representative
      (KempeClawFree.ProtectedGates.Protected.Gates.andSlotEdge hk j b)
  | .or, j, b => (orPairView hk).representative
      ⟨.inl j, output hk (KempeClawFree.ProtectedGates.Protected.Gates.orCoord j b)⟩

theorem slot_eq {k : Nat} (hk : 3 ≤ k) (t : VertexType) (j : Slot) (b : Bool) :
    slot hk t j b = KempeClawFree.ProtectedGates.Protected.Gates.slot hk t j b := by
  cases t <;> apply Subtype.ext <;>
    simp only [slot, PairView.representative, PairView.lookupDrop_eq]
  · rfl
  · rfl

end Gadgets

end KempeClawFree.Executable.Target

end ExecutablePart10

section ExecutablePart11

namespace KempeClawFree.Executable.Target

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.Negators.Negator KempeClawFree.ProtectedSource
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.ProtectedGates.Protected.Gates
open KempeClawFree.ProtectedGates.Gates (PairData input output triangle pendant)

namespace Network

variable (I : Input)

def wireLength (f : I.X.E) : Nat :=
  if pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) =
      pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) then 3 else 2

theorem wireLength_eq (f : I.X.E) : wireLength I f = I.wireLength f := rfl

def endNeg (f : I.X.E) : Bool → Fin (I.wireLength f)
  | false => ⟨0, by have := I.two_le_wireLength f; omega⟩
  | true => ⟨wireLength I f - 1, by rw [wireLength_eq]; have := I.two_le_wireLength f; omega⟩

def wireEnum (f : I.X.E) : Enumeration (Fin (I.wireLength f)) :=
  (wireLength_eq I f) ▸ Enumeration.fin (wireLength I f)

variable [DecidableEq I.X.V] [DecidableEq I.X.E]

instance wireFinDecEq (f : I.X.E) : DecidableEq (Fin (I.wireLength f)) :=
  fun a b => decidable_of_iff (a.val = b.val) Fin.ext_iff.symm

instance innerWireFinDecEq (f : I.X.E) : DecidableEq (Fin (I.wireLength f - 1)) :=
  fun a b => decidable_of_iff (a.val = b.val) Fin.ext_iff.symm

def innerWireEnum (f : I.X.E) : Enumeration (Fin (I.wireLength f - 1)) :=
  (congrArg (fun n => n - 1) (wireLength_eq I f)) ▸ Enumeration.fin (wireLength I f - 1)

def pairEnum (E : Enumeration I.X.E) (k : Nat) : Enumeration (I.PairIdx k) :=
  E.sigma fun f => ((innerWireEnum I f).prod Enumeration.bool).sum
    ((Enumeration.bool.prod Enumeration.bool).sum
      (Enumeration.bool.prod (Enumeration.fin (k - 2))))

def components (V : Enumeration I.X.V) (E : Enumeration I.X.E) : Enumeration I.Idx :=
  (V.sum V).sum (E.sigma (wireEnum I))

instance vertexDecEq {k : Nat} (hk : 3 ≤ k) : ∀ i : I.Idx, DecidableEq (I.comp hk i).Vertex
  | .inl (.inl z) => Gadgets.gateVertexDecEq hk (I.X.vertexType z)
  | .inl (.inr _) => inferInstance
  | .inr _ => inferInstance

instance edgeDecEq {k : Nat} (hk : 3 ≤ k) : ∀ i : I.Idx, DecidableEq (I.comp hk i).Edge
  | .inl (.inl z) => Gadgets.gateEdgeDecEq hk (I.X.vertexType z)
  | .inl (.inr _) => inferInstance
  | .inr _ => inferInstance

@[macro_inline] def componentView {k : Nat} (hk : 3 ≤ k) : ∀ i : I.Idx, MultipoleView (I.comp hk i)
  | .inl (.inl z) => Gadgets.gateView hk (I.X.vertexType z)
  | .inl (.inr _) => Gadgets.triangleView k
  | .inr _ => Gadgets.negatorView k

def netDrop {k : Nat} (hk : 3 ≤ k) : I.PairIdx k → Edge (I.comp hk)
  | ⟨f, .inl (i, b)⟩ => ⟨I.wire f ⟨i.val + 1, by omega⟩, input hk b⟩
  | ⟨f, .inr (.inl (e, b))⟩ => ⟨I.wire f (endNeg I f e), Input.endConnector hk e b⟩
  | ⟨f, .inr (.inr (e, m))⟩ => ⟨I.wire f (endNeg I f e), residual m⟩

def netName {k : Nat} (hk : 3 ≤ k) : I.PairIdx k → Edge (I.comp hk)
  | ⟨f, .inl (i, b)⟩ => ⟨I.wire f ⟨i.val, by omega⟩, output hk b⟩
  | ⟨f, .inr (.inl (e, b))⟩ =>
      ⟨I.gateIdx (I.endV f e), Gadgets.slot hk (I.X.vertexType (I.endV f e)) (I.endSlot f e) b⟩
  | ⟨f, .inr (.inr (e, m))⟩ => ⟨I.triIdx (I.endV f e), pendant (I.endSlot f e) m⟩

def pairView (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k) : PairView (I.netPairs hk) where
  indices := pairEnum I E k
  drop := netDrop I hk
  name := netName I hk
  drop_eq := by
    rintro ⟨f, (⟨i,b⟩ | ⟨e,b⟩ | ⟨e,m⟩)⟩ <;>
      simp only [netDrop, Input.netPairs, Input.netDrop]
    all_goals rfl
  name_eq := by
    rintro ⟨f, (⟨i,b⟩ | ⟨e,b⟩ | ⟨e,m⟩)⟩ <;>
      simp only [netName, Input.netPairs, Input.netName, Gadgets.slot_eq]

@[macro_inline] def view (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k) :
    MultipoleView (I.network hk) := by
  let ci := (components I V E).fintype
  let D := @glueView I.Idx (I.PairIdx k) ci (I.comp hk)
    inferInstance (vertexDecEq I hk) (edgeDecEq I hk)
    (components I V E) (componentView I hk) (I.netPairs hk) (pairView I E hk)
  have he : @glue I.Idx (I.comp hk) ci (I.netPairs hk).toPairing = I.network hk := by
    congr 1
    exact Subsingleton.elim _ _
  exact he ▸ D

end Network

end KempeClawFree.Executable.Target

end ExecutablePart11

section ExecutablePart12

namespace KempeClawFree.Executable.Target

open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.ProtectedGates.Protected.Gates
open KempeClawFree.ProtectedSource KempeClawFree.ConstraintLogic
open KempeClawFree.CanonicalColourings.Protected.Three
open KempeClawFree.CubicNegators.Three

namespace Canonical

variable (I : Input)

def sigma : (t : VertexType) → State → (gate (le_refl 3) t).Edge → Fin 3
  | .and, β, e => andComp β e.val.1 e.val.2
  | .or, β, e => orComp β e.val.1 e.val.2

theorem sigma_eq (t : VertexType) (β : State) (e : (gate (le_refl 3) t).Edge) :
    sigma t β e = KempeClawFree.CanonicalColourings.Protected.Three.sigma (le_refl 3) t β e := by
  cases t <;> rfl

def tau (τ : I.X.E → Fin 3) (v : I.X.V) (j : Slot) : Fin 3 := τ (I.X.edgeAt v j)

def first (τ : I.X.E → Fin 3) (f : I.X.E) (i : Nat) : Fin 3 :=
  if i < Network.wireLength I f then
    tau I τ (I.endV f false) (gamma (I.X.vertexType (I.endV f false)) (I.endSlot f false))
  else tau I τ (I.endV f true) (gamma (I.X.vertexType (I.endV f true)) (I.endSlot f true))

def equal (x : I.X.Orientation) (f : I.X.E) (i : Nat) : Bool :=
  xor (xor (I.X.localState x (I.endV f false) (I.endSlot f false))
    (pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false))) (decide (i % 2 = 1))

def second (τ : I.X.E → Fin 3) (x : I.X.Orientation) (f : I.X.E) (i : Nat) : Fin 3 :=
  if equal I x f i then first I τ f i else KempeClawFree.CubicNegators.Three.third (τ f) (first I τ f i)

def component (τ : I.X.E → Fin 3) (x : I.X.Orientation) :
    ∀ i : I.Idx, (I.comp (le_refl 3) i).Edge → Fin 3
  | .inl (.inl z), e => tau I τ z (sigma (I.X.vertexType z) (I.X.localState x z) e)
  | .inl (.inr z), ⟨.inl j, _⟩ => tau I τ z (j + 2)
  | .inl (.inr z), ⟨.inr j, _⟩ => tau I τ z j
  | .inr ⟨f, i⟩, e => w3Colouring (first I τ f i.val) (second I τ x f i.val)
      (first I τ f (i.val + 1)) (second I τ x f (i.val + 1)) e

def colour (τ : I.X.E → Fin 3) (x : I.X.Orientation) :
    (I.network (le_refl 3)).Edge → Fin 3 :=
  fun e => component I τ x e.val.1 e.val.2

theorem component_eq (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (i : I.Idx) (e : (I.comp (le_refl 3) i).Edge) :
    component I τ x.val i e = netComp I (le_refl 3) τ x i e := by
  rcases i with (z | z) | ⟨f,i⟩
  · change tau I τ z (sigma (I.X.vertexType z) (I.X.localState x.val z) e) = _
    rw [sigma_eq]
    rfl
  · rcases e with ⟨j | j, m⟩ <;> rfl
  · rfl

theorem colour_eq (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (e : (I.network (le_refl 3)).Edge) :
    colour I τ x.val e = canonical I (le_refl 3) τ x e :=
  component_eq I τ x _ _

end Canonical

end KempeClawFree.Executable.Target

end ExecutablePart12

section ExecutablePart13

namespace KempeClawFree.Executable.Target

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.Negators.Negator KempeClawFree.ProtectedGates.Gates
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.AddedColours

structure ColourCover {F' F : Multipole} (R : RawCoverData F' F) where
  added : F'.Edge → Bool
  addedColour : F'.Edge → Nat
  «over» : F'.Edge → F.Edge
  parallel : F'.Edge → Bool
  first : F'.Edge → Bool
  added_iff : ∀ e, added e = true ↔ R.IsAdded e
  addedColour_eq : ∀ e, addedColour e = R.addedColour e
  over_eq : ∀ e, «over» e = R.overEdge e
  parallel_iff : ∀ e, parallel e = true ↔ R.IsParallel e
  first_iff : ∀ e, first e = true ↔ R.IsFirst e

namespace ColourCover

variable {F' F : Multipole} {R : RawCoverData F' F}

@[macro_inline] def lift (D : ColourCover R) {k : Nat} (hk : 3 ≤ k) (c : F.Edge → Fin 3)
    (e : F'.Edge) : Fin k :=
  if D.added e then ⟨D.addedColour e % k, Nat.mod_lt _ (by omega)⟩
  else if D.parallel e then
    (if D.first e then (KempeClawFree.DigonSeries.Adding.otherTwoD (c (D.over e))).1
      else (KempeClawFree.DigonSeries.Adding.otherTwoD (c (D.over e))).2).castLE hk
  else (c (D.over e)).castLE hk

theorem lift_eq (D : ColourCover R) {k : Nat} (hk : 3 ≤ k) (c : F.Edge → Fin 3)
    (e : F'.Edge) : D.lift hk c e = rawLift R hk c e := by
  unfold lift rawLift
  by_cases ha : D.added e = true
  · have hra := (D.added_iff e).mp ha
    simp [ha, hra, D.addedColour_eq]
  · have hra : ¬ R.IsAdded e := fun h => ha ((D.added_iff e).mpr h)
    by_cases hp : D.parallel e = true
    · have hrp := (D.parallel_iff e).mp hp
      by_cases hf : D.first e = true
      · have hrf := (D.first_iff e).mp hf
        simp [ha, hra, hp, hrp, hf, hrf, D.over_eq]
      · have hrf : ¬ R.IsFirst e := fun h => hf ((D.first_iff e).mpr h)
        simp [ha, hra, hp, hrp, hf, hrf, D.over_eq]
    · have hrp : ¬ R.IsParallel e := fun h => hp ((D.parallel_iff e).mpr h)
      simp [ha, hra, hp, hrp, D.over_eq]

end ColourCover

namespace Covers

def negAdded {k : Nat} (e : (negator k).Edge) : Bool := by
  letI : Decidable (Adding.IsAdded e) := by
    unfold Adding.IsAdded Adding.IsAddedRaw
    split <;> infer_instance
  exact decide (Adding.IsAdded e)

theorem negAdded_iff {k : Nat} (e : (negator k).Edge) :
    negAdded e = true ↔ Adding.IsAdded e := by
  let : Decidable (Adding.IsAdded e) := by
    unfold Adding.IsAdded Adding.IsAddedRaw
    split <;> infer_instance
  unfold negAdded
  exact decide_eq_true_iff

def negatorCover (k : Nat) : ColourCover (negatorData k) where
  added := negAdded
  addedColour := Adding.addedColour
  «over» e := Adding.clsEdge3 (Adding.overCls e.1.1 e.1.2)
  parallel e := decide (Adding.isParallelCls e.1.1 e.1.2 ∧
    (e.2.val = 0 ∨ e.2.val = e.1.1.val))
  first e := decide (e.2.val = 0)
  added_iff := negAdded_iff
  addedColour_eq _ := rfl
  over_eq _ := rfl
  parallel_iff _ := decide_eq_true_iff
  first_iff _ := decide_eq_true_iff

def starAdded {k : Nat} : (KempeClawFree.ProtectedGates.Gates.star k).Edge → Bool
  | .inl _ => false
  | .inr m => decide (m.val ≠ 0)

def starCover (k : Nat) : ColourCover (starData k) where
  added := starAdded
  addedColour := Adding.starColour
  «over» := Adding.starOver
  parallel _ := false
  first _ := false
  added_iff e := by cases e <;> simp [starAdded, starData, Adding.starAdded]
  addedColour_eq _ := rfl
  over_eq _ := rfl
  parallel_iff _ := by simp [starData]
  first_iff _ := by simp [starData]

def triangleAdded {k : Nat} : (triangle k).Edge → Bool
  | ⟨.inl _, _⟩ => false
  | ⟨.inr _, m⟩ => decide (m.val ≠ 0)

def triangleCover (k : Nat) : ColourCover (triangleData k) where
  added := triangleAdded
  addedColour := Adding.triColour
  «over» := Adding.triOver
  parallel _ := false
  first _ := false
  added_iff e := by rcases e with ⟨j | j, m⟩ <;> simp [triangleAdded, triangleData, Adding.triAdded]
  addedColour_eq _ := rfl
  over_eq _ := rfl
  parallel_iff _ := by simp [triangleData]
  first_iff _ := by simp [triangleData]

@[macro_inline] def glueCover {ι J' J : Type} [Fintype ι] [Fintype J'] [Fintype J]
    {A' A : ι → Multipole} [DecidableEq J] [DecidableEq (Edge A)]
    (R : ∀ i, RawCoverData (A' i) (A i)) (D : ∀ i, ColourCover (R i))
    (pd' : PairData A' J') (pd : PairData A J) (P : PairView pd) :
    ColourCover (glueData R pd'.toPairing pd.toPairing) :=
  let representative := P.cachedRepresentative
  {
    added e := (D e.val.1).added e.val.2
    addedColour e := (D e.val.1).addedColour e.val.2
    «over» e := representative ⟨e.val.1, (D e.val.1).over e.val.2⟩
    parallel e := (D e.val.1).parallel e.val.2
    first e := (D e.val.1).first e.val.2
    added_iff e := (D e.val.1).added_iff e.val.2
    addedColour_eq e := (D e.val.1).addedColour_eq e.val.2
    over_eq e := by
      apply Subtype.ext
      simp only [representative, PairView.cachedRepresentative_eq, PairView.representative, PairView.lookupDrop_eq, (D _).over_eq]
      rfl
    parallel_iff e := (D e.val.1).parallel_iff e.val.2
    first_iff e := (D e.val.1).first_iff e.val.2 }

def andCover {k : Nat} (hk : 3 ≤ k) : ColourCover (andData hk) :=
  glueCover (andLocalData k)
    (fun i => match i with
      | .inl _ => negatorCover k
      | .inr _ => starCover k)
    (KempeClawFree.ProtectedGates.Protected.Gates.andPairs hk)
    (KempeClawFree.ProtectedGates.Protected.Gates.andPairs (le_refl 3))
    (Gadgets.andPairView (le_refl 3))

def orCover {k : Nat} (hk : 3 ≤ k) : ColourCover (orData hk) :=
  glueCover (orLocalData k)
    (fun i => match i with
      | .inl _ => negatorCover k
      | .inr _ => starCover k)
    (orPairs hk) (orPairs (le_refl 3)) (Gadgets.orPairView (le_refl 3))

def gateCover {k : Nat} (hk : 3 ≤ k) :
    (t : KempeClawFree.ConstraintLogic.VertexType) → ColourCover (gateData hk t)
  | .and => andCover hk
  | .or => orCover hk

def networkCover (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
    (E : Enumeration I.X.E)
    {k : Nat} (hk : 3 ≤ k) : ColourCover (networkData I hk) :=
  glueCover (networkLocalData I hk)
    (fun i => match i with
      | .inl (.inl z) => gateCover hk (I.X.vertexType z)
      | .inl (.inr _) => triangleCover k
      | .inr _ => negatorCover k)
    (I.netPairs hk) (I.netPairs (le_refl 3)) (Network.pairView I E (le_refl 3))

def colour (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
    (E : Enumeration I.X.E)
    {k : Nat} (hk : 3 ≤ k) (τ : I.X.E → Fin 3) (x : I.X.Orientation) :
    (I.network hk).Edge → Fin k :=
  (networkCover I E hk).lift hk (Canonical.colour I τ x)

theorem colour_eq_rawHat (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
    (E : Enumeration I.X.E)
    {k : Nat} (hk : 3 ≤ k) (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (e : (I.network hk).Edge) : colour I E hk τ x.val e = rawHat I hk τ x e := by
  unfold colour rawHat
  rw [ColourCover.lift_eq]
  congr 1
  exact funext (Canonical.colour_eq I τ x)

end Covers

end KempeClawFree.Executable.Target

end ExecutablePart13

section ExecutablePart14

set_option maxHeartbeats 400000

namespace KempeClawFree.Executable.Target

open KempeClawFree.MultipoleOperations.Glue
open KempeClawFree.ProtectedNetworks.Protected.Network

/-- The vector loop uses the supplied finite edge list and its own length. -/
@[noinline] def finiteColours {α : Type} {k : Nat}
    (es : List α) (colour : α → Fin k) : Vector (Fin k) es.length :=
  let tags := listVector es
  Vector.ofFn (n := es.length) fun e => colour (tags.get e)

namespace Compiler

variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k)

instance vertexDecEq : DecidableEq (I.network hk).Vertex :=
  inferInstanceAs (DecidableEq (Vertex (I.comp hk)))

instance edgeDecEq : DecidableEq (I.network hk).Edge :=
  inferInstanceAs (DecidableEq {e : Edge (I.comp hk) // (I.netPairs hk).toPairing.Kept e})

def network : MultipoleData :=
  let D := Network.view I V E hk
  serializeMultipole D.vertices D.edges D.ends

def networkColours (τ : I.X.E → Fin 3) (x : I.X.Orientation) :
    Vector (Fin k) (network I V E hk).m :=
  let cover := Covers.networkCover I E hk
  let canonical := Canonical.colour I τ x
  finiteColours (Network.view I V E hk).edges.values (cover.lift hk canonical)

@[simp] theorem networkColours_get (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (e : Fin (network I V E hk).m) :
    (networkColours I V E hk τ x.val).get e =
      KempeClawFree.AddedColours.rawHat I hk τ x ((Network.view I V E hk).iso.edgeEquiv e) := by
  calc _ = Covers.colour I E hk τ x.val
        ((listVector (Network.view I V E hk).edges.values).get e) :=
      KempeClawFree.Executable.Target.vector_get_ofFn _ e
    _ = Covers.colour I E hk τ x.val ((Network.view I V E hk).edges.equiv e) :=
      congrArg (Covers.colour I E hk τ x.val) (listVector_get _ e)
    _ = _ := Covers.colour_eq_rawHat I E hk τ x _


end Compiler

end KempeClawFree.Executable.Target

end ExecutablePart14

section ExecutablePart15

namespace KempeClawFree.Executable.Target

def targetGraph (F : MultipoleData) (k : Nat) (hk : 0 < k) : GraphData :=
  lineGraph (blocks (double F) k hk)

def targetEncode (F : MultipoleData) (k : Nat) (hk : 0 < k) (c : Vector (Fin k) F.m) :
    Vector (Fin k) (targetGraph F k hk).n :=
  blockColours (double F) k hk (doubleColours F c)

open KempeClawFree.ProtectedNetworks.Protected.Network
namespace Compiler
variable (I : Input) [DecidableEq I.X.V] [DecidableEq I.X.E]
  (V : Enumeration I.X.V) (E : Enumeration I.X.E) {k : Nat} (hk : 3 ≤ k)

def closed : GraphData := double (network I V E hk)

def regular : GraphData := blocks (closed I V E hk) k (by omega)

def graph : GraphData := targetGraph (network I V E hk) k (by omega)

def encode (τ : I.X.E → Fin 3) (x : I.X.Orientation) :
    Vector (Fin k) (graph I V E hk).n :=
  targetEncode (network I V E hk) k (by omega) (networkColours I V E hk τ x)

end Compiler
end KempeClawFree.Executable.Target

end ExecutablePart15

section ExecutablePart16

namespace KempeClawFree.Executable.Target.Prepared

open KempeClawFree.ProtectedNetworks.Protected.Network

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)
  (hprotected : (X.graph hX).Protected)

def input : Input := ⟨X.graph hX, hloop, hprotected⟩

instance vertexDecEq : DecidableEq (input X hX hloop hprotected).X.V :=
  inferInstanceAs (DecidableEq (Fin X.n))

instance edgeDecEq : DecidableEq (input X hX hloop hprotected).X.E :=
  inferInstanceAs (DecidableEq (Fin X.m))

def network {k : Nat} (hk : 3 ≤ k) : MultipoleData :=
  Compiler.network (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

def regular {k : Nat} (hk : 3 ≤ k) : GraphData :=
  Compiler.regular (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

def graph {k : Nat} (hk : 3 ≤ k) : GraphData :=
  Compiler.graph (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

def networkColours {k : Nat} (hk : 3 ≤ k) (τ : Vector (Fin 3) X.m)
    (x : Vector Bool X.m) : Vector (Fin k) (network X hX hloop hprotected hk).m :=
  Compiler.networkColours (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk
    τ.get x.get

def encode {k : Nat} (hk : 3 ≤ k) (τ : Vector (Fin 3) X.m)
    (x : Vector Bool X.m) : Vector (Fin k) (graph X hX hloop hprotected hk).n :=
  Compiler.encode (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk
    τ.get x.get

end KempeClawFree.Executable.Target.Prepared

end ExecutablePart16

section ExecutablePart17

namespace KempeClawFree.Executable

def GraphData.graph (G : GraphData) : SimpleGraph (Fin G.n) where
  Adj u v := u ≠ v ∧ ∃ e : Fin G.m,
    G.ends.get e = (u, v) ∨ G.ends.get e = (v, u)
  symm := ⟨by intro u v h; exact ⟨Ne.symm h.1, h.2.imp fun e he => he.symm⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

def GraphData.Proper {k : Nat} (G : GraphData) (c : G.Assignment k) : Prop :=
  ∀ u v, G.graph.Adj u v → c.get u ≠ c.get v

def GraphData.coloring {k : Nat} (G : GraphData) (c : G.Assignment k) (h : G.Proper c) :
    G.graph.Coloring (Fin k) := ⟨c.get, fun {_ _} huv => h _ _ huv⟩

@[simp] theorem vector_get_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

end KempeClawFree.Executable

end ExecutablePart17

section ExecutablePart18

/- # Simple Numbered Graphs

The edge identifiers biject with the simple graph edge set precisely when loops
and duplicate unordered endpoint pairs are excluded.
-/

namespace KempeClawFree.Executable.GraphData

def edgeSymm (X : GraphData) (e : Fin X.m) : Sym2 (Fin X.n) :=
  s((X.ends.get e).1, (X.ends.get e).2)

def Simple (X : GraphData) : Prop :=
  (∀ e, (X.ends.get e).1 ≠ (X.ends.get e).2) ∧ Function.Injective X.edgeSymm

end KempeClawFree.Executable.GraphData

end ExecutablePart18
