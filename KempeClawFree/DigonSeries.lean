import KempeClawFree.MultipoleOperations
import KempeClawFree.MultipoleKempe
import Mathlib.Tactic.FinCases

/-!
# Digons in Series

An indexed serial expansion has two new vertices and two separately tagged
parallel edges per digon. Its structural witness preserves incidence, the
underlying original edge, and the chosen first parallel edge.
A local digon cover alone does not assert this serial topology.
-/


/- Definitions re-exported in `KempeClawFreeProofs/Adding/DigonCover.lean`. -/

namespace KempeClawFree.DigonSeries.Adding

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe
  

open scoped Classical

variable {F' F : Multipole} {k : ℕ}

def otherTwoD : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

structure DigonCover (F' F : Multipole) (k : ℕ) where
  /-- An edge of `F'` is an added edge. -/
  IsAdded : F'.Edge → Prop
  /-- The fixed color of an added edge. -/
  addedColour : F'.Edge → ℕ
  /-- The fixed colors of the added edges lie in `{3, …, k - 1}` (part of `lem:reduct`(a)). -/
  addedColour_mem : ∀ {e}, IsAdded e → 3 ≤ addedColour e ∧ addedColour e < k
  /-- **`lem:reduct`(a).** Every vertex of `F'` is incident with exactly one added edge of each
  color `h` with `3 ≤ h`. -/
  existsUnique_added : ∀ (v : F'.Vertex) (h : Fin k), 3 ≤ h.val →
    ∃! e, F'.Incident v e ∧ IsAdded e ∧ addedColour e = h.val
  /-- The edge of `F` that a non-added edge of `F'` lies over, or whose digon it is inserted
  into. -/
  overEdge : F'.Edge → F.Edge
  /-- A non-added edge of `F'` is a parallel edge of a digon. -/
  IsParallel : F'.Edge → Prop
  /-- A parallel edge is the first parallel edge of its digon (`def:digon`). -/
  IsFirst : F'.Edge → Prop
  /-- A parallel edge is never an added edge: the two kinds of non-original edges are disjoint. -/
  not_isAdded_of_isParallel : ∀ {e}, IsParallel e → ¬ IsAdded e
  /-- The classification of a vertex of `F'` (`lem:reduct`(b)): original, over a vertex of `F`,
  or a digon vertex, on an edge of `F`. -/
  vertex : F'.Vertex → F.Vertex ⊕ F.Edge
  /-- At an original vertex, a non-added edge is not a parallel edge, and lies over an edge
  incident to the corresponding vertex of `F`. -/
  original_of_nonadded : ∀ {v vF e}, vertex v = Sum.inl vF → F'.Incident v e → ¬ IsAdded e →
    ¬ IsParallel e ∧ F.Incident vF (overEdge e)
  /-- At an original vertex, every edge incident to the corresponding vertex of `F` is the image
  of exactly one non-added edge. -/
  original_existsUnique : ∀ {v vF}, vertex v = Sum.inl vF → ∀ f, F.Incident vF f →
    ∃! e, F'.Incident v e ∧ ¬ IsAdded e ∧ overEdge e = f
  /-- At a digon vertex on `ε`, every non-added incident edge lies over `ε`. -/
  digon_of_nonadded : ∀ {v ε e}, vertex v = Sum.inr ε → F'.Incident v e → ¬ IsAdded e → overEdge e = ε
  /-- At a digon vertex on `ε`, exactly one incident edge lies over `ε` without being a parallel
  edge. -/
  digon_over : ∀ {v ε}, vertex v = Sum.inr ε →
    ∃! e, F'.Incident v e ∧ ¬ IsAdded e ∧ ¬ IsParallel e ∧ overEdge e = ε
  /-- At a digon vertex on `ε`, exactly one incident edge is the first parallel edge of the
  digon. -/
  digon_first : ∀ {v ε}, vertex v = Sum.inr ε →
    ∃! e, F'.Incident v e ∧ IsParallel e ∧ IsFirst e ∧ overEdge e = ε
  /-- At a digon vertex on `ε`, exactly one incident edge is the second parallel edge of the
  digon. -/
  digon_second : ∀ {v ε}, vertex v = Sum.inr ε →
    ∃! e, F'.Incident v e ∧ IsParallel e ∧ ¬ IsFirst e ∧ overEdge e = ε

namespace DigonCover

variable (D : DigonCover F' F k)

noncomputable def lift (D : DigonCover F' F k) (hk : 3 ≤ k) (c : F.Edge → Fin 3) (e : F'.Edge) :
    Fin k :=
  if h : D.IsAdded e then ⟨D.addedColour e, (D.addedColour_mem h).2⟩
  else if D.IsParallel e then
    (if D.IsFirst e then (otherTwoD (c (D.overEdge e))).1 else (otherTwoD (c (D.overEdge e))).2).castLE hk
  else (c (D.overEdge e)).castLE hk

def liftChain (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) (Y : Set F.Edge) : Set F'.Edge :=
  {e | ¬ D.IsAdded e ∧ D.overEdge e ∈ Y ∧
    (D.lift hk c e = a.castLE hk ∨ D.lift hk c e = b.castLE hk)}

end DigonCover

end KempeClawFree.DigonSeries.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesModel.lean`. -/

namespace KempeClawFree.DigonSeries.Adding

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe
  KempeClawFree.MultipoleOperations.Glue SimpleGraph

open scoped Classical

namespace SeriesExpansion

variable (F : Multipole) (n : F.Edge → ℕ)

abbrev Digon := Σ e : F.Edge, Fin (n e)

abbrev Vertex := F.Vertex ⊕ (Digon F n × Bool)

abbrev Edge := Σ e : F.Edge, Fin (n e + 1) ⊕ (Fin (n e) × Bool)

def segment (e : F.Edge) (i : Fin (n e + 1)) : Edge F n := ⟨e, .inl i⟩

def parallel (e : F.Edge) (i : Fin (n e)) (second : Bool) : Edge F n :=
  ⟨e, .inr (i, second)⟩

def before (e : F.Edge) (i : Fin (n e + 1)) : Vertex F n :=
  if h : i.val = 0 then .inl (F.ends e).1
  else .inr (⟨e, ⟨i.val - 1, by omega⟩⟩, true)

def after (e : F.Edge) (i : Fin (n e + 1)) : Option (Vertex F n) :=
  if h : i.val < n e then some (.inr (⟨e, ⟨i.val, h⟩⟩, false))
  else (F.ends e).2.map Sum.inl

def ends : Edge F n → Vertex F n × Option (Vertex F n)
  | ⟨e, .inl i⟩ => (before F n e i, after F n e i)
  | ⟨e, .inr (i, _)⟩ => (.inr (⟨e, i⟩, false), some (.inr (⟨e, i⟩, true)))

end SeriesExpansion

abbrev SeriesExpansion (F : Multipole) (n : F.Edge → ℕ) : Multipole where
  Vertex := SeriesExpansion.Vertex F n
  Edge := SeriesExpansion.Edge F n
  ends := SeriesExpansion.ends F n

namespace SeriesExpansion

variable {F : Multipole} {n : F.Edge → ℕ}

def overEdge (e : (SeriesExpansion F n).Edge) : F.Edge := e.1

def IsParallel (e : (SeriesExpansion F n).Edge) : Prop :=
  match e.2 with | .inl _ => False | .inr _ => True

def IsFirst (e : (SeriesExpansion F n).Edge) : Prop :=
  match e.2 with | .inl _ => False | .inr (_, second) => second = false

def vertex : (SeriesExpansion F n).Vertex → F.Vertex ⊕ F.Edge
  | .inl v => .inl v
  | .inr (⟨e, _⟩, _) => .inr e

def seriesLift (c : F.Edge → Fin 3) : (SeriesExpansion F n).Edge → Fin 3
  | ⟨e, .inl _⟩ => c e
  | ⟨e, .inr (_, false)⟩ => (otherTwoD (c e)).1
  | ⟨e, .inr (_, true)⟩ => (otherTwoD (c e)).2

def digonPair (e : F.Edge) (i : Fin (n e)) : Set (SeriesExpansion F n).Edge :=
  {parallel F n e i false, parallel F n e i true}

end SeriesExpansion

namespace DigonCover

variable {F' F : Multipole} {k : ℕ} (D : DigonCover F' F k)

noncomputable abbrev retained : Multipole where
  Vertex := F'.Vertex
  Edge := {e : F'.Edge // ¬ D.IsAdded e}
  ends e := F'.ends e.val

end DigonCover

structure SeriesWitness {F' F : Multipole} {k : ℕ} (D : DigonCover F' F k)
    (n : F.Edge → ℕ) where
  iso : Iso (SeriesExpansion F n) D.retained
  vertex_eq : ∀ v, D.vertex (iso.vertexEquiv v) = SeriesExpansion.vertex v
  overEdge_eq : ∀ e, D.overEdge (iso.edgeEquiv e).val = SeriesExpansion.overEdge e
  parallel_iff : ∀ e, D.IsParallel (iso.edgeEquiv e).val ↔ SeriesExpansion.IsParallel e
  first_iff : ∀ e, SeriesExpansion.IsParallel e →
    (D.IsFirst (iso.edgeEquiv e).val ↔ SeriesExpansion.IsFirst e)

end KempeClawFree.DigonSeries.Adding


/- Definitions re-exported in `KempeClawFreeProofs/Adding/SeriesPairs.lean`. -/

namespace KempeClawFree.DigonSeries.Adding

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe
   SimpleGraph

open scoped Classical

namespace SeriesWitness

variable {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k} {n : F.Edge → ℕ}
  (W : SeriesWitness D n)

def parallelPair (d : SeriesExpansion.Digon F n) : Set F'.Edge :=
  {e | ∃ t : Bool, (W.iso.edgeEquiv (SeriesExpansion.parallel F n d.1 d.2 t)).val = e}

end SeriesWitness

end KempeClawFree.DigonSeries.Adding
