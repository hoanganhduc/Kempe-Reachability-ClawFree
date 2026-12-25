import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.DigonCover
import KempeClawFreeProofs.Adding.NegatorDigon
import Mathlib.Tactic.NormNum

/-!
# The Digon Cover of One Negator

`lem:reduct`(b) for one negator: deleting the added edges from `W_k` gives `W_3` with digons
inserted in series into the edges `c` and `d`. This file builds the corresponding `DigonCover`
of `W_3` by `W_k`.

* `clsEdge3 x` is the unique edge of `W_3` of class `x`.
* `negVertex` classifies the vertices of `W_k`: a vertex of the first copy is original, and every
  vertex of a later copy, and every vertex `Z_i`, is a digon vertex.
* `negatorCover` is the cover: the added edges are those of `NegatorAdded`, the edge over which a
  non-added edge lies and the parallel edges are those of `NegatorDigon` (`overCls`,
  `isParallelCls`), the first parallel edge has raw index `0`, and the second has raw index `J`.
* `negatorCover_inputA`, …, `negatorCover_residual_overEdge` are the interface lemmas for the
  connector and residual edges.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator

variable {k : ℕ}

/- The edge of `W_3` of class `x`. -/
export KempeClawFree.AddedColours.Adding (clsEdge3)

export KempeClawFree.AddedColours.Adding (digonCls)

export KempeClawFree.AddedColours.Adding (negVertex)

theorem nc_not_isAdded_of_isParallel {e : (negator k).Edge}
    (h : isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) : ¬ IsAdded e := by
  rcases e with ⟨⟨J, x⟩, m⟩
  obtain ⟨⟨hJ, hx⟩, hm⟩ := h
  dsimp only at hx hm
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [IsAdded, IsAddedRaw] <;> omega

/-! ## The Edges of `W_3` -/

/-- `W_3` has exactly one edge of each class. -/
theorem edge3_eq (f : (negator 3).Edge) : f = clsEdge3 f.1.2 := by
  rcases f with ⟨⟨J, x⟩, m⟩
  have hJ : J = 0 := Fin.ext (by have := J.2; show J.val = 0; omega)
  subst hJ
  refine edge_ext rfl ?_
  have h := m.2
  have h1 : mult 3 (0, x) = 1 := by
    cases x <;> simp [mult, KempeClawFree.InvertingComponent.multiplicity]
  simp only [clsEdge3]
  omega

/-- The edges of `W_3` at a vertex `(J, vtx)`: those of the classes at `vtx`. -/
theorem incident3_iff (J : Fin (3 - 2)) (vtx : Vtx) (f : (negator 3).Edge) :
    (negator 3).Incident (Sum.inl (J, vtx)) f ↔ AtVtx vtx f.1.2 := by
  rw [incident_inl_iff]
  have hf : f.1.1 = J := Fin.ext (by have h1 := f.1.1.2; have h2 := J.2; omega)
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h, -⟩)
    · exact h
    · have := J.2; omega
  · intro h; exact Or.inl ⟨hf, h⟩

/-! ## The Vertex Classification -/

theorem negVertex_inl_zero {J : Fin (k - 2)} (hJ : J.val = 0) (vtx : Vtx) :
    negVertex (Sum.inl (J, vtx) : (negator k).Vertex) = Sum.inl (Sum.inl (0, vtx)) := by
  simp [negVertex, hJ]

theorem negVertex_inl_pos {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    negVertex (Sum.inl (J, vtx) : (negator k).Vertex) = Sum.inr (clsEdge3 (digonCls vtx)) := by
  simp [negVertex, hJ]

theorem negVertex_inr (i : Fin (k - 3)) :
    negVertex (Sum.inr i : (negator k).Vertex) = Sum.inr (clsEdge3 .c) := rfl

/-! ## Original Vertices -/

theorem nc_original_of_nonadded {v : (negator k).Vertex} {vF : (negator 3).Vertex}
    {e : (negator k).Edge} (hv : negVertex v = Sum.inl vF) (hinc : (negator k).Incident v e) :
    ¬ (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧
      (negator 3).Incident vF (clsEdge3 (overCls e.1.1 e.1.2)) := by
  rcases v with ⟨J, vtx⟩ | i
  · by_cases hJ : J.val = 0
    · rw [negVertex_inl_zero hJ] at hv
      obtain rfl := Sum.inl.inj hv
      rw [incident_inl_iff] at hinc
      rcases hinc with ⟨h1, h2⟩ | ⟨-, h2, -⟩
      · have h0 : e.1.1.val = 0 := by rw [h1]; exact hJ
        refine ⟨fun h => h.1.1 h0, ?_⟩
        rw [incident3_iff]
        show AtVtx vtx (overCls e.1.1 e.1.2)
        rw [overCls, ite_eq_left h0]
        exact h2
      · omega
    · rw [negVertex_inl_pos hJ] at hv; cases hv
  · rw [negVertex_inr] at hv; cases hv

theorem nc_mult_zero_pos (hk : 3 ≤ k) {J : Fin (k - 2)} (hJ : J.val = 0) (x : Cls) :
    0 < mult k (J, x) := by
  cases x <;> simp [mult, KempeClawFree.InvertingComponent.multiplicity, hJ] <;> omega

/-- At the first copy, an edge is not added exactly when its raw index is `0`. -/
theorem nc_not_isAdded_zero_iff {J : Fin (k - 2)} (hJ : J.val = 0) (x : Cls)
    (m : Fin (mult k (J, x))) : ¬ IsAdded (⟨(J, x), m⟩ : (negator k).Edge) ↔ m.val = 0 := by
  have hm := m.2
  cases x <;>
    simp_all [IsAdded, IsAddedRaw, mult, KempeClawFree.InvertingComponent.multiplicity]

theorem nc_original_existsUnique (hk : 3 ≤ k) {v : (negator k).Vertex} {vF : (negator 3).Vertex}
    (hv : negVertex v = Sum.inl vF) (f : (negator 3).Edge) (hf : (negator 3).Incident vF f) :
    ∃! e : (negator k).Edge, (negator k).Incident v e ∧ ¬ IsAdded e ∧
      clsEdge3 (overCls e.1.1 e.1.2) = f := by
  rcases v with ⟨J, vtx⟩ | i
  · by_cases hJ : J.val = 0
    · rw [negVertex_inl_zero hJ] at hv
      obtain rfl := Sum.inl.inj hv
      rw [incident3_iff] at hf
      have hpos := nc_mult_zero_pos hk hJ f.1.2
      refine ⟨⟨(J, f.1.2), ⟨0, hpos⟩⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [incident_inl_iff]; exact Or.inl ⟨rfl, hf⟩
      · exact (nc_not_isAdded_zero_iff hJ f.1.2 ⟨0, hpos⟩).2 rfl
      · show clsEdge3 (overCls J f.1.2) = f
        rw [overCls, ite_eq_left hJ]; exact (edge3_eq f).symm
      · rintro ⟨⟨J', x'⟩, m'⟩ ⟨hinc, hna, hov⟩
        rw [incident_inl_iff] at hinc
        rcases hinc with ⟨h1, h2⟩ | ⟨-, h2, -⟩
        · dsimp only at h1 h2 hna hov
          subst h1
          have hm' := (nc_not_isAdded_zero_iff hJ x' m').1 hna
          rw [overCls, ite_eq_left hJ] at hov
          have hx : x' = f.1.2 := congrArg (fun e => e.1.2) hov
          subst hx
          exact edge_ext rfl hm'
        · omega
    · rw [negVertex_inl_pos hJ] at hv; cases hv
  · rw [negVertex_inr] at hv; cases hv

/-! ## Digon Vertices of a Later Copy -/

/-- The copy carrying the edge over `ε` at the digon vertex `(J, vtx)`: the preceding copy at `B`
(whose `d` is identified with the `b` of `J`), and `J` elsewhere. -/
def ovCopy (J : Fin (k - 2)) (vtx : Vtx) : Fin (k - 2) :=
  if vtx = .B then ⟨J.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩ else J

/-- The class of the edge over `ε` at the digon vertex `(J, vtx)`. -/
def ovCls : Vtx → Cls
  | .B => .d | .D => .d | .M => .o | .L => .o | .R => .q | .A => .q | .C => .c

/-- The class of the two parallel edges at the digon vertex `(J, vtx)`. -/
def parCls : Vtx → Cls
  | .B => .u | .D => .u | .M => .p | .L => .s | .R => .p | .A => .a | .C => .s

theorem ov_pos (J : Fin (k - 2)) (vtx : Vtx) : 0 < mult k (ovCopy J vtx, ovCls vtx) := by
  have := J.2
  cases vtx <;> simp [ovCopy, ovCls, mult, KempeClawFree.InvertingComponent.multiplicity] <;> omega

theorem par_pos (J : Fin (k - 2)) (vtx : Vtx) : J.val < mult k (J, parCls vtx) := by
  have := J.2
  cases vtx <;> simp [parCls, mult, KempeClawFree.InvertingComponent.multiplicity]

/-- The edge over `ε` at the digon vertex `(J, vtx)`. -/
def ovEdge (J : Fin (k - 2)) (vtx : Vtx) : (negator k).Edge :=
  ⟨(ovCopy J vtx, ovCls vtx), ⟨0, ov_pos J vtx⟩⟩

/-- The parallel edge of raw index `m ≤ J` at the digon vertex `(J, vtx)`. -/
def parEdge (J : Fin (k - 2)) (vtx : Vtx) (m : ℕ) (hm : m ≤ J.val) : (negator k).Edge :=
  ⟨(J, parCls vtx), ⟨m, lt_of_le_of_lt hm (par_pos J vtx)⟩⟩

theorem ovEdge_incident {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    (negator k).Incident (Sum.inl (J, vtx)) (ovEdge J vtx) := by
  have := J.2
  rw [incident_inl_iff]
  cases vtx <;> simp [ovEdge, ovCopy, ovCls, AtVtx, classEnds, Fin.ext_iff]
  omega

theorem ovEdge_not_isAdded (J : Fin (k - 2)) (vtx : Vtx) : ¬ IsAdded (ovEdge J vtx) := by
  cases vtx <;> simp [IsAdded, IsAddedRaw, ovEdge, ovCls]

theorem ovEdge_not_parallel (J : Fin (k - 2)) (vtx : Vtx) :
    ¬ (isParallelCls (ovEdge J vtx).1.1 (ovEdge J vtx).1.2 ∧
      ((ovEdge J vtx).2.val = 0 ∨ (ovEdge J vtx).2.val = (ovEdge J vtx).1.1.val)) := by
  cases vtx <;> simp [isParallelCls, ovEdge, ovCls]

theorem ovEdge_over {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    overCls (ovEdge J vtx).1.1 (ovEdge J vtx).1.2 = digonCls vtx := by
  cases vtx <;> simp [ovEdge, ovCopy, ovCls, overCls, digonCls, hJ]

theorem parEdge_incident (J : Fin (k - 2)) (vtx : Vtx) (m : ℕ) (hm : m ≤ J.val) :
    (negator k).Incident (Sum.inl (J, vtx)) (parEdge J vtx m hm) := by
  rw [incident_inl_iff]
  cases vtx <;> simp [parEdge, parCls, AtVtx, classEnds]

theorem parEdge_parallel {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) (m : ℕ) (hm : m ≤ J.val)
    (h : m = 0 ∨ m = J.val) :
    isParallelCls (parEdge J vtx m hm).1.1 (parEdge J vtx m hm).1.2 ∧
      ((parEdge J vtx m hm).2.val = 0 ∨ (parEdge J vtx m hm).2.val = (parEdge J vtx m hm).1.1.val) := by
  cases vtx <;> simp [isParallelCls, parEdge, parCls, hJ, h]

theorem parEdge_over {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) (m : ℕ) (hm : m ≤ J.val) :
    overCls (parEdge J vtx m hm).1.1 (parEdge J vtx m hm).1.2 = digonCls vtx := by
  cases vtx <;> simp [parEdge, parCls, overCls, digonCls, hJ]

/-- A non-added edge of a later copy is of an "over" class with raw index `0`, or of a parallel
class with raw index `0` or `J`. -/
theorem nc_nonadded_classes {J : Fin (k - 2)} (hJ : J.val ≠ 0) (x : Cls)
    (m : Fin (mult k (J, x))) (hna : ¬ IsAdded (⟨(J, x), m⟩ : (negator k).Edge)) :
    ((x = .o ∨ x = .q ∨ x = .c ∨ x = .d) ∧ m.val = 0) ∨
      ((x = .u ∨ x = .p ∨ x = .s ∨ x = .a) ∧ (m.val = 0 ∨ m.val = J.val)) := by
  have hm := m.2
  cases x <;>
    simp_all [IsAdded, IsAddedRaw, mult, KempeClawFree.InvertingComponent.multiplicity] <;> omega

theorem atVtx_over (vtx : Vtx) (x : Cls) (h : AtVtx vtx x)
    (hx : x = .o ∨ x = .q ∨ x = .c ∨ x = .d) : x = ovCls vtx ∧ vtx ≠ .B := by
  revert vtx x; decide

theorem atVtx_par (vtx : Vtx) (x : Cls) (h : AtVtx vtx x)
    (hx : x = .u ∨ x = .p ∨ x = .s ∨ x = .a) : x = parCls vtx := by
  revert vtx x; decide

/-- The non-added edges at a digon vertex `(J, vtx)`: the edge over `ε`, and the two parallel
edges. -/
theorem nc_classify {J : Fin (k - 2)} (hJ : J.val ≠ 0) {vtx : Vtx} {e : (negator k).Edge}
    (hinc : (negator k).Incident (Sum.inl (J, vtx)) e) (hna : ¬ IsAdded e) :
    e = ovEdge J vtx ∨ (e.1 = (J, parCls vtx) ∧ (e.2.val = 0 ∨ e.2.val = J.val)) := by
  rcases e with ⟨⟨J', x⟩, m⟩
  rw [incident_inl_iff] at hinc
  dsimp only at hinc
  rcases hinc with ⟨rfl, h2⟩ | ⟨rfl, h2, rfl⟩
  · rcases nc_nonadded_classes hJ x m hna with ⟨hx, hm0⟩ | ⟨hx, hm⟩
    · left
      obtain ⟨hx', hB⟩ := atVtx_over vtx x h2 hx
      refine edge_ext (Prod.ext ?_ hx') hm0
      simp [ovEdge, ovCopy, hB]
    · right
      exact ⟨Prod.ext rfl (atVtx_par vtx x h2 hx), hm⟩
  · left
    have hm := m.2
    have hm0 : m.val = 0 := by
      simp only [mult, KempeClawFree.InvertingComponent.multiplicity] at hm
      omega
    have hc : J' = ovCopy J .B := by
      simp only [ovCopy, ↓reduceIte]
      exact Fin.ext (by show J'.val = J.val - 1; omega)
    exact edge_ext (Prod.ext hc rfl) hm0

theorem isParallelCls_parCls {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    isParallelCls J (parCls vtx) := by
  cases vtx <;> simp [isParallelCls, parCls, hJ]

theorem nc_digon_of_nonadded_inl {J : Fin (k - 2)} (hJ : J.val ≠ 0) {vtx : Vtx}
    {e : (negator k).Edge} (hinc : (negator k).Incident (Sum.inl (J, vtx)) e) (hna : ¬ IsAdded e) :
    clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 (digonCls vtx) := by
  refine congrArg clsEdge3 ?_
  rcases nc_classify hJ hinc hna with h | ⟨h1, -⟩
  · subst h; exact ovEdge_over hJ vtx
  · have h11 : e.1.1 = J := congrArg Prod.fst h1
    have h12 : e.1.2 = parCls vtx := congrArg Prod.snd h1
    rw [h11, h12]
    exact parEdge_over hJ vtx 0 (Nat.zero_le _)

theorem nc_digon_over_inl {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧ ¬ IsAdded e ∧
      ¬ (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 (digonCls vtx) := by
  refine ⟨ovEdge J vtx, ⟨ovEdge_incident hJ vtx, ovEdge_not_isAdded J vtx,
    ovEdge_not_parallel J vtx, by rw [ovEdge_over hJ]⟩, ?_⟩
  rintro e ⟨hinc, hna, hnp, -⟩
  rcases nc_classify hJ hinc hna with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h11 : e.1.1 = J := congrArg Prod.fst h1
    have h12 : e.1.2 = parCls vtx := congrArg Prod.snd h1
    apply hnp
    refine ⟨?_, ?_⟩
    · rw [h11, h12]; exact isParallelCls_parCls hJ vtx
    · rw [h11]; exact h2

theorem nc_digon_first_inl {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧
      (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧ e.2.val = 0 ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 (digonCls vtx) := by
  refine ⟨parEdge J vtx 0 (Nat.zero_le _), ⟨parEdge_incident J vtx 0 _,
    parEdge_parallel hJ vtx 0 _ (Or.inl rfl), rfl, by rw [parEdge_over hJ]⟩, ?_⟩
  rintro e ⟨hinc, hpar, hfirst, -⟩
  have hna := nc_not_isAdded_of_isParallel hpar
  rcases nc_classify hJ hinc hna with h | ⟨h1, -⟩
  · subst h; exact absurd hpar (ovEdge_not_parallel J vtx)
  · exact edge_ext h1 hfirst

theorem nc_digon_second_inl {J : Fin (k - 2)} (hJ : J.val ≠ 0) (vtx : Vtx) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧
      (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧ ¬ e.2.val = 0 ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 (digonCls vtx) := by
  refine ⟨parEdge J vtx J.val le_rfl, ⟨parEdge_incident J vtx _ _,
    parEdge_parallel hJ vtx _ _ (Or.inr rfl), hJ, by rw [parEdge_over hJ]⟩, ?_⟩
  rintro e ⟨hinc, hpar, hnfirst, -⟩
  have hna := nc_not_isAdded_of_isParallel hpar
  rcases nc_classify hJ hinc hna with h | ⟨h1, h2⟩
  · subst h; exact absurd hpar (ovEdge_not_parallel J vtx)
  · refine edge_ext h1 ?_
    rcases h2 with h2 | h2
    · exact absurd h2 hnfirst
    · exact h2

/-! ## The Vertices `Z_i` -/

/-- The copy `i` (before `Z_i`) as an element of `Fin (k - 2)`. -/
def zCopy (i : Fin (k - 3)) : Fin (k - 2) := ⟨i.val, by have := i.2; omega⟩

/-- The copy `i + 1` (after `Z_i`) as an element of `Fin (k - 2)`. -/
def zCopy' (i : Fin (k - 3)) : Fin (k - 2) := ⟨i.val + 1, by have := i.2; omega⟩

theorem zOver_pos (i : Fin (k - 3)) : 0 < mult k (zCopy i, Cls.c) := by
  have := i.2
  simp [zCopy, mult, KempeClawFree.InvertingComponent.multiplicity]; omega

theorem zPar_pos (i : Fin (k - 3)) {m : ℕ} (hm : m ≤ i.val + 1) : m < mult k (zCopy' i, Cls.a) := by
  simp [zCopy', mult, KempeClawFree.InvertingComponent.multiplicity]; omega

/-- The edge over `ε` at the vertex `Z_i`: the edge `c` of the copy `i`. -/
def zOver (i : Fin (k - 3)) : (negator k).Edge := ⟨(zCopy i, .c), ⟨0, zOver_pos i⟩⟩

/-- The parallel edge of raw index `m ≤ i + 1` at the vertex `Z_i`: an edge `a` of the copy
`i + 1`. -/
def zPar (i : Fin (k - 3)) (m : ℕ) (hm : m ≤ i.val + 1) : (negator k).Edge :=
  ⟨(zCopy' i, .a), ⟨m, zPar_pos i hm⟩⟩

theorem zOver_incident (i : Fin (k - 3)) : (negator k).Incident (Sum.inr i) (zOver i) := by
  rw [incident_inr_iff]; exact Or.inl ⟨rfl, rfl⟩

theorem zPar_incident (i : Fin (k - 3)) (m : ℕ) (hm : m ≤ i.val + 1) :
    (negator k).Incident (Sum.inr i) (zPar i m hm) := by
  rw [incident_inr_iff]; exact Or.inr ⟨rfl, rfl⟩

theorem zOver_not_isAdded (i : Fin (k - 3)) : ¬ IsAdded (zOver i) := by
  simp [IsAdded, IsAddedRaw, zOver]

theorem zOver_not_parallel (i : Fin (k - 3)) :
    ¬ (isParallelCls (zOver i).1.1 (zOver i).1.2 ∧
      ((zOver i).2.val = 0 ∨ (zOver i).2.val = (zOver i).1.1.val)) := by
  simp [isParallelCls, zOver]

theorem zOver_over (i : Fin (k - 3)) : overCls (zOver i).1.1 (zOver i).1.2 = .c := by
  simp [overCls, zOver]

theorem zPar_parallel (i : Fin (k - 3)) (m : ℕ) (hm : m ≤ i.val + 1) (h : m = 0 ∨ m = i.val + 1) :
    isParallelCls (zPar i m hm).1.1 (zPar i m hm).1.2 ∧
      ((zPar i m hm).2.val = 0 ∨ (zPar i m hm).2.val = (zPar i m hm).1.1.val) := by
  simp [isParallelCls, zPar, zCopy', h]

theorem zPar_over (i : Fin (k - 3)) (m : ℕ) (hm : m ≤ i.val + 1) :
    overCls (zPar i m hm).1.1 (zPar i m hm).1.2 = .c := by
  simp [overCls, zPar, zCopy']

/-- The non-added edges at the vertex `Z_i`: the edge over `ε`, and the two parallel edges. -/
theorem nc_classifyZ {i : Fin (k - 3)} {e : (negator k).Edge}
    (hinc : (negator k).Incident (Sum.inr i) e) (hna : ¬ IsAdded e) :
    e = zOver i ∨ (e.1 = (zCopy' i, .a) ∧ (e.2.val = 0 ∨ e.2.val = i.val + 1)) := by
  rcases e with ⟨⟨J', x⟩, m⟩
  rw [incident_inr_iff] at hinc
  dsimp only at hinc
  rcases hinc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · left
    have hm0 : m.val = 0 := by simpa [IsAdded, IsAddedRaw] using hna
    exact edge_ext (Prod.ext (Fin.ext h1) rfl) hm0
  · right
    refine ⟨Prod.ext (Fin.ext h1) rfl, ?_⟩
    simp only [IsAdded, IsAddedRaw] at hna
    dsimp only at hna ⊢
    omega

theorem isParallelCls_zCopy' (i : Fin (k - 3)) : isParallelCls (zCopy' i) .a := by
  simp [isParallelCls, zCopy']

theorem nc_digon_of_nonadded_inr {i : Fin (k - 3)} {e : (negator k).Edge}
    (hinc : (negator k).Incident (Sum.inr i) e) (hna : ¬ IsAdded e) :
    clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 .c := by
  refine congrArg clsEdge3 ?_
  rcases nc_classifyZ hinc hna with h | ⟨h1, -⟩
  · subst h; exact zOver_over i
  · have h11 : e.1.1 = zCopy' i := congrArg Prod.fst h1
    have h12 : e.1.2 = .a := congrArg Prod.snd h1
    rw [h11, h12]
    exact zPar_over i 0 (Nat.zero_le _)

theorem nc_digon_over_inr (i : Fin (k - 3)) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inr i) e ∧ ¬ IsAdded e ∧
      ¬ (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 .c := by
  refine ⟨zOver i, ⟨zOver_incident i, zOver_not_isAdded i, zOver_not_parallel i,
    by rw [zOver_over]⟩, ?_⟩
  rintro e ⟨hinc, hna, hnp, -⟩
  rcases nc_classifyZ hinc hna with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h11 : e.1.1 = zCopy' i := congrArg Prod.fst h1
    have h12 : e.1.2 = .a := congrArg Prod.snd h1
    apply hnp
    refine ⟨?_, ?_⟩
    · rw [h11, h12]; exact isParallelCls_zCopy' i
    · rw [h11]; exact h2

theorem nc_digon_first_inr (i : Fin (k - 3)) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inr i) e ∧
      (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧ e.2.val = 0 ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 .c := by
  refine ⟨zPar i 0 (Nat.zero_le _), ⟨zPar_incident i 0 _,
    zPar_parallel i 0 _ (Or.inl rfl), rfl, by rw [zPar_over]⟩, ?_⟩
  rintro e ⟨hinc, hpar, hfirst, -⟩
  have hna := nc_not_isAdded_of_isParallel hpar
  rcases nc_classifyZ hinc hna with h | ⟨h1, -⟩
  · subst h; exact absurd hpar (zOver_not_parallel i)
  · exact edge_ext h1 hfirst

theorem nc_digon_second_inr (i : Fin (k - 3)) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inr i) e ∧
      (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) ∧ ¬ e.2.val = 0 ∧
      clsEdge3 (overCls e.1.1 e.1.2) = clsEdge3 .c := by
  refine ⟨zPar i (i.val + 1) le_rfl, ⟨zPar_incident i _ _,
    zPar_parallel i _ _ (Or.inr rfl), Nat.succ_ne_zero _, by rw [zPar_over]⟩, ?_⟩
  rintro e ⟨hinc, hpar, hnfirst, -⟩
  have hna := nc_not_isAdded_of_isParallel hpar
  rcases nc_classifyZ hinc hna with h | ⟨h1, h2⟩
  · subst h; exact absurd hpar (zOver_not_parallel i)
  · refine edge_ext h1 ?_
    rcases h2 with h2 | h2
    · exact absurd h2 hnfirst
    · exact h2

/-- A digon vertex is a vertex of a later copy, or a vertex `Z_i`. -/
theorem negVertex_eq_inr {v : (negator k).Vertex} {ε : (negator 3).Edge}
    (hv : negVertex v = Sum.inr ε) :
    (∃ (J : Fin (k - 2)) (vtx : Vtx), J.val ≠ 0 ∧ v = Sum.inl (J, vtx) ∧
        ε = clsEdge3 (digonCls vtx)) ∨
      (∃ i : Fin (k - 3), v = Sum.inr i ∧ ε = clsEdge3 .c) := by
  rcases v with ⟨J, vtx⟩ | i
  · by_cases hJ : J.val = 0
    · rw [negVertex_inl_zero hJ] at hv; cases hv
    · rw [negVertex_inl_pos hJ] at hv
      exact Or.inl ⟨J, vtx, hJ, rfl, (Sum.inr.inj hv).symm⟩
  · rw [negVertex_inr] at hv
    exact Or.inr ⟨i, rfl, (Sum.inr.inj hv).symm⟩

/-- **`lem:reduct`(b), one negator.** The digon cover of `W_3` by `W_k`. -/
noncomputable def negatorCover (hk : 3 ≤ k) : DigonCover (negator k) (negator 3) k where
  IsAdded := IsAdded
  addedColour := addedColour
  addedColour_mem := addedColour_mem hk
  existsUnique_added := by
    rintro (⟨J, vtx⟩ | i) h hh3
    · exact existsUnique_isAdded J vtx h hh3
    · exact existsUnique_isAdded_of_shapeZ i h hh3
  overEdge e := clsEdge3 (overCls e.1.1 e.1.2)
  IsParallel e := isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)
  IsFirst e := e.2.val = 0
  not_isAdded_of_isParallel := nc_not_isAdded_of_isParallel
  vertex := negVertex
  original_of_nonadded := fun hv hinc _ => nc_original_of_nonadded hv hinc
  original_existsUnique := fun hv f hf => nc_original_existsUnique hk hv f hf
  digon_of_nonadded := fun hv hinc hna => by
    rcases negVertex_eq_inr hv with ⟨J, vtx, hJ, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact nc_digon_of_nonadded_inl hJ hinc hna
    · exact nc_digon_of_nonadded_inr hinc hna
  digon_over := fun hv => by
    rcases negVertex_eq_inr hv with ⟨J, vtx, hJ, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact nc_digon_over_inl hJ vtx
    · exact nc_digon_over_inr i
  digon_first := fun hv => by
    rcases negVertex_eq_inr hv with ⟨J, vtx, hJ, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact nc_digon_first_inl hJ vtx
    · exact nc_digon_first_inr i
  digon_second := fun hv => by
    rcases negVertex_eq_inr hv with ⟨J, vtx, hJ, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact nc_digon_second_inl hJ vtx
    · exact nc_digon_second_inr i

/-! ## The Interface Lemmas -/

theorem negatorCover_isParallel_iff (hk : 3 ≤ k) (e : (negator k).Edge) :
    (negatorCover hk).IsParallel e ↔
      (isParallelCls e.1.1 e.1.2 ∧ (e.2.val = 0 ∨ e.2.val = e.1.1.val)) := Iff.rfl

theorem negatorCover_overEdge_eq (hk : 3 ≤ k) (e : (negator k).Edge) :
    (negatorCover hk).overEdge e = clsEdge3 (overCls e.1.1 e.1.2) := rfl

theorem negatorCover_inputA (hk : 3 ≤ k) :
    ¬ (negatorCover hk).IsAdded (inputA hk) ∧ ¬ (negatorCover hk).IsParallel (inputA hk) ∧
      (negatorCover hk).overEdge (inputA hk) = inputA (le_refl 3) := by
  refine ⟨not_isAdded_inputA hk, ?_, ?_⟩
  · rw [negatorCover_isParallel_iff]; rintro ⟨⟨h, -⟩, -⟩; exact h rfl
  · rw [negatorCover_overEdge_eq]
    refine edge_ext (Prod.ext rfl ?_) rfl
    simp [inputA, overCls, clsEdge3]

theorem negatorCover_inputB (hk : 3 ≤ k) :
    ¬ (negatorCover hk).IsAdded (inputB hk) ∧ ¬ (negatorCover hk).IsParallel (inputB hk) ∧
      (negatorCover hk).overEdge (inputB hk) = inputB (le_refl 3) := by
  refine ⟨not_isAdded_inputB hk, ?_, ?_⟩
  · rw [negatorCover_isParallel_iff]; rintro ⟨⟨h, -⟩, -⟩; exact h rfl
  · rw [negatorCover_overEdge_eq]
    refine edge_ext (Prod.ext rfl ?_) rfl
    simp [inputB, overCls, clsEdge3]

theorem negatorCover_outputC (hk : 3 ≤ k) :
    ¬ (negatorCover hk).IsAdded (outputC hk) ∧ ¬ (negatorCover hk).IsParallel (outputC hk) ∧
      (negatorCover hk).overEdge (outputC hk) = outputC (le_refl 3) := by
  refine ⟨not_isAdded_outputC hk, ?_, ?_⟩
  · rw [negatorCover_isParallel_iff]; simp [outputC, isParallelCls]
  · rw [negatorCover_overEdge_eq]
    refine edge_ext (Prod.ext rfl ?_) rfl
    simp [outputC, overCls, clsEdge3]

theorem negatorCover_outputD (hk : 3 ≤ k) :
    ¬ (negatorCover hk).IsAdded (outputD hk) ∧ ¬ (negatorCover hk).IsParallel (outputD hk) ∧
      (negatorCover hk).overEdge (outputD hk) = outputD (le_refl 3) := by
  refine ⟨not_isAdded_outputD hk, ?_, ?_⟩
  · rw [negatorCover_isParallel_iff]; simp [outputD, dEdge, isParallelCls]
  · rw [negatorCover_overEdge_eq]
    refine edge_ext (Prod.ext rfl ?_) rfl
    simp [outputD, dEdge, overCls, clsEdge3]

theorem negatorCover_residual_isAdded (hk : 3 ≤ k) (m : Fin (k - 2)) :
    (negatorCover hk).IsAdded (residual m) ↔ m.val ≠ 0 := Iff.rfl

theorem negatorCover_residual_addedColour (hk : 3 ≤ k) (m : Fin (k - 2)) :
    (negatorCover hk).addedColour (residual m) = m.val + 2 := rfl

theorem negatorCover_residual_isParallel (hk : 3 ≤ k) (m : Fin (k - 2)) :
    ¬ (negatorCover hk).IsParallel (residual m) := by
  rw [negatorCover_isParallel_iff]; simp [Negator.residual, isParallelCls]

theorem negatorCover_residual_overEdge (hk : 3 ≤ k) (m : Fin (k - 2)) (hm : m.val = 0) :
    (negatorCover hk).overEdge (residual m) = residual (⟨0, by norm_num⟩ : Fin (3 - 2)) := by
  rw [negatorCover_overEdge_eq]
  refine edge_ext (Prod.ext rfl ?_) rfl
  simp [Negator.residual, overCls, hm, clsEdge3]

end KempeClawFreeProofs.Adding
