import KempeClawFree.Negators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Action.Defs
import KempeClawFreeProofs.Inverting
import KempeClawFreeProofs.Parity
import KempeClawFreeProofs.Multipole

/-!
# The Negator `W_k`

The negator `W_k` of `def:negator` is the chain of the inverting components `H_1, …, H_{k-2}` of
`def:inverting`: for `1 ≤ i ≤ k-3`, the dangling edges of `c` in `H_i` and of `a` in `H_{i+1}` are
attached to a new vertex `Z_i`, and the dangling edge `d` of `H_i` is identified with the dangling
edge `b` of `H_{i+1}`. Its input connector is `(a, b)` of `H_1`, its output connector is `(c, d)`
of `H_{k-2}`, and its residual edges are the edges `e` of `H_1, …, H_{k-2}`.

## The Model

The copies are indexed by `j : Fin (k - 2)`, the copy `j` being `H_{j+1}`, and the vertices
`Z_{i+1}` by `i : Fin (k - 3)`. An edge of `W_k` is an edge of a multiple edge `x` of a copy `j`,
with the multiplicity of `H_{j+1}`, except that the `b` of every copy after the first has
multiplicity `0`: the identified edge is the `d` of the preceding copy. The ends of the multiple
edges `a`, `c` and `d` are completed by the vertices `Z` and by the identification; every other
multiple edge keeps the ends it has in its copy. For `k = 3` there is one copy and no vertex `Z`,
and `W_3` is `H_1`.

## Results

* `isOfDegree`: `W_k` is a multipole of degree `k`, and `card_vertex`: it has `8k - 17` internal
  vertices.
* `danglingEdge`: the `k + 2` dangling edges are the four connector edges and the `k - 2` residual
  edges (`danglingEdge_injective`, `isDangling_iff_exists`).
* `emb j`: the embedding of the copy `H_{j+1}` into `W_k`.
* `law_a`, that is `lem:negator-law`(a): under every coloring, the input connector is equal
  exactly when the output connector is unequal. The proof chains the law of the inverting
  components along the negator, using the complementary color sets at the vertices `Z`.
* `law_b`, that is `lem:negator-law`(b): the residual edges have pairwise distinct colors, and
  these colors are exactly the colors that do not occur on the unequal connector. The proof
  applies the Parity Lemma to `W_k`, whose number `8k - 17` of internal vertices is odd.
-/

namespace KempeClawFreeProofs.Negator

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole Finset

/-! ## The Definition -/

variable (k : ℕ)

/- The internal vertices of `W_k`: the internal vertices of the copies `H_{j+1}` for
`j : Fin (k - 2)`, and the vertices `Z_{i+1}` for `i : Fin (k - 3)`. -/
export KempeClawFree.Negators.Negator (Vertex)

/- The multiplicity in `W_k` of the multiple edge `x` of the copy `H_{j+1}`: the multiplicity in
`H_{j+1}`, except that the `b` of every copy after the first is identified with the `d` of the
preceding copy and so contributes no edge of its own. -/
export KempeClawFree.Negators.Negator (mult)

/- The second end in `W_k` of the multiple edge `x` of the copy `H_{j+1}`: the `a` of a copy after
the first is attached to the preceding vertex `Z`, the `c` of a copy before the last to the
following vertex `Z`, and the `d` of a copy before the last is identified with the `b` of the
following copy, whose end is `B`. Every other multiple edge keeps its second end. -/
export KempeClawFree.Negators.Negator (secondEnd)

/- The negator `W_k` of `def:negator`. -/
export KempeClawFree.Negators.Negator (negator)

/- The multiple edge `x` of an inverting component is at the vertex `v`. -/
export KempeClawFree.Negators.Negator (AtVtx)

instance (v : Vtx) : DecidablePred (AtVtx v) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance (v : Vertex k) : DecidablePred ((negator k).Incident v) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred (negator k).IsDangling :=
  fun _ => inferInstanceAs (Decidable (_ = _))

variable {k}

/- Two edges of `W_k` are equal when they lie in the same multiple edge and have the same
index. -/
export KempeClawFree.Negators.Negator (edge_ext)

/-- The edges at an internal vertex of a copy: the edges of the copy at that vertex, and, at a
vertex `B` of a copy after the first, the identified edge `d` of the preceding copy. -/
theorem incident_inl_iff (j : Fin (k - 2)) (v : Vtx) (e : (negator k).Edge) :
    (negator k).Incident (Sum.inl (j, v)) e ↔
      (e.1.1 = j ∧ AtVtx v e.1.2) ∨ (e.1.2 = .d ∧ e.1.1.val + 1 = j.val ∧ v = .B) := by
  rcases e with ⟨⟨j', x⟩, m⟩
  simp only [Multipole.Incident, negator, AtVtx, Sum.inl.injEq, Prod.mk.injEq]
  cases x <;> simp only [secondEnd, classEnds, Option.map_some, Option.map_none, Option.some.injEq,
    Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false, true_and]
  case a => split_ifs <;> simp
  case c => split_ifs <;> simp
  case d =>
    split_ifs with h
    · simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact or_congr Iff.rfl (and_congr Iff.rfl eq_comm)
    · simp only [or_false]
      refine ⟨Or.inl, ?_⟩
      rintro (h' | ⟨h', -⟩)
      · exact h'
      · exact absurd (by omega : j'.val + 1 < k - 2) h
  all_goals exact and_or_left.symm


/-- The edges at the vertex `Z_{i+1}`: the edges `c` of the copy `i` and the edges `a` of the copy
`i + 1`. -/
theorem incident_inr_iff (i : Fin (k - 3)) (e : (negator k).Edge) :
    (negator k).Incident (Sum.inr i) e ↔
      (e.1.1.val = i.val ∧ e.1.2 = .c) ∨ (e.1.1.val = i.val + 1 ∧ e.1.2 = .a) := by
  rcases e with ⟨⟨j, x⟩, m⟩
  simp only [Multipole.Incident, negator, reduceCtorEq, false_or]
  cases x <;> simp only [secondEnd, classEnds, Option.map_some, Option.map_none, Option.some.injEq,
    reduceCtorEq, and_false, and_true, or_false, false_or, or_self]
  case a =>
    split_ifs with h
    · simp only [false_iff]
      omega
    · simp only [Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
      omega
  case c =>
    split_ifs with h
    · simp only [Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
    · simp only [false_iff]
      omega
  case d => split_ifs <;> simp


/- The dangling edges of `W_k`, by multiple edges: the `a` of the first copy, the `b` (of the
first copy, the only one with edges), the `c` and the `d` of the last copy, and every `e`. -/
export KempeClawFree.Negators.Negator (isDangling_iff)

theorem loopless : (negator k).Loopless := by
  rintro ⟨⟨j, x⟩, m⟩ v h
  simp only [negator, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases x <;> simp only [secondEnd, classEnds, Option.map_some, Option.map_none, Option.some.injEq,
    Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h
  case a => split_ifs at h; simp at h
  case c => split_ifs at h; simp at h
  case d => split_ifs at h; simp at h


/-- `W_k` has `8k - 17` internal vertices (`lem:negator-law`). -/
theorem card_vertex (hk : 3 ≤ k) : Nat.card (negator k).Vertex = 8 * k - 17 := by
  have h7 : Fintype.card Vtx = 7 := rfl
  show Nat.card (Vertex k) = 8 * k - 17
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, h7]
  omega


/-! ## The Named Dangling Edges -/

/- The single edge `d` of the copy `H_{j+1}`. -/
export KempeClawFree.Negators.Negator (dEdge)

/- The edge `a` of `H_1`: the first edge of the input connector. -/
export KempeClawFree.Negators.Negator (inputA)

/- The edge `b` of `H_1`: the second edge of the input connector. -/
export KempeClawFree.Negators.Negator (inputB)

/- The edge `c` of `H_{k-2}`: the first edge of the output connector. -/
export KempeClawFree.Negators.Negator (outputC)

/- The edge `d` of `H_{k-2}`: the second edge of the output connector. -/
export KempeClawFree.Negators.Negator (outputD)

/- The residual edge `e` of the copy `H_{j+1}`. -/
export KempeClawFree.Negators.Negator (residual)

/- The `k + 2` dangling edges of `W_k`: the four connector edges and the residual edges. -/
export KempeClawFree.Negators.Negator (danglingEdge)

/- The `k + 2` dangling edges are distinct. -/
export KempeClawFree.Negators.Negator (danglingEdge_injective)

/- The dangling edges of `W_k` are exactly the `k + 2` named edges. -/
export KempeClawFree.Negators.Negator (isDangling_iff_exists)

/-- `W_k` has `k + 2` dangling edges (`lem:negator-law`). -/
theorem card_dangling (hk : 3 ≤ k) : Nat.card {e // (negator k).IsDangling e} = k + 2 := by
  have hcard : Nat.card (Fin 4 ⊕ Fin (k - 2)) = k + 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [← hcard]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun d => ⟨danglingEdge hk d, (isDangling_iff_exists hk _).2 ⟨d, rfl⟩⟩) ⟨?_, ?_⟩)).symm
  · intro d d' h
    exact danglingEdge_injective hk (congrArg Subtype.val h)
  · intro e
    obtain ⟨d, hd⟩ := (isDangling_iff_exists hk e.1).1 e.2
    exact ⟨d, Subtype.ext hd⟩


/-! ## The Embeddings of the Inverting Components -/

/- The multiplicity of an edge in its copy and in `W_k` agree, except for the identified edges. -/
export KempeClawFree.Negators.Negator (mult_eq)

/- The edge of `W_k` carrying the edge `e` of the copy `H_{j+1}`: the `b` of a copy after the
first is the `d` of the preceding copy, and every other edge is its own copy. -/
export KempeClawFree.Negators.Negator (emap)

theorem emap_of_not (j : Fin (k - 2)) (e : (H k (j.val + 1)).Edge)
    (h : ¬ (e.1 = .b ∧ j.val ≠ 0)) :
    emap j e = ⟨(j, e.1), Fin.cast (mult_eq j e.1 h) e.2⟩ := dite_eq_right h


theorem emap_b (j : Fin (k - 2)) (hj : j.val ≠ 0) (m : Fin (multiplicity k (j.val + 1) .b)) :
    emap j ⟨.b, m⟩ = dEdge ⟨j.val - 1, by have := j.2; omega⟩ := dite_eq_left ⟨rfl, hj⟩


/-- The embedding of the copy `H_{j+1}` into `W_k`. -/
def emb (j : Fin (k - 2)) : Embedding (H k (j.val + 1)) (negator k) where
  vmap v := Sum.inl (j, v)
  emap := emap j
  vmap_injective v w h := by simpa using h
  emap_injective := by
    rintro ⟨x, m⟩ ⟨x', m'⟩ h
    unfold emap at h
    split_ifs at h with h₁ h₂ h₂
    · obtain ⟨rfl, -⟩ := h₁
      obtain ⟨rfl, -⟩ := h₂
      have hm : m.val < 1 := m.isLt
      have hm' : m'.val < 1 := m'.isLt
      have : m = m' := Fin.ext (by omega)
      rw [this]
    · obtain ⟨rfl, hj⟩ := h₁
      simp only [dEdge, Sigma.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      omega
    · obtain ⟨rfl, hj⟩ := h₂
      simp only [dEdge, Sigma.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      omega
    · simp only [Sigma.mk.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      have := congrArg Fin.val (eq_of_heq h)
      simp only [Fin.val_cast] at this
      rw [Fin.ext this]
  incident_iff v e := by
    rw [incident_inl_iff]
    rcases e with ⟨x, m⟩
    show AtVtx v x ↔ _
    unfold emap
    split_ifs with h
    · obtain ⟨rfl, hj⟩ := h
      simp only [dEdge, AtVtx, classEnds, reduceCtorEq, or_false, Fin.ext_iff, true_and]
      constructor
      · intro hv
        exact Or.inr ⟨by omega, hv.symm⟩
      · rintro (⟨h', -⟩ | ⟨-, rfl⟩)
        · omega
        · rfl
    · simp only
      constructor
      · intro hx
        exact Or.inl ⟨by simp, hx⟩
      · rintro (⟨-, hx⟩ | ⟨-, h', -⟩)
        · exact hx
        · omega
  exists_emap_eq v e he := by
    rw [incident_inl_iff] at he
    rcases e with ⟨⟨j', x⟩, m⟩
    simp only at he
    rcases he with ⟨rfl, -⟩ | ⟨rfl, hj, rfl⟩
    · have hnb : ¬ (x = .b ∧ j'.val ≠ 0) := by
        rintro ⟨rfl, hj⟩
        have hm := m.isLt
        simp [mult, hj] at hm
      refine ⟨⟨x, Fin.cast (mult_eq j' x hnb).symm m⟩, ?_⟩
      rw [emap_of_not _ _ hnb]
      exact edge_ext rfl (by simp)
    · refine ⟨⟨.b, ⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩⟩, ?_⟩
      rw [emap_b j (by omega)]
      have hm : m.val < 1 := m.isLt
      exact edge_ext (by simp only [dEdge, Prod.mk.injEq, Fin.ext_iff, and_true]; omega)
        (by simp only [dEdge]; omega)

@[simp] theorem emb_emap (j : Fin (k - 2)) : (emb j).emap = emap j := rfl


theorem emap_a (j : Fin (k - 2)) (m : Fin (multiplicity k (j.val + 1) .a)) :
    emap j ⟨.a, m⟩ = ⟨(j, .a), Fin.cast (mult_eq j .a (by simp)) m⟩ := emap_of_not _ _ (by simp)


theorem emap_c (j : Fin (k - 2)) (m : Fin (multiplicity k (j.val + 1) .c)) :
    emap j ⟨.c, m⟩ = ⟨(j, .c), Fin.cast (mult_eq j .c (by simp)) m⟩ := emap_of_not _ _ (by simp)


/-- The single edge `d` of a copy is its own copy, identified or not. -/
theorem emap_d (j : Fin (k - 2)) (m : Fin (multiplicity k (j.val + 1) .d)) :
    emap j ⟨.d, m⟩ = dEdge j := by
  rw [emap_of_not _ _ (by simp)]
  have hm : m.val < 1 := m.isLt
  exact edge_ext rfl (by simp only [dEdge, Fin.val_cast]; omega)


/-- The connector edges of `W_k` are the edges `a`, `b` of the first copy and `c`, `d` of the
last copy. -/
theorem emap_a_first (hk : 3 ≤ k)
    (m : Fin (multiplicity k ((⟨0, by omega⟩ : Fin (k - 2)).val + 1) .a)) :
    emap ⟨0, by omega⟩ ⟨.a, m⟩ = inputA hk := by
  rw [emap_a]
  have hm : m.val < 1 := m.isLt
  exact edge_ext rfl (by simp only [inputA, Fin.val_cast]; omega)


theorem emap_b_first (hk : 3 ≤ k)
    (m : Fin (multiplicity k ((⟨0, by omega⟩ : Fin (k - 2)).val + 1) .b)) :
    emap ⟨0, by omega⟩ ⟨.b, m⟩ = inputB hk := by
  rw [emap_of_not _ _ (by simp)]
  have hm : m.val < 1 := m.isLt
  exact edge_ext rfl (by simp only [inputB, Fin.val_cast]; omega)


theorem emap_c_last (hk : 3 ≤ k)
    (m : Fin (multiplicity k ((⟨k - 3, by omega⟩ : Fin (k - 2)).val + 1) .c)) :
    emap ⟨k - 3, by omega⟩ ⟨.c, m⟩ = outputC hk := by
  rw [emap_c]
  have hm : m.val < k - 1 - (k - 3 + 1) := m.isLt
  exact edge_ext rfl (by simp only [outputC, Fin.val_cast]; omega)


theorem emap_d_last (hk : 3 ≤ k)
    (m : Fin (multiplicity k ((⟨k - 3, by omega⟩ : Fin (k - 2)).val + 1) .d)) :
    emap ⟨k - 3, by omega⟩ ⟨.d, m⟩ = outputD hk := emap_d _ m


/-! ## The Degree -/

/-- The inverting component `H_i` is a multipole of degree `k` (`def:inverting`). -/
theorem H_isOfDegree (i : ℕ) (hi : 1 ≤ i) (hik : i + 2 ≤ k) : (H k i).IsOfDegree k := by
  refine ⟨fun e v => (by decide : ∀ x : Cls, ∀ v : Vtx, classEnds x ≠ (v, some v)) e.1 v,
    fun v => ?_⟩
  rw [show Nat.card {e // (H k i).Incident v e}
      = Nat.card {e : Σ x : Cls, Fin (multiplicity k i x) // AtVtx v e.1} from rfl,
    card_subtype_sigma_fin]
  cases v
  · rw [show univ.filter (AtVtx .B) = {.u, .t, .b} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .D) = {.u, .v, .d} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .M) = {.o, .p, .e} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .L) = {.t, .o, .s} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .R) = {.v, .p, .q} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .A) = {.q, .r, .a} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega
  · rw [show univ.filter (AtVtx .C) = {.s, .r, .c} from by decide]
    simp [KempeClawFree.InvertingComponent.multiplicity]; omega


/-- `W_k` is a multipole of degree `k` (`lem:negator-law`): at the vertices of the copies by the
embeddings, and at the vertices `Z` by the multiplicities `(k - 1 - i) + (i + 1)` of the multiple
edges `c` and `a` attached there. -/
theorem isOfDegree (hk : 3 ≤ k) : (negator k).IsOfDegree k := by
  refine ⟨loopless, fun v => ?_⟩
  rcases v with ⟨j, v⟩ | i
  · rw [show Sum.inl (j, v) = (emb j).vmap v from rfl, (emb j).card_incident]
    exact (H_isOfDegree (j.val + 1) (by omega) (by have := j.2; omega)).2 v
  · have hcount := card_subtype_sigma_fin (mult k) (fun p : Fin (k - 2) × Cls =>
      (p.1.val = i.val ∧ p.2 = .c) ∨ (p.1.val = i.val + 1 ∧ p.2 = .a))
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun e => incident_inr_iff i e)), hcount]
    have hi := i.2
    have hfilter : univ.filter (fun p : Fin (k - 2) × Cls =>
        (p.1.val = i.val ∧ p.2 = .c) ∨ (p.1.val = i.val + 1 ∧ p.2 = .a))
        = {(⟨i.val, by omega⟩, .c), (⟨i.val + 1, by omega⟩, .a)} := by
      ext ⟨j, x⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
        Fin.ext_iff]
    rw [hfilter, Finset.sum_pair (by simp)]
    simp [mult, KempeClawFree.InvertingComponent.multiplicity]
    omega


/-! ## `lem:negator-law`(a): The Connectors -/

/-- `β_{j+1}`: in the copy `H_{j+1}`, `b` shares a color with `a`. The proof of `lem:negator-law` in
the paper writes `δ_{j+1}` for this statement. -/
def Beta (col : (negator k).Edge → Fin k) (j : Fin (k - 2)) : Prop :=
  SharesColour k (j.val + 1) ((emb j).restrict col) .b .a

/-- `δ_{j+1}`: in the copy `H_{j+1}`, `d` shares a color with `c`. The proof of `lem:negator-law` in
the paper writes `δ'_{j+1}` for this statement. -/
def Delta (col : (negator k).Edge → Fin k) (j : Fin (k - 2)) : Prop :=
  SharesColour k (j.val + 1) ((emb j).restrict col) .d .c

/-- `lem:inverting`(b) in the copy `H_{j+1}`: `β_{j+1}` holds exactly when `δ_{j+1}` fails. -/
theorem beta_iff_not_delta (col : (negator k).Edge → Fin k) (hcol : (negator k).IsColouring k col)
    (j : Fin (k - 2)) : Beta col j ↔ ¬ Delta col j :=
  (KempeClawFreeProofs.Inverting.law k (j.val + 1) (by omega) (by have := j.2; omega) _
    ((emb j).isColouring_restrict hcol)).2


/-- `δ_{n+1}` says that some edge `c` at `Z_{n+1}` has the color of the identified edge `d` of the
copy `n`. -/
theorem delta_iff (col : (negator k).Edge → Fin k) (n : ℕ) (hn : n + 1 < k - 2) :
    Delta col ⟨n, Nat.lt_of_succ_lt hn⟩ ↔ ∃ e, (negator k).Incident (Sum.inr ⟨n, by omega⟩) e ∧
      e.1.2 = .c ∧ col e = col (dEdge ⟨n, Nat.lt_of_succ_lt hn⟩) := by
  constructor
  · rintro ⟨m, n', hmn⟩
    simp only [Embedding.restrict_apply, emb_emap] at hmn
    rw [emap_d, emap_c] at hmn
    refine ⟨_, ?_, ?_, hmn.symm⟩
    · rw [incident_inr_iff]
      exact Or.inl ⟨rfl, rfl⟩
    · rfl
  · rintro ⟨⟨⟨j, x⟩, n'⟩, he, hx, hcol⟩
    simp only at hx
    subst hx
    rw [incident_inr_iff] at he
    simp only [reduceCtorEq, and_false, or_false, and_true] at he
    have hj : j = ⟨n, Nat.lt_of_succ_lt hn⟩ := Fin.ext he
    subst hj
    refine ⟨⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩,
      Fin.cast (mult_eq _ .c (by simp)).symm n', ?_⟩
    simp only [Embedding.restrict_apply, emb_emap]
    rw [emap_d, emap_c, ← hcol]
    exact congrArg col (edge_ext rfl (by simp))


/-- `β_{n+2}` says that some edge `a` at `Z_{n+1}` has the color of the identified edge `d` of
the copy `n`, which is the edge `b` of the copy `n + 1`. -/
theorem beta_succ_iff (col : (negator k).Edge → Fin k) (n : ℕ) (hn : n + 1 < k - 2) :
    Beta col ⟨n + 1, hn⟩ ↔ ∃ e, (negator k).Incident (Sum.inr ⟨n, by omega⟩) e ∧
      e.1.2 = .a ∧ col e = col (dEdge ⟨n, Nat.lt_of_succ_lt hn⟩) := by
  have hd : dEdge (k := k) ⟨(⟨n + 1, hn⟩ : Fin (k - 2)).val - 1, by simp; omega⟩
      = dEdge ⟨n, Nat.lt_of_succ_lt hn⟩ := congrArg dEdge (Fin.ext (by simp))
  constructor
  · rintro ⟨m, n', hmn⟩
    simp only [Embedding.restrict_apply, emb_emap] at hmn
    rw [emap_b _ (by simp), emap_a, hd] at hmn
    refine ⟨_, ?_, ?_, hmn.symm⟩
    · rw [incident_inr_iff]
      exact Or.inr ⟨rfl, rfl⟩
    · rfl
  · rintro ⟨⟨⟨j, x⟩, n'⟩, he, hx, hcol⟩
    simp only at hx
    subst hx
    rw [incident_inr_iff] at he
    simp only [reduceCtorEq, and_false, false_or, and_true] at he
    have hj : j = ⟨n + 1, hn⟩ := Fin.ext he
    subst hj
    refine ⟨⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩,
      Fin.cast (mult_eq _ .a (by simp)).symm n', ?_⟩
    simp only [Embedding.restrict_apply, emb_emap]
    rw [emap_b _ (by simp), emap_a, hd, ← hcol]
    exact congrArg col (edge_ext rfl (by simp))


/-- The complementary color sets at `Z_{n+1}`: `δ_{n+1}` holds exactly when `β_{n+2}` fails. -/
theorem delta_iff_not_beta_succ (hk : 3 ≤ k) (col : (negator k).Edge → Fin k)
    (hcol : (negator k).IsColouring k col) (n : ℕ) (hn : n + 1 < k - 2) :
    Delta col ⟨n, Nat.lt_of_succ_lt hn⟩ ↔ ¬ Beta col ⟨n + 1, hn⟩ := by
  rw [delta_iff col n hn, beta_succ_iff col n hn,
    exists_incident_and_iff_not (isOfDegree hk) hcol (Sum.inr ⟨n, by omega⟩) (fun e => e.1.2 = .c)]
  apply not_congr
  apply exists_congr
  intro e
  constructor
  · rintro ⟨he, hne, hc⟩
    refine ⟨he, ?_, hc⟩
    rw [incident_inr_iff] at he
    rcases he with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h hne
    · exact h
  · rintro ⟨he, ha, hc⟩
    exact ⟨he, by rw [ha]; decide, hc⟩


/-- Chaining along the negator: `β_1` holds exactly when `β_{n+1}` holds. -/
theorem beta_first_iff (hk : 3 ≤ k) (col : (negator k).Edge → Fin k)
    (hcol : (negator k).IsColouring k col) :
    ∀ n (hn : n < k - 2), Beta col ⟨0, by omega⟩ ↔ Beta col ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero => intro hn; exact Iff.rfl
  | succ n ih =>
    intro hn
    rw [ih (Nat.lt_of_succ_lt hn), beta_iff_not_delta col hcol,
      delta_iff_not_beta_succ hk col hcol n hn, not_not]


/-- `β_1` says that the input connector is equal. -/
theorem beta_first (hk : 3 ≤ k) (col : (negator k).Edge → Fin k) :
    Beta col ⟨0, by omega⟩ ↔ col (inputB hk) = col (inputA hk) := by
  constructor
  · rintro ⟨m, n, hmn⟩
    simp only [Embedding.restrict_apply, emb_emap] at hmn
    rwa [emap_b_first hk, emap_a_first hk] at hmn
  · intro h
    refine ⟨⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩,
      ⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩, ?_⟩
    simp only [Embedding.restrict_apply, emb_emap]
    rw [emap_b_first hk, emap_a_first hk]
    exact h


/-- `δ_{k-2}` says that the output connector is equal. -/
theorem delta_last (hk : 3 ≤ k) (col : (negator k).Edge → Fin k) :
    Delta col ⟨k - 3, by omega⟩ ↔ col (outputD hk) = col (outputC hk) := by
  constructor
  · rintro ⟨m, n, hmn⟩
    simp only [Embedding.restrict_apply, emb_emap] at hmn
    rwa [emap_d_last hk, emap_c_last hk] at hmn
  · intro h
    refine ⟨⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]⟩,
      ⟨0, by simp [KempeClawFree.InvertingComponent.multiplicity]; omega⟩, ?_⟩
    simp only [Embedding.restrict_apply, emb_emap]
    rw [emap_d_last hk, emap_c_last hk]
    exact h


/-- `lem:negator-law`(a): under every coloring of `W_k`, the input connector is equal exactly
when the output connector is unequal. -/
theorem law_a (hk : 3 ≤ k) (col : (negator k).Edge → Fin k)
    (hcol : (negator k).IsColouring k col) :
    col (inputA hk) = col (inputB hk) ↔ col (outputC hk) ≠ col (outputD hk) := by
  rw [eq_comm, ← beta_first hk col, beta_first_iff hk col hcol (k - 3) (by omega),
    beta_iff_not_delta col hcol, delta_last hk col, ne_comm]


/-! ## `lem:negator-law`(b): The Residual Edges -/

/- The unequal connector of `W_k` under `col`: the output connector if the input connector is
equal, and the input connector otherwise. By `law_a`, its two edges have distinct colors. -/
export KempeClawFree.Negators.Negator (unequalConnector)

/-- The dangling edges of a color, counted through the named dangling edges. -/
theorem card_dangling_colour (hk : 3 ≤ k) (col : (negator k).Edge → Fin k) (h : Fin k) :
    Nat.card {e // (negator k).IsDangling e ∧ col e = h}
      = (univ.filter (fun d => col (danglingEdge hk d) = h)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : univ.filter (fun e => (negator k).IsDangling e ∧ col e = h)
      = (univ.image (danglingEdge hk)).filter (fun e => col e = h) := by
    ext e
    simp [isDangling_iff_exists hk]
  rw [this, Finset.filter_image, Finset.card_image_of_injective _ (danglingEdge_injective hk)]


/-- The counting argument of `lem:negator-law`(b), for a function `f` on `k + 2` elements all of
whose fibers have odd size: if `p₀ ≠ q₀` have the same value, then `f` is injective outside
`p₀`, `q₀` and two further elements `p`, `q`, and the values taken there are exactly the values
other than `f p` and `f q`. -/
theorem residual_of_fibres {D : Type} [Fintype D] [DecidableEq D] (f : D → Fin k)
    (hcard : Fintype.card D = k + 2)
    (hodd : ∀ h, (univ.filter (fun d => f d = h)).card % 2 = 1)
    {p₀ q₀ p q : D} (hne : p₀ ≠ q₀) (heq : f p₀ = f q₀)
    (hp : p ≠ p₀ ∧ p ≠ q₀) (hq : q ≠ p₀ ∧ q ≠ q₀) :
    (∀ r r', r ≠ p₀ → r ≠ q₀ → r ≠ p → r ≠ q → r' ≠ p₀ → r' ≠ q₀ → r' ≠ p → r' ≠ q →
      f r = f r' → r = r') ∧
    ∀ h, (∃ r, r ≠ p₀ ∧ r ≠ q₀ ∧ r ≠ p ∧ r ≠ q ∧ f r = h) ↔ h ≠ f p ∧ h ≠ f q := by
  obtain ⟨N, hN⟩ : ∃ N : Fin k → ℕ, ∀ h, N h = (univ.filter (fun d => f d = h)).card :=
    ⟨_, fun _ => rfl⟩
  have hoddN : ∀ h, N h % 2 = 1 := fun h => by rw [hN]; exact hodd h
  have hsum : ∑ h, N h = k + 2 := by
    rw [← hcard, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl (fun h _ => hN h)
  have hpos : ∀ h, 1 ≤ N h := fun h => by have := hoddN h; omega
  -- the fiber of `f p₀` has three elements and every other fiber one
  have h₀ : N (f p₀) = 3 ∧ ∀ h, h ≠ f p₀ → N h = 1 := by
    have h2 : 2 ≤ N (f p₀) := by
      have hsub : ({p₀, q₀} : Finset D) ⊆ univ.filter (fun d => f d = f p₀) := by
        intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl
        · simp
        · simp [heq]
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne, ← hN] at this
    obtain ⟨S, hS⟩ : ∃ S, (univ.erase (f p₀)).sum N = S := ⟨_, rfl⟩
    have hrest : N (f p₀) + S = k + 2 := by
      rw [← hS, Finset.add_sum_erase univ N (mem_univ (f p₀))]
      exact hsum
    have hge : k - 1 ≤ S := by
      have := Finset.card_nsmul_le_sum (univ.erase (f p₀)) N 1 (fun h _ => hpos h)
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, hS] at this
      exact this
    have hN₀ : N (f p₀) = 3 := by have := hoddN (f p₀); omega
    refine ⟨hN₀, fun h hh => ?_⟩
    have hle := Finset.sum_eq_sum_iff_of_le (s := univ.erase (f p₀)) (f := fun _ => (1 : ℕ))
      (g := N) (fun h _ => hpos h)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Fintype.card_fin, hS] at hle
    exact ((hle.1 (by omega)) h (Finset.mem_erase.2 ⟨hh, mem_univ _⟩)).symm
  -- two distinct elements with the same value: the value is `f p₀`, and one of them is `p₀` or `q₀`
  have key : ∀ d d', d ≠ d' → f d = f d' → f d = f p₀ ∧ (d = p₀ ∨ d = q₀ ∨ d' = p₀ ∨ d' = q₀) := by
    intro d d' hdd' hf
    have hfd : f d = f p₀ := by
      by_contra hne'
      have hsub : ({d, d'} : Finset D) ⊆ univ.filter (fun x => f x = f d) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hf]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hdd', ← hN] at hc
      have := h₀.2 (f d) hne'
      omega
    refine ⟨hfd, ?_⟩
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcon
    have hsub : ({p₀, q₀, d, d'} : Finset D) ⊆ univ.filter (fun x => f x = f p₀) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · simp [heq]
      · simp [hfd]
      · simp [← hf, hfd]
    have hc := Finset.card_le_card hsub
    have h4 : ({p₀, q₀, d, d'} : Finset D).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hdd']
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => h₂ h.symm, fun h => h₄ h.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne, fun h => h₁ h.symm, fun h => h₃ h.symm⟩
    rw [h4, ← hN] at hc
    omega
  refine ⟨fun r r' hr₀ hr₁ hr₂ hr₃ hr'₀ hr'₁ hr'₂ hr'₃ hf => ?_, fun h => ⟨?_, ?_⟩⟩
  · by_contra hrr'
    rcases (key r r' hrr' hf).2 with h | h | h | h
    · exact hr₀ h
    · exact hr₁ h
    · exact hr'₀ h
    · exact hr'₁ h
  · rintro ⟨r, hr₀, hr₁, hr₂, hr₃, rfl⟩
    constructor
    · intro hfp
      rcases (key r p hr₂ hfp).2 with h | h | h | h
      · exact hr₀ h
      · exact hr₁ h
      · exact hp.1 h
      · exact hp.2 h
    · intro hfq
      rcases (key r q hr₃ hfq).2 with h | h | h | h
      · exact hr₀ h
      · exact hr₁ h
      · exact hq.1 h
      · exact hq.2 h
  · rintro ⟨hhp, hhq⟩
    have hne0 : (univ.filter (fun d => f d = h)).Nonempty :=
      Finset.card_pos.1 (by have := hpos h; rw [hN] at this; omega)
    obtain ⟨d, hd⟩ := hne0
    simp only [mem_filter, mem_univ, true_and] at hd
    have hdp : d ≠ p := fun e => hhp (e ▸ hd).symm
    have hdq : d ≠ q := fun e => hhq (e ▸ hd).symm
    by_cases hd₀ : d = p₀ ∨ d = q₀
    · have hh₀ : h = f p₀ := by
        rcases hd₀ with rfl | rfl
        · exact hd.symm
        · rw [← hd, heq]
      have hN3 : (univ.filter (fun x => f x = h)).card = 3 := by
        rw [← hN, hh₀]
        exact h₀.1
      have : ∃ d' ∈ univ.filter (fun x => f x = h), d' ≠ p₀ ∧ d' ≠ q₀ := by
        by_contra hcon
        simp only [not_exists, not_and, not_not, ne_eq] at hcon
        have hsub : univ.filter (fun x => f x = h) ⊆ {p₀, q₀} := by
          intro x hx
          simp only [mem_insert, mem_singleton]
          by_contra hx'
          simp only [not_or] at hx'
          exact hx'.2 (hcon x hx hx'.1)
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this
        omega
      obtain ⟨d', hd', hd'₀, hd'₁⟩ := this
      simp only [mem_filter, mem_univ, true_and] at hd'
      exact ⟨d', hd'₀, hd'₁, fun e => hhp (e ▸ hd').symm, fun e => hhq (e ▸ hd').symm, hd'⟩
    · simp only [not_or] at hd₀
      exact ⟨d, hd₀.1, hd₀.2, hdp, hdq, hd⟩


/-- `lem:negator-law`(b) with the connectors given by their positions among the four connector
edges: `p₀`, `q₀` form the equal connector and `p`, `q` the other one. -/
theorem law_b_of (hk : 3 ≤ k) (col : (negator k).Edge → Fin k)
    (hcol : (negator k).IsColouring k col) (p₀ q₀ p q : Fin 4)
    (hall : ∀ i : Fin 4, i = p₀ ∨ i = q₀ ∨ i = p ∨ i = q) (hne : p₀ ≠ q₀)
    (heq : col (danglingEdge hk (Sum.inl p₀)) = col (danglingEdge hk (Sum.inl q₀)))
    (hp : p ≠ p₀ ∧ p ≠ q₀) (hq : q ≠ p₀ ∧ q ≠ q₀) :
    Function.Injective (fun j => col (residual (k := k) j)) ∧
    ∀ h : Fin k, (∃ j, col (residual j) = h) ↔
      h ≠ col (danglingEdge hk (Sum.inl p)) ∧ h ≠ col (danglingEdge hk (Sum.inl q)) := by
  -- the Parity Lemma: every color occurs on an odd number of dangling edges
  have hodd : ∀ h : Fin k,
      (univ.filter (fun d : Fin 4 ⊕ Fin (k - 2) => col (danglingEdge hk d) = h)).card % 2 = 1 := by
    intro h
    have := KempeClawFreeProofs.Parity.parity (negator k) k (isOfDegree hk) col hcol h
    rw [card_vertex hk, card_dangling_colour hk col h] at this
    rw [this]
    omega
  have hcard : Fintype.card (Fin 4 ⊕ Fin (k - 2)) = k + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have key := residual_of_fibres (col ∘ danglingEdge hk) hcard hodd (p₀ := Sum.inl p₀)
    (q₀ := Sum.inl q₀) (p := Sum.inl p) (q := Sum.inl q) (Sum.inl_injective.ne hne) heq
    ⟨Sum.inl_injective.ne hp.1, Sum.inl_injective.ne hp.2⟩
    ⟨Sum.inl_injective.ne hq.1, Sum.inl_injective.ne hq.2⟩
  refine ⟨fun j j' hjj' => ?_, fun h => ⟨?_, ?_⟩⟩
  · have := key.1 (Sum.inr j) (Sum.inr j') (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) hjj'
    simpa using this
  · rintro ⟨j, hj⟩
    exact (key.2 h).1 ⟨Sum.inr j, by simp, by simp, by simp, by simp, hj⟩
  · intro hh
    obtain ⟨d, h₀, h₁, h₂, h₃, hd⟩ := (key.2 h).2 hh
    rcases d with i | j
    · exfalso
      rcases hall i with rfl | rfl | rfl | rfl
      · exact h₀ rfl
      · exact h₁ rfl
      · exact h₂ rfl
      · exact h₃ rfl
    · exact ⟨j, hd⟩


/-- `lem:negator-law`(b): under every coloring of `W_k`, the `k - 2` residual edges have pairwise
distinct colors, and a color occurs on a residual edge exactly when it occurs on neither edge of
the unequal connector. -/
theorem law_b (hk : 3 ≤ k) (col : (negator k).Edge → Fin k)
    (hcol : (negator k).IsColouring k col) :
    Function.Injective (fun j => col (residual (k := k) j)) ∧
    ∀ h : Fin k, (∃ j, col (residual j) = h) ↔
      h ≠ col (unequalConnector hk col).1 ∧ h ≠ col (unequalConnector hk col).2 := by
  by_cases heq : col (inputA hk) = col (inputB hk)
  · have := law_b_of hk col hcol 0 1 2 3 (by decide) (by decide) heq
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    simpa only [unequalConnector, ite_eq_left heq, danglingEdge, Sum.elim_inl, Matrix.cons_val]
      using this
  · -- by `law_a`, the output connector is equal
    have hne : col (outputC hk) = col (outputD hk) := by
      by_contra hne
      exact heq ((law_a hk col hcol).2 hne)
    have := law_b_of hk col hcol 2 3 0 1 (by decide) (by decide) hne
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    simpa only [unequalConnector, ite_eq_right heq, danglingEdge, Sum.elim_inl, Matrix.cons_val]
      using this


end KempeClawFreeProofs.Negator

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.Negators.Negator
export KempeClawFreeProofs.Negator (incident_inl_iff incident_inr_iff loopless card_vertex card_dangling emap_of_not emap_b emb_emap emap_a emap_c emap_d emap_a_first emap_b_first emap_c_last emap_d_last H_isOfDegree isOfDegree beta_iff_not_delta delta_iff beta_succ_iff delta_iff_not_beta_succ beta_first_iff beta_first delta_last law_a card_dangling_colour residual_of_fibres law_b_of law_b)
end KempeClawFree.Negators.Negator
