import KempeClawFree.MultipoleClosure
import KempeClawFreeProofs.Glue
import Mathlib.Tactic.FinCases

/-!
# Two Copies of a Multipole

The multigraph `D(F)` of `sec:double` glues two copies of a multipole `F` along its dangling
edges: every dangling edge of `F` becomes a cross edge between its two copies. It is defined in
`KempeClawFree.MultipoleClosure` as the glue of the two copies. This file proves
`lem:closure-graph`, together with the properties of the projections that the reverse direction of
`thm:equivalence` takes from `lem:diagonal-closure`(b).

* `double F` is `D(F)`, with the vertices `(g, j)` for `j : Fin 2`. It has no dangling edge and
  has degree `k` when `F` has (`lem:closure-graph`(a)), it is connected when `F` is connected
  and has a dangling edge (`lem:closure-graph`(d)), and it has twice the internal vertices of
  `F`.
* `iota j` is the embedding `ι_j` of the copy `j`, `diag c` the diagonal coloring and `pr j`
  the projection to the copy `j`. The diagonal coloring of a coloring is a coloring with
  `pr j (diag c) = c` (`lem:closure-graph`(b)), and `pr j` maps colorings to colorings
  (`lem:closure-graph`(c)) and P-related pairs to P-related pairs, which is the form of
  `lem:diagonal-closure`(b) that the reverse direction of `thm:equivalence` uses.
-/

namespace KempeClawFreeProofs.Closure

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue

variable (F : Multipole) {k : ℕ}

export KempeClawFree.MultipoleClosure.Closure (zero_ne_one_fin2)

export KempeClawFree.MultipoleClosure.Closure (copies)

export KempeClawFree.MultipoleClosure.Closure (doubleDrop)

export KempeClawFree.MultipoleClosure.Closure (doubleDrop_eq_some_iff)

export KempeClawFree.MultipoleClosure.Closure (doubleDrop_eq_none_iff)

export KempeClawFree.MultipoleClosure.Closure (pairing)

theorem pairing_drop_one {f : F.Edge} (hf : F.IsDangling f) :
    (pairing F).drop ⟨1, f⟩ = some ⟨0, f⟩ :=
  (doubleDrop_eq_some_iff F).2 ⟨rfl, hf, rfl⟩

theorem pairing_drop_zero (f : F.Edge) : (pairing F).drop ⟨0, f⟩ = none := by
  show doubleDrop F ⟨0, f⟩ = none
  exact (doubleDrop_eq_none_iff F).2 fun h => zero_ne_one_fin2 h.1

theorem pairing_drop_of_not_isDangling {f : F.Edge} (hf : ¬ F.IsDangling f) (j : Fin 2) :
    (pairing F).drop ⟨j, f⟩ = none :=
  (doubleDrop_eq_none_iff F).2 fun h => hf h.2

/- The multigraph `D(F)` of `sec:double`: two copies of `F`, in which every dangling edge of
`F` becomes a cross edge between its two copies. -/
export KempeClawFree.MultipoleClosure.Closure (double)

export KempeClawFree.MultipoleClosure.Closure (iota)

export KempeClawFree.MultipoleClosure.Closure (pr)

export KempeClawFree.MultipoleClosure.Closure (diag)

@[simp] theorem iota_vmap (j : Fin 2) (v : F.Vertex) : (iota F j).vmap v = ⟨j, v⟩ := rfl

theorem iota_zero_emap_val (f : F.Edge) : ((iota F 0).emap f).1 = ⟨0, f⟩ :=
  (pairing F).emb_emap_of_kept (pairing_drop_zero F f)

theorem iota_one_emap_val_of_isDangling {f : F.Edge} (hf : F.IsDangling f) :
    ((iota F 1).emap f).1 = ⟨0, f⟩ :=
  (pairing F).emb_emap_of_drop (pairing_drop_one F hf)

theorem iota_one_emap_val_of_not_isDangling {f : F.Edge} (hf : ¬ F.IsDangling f) :
    ((iota F 1).emap f).1 = ⟨1, f⟩ :=
  (pairing F).emb_emap_of_kept (pairing_drop_of_not_isDangling F hf 1)

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
`ι_0(f) = ι_1(f')` holds exactly when `f = f'` is a dangling edge (`sec:double`).
-/
theorem iota_zero_emap_eq_iota_one_emap_iff (f f' : F.Edge) :
    (iota F 0).emap f = (iota F 1).emap f' ↔ f = f' ∧ F.IsDangling f := by
  rw [← Subtype.val_inj, iota_zero_emap_val]
  by_cases hf' : F.IsDangling f'
  · rw [iota_one_emap_val_of_isDangling F hf', sigma_mk_injective.eq_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, hf'⟩
    · exact fun h => h.1
  · rw [iota_one_emap_val_of_not_isDangling F hf']
    constructor
    · intro h
      exact (zero_ne_one_fin2 (congrArg Sigma.fst h)).elim
    · rintro ⟨rfl, hf⟩
      exact absurd hf hf'

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
Every edge of `D(F)` is an image of `ι_0` or of `ι_1` (`sec:double`).
-/
theorem exists_iota_emap_eq (r : (double F).Edge) : ∃ j f, (iota F j).emap f = r :=
  (pairing F).exists_emb_emap_eq r

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
`D(F)` is loopless and `k`-regular when `F` has degree `k` (part (a)).
-/
theorem isOfDegree_double (hF : F.IsOfDegree k) : (double F).IsOfDegree k :=
  (pairing F).isOfDegree fun _ => hF

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
`D(F)` has no dangling edge.
-/
theorem not_isDangling_double (r : (double F).Edge) : ¬ (double F).IsDangling r := by
  obtain ⟨⟨j, f⟩, hkept⟩ := r
  rw [(pairing F).isDangling_glue_iff]
  rintro ⟨hf, hp⟩
  fin_cases j
  · exact (pairing F).partner_eq_none_iff.1 hp ⟨1, f⟩ (pairing_drop_one F hf)
  · exact hkept.not_drop _ (pairing_drop_one F hf)

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
`D(F)` is connected when `F` is connected and has a dangling edge (part (d)).
-/
theorem connected_double (hF : Connected F) (hd : ∃ f, F.IsDangling f) :
    Connected (double F) := by
  refine (pairing F).connected (fun _ => hF) ?_
  obtain ⟨f, hf⟩ := hd
  have hadj : (pairing F).componentGraph.Adj 1 0 :=
    ((pairing F).componentGraph_adj 1 0).2
      ⟨by decide, ⟨1, f⟩, ⟨0, f⟩, pairing_drop_one F hf, Or.inl ⟨rfl, rfl⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨0⟩⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.symm.reachable
  · exact hadj.reachable
  · exact SimpleGraph.Reachable.refl _

/- `D(F)` has twice the internal vertices of `F`. -/
theorem card_vertex_double : Nat.card (double F).Vertex = 2 * Nat.card F.Vertex := by
  rw [(pairing F).card_vertex]
  show ∑ _j : Fin 2, Nat.card F.Vertex = 2 * Nat.card F.Vertex
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The two colorings of a pair agree under the diagonal coloring. -/
theorem diag_agree (c : F.Edge → Fin k) (e r : Edge (copies F)) (h : (pairing F).drop e = some r) :
    (fun _ : Fin 2 => c) e.1 e.2 = (fun _ : Fin 2 => c) r.1 r.2 := by
  obtain ⟨-, -, rfl⟩ := (doubleDrop_eq_some_iff F).1 h
  rfl

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
The diagonal coloring of `c` restricts to `c` on every copy (part (b)).
-/
theorem pr_diag (j : Fin 2) (c : F.Edge → Fin k) : pr F j (diag F c) = c :=
  (pairing F).restrict_colouring (fun _ => c) (diag_agree F c) j

theorem diag_iota_emap (c : F.Edge → Fin k) (j : Fin 2) (f : F.Edge) :
    diag F c ((iota F j).emap f) = c f :=
  congrFun (pr_diag F j c) f

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
The diagonal coloring of a coloring is a coloring (part (b)).
-/
theorem isColouring_diag {c : F.Edge → Fin k} (hc : F.IsColouring k c) :
    (double F).IsColouring k (diag F c) :=
  (pairing F).isColouring_colouring (fun _ => c) (diag_agree F c) fun _ => hc

/--
Proves part of Lemma 5.2 (`lem:closure-graph`) of the paper.
The projection of a coloring is a coloring (part (c)).
-/
theorem isColouring_pr (j : Fin 2) {φ : (double F).Edge → Fin k}
    (hφ : (double F).IsColouring k φ) : F.IsColouring k (pr F j φ) :=
  (iota F j).isColouring_restrict hφ

/--
Proves part of Lemma 5.3 (`lem:diagonal-closure`) of the paper.
If two colorings of `D(F)` differ only by exchanging two colors `a` and `b` on some edges, then so
do their restrictions to each copy of `F` (part (b)).
-/
theorem pRelated_pr (j : Fin 2) {a b : Fin k} {φ φ' : (double F).Edge → Fin k}
    (h : PRelated a b φ φ') : PRelated a b (pr F j φ) (pr F j φ') :=
  (iota F j).pRelated_restrict h

end KempeClawFreeProofs.Closure
