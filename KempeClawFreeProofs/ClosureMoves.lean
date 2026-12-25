import KempeClawFree.MultipoleClosure
import KempeClawFreeProofs.Closure
import KempeClawFreeProofs.Kempe

/-!
# Lifting the Moves of `F` to `D(F)`

`lem:diagonal-closure`(a): if `c ∼_F c'`, then `diag(c) ∼_{D(F)} diag(c')`.

It suffices to lift one move. Let `c'` be obtained from `c` by the exchange of `{a, b}` on a
Kempe chain `Y` of `c`, and let `W = ι_0(Y) ∪ ι_1(Y)`. An edge `ι_j(f)` of `D(F)` lies in `W`
exactly when `f ∈ Y` (`mem_doubleSet_iff`), so the exchange of `a` and `b` on `W` turns `diag(c)`
into `diag(c')` (`swapOn_doubleSet`). The set `W` is closed for `diag(c)` (`isClosed_doubleSet`):
an end `(g, i)` of an edge `ι_j(f)` of `W` is the image of an end `g` of `f`, with
`ι_i(f) = ι_j(f)`, since either `f` is an internal edge and `i = j`, or `f` is a dangling edge and
`ι_0(f) = ι_1(f)`; the edges of `D(F)` at `(g, i)` are the images under `ι_i` of the edges of `F`
at `g`, and an edge colored `a` or `b` among them is the image of an edge colored `a` or `b` at
`g`, which lies in the Kempe chain `Y`. Then `lem:closed-set`, applied in `D(F)`, gives the
sequence of moves (`moveEquiv_diag_of_isMove`, `moveEquiv_diag`).

Neither the degree of `F` nor the properness of `c` is needed for the lift.
-/

namespace KempeClawFreeProofs.ClosureMoves

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Closure

variable (F : Multipole) {k : ℕ}

/-! ## The Embeddings of the Two Copies -/

/-- Two images `ι_i(f)` and `ι_j(f')` coincide only when `f = f'` (`sec:double`). -/
theorem iota_emap_inj {i j : Fin 2} {f f' : F.Edge}
    (h : (iota F i).emap f = (iota F j).emap f') : f = f' := by
  fin_cases i <;> fin_cases j
  · exact (iota F 0).emap_injective h
  · exact ((iota_zero_emap_eq_iota_one_emap_iff F f f').1 h).1
  · exact ((iota_zero_emap_eq_iota_one_emap_iff F f' f).1 h.symm).1.symm
  · exact (iota F 1).emap_injective h

/-- An end `(g, i)` of the edge `ι_j(f)` of `D(F)` is the image of an end `g` of `f`, and
`ι_i(f) = ι_j(f)`. -/
theorem incident_iota_emap {i j : Fin 2} {g : F.Vertex} {f : F.Edge}
    (h : (double F).Incident ⟨i, g⟩ ((iota F j).emap f)) :
    F.Incident g f ∧ (iota F i).emap f = (iota F j).emap f := by
  rw [← iota_vmap F i g] at h
  obtain ⟨f', hf'⟩ := (iota F i).exists_emap_eq g _ h
  rw [iota_emap_inj F hf'] at hf'
  refine ⟨((iota F i).incident_iff g f).2 ?_, hf'⟩
  rw [hf']
  exact h

/-! ## The Set `W` -/

/- The set `W = ι_0(Y) ∪ ι_1(Y)` of `lem:diagonal-closure`(a). -/
export KempeClawFree.MultipoleClosure.ClosureMoves (doubleSet)

theorem mem_doubleSet_iff {Y : Set F.Edge} (j : Fin 2) (f : F.Edge) :
    (iota F j).emap f ∈ doubleSet F Y ↔ f ∈ Y := by
  constructor
  · rintro (⟨f', hf', h⟩ | ⟨f', hf', h⟩)
    · exact iota_emap_inj F h ▸ hf'
    · exact iota_emap_inj F h ▸ hf'
  · intro hf
    fin_cases j
    · exact Or.inl ⟨f, hf, rfl⟩
    · exact Or.inr ⟨f, hf, rfl⟩

/-- `W` is closed for `diag(c)` when `Y` is a Kempe chain of `c` for `{a, b}`: the edges
colored `a` or `b` at an end `(g, i)` of an edge of `W` are the images under `ι_i` of the edges
colored `a` or `b` at `g`, which lie in `Y`. -/
theorem isClosed_doubleSet {c : F.Edge → Fin k} {a b : Fin k} {Y : Set F.Edge}
    (hY : IsChain c a b Y) :
    IsClosed (shareGraph (double F)) (diag F c) a b (doubleSet F Y) := by
  refine isClosed_of_forall (fun r hr => ?_) (fun r hr v hvr r' hvr' hne hab => ?_)
  · obtain ⟨j, f, rfl⟩ := exists_iota_emap_eq F r
    rw [diag_iota_emap]
    exact IsChainOf.colour hY ((mem_doubleSet_iff F j f).1 hr)
  · obtain ⟨j, f, rfl⟩ := exists_iota_emap_eq F r
    obtain ⟨i, g⟩ := v
    have hfY : f ∈ Y := (mem_doubleSet_iff F j f).1 hr
    obtain ⟨hgf, hif⟩ := incident_iota_emap F hvr
    rw [← iota_vmap F i g] at hvr'
    obtain ⟨f', rfl⟩ := (iota F i).exists_emap_eq g r' hvr'
    rw [diag_iota_emap] at hab
    rw [mem_doubleSet_iff]
    refine IsChainOf.mem_of_adj hY hfY (twoColourGraph_adj.2
      ⟨?_, IsChainOf.colour hY hfY, hab, g, hgf, ((iota F i).incident_iff g f').2 hvr'⟩)
    rintro rfl
    exact hne hif

/-- The exchange of `a` and `b` on `W` turns `diag(c)` into `diag(c')`, where `c'` is the
exchange of `a` and `b` on `Y`. -/
theorem swapOn_doubleSet (c : F.Edge → Fin k) (a b : Fin k) (Y : Set F.Edge) :
    swapOn (diag F c) a b (doubleSet F Y) = diag F (swapOn c a b Y) := by
  funext r
  obtain ⟨j, f, rfl⟩ := exists_iota_emap_eq F r
  rw [diag_iota_emap]
  by_cases hf : f ∈ Y
  · rw [swapOn_of_mem ((mem_doubleSet_iff F j f).2 hf), swapOn_of_mem hf, diag_iota_emap]
  · rw [swapOn_of_notMem (fun h => hf ((mem_doubleSet_iff F j f).1 h)), swapOn_of_notMem hf,
      diag_iota_emap]

/-! ## `lem:diagonal-closure`(a) -/

/-- `lem:diagonal-closure`(a) for one move: if `c'` is obtained from `c` by a move of `F`, then
`diag(c')` is obtained from `diag(c)` by a sequence of moves of `D(F)`. -/
theorem moveEquiv_diag_of_isMove {c c' : F.Edge → Fin k} (h : IsMove c c') :
    MoveEquiv (diag F c) (diag F c') := by
  obtain ⟨a, b, Y, -, hY, rfl⟩ := h
  rw [← swapOn_doubleSet]
  exact moveEquiv_swapOn (isClosed_doubleSet F hY)

/--
Proves part of Lemma 5.3 (`lem:diagonal-closure`) of the paper.
If `c ∼_F c'`, then `diag(c) ∼_{D(F)} diag(c')` (part (a)).
-/
theorem moveEquiv_diag {c c' : F.Edge → Fin k} (h : MoveEquiv c c') :
    MoveEquiv (diag F c) (diag F c') := by
  unfold MoveEquiv at h
  induction h with
  | refl => exact MoveEquiv.refl _
  | tail _ hmove ih => exact ih.trans (moveEquiv_diag_of_isMove F hmove)

end KempeClawFreeProofs.ClosureMoves
