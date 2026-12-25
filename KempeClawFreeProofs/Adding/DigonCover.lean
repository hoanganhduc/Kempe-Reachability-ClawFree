import KempeClawFree.DigonSeries
import KempeClawFreeProofs.Cut

/-!
# Digon Covers: The Abstract Lift of a Coloring and of Moves

`lem:reduct`(b) and the paragraph before `lem:digon` describe, for a multipole `F` of degree
three and a multipole `F'` obtained from `F` by inserting digons into edges in series and then
placing fixed colors `3, …, k - 1` on further edges, a lift `\widetilde c` of a coloring `c` of
`F` to a coloring of `F'`. This file records the combinatorial data behind this construction
once, as a `DigonCover`, and proves `lem:digon` for it: the lift of a coloring is a coloring,
and the lift of a move, or of a sequence of moves, of `F` is a sequence of moves of `F'`.

* `DigonCover F' F k` packages, for every edge of `F'`, whether it is an added edge, with a fixed
  color at least `3` and one of each color at every vertex (`existsUnique_added`,
  `lem:reduct`(a)), or lies over an edge of `F` or is a parallel edge of a digon inserted into an
  edge of `F`; and, for every vertex of `F'`, whether it is an original vertex, whose non-added
  edges lie bijectively over the edges of a vertex of `F` (`original_of_nonadded`,
  `original_existsUnique`), or a digon vertex, whose non-added edges are one edge over an edge `ε`
  of `F` and the two parallel edges of its digon on `ε` (`digon_of_nonadded`, `digon_over`,
  `digon_first`, `digon_second`).
* `lift` is the coloring `\widetilde c` of the paragraph before `lem:digon`, and
  `isColouring_lift` shows that it is a coloring of `F'` whenever `c` is a coloring of `F`.
* `moveEquiv_lift_of_isMove` and `moveEquiv_lift` are `lem:digon`: a move, respectively a sequence
  of moves, of `F` with a pair of colors lifts to a sequence of moves of `F'`.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical

variable {F' F : Multipole} {k : ℕ}

/-! ## The Other Two Colors of `Fin 3` -/

/- The other two colors of `Fin 3` besides `x`, the smaller first (`def:digon`). -/
export KempeClawFree.DigonSeries.Adding (otherTwoD)

theorem otherTwoD_fst_ne (x : Fin 3) : (otherTwoD x).1 ≠ x := by fin_cases x <;> decide
theorem otherTwoD_snd_ne (x : Fin 3) : (otherTwoD x).2 ≠ x := by fin_cases x <;> decide
theorem otherTwoD_fst_ne_snd (x : Fin 3) : (otherTwoD x).1 ≠ (otherTwoD x).2 := by
  fin_cases x <;> decide

/-- **The reordering fact behind `lem:digon`(b).** Exchanging `a` and `b` at a digon whose edge
had the color `x`, one of `a` and `b`, replaces the color `x` of the parallel edge colored in
`{a, b}` by `y`, the other of `a` and `b`, and leaves the color of the other parallel edge
unchanged; the two resulting colors are the two colors of `otherTwoD y`, possibly in the wrong
order, and exchanging these two colors puts them in the order of `otherTwoD y`. -/
theorem otherTwoD_reorder (a b x : Fin 3) (hab : a ≠ b) (hx : x = a ∨ x = b) :
    (letI y := Equiv.swap a b x
     letI new1 := if (otherTwoD x).1 = y then x else (otherTwoD x).1
     letI new2 := if (otherTwoD x).2 = y then x else (otherTwoD x).2
     (new1 = (otherTwoD y).1 ∧ new2 = (otherTwoD y).2) ∨
       (Equiv.swap (otherTwoD y).1 (otherTwoD y).2 new1 = (otherTwoD y).1 ∧
         Equiv.swap (otherTwoD y).1 (otherTwoD y).2 new2 = (otherTwoD y).2)) := by
  revert a b x; decide

/-- `otherTwoD_reorder`, stated without the intermediate `let`s, ready to `rcases`. -/
theorem otherTwoD_reorder' (a b x : Fin 3) (hab : a ≠ b) (hx : x = a ∨ x = b) :
    ((if (otherTwoD x).1 = Equiv.swap a b x then x else (otherTwoD x).1) =
        (otherTwoD (Equiv.swap a b x)).1 ∧
      (if (otherTwoD x).2 = Equiv.swap a b x then x else (otherTwoD x).2) =
        (otherTwoD (Equiv.swap a b x)).2) ∨
    (Equiv.swap (otherTwoD (Equiv.swap a b x)).1 (otherTwoD (Equiv.swap a b x)).2
          (if (otherTwoD x).1 = Equiv.swap a b x then x else (otherTwoD x).1) =
        (otherTwoD (Equiv.swap a b x)).1 ∧
      Equiv.swap (otherTwoD (Equiv.swap a b x)).1 (otherTwoD (Equiv.swap a b x)).2
          (if (otherTwoD x).2 = Equiv.swap a b x then x else (otherTwoD x).2) =
        (otherTwoD (Equiv.swap a b x)).2) :=
  otherTwoD_reorder a b x hab hx

/-- A color `y ≠ x` lies in `{a, b}` exactly when it is the exchange of `a` and `b` at `x`,
given `x ∈ {a, b}`: used to test membership in `liftChain` at a parallel edge. -/
theorem mem_pair_iff_eq_swap (a b x y : Fin 3) (hab : a ≠ b) (hx : x = a ∨ x = b) (hyx : y ≠ x) :
    (y = a ∨ y = b) ↔ y = Equiv.swap a b x := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

/-- Casting to `Fin k` commutes with exchanging two colors. -/
theorem castLE_swap (hk : 3 ≤ k) (a b x : Fin 3) :
    Equiv.swap (a.castLE hk) (b.castLE hk) (x.castLE hk) = (Equiv.swap a b x).castLE hk := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  rcases eq_or_ne x b with rfl | hxb
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
      Equiv.swap_apply_of_ne_of_ne (fun h => hxa (Fin.castLE_injective hk h))
        (fun h => hxb (Fin.castLE_injective hk h))]

/-- If exchanging `p` and `q` at `x` gives `p`, then `x` was `q`. -/
theorem eq_of_swap_eq_left {p q x : Fin 3} (h : Equiv.swap p q x = p) : x = q := by
  have := congrArg (Equiv.swap p q) h
  simpa using this

/-- If exchanging `p` and `q` at `x` gives `q`, then `x` was `p`. -/
theorem eq_of_swap_eq_right {p q x : Fin 3} (h : Equiv.swap p q x = q) : x = p := by
  have := congrArg (Equiv.swap p q) h
  simpa using this

/-- A color of `Fin 3` cast into `Fin k` is less than `3`. -/
theorem castLE_lt_three (hk : 3 ≤ k) (z : Fin 3) : (z.castLE hk).val < 3 := by
  simp [Fin.castLE]

/-! ## The Cover -/

/- A digon cover of `F` by `F'` (`lem:reduct`(b), before `lem:digon`): the local incidence data
that lets a coloring of `F` lift to a coloring of `F'`. The fields constrain the edges at each
vertex only; they do not say that the digons of an edge lie in series, and `lem:digon`(a) is
not proved for this structure. -/
export KempeClawFree.DigonSeries.Adding (DigonCover)
namespace DigonCover
export KempeClawFree.DigonSeries.Adding.DigonCover (rec casesOn vertex original_of_nonadded recOn noConfusion digon_of_nonadded digon_second ctorIdx existsUnique_added original_existsUnique IsParallel noConfusionType digon_over IsFirst not_isAdded_of_isParallel IsAdded mk addedColour_mem overEdge digon_first addedColour)
end DigonCover

namespace DigonCover

variable (D : DigonCover F' F k)

/-! ## The Lift of a Coloring -/

/- The lift `\widetilde c` of a coloring `c` of `F` to `F'` (the paragraph before `lem:digon`):
the fixed color on an added edge, the color `c (D.overEdge e)` on an edge over an edge of `F`, and,
on a parallel edge, the smaller or larger of the other two colors of `c (D.overEdge e)`. -/
export KempeClawFree.DigonSeries.Adding.DigonCover (lift)

theorem lift_of_added (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e : F'.Edge} (h : D.IsAdded e) :
    (D.lift hk c e).val = D.addedColour e := by unfold lift; rw [dite_eq_left h]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_of_added)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem lift_val_lt_three (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e : F'.Edge} (h : ¬ D.IsAdded e) :
    (D.lift hk c e).val < 3 := by
  unfold lift
  rw [dite_eq_right h]
  split_ifs <;> simp [Fin.castLE]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_val_lt_three)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem lift_of_not_added_not_parallel (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e : F'.Edge}
    (h : ¬ D.IsAdded e) (hp : ¬ D.IsParallel e) : D.lift hk c e = (c (D.overEdge e)).castLE hk := by
  unfold lift; rw [dite_eq_right h, ite_eq_right hp]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_of_not_added_not_parallel)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem lift_of_first (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e : F'.Edge} (h : ¬ D.IsAdded e)
    (hp : D.IsParallel e) (hf : D.IsFirst e) :
    D.lift hk c e = (otherTwoD (c (D.overEdge e))).1.castLE hk := by
  unfold lift; rw [dite_eq_right h, ite_eq_left hp, ite_eq_left hf]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_of_first)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem lift_of_second (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e : F'.Edge} (h : ¬ D.IsAdded e)
    (hp : D.IsParallel e) (hf : ¬ D.IsFirst e) :
    D.lift hk c e = (otherTwoD (c (D.overEdge e))).2.castLE hk := by
  unfold lift; rw [dite_eq_right h, ite_eq_left hp, ite_eq_right hf]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_of_second)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- An added edge and a non-added edge always get different colors under the lift. -/
theorem lift_added_ne_not (hk : 3 ≤ k) (c : F.Edge → Fin 3) {e f : F'.Edge} (ha : D.IsAdded e)
    (hna : ¬ D.IsAdded f) : D.lift hk c e ≠ D.lift hk c f := by
  intro heq
  have h1 := (D.addedColour_mem ha).1
  have h2 := D.lift_val_lt_three hk c hna
  have heqval : (D.lift hk c e).val = (D.lift hk c f).val := by rw [heq]
  rw [D.lift_of_added hk c ha] at heqval
  omega

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_added_ne_not)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-! ### Properness of the Lift at an Original Vertex -/

/-- At an original vertex, two distinct non-added edges lie over distinct edges of `F`, hence get
distinct colors under the lift: the non-added part of `lem:reduct`(a) at an original vertex. -/
theorem lift_ne_of_original (hk : 3 ≤ k) {c : F.Edge → Fin 3} (hc : F.IsColouring 3 c)
    {v : F'.Vertex} {vF : F.Vertex} (hv : D.vertex v = Sum.inl vF) {e f : F'.Edge}
    (hve : F'.Incident v e) (hvf : F'.Incident v f) (hef : e ≠ f) (hae : ¬ D.IsAdded e)
    (haf : ¬ D.IsAdded f) : D.lift hk c e ≠ D.lift hk c f := by
  obtain ⟨hpe, hoe⟩ := D.original_of_nonadded hv hve hae
  obtain ⟨hpf, hof⟩ := D.original_of_nonadded hv hvf haf
  have hovne : D.overEdge e ≠ D.overEdge f := by
    intro heq
    obtain ⟨e', -, hu⟩ := D.original_existsUnique hv (D.overEdge e) hoe
    have h1 : e = e' := hu e ⟨hve, hae, rfl⟩
    have h2 : f = e' := hu f ⟨hvf, haf, heq.symm⟩
    exact hef (h1.trans h2.symm)
  have hcne : c (D.overEdge e) ≠ c (D.overEdge f) := hc vF (D.overEdge e) (D.overEdge f) hoe hof hovne
  rw [D.lift_of_not_added_not_parallel hk c hae hpe, D.lift_of_not_added_not_parallel hk c haf hpf]
  intro heq
  exact hcne (Fin.castLE_injective hk heq)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_ne_of_original)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-! ### Properness of the Lift at a Digon Vertex -/

/-- At a digon vertex, the edge over `ε` and the two parallel edges of its digon get pairwise
distinct colors under the lift: the non-added part of `lem:reduct`(a) at a digon vertex, and the
case of `lem:digon`'s paragraph that the three colors at a digon are distinct. -/
theorem lift_ne_of_digon (hk : 3 ≤ k) (c : F.Edge → Fin 3) {v : F'.Vertex} {ε : F.Edge}
    (hv : D.vertex v = Sum.inr ε) {e f : F'.Edge} (hve : F'.Incident v e)
    (hvf : F'.Incident v f) (hef : e ≠ f) (hae : ¬ D.IsAdded e) (haf : ¬ D.IsAdded f) :
    D.lift hk c e ≠ D.lift hk c f := by
  have hoe : D.overEdge e = ε := D.digon_of_nonadded hv hve hae
  have hof : D.overEdge f = ε := D.digon_of_nonadded hv hvf haf
  by_cases hpe : D.IsParallel e
  · by_cases hpf : D.IsParallel f
    · -- both parallel: `IsFirst` distinguishes them, since equal `IsFirst` forces `e = f`
      by_cases hfe : D.IsFirst e
      · by_cases hff : D.IsFirst f
        · obtain ⟨e', -, hu⟩ := D.digon_first hv
          exact absurd ((hu e ⟨hve, hpe, hfe, hoe⟩).trans (hu f ⟨hvf, hpf, hff, hof⟩).symm) hef
        · rw [D.lift_of_first hk c hae hpe hfe, D.lift_of_second hk c haf hpf hff, hoe, hof]
          exact fun h => otherTwoD_fst_ne_snd _ (Fin.castLE_injective hk h)
      · by_cases hff : D.IsFirst f
        · rw [D.lift_of_second hk c hae hpe hfe, D.lift_of_first hk c haf hpf hff, hoe, hof]
          exact fun h => (otherTwoD_fst_ne_snd _ (Fin.castLE_injective hk h).symm)
        · obtain ⟨e', -, hu⟩ := D.digon_second hv
          exact absurd ((hu e ⟨hve, hpe, hfe, hoe⟩).trans (hu f ⟨hvf, hpf, hff, hof⟩).symm) hef
    · -- `e` parallel, `f` the over edge
      rw [D.lift_of_not_added_not_parallel hk c haf hpf, hof]
      by_cases hfe : D.IsFirst e
      · rw [D.lift_of_first hk c hae hpe hfe, hoe]
        exact fun h => otherTwoD_fst_ne _ (Fin.castLE_injective hk h)
      · rw [D.lift_of_second hk c hae hpe hfe, hoe]
        exact fun h => otherTwoD_snd_ne _ (Fin.castLE_injective hk h)
  · by_cases hpf : D.IsParallel f
    · -- `f` parallel, `e` the over edge
      rw [D.lift_of_not_added_not_parallel hk c hae hpe, hoe]
      by_cases hff : D.IsFirst f
      · rw [D.lift_of_first hk c haf hpf hff, hof]
        exact fun h => (otherTwoD_fst_ne _ (Fin.castLE_injective hk h).symm)
      · rw [D.lift_of_second hk c haf hpf hff, hof]
        exact fun h => (otherTwoD_snd_ne _ (Fin.castLE_injective hk h).symm)
    · -- both the over edge: this forces `e = f`, contradicting `hef`
      obtain ⟨e', -, hu⟩ := D.digon_over hv
      exact absurd ((hu e ⟨hve, hae, hpe, hoe⟩).trans (hu f ⟨hvf, haf, hpf, hof⟩).symm) hef

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_ne_of_digon)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/- **The lift of a coloring is a coloring (`lem:digon`'s paragraph).** -/
theorem isColouring_lift (hk : 3 ≤ k) {c : F.Edge → Fin 3} (hc : F.IsColouring 3 c) :
    F'.IsColouring k (D.lift hk c) := by
  intro v e f hve hvf hef
  by_cases hae : D.IsAdded e
  · by_cases haf : D.IsAdded f
    · intro heq
      apply hef
      have hcol : D.addedColour e = D.addedColour f := by
        rw [← D.lift_of_added hk c hae, ← D.lift_of_added hk c haf, heq]
      have h3 := D.addedColour_mem hae
      obtain ⟨e', he'⟩ := D.existsUnique_added v ⟨D.addedColour e, h3.2⟩ h3.1
      have hee' : e = e' := he'.2 e ⟨hve, hae, rfl⟩
      have hfe' : f = e' := he'.2 f ⟨hvf, haf, by rw [← hcol]⟩
      rw [hee', hfe']
    · exact D.lift_added_ne_not hk c hae haf
  · by_cases haf : D.IsAdded f
    · exact (D.lift_added_ne_not hk c haf hae).symm
    · rcases hdv : D.vertex v with vF | ε
      · exact D.lift_ne_of_original hk hc hdv hve hvf hef hae haf
      · exact D.lift_ne_of_digon hk c hdv hve hvf hef hae haf

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (isColouring_lift)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-! ## Lifting a Move -/

/- The set of edges of `F'` used in the main exchange of `lem:digon`(b): the non-added edges
lying over an edge of the Kempe chain `Y`, together with the parallel edge of every digon on an
edge of `Y` that is colored in `{a, b}` under the lift. -/
export KempeClawFree.DigonSeries.Adding.DigonCover (liftChain)

theorem not_isAdded_of_lift_eq_castLE (hk : 3 ≤ k) (c : F.Edge → Fin 3) {f : F'.Edge} {x : Fin 3}
    (hf : D.lift hk c f = x.castLE hk) : ¬ D.IsAdded f := by
  intro haf
  have h1 := (D.addedColour_mem haf).1
  have h2 : (D.lift hk c f).val = x.val := by rw [hf]; simp [Fin.castLE]
  rw [D.lift_of_added hk c haf] at h2
  omega

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (not_isAdded_of_lift_eq_castLE)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem not_isAdded_of_mem_pair (hk : 3 ≤ k) (c : F.Edge → Fin 3) {f : F'.Edge} {x y : Fin 3}
    (hf : D.lift hk c f = x.castLE hk ∨ D.lift hk c f = y.castLE hk) : ¬ D.IsAdded f :=
  hf.elim (D.not_isAdded_of_lift_eq_castLE hk c) (D.not_isAdded_of_lift_eq_castLE hk c)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (not_isAdded_of_mem_pair)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- `liftChain` is closed at an original vertex: the non-added part of `lem:digon`(a) at an
original vertex, transporting closedness of `Y` in `F` through the bijection `overEdge`. -/
theorem closedAt_liftChain_of_original (hk : 3 ≤ k) {c : F.Edge → Fin 3}
    {a b : Fin 3} {Y : Set F.Edge} (hYcl : ∀ w, ClosedAt c a b Y w) {v : F'.Vertex}
    {vF : F.Vertex} (hv : D.vertex v = Sum.inl vF) :
    ClosedAt (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) v := by
  rintro e ⟨hae, hoeY, -⟩ hve f hvf hne hf
  have haf := D.not_isAdded_of_mem_pair hk c hf
  obtain ⟨-, hoevFe⟩ := D.original_of_nonadded hv hve hae
  obtain ⟨hpf, hoevFf⟩ := D.original_of_nonadded hv hvf haf
  have hcf : c (D.overEdge f) = a ∨ c (D.overEdge f) = b := by
    rw [D.lift_of_not_added_not_parallel hk c haf hpf] at hf
    rcases hf with hf | hf
    · exact Or.inl (Fin.castLE_injective hk hf)
    · exact Or.inr (Fin.castLE_injective hk hf)
  have hovne : D.overEdge f ≠ D.overEdge e := by
    intro heq
    obtain ⟨e', -, hu⟩ := D.original_existsUnique hv (D.overEdge e) hoevFe
    exact hne (((hu f ⟨hvf, haf, heq⟩)).trans (hu e ⟨hve, hae, rfl⟩).symm)
  have hoefY : D.overEdge f ∈ Y := hYcl vF (D.overEdge e) hoeY hoevFe (D.overEdge f) hoevFf hovne hcf
  exact ⟨haf, hoefY, hf⟩

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (closedAt_liftChain_of_original)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- `liftChain` is closed at a digon vertex: every non-added edge there lies over the same edge
`ε` of `F`, so it is in `liftChain` as soon as one of them is. -/
theorem closedAt_liftChain_of_digon (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3}
    {Y : Set F.Edge} {v : F'.Vertex} {ε : F.Edge} (hv : D.vertex v = Sum.inr ε) :
    ClosedAt (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) v := by
  rintro e ⟨hae, hoeY, -⟩ hve f hvf hne hf
  have haf := D.not_isAdded_of_mem_pair hk c hf
  have hoe : D.overEdge e = ε := D.digon_of_nonadded hv hve hae
  have hof : D.overEdge f = ε := D.digon_of_nonadded hv hvf haf
  have hofY : D.overEdge f ∈ Y := by rw [hof, ← hoe]; exact hoeY
  exact ⟨haf, hofY, hf⟩

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (closedAt_liftChain_of_digon)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- `liftChain` is closed (`lem:digon`(a), the check behind the main exchange). -/
theorem isClosed_liftChain (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    {Y : Set F.Edge} (hYcl : ∀ w, ClosedAt c a b Y w) :
    IsClosed (shareGraph F') (D.lift hk c) (a.castLE hk) (b.castLE hk)
      (D.liftChain hk c a b Y) := by
  rw [isClosed_iff_forall_closedAt]
  refine ⟨fun e he => he.2.2, fun v => ?_⟩
  rcases hdv : D.vertex v with vF | ε
  · exact D.closedAt_liftChain_of_original hk hYcl hdv
  · exact D.closedAt_liftChain_of_digon hk c hdv

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (isClosed_liftChain)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The first move of `lem:digon`(b): the exchange of `a` and `b` on `liftChain`. -/
theorem moveEquiv_lift_step1 (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3}
    {Y : Set F.Edge} (hYcl : ∀ w, ClosedAt c a b Y w) :
    MoveEquiv (D.lift hk c)
      (swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y)) :=
  moveEquiv_swapOn (D.isClosed_liftChain hk hYcl)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (moveEquiv_lift_step1)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-! ## The Second Move: Reordering the Parallel Edges -/

/-- The group of parallel edges of the digons on an edge of `Y` colored `x` under `c`: the group
that `lem:digon`(b) exchanges together, if at all, after the main exchange. -/
def fixGroup (c : F.Edge → Fin 3) (Y : Set F.Edge) (x : Fin 3) : Set F'.Edge :=
  {e | D.IsParallel e ∧ D.overEdge e ∈ Y ∧ c (D.overEdge e) = x}

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (fixGroup)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The value that the main exchange gives to the edge over `ε`, at a digon on `ε ∈ Y`. -/
theorem swapOn_lift_eq_over (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3}
    {Y : Set F.Edge} {v : F'.Vertex} {ε : F.Edge} (hv : D.vertex v = Sum.inr ε) (hY : ε ∈ Y)
    (hx : c ε = a ∨ c ε = b) {e : F'.Edge} (hve : F'.Incident v e) (hae : ¬ D.IsAdded e)
    (hpe : ¬ D.IsParallel e) :
    swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) e =
      (Equiv.swap a b (c ε)).castLE hk := by
  have hoe : D.overEdge e = ε := D.digon_of_nonadded hv hve hae
  have hlift : D.lift hk c e = (c ε).castLE hk := by
    rw [D.lift_of_not_added_not_parallel hk c hae hpe, hoe]
  have hmem : e ∈ D.liftChain hk c a b Y := by
    refine ⟨hae, by rw [hoe]; exact hY, ?_⟩
    rw [hlift]
    rcases hx with hx | hx
    · exact Or.inl (by rw [hx])
    · exact Or.inr (by rw [hx])
  rw [swapOn_of_mem hmem, hlift, castLE_swap]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (swapOn_lift_eq_over)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The value that the main exchange gives to the first parallel edge of a digon on `ε ∈ Y`. -/
theorem swapOn_lift_eq_first (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    {Y : Set F.Edge} {v : F'.Vertex} {ε : F.Edge} (hv : D.vertex v = Sum.inr ε) (hY : ε ∈ Y)
    (hx : c ε = a ∨ c ε = b) {e : F'.Edge} (hve : F'.Incident v e) (hpe : D.IsParallel e)
    (hfe : D.IsFirst e) :
    swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) e =
      (if (otherTwoD (c ε)).1 = Equiv.swap a b (c ε) then c ε
        else (otherTwoD (c ε)).1).castLE hk := by
  have hae : ¬ D.IsAdded e := D.not_isAdded_of_isParallel hpe
  have hoe : D.overEdge e = ε := D.digon_of_nonadded hv hve hae
  have hlift : D.lift hk c e = (otherTwoD (c ε)).1.castLE hk := by
    rw [D.lift_of_first hk c hae hpe hfe, hoe]
  by_cases h : (otherTwoD (c ε)).1 = Equiv.swap a b (c ε)
  · rw [ite_eq_left h]
    have hmem : e ∈ D.liftChain hk c a b Y := by
      refine ⟨hae, by rw [hoe]; exact hY, ?_⟩
      rw [hlift, h]
      rcases hx with hx | hx
      · exact Or.inr (by rw [hx, Equiv.swap_apply_left])
      · exact Or.inl (by rw [hx, Equiv.swap_apply_right])
    rw [swapOn_of_mem hmem, hlift, h, castLE_swap]
    simp
  · rw [ite_eq_right h]
    have hnmem : e ∉ D.liftChain hk c a b Y := by
      rintro ⟨-, -, hmem⟩
      rw [hlift] at hmem
      have h1 : (otherTwoD (c ε)).1 = a ∨ (otherTwoD (c ε)).1 = b := by
        rcases hmem with hmem | hmem
        · exact Or.inl (Fin.castLE_injective hk hmem)
        · exact Or.inr (Fin.castLE_injective hk hmem)
      exact h ((mem_pair_iff_eq_swap a b (c ε) _ hab hx (otherTwoD_fst_ne _)).1 h1)
    rw [swapOn_of_notMem hnmem, hlift]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (swapOn_lift_eq_first)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The value that the main exchange gives to the second parallel edge of a digon on `ε ∈ Y`. -/
theorem swapOn_lift_eq_second (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    {Y : Set F.Edge} {v : F'.Vertex} {ε : F.Edge} (hv : D.vertex v = Sum.inr ε) (hY : ε ∈ Y)
    (hx : c ε = a ∨ c ε = b) {e : F'.Edge} (hve : F'.Incident v e) (hpe : D.IsParallel e)
    (hfe : ¬ D.IsFirst e) :
    swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y) e =
      (if (otherTwoD (c ε)).2 = Equiv.swap a b (c ε) then c ε
        else (otherTwoD (c ε)).2).castLE hk := by
  have hae : ¬ D.IsAdded e := D.not_isAdded_of_isParallel hpe
  have hoe : D.overEdge e = ε := D.digon_of_nonadded hv hve hae
  have hlift : D.lift hk c e = (otherTwoD (c ε)).2.castLE hk := by
    rw [D.lift_of_second hk c hae hpe hfe, hoe]
  by_cases h : (otherTwoD (c ε)).2 = Equiv.swap a b (c ε)
  · rw [ite_eq_left h]
    have hmem : e ∈ D.liftChain hk c a b Y := by
      refine ⟨hae, by rw [hoe]; exact hY, ?_⟩
      rw [hlift, h]
      rcases hx with hx | hx
      · exact Or.inr (by rw [hx, Equiv.swap_apply_left])
      · exact Or.inl (by rw [hx, Equiv.swap_apply_right])
    rw [swapOn_of_mem hmem, hlift, h, castLE_swap]
    simp
  · rw [ite_eq_right h]
    have hnmem : e ∉ D.liftChain hk c a b Y := by
      rintro ⟨-, -, hmem⟩
      rw [hlift] at hmem
      have h1 : (otherTwoD (c ε)).2 = a ∨ (otherTwoD (c ε)).2 = b := by
        rcases hmem with hmem | hmem
        · exact Or.inl (Fin.castLE_injective hk hmem)
        · exact Or.inr (Fin.castLE_injective hk hmem)
      exact h ((mem_pair_iff_eq_swap a b (c ε) _ hab hx (otherTwoD_snd_ne _)).1 h1)
    rw [swapOn_of_notMem hnmem, hlift]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (swapOn_lift_eq_second)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- `fixGroup c Y x` is closed for the main exchange's result, for the pair `otherTwoD` gives to
the exchange of `a` and `b` at `x`: the non-added edges at a digon on `ε ∈ Y` colored `x` with
this color are exactly its two parallel edges, by `otherTwoD_reorder`, and no other vertex meets
the group at all. -/
theorem isClosed_fixGroup (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    {Y : Set F.Edge} (x : Fin 3) (hx : x = a ∨ x = b) :
    IsClosed (shareGraph F')
      (swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y))
      ((otherTwoD (Equiv.swap a b x)).1.castLE hk) ((otherTwoD (Equiv.swap a b x)).2.castLE hk)
      (D.fixGroup c Y x) := by
  rw [isClosed_iff_forall_closedAt]
  refine ⟨?_, fun v e he hve f hvf hfe hf => ?_⟩
  · rintro e ⟨hpe, hoeY, hce⟩
    have hae := D.not_isAdded_of_isParallel hpe
    have hve : F'.Incident (F'.ends e).1 e := Or.inl rfl
    rcases hdv : D.vertex (F'.ends e).1 with vF | ε
    · exact absurd hpe (D.original_of_nonadded hdv hve hae).1
    · have hoe : D.overEdge e = ε := D.digon_of_nonadded hdv hve hae
      have hxeq : c ε = x := by rw [← hoe]; exact hce
      have hYeq : ε ∈ Y := by rw [← hoe]; exact hoeY
      have hx' : c ε = a ∨ c ε = b := by rw [hxeq]; exact hx
      by_cases hfe : D.IsFirst e
      · rw [D.swapOn_lift_eq_first hk c hab hdv hYeq hx' hve hpe hfe, hxeq]
        rcases otherTwoD_reorder' a b x hab hx with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl (by rw [h1])
        · exact Or.inr (by rw [eq_of_swap_eq_left h1])
      · rw [D.swapOn_lift_eq_second hk c hab hdv hYeq hx' hve hpe hfe, hxeq]
        rcases otherTwoD_reorder' a b x hab hx with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact Or.inr (by rw [h2])
        · exact Or.inl (by rw [eq_of_swap_eq_right h2])
  · have hae := D.not_isAdded_of_isParallel he.1
    rcases hdv : D.vertex v with vF | ε
    · exact absurd he.1 (D.original_of_nonadded hdv hve hae).1
    · have hoe : D.overEdge e = ε := D.digon_of_nonadded hdv hve hae
      have hxeq : c ε = x := by rw [← hoe]; exact he.2.2
      have hYeq : ε ∈ Y := by rw [← hoe]; exact he.2.1
      have hx' : c ε = a ∨ c ε = b := by rw [hxeq]; exact hx
      have haf : ¬ D.IsAdded f := by
        intro haf'
        have hfnotin : f ∉ D.liftChain hk c a b Y := fun h => h.1 haf'
        rw [swapOn_of_notMem hfnotin] at hf
        have h1 := (D.addedColour_mem haf').1
        have h2 := D.lift_of_added hk c haf'
        have h4 : (D.lift hk c f).val < 3 := by
          rcases hf with hf | hf <;> rw [hf]
          · exact castLE_lt_three hk _
          · exact castLE_lt_three hk _
        omega
      by_cases hpf : D.IsParallel f
      · refine ⟨hpf, ?_, ?_⟩
        · rw [D.digon_of_nonadded hdv hvf haf]; exact hYeq
        · rw [D.digon_of_nonadded hdv hvf haf]; exact hxeq
      · exfalso
        rw [D.swapOn_lift_eq_over hk c hdv hYeq hx' hvf haf hpf, hxeq] at hf
        rcases hf with hf | hf
        · exact otherTwoD_fst_ne _ (Fin.castLE_injective hk hf).symm
        · exact otherTwoD_snd_ne _ (Fin.castLE_injective hk hf).symm

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (isClosed_fixGroup)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- A vertex at a parallel edge is a digon vertex on the edge of `F` that the parallel edge lies
over. -/
theorem vertex_eq_of_isParallel {v : F'.Vertex} {e : F'.Edge} (hve : F'.Incident v e)
    (hpe : D.IsParallel e) : D.vertex v = Sum.inr (D.overEdge e) := by
  have hae := D.not_isAdded_of_isParallel hpe
  rcases hdv : D.vertex v with vF | ε
  · exact absurd hpe (D.original_of_nonadded hdv hve hae).1
  · rw [D.digon_of_nonadded hdv hve hae]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (vertex_eq_of_isParallel)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The lift gives an added edge its fixed color, whatever the coloring of `F`. -/
theorem lift_eq_of_added (hk : 3 ≤ k) (c c' : F.Edge → Fin 3) {e : F'.Edge} (h : D.IsAdded e) :
    D.lift hk c e = D.lift hk c' e := by
  unfold lift; rw [dite_eq_left h, dite_eq_left h]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (lift_eq_of_added)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- Two edges of the groups `fixGroup c Y x` and `fixGroup c Y x'` at a common vertex lie over
the same edge of `F`, so `x = x'`. -/
theorem eq_of_mem_fixGroup {c : F.Edge → Fin 3} {Y : Set F.Edge} {x x' : Fin 3} {e f : F'.Edge}
    (he : e ∈ D.fixGroup c Y x) (hf : f ∈ D.fixGroup c Y x') {v : F'.Vertex}
    (hve : F'.Incident v e) (hvf : F'.Incident v f) : x = x' := by
  have hv := D.vertex_eq_of_isParallel hve he.1
  have hof := D.digon_of_nonadded hv hvf (D.not_isAdded_of_isParallel hf.1)
  rw [← he.2.2, ← hf.2.2, hof]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (eq_of_mem_fixGroup)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- Closedness depends only on the colors of the edges that share a vertex with an edge of the
set. -/
theorem isClosed_of_agree {d d' : F'.Edge → Fin k} {p q : Fin k} {W : Set F'.Edge}
    (hW : IsClosed (shareGraph F') d p q W)
    (h : ∀ e ∈ W, ∀ v, F'.Incident v e → ∀ f, F'.Incident v f → d' f = d f) :
    IsClosed (shareGraph F') d' p q W := by
  obtain ⟨hcol, hcl⟩ := (isClosed_iff_forall_closedAt d p q W).1 hW
  refine isClosed_of_forall (fun e he => ?_) fun e he v hve f hvf hne hf => ?_
  · rw [h e he (F'.ends e).1 (Or.inl rfl) e (Or.inl rfl)]
    exact hcol e he
  · rw [h e he v hve f hvf] at hf
    exact hcl v e he hve f hvf hne hf

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (isClosed_of_agree)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- After the main exchange of `lem:digon`(b), the two parallel edges of a digon on an edge of
`Y` colored `x` carry the two colors of `otherTwoD (Equiv.swap a b x)` in the right order: the
first alternative of `otherTwoD_reorder`. -/
def InOrder (a b x : Fin 3) : Prop :=
  (if (otherTwoD x).1 = Equiv.swap a b x then x else (otherTwoD x).1) =
      (otherTwoD (Equiv.swap a b x)).1 ∧
    (if (otherTwoD x).2 = Equiv.swap a b x then x else (otherTwoD x).2) =
      (otherTwoD (Equiv.swap a b x)).2

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (InOrder)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The reordering exchange of `lem:digon`(b) for the digons on the edges of `Y` colored `x`:
the exchange of the two colors of `otherTwoD (Equiv.swap a b x)` on `fixGroup c Y x` when these
digons are out of order, and nothing otherwise. -/
noncomputable def reorder (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) (Y : Set F.Edge)
    (x : Fin 3) (d : F'.Edge → Fin k) : F'.Edge → Fin k :=
  if InOrder a b x then d
  else swapOn d ((otherTwoD (Equiv.swap a b x)).1.castLE hk)
    ((otherTwoD (Equiv.swap a b x)).2.castLE hk) (D.fixGroup c Y x)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (reorder)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

theorem reorder_of_notMem (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) (Y : Set F.Edge)
    (x : Fin 3) (d : F'.Edge → Fin k) {e : F'.Edge} (he : e ∉ D.fixGroup c Y x) :
    D.reorder hk c a b Y x d e = d e := by
  unfold reorder
  split_ifs
  · rfl
  · exact swapOn_of_notMem he _ _ _

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (reorder_of_notMem)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The reordering exchange is a sequence of moves as soon as `fixGroup c Y x` is closed. -/
theorem moveEquiv_reorder (hk : 3 ≤ k) (c : F.Edge → Fin 3) (a b : Fin 3) (Y : Set F.Edge)
    (x : Fin 3) (d : F'.Edge → Fin k)
    (hcl : IsClosed (shareGraph F') d ((otherTwoD (Equiv.swap a b x)).1.castLE hk)
      ((otherTwoD (Equiv.swap a b x)).2.castLE hk) (D.fixGroup c Y x)) :
    MoveEquiv d (D.reorder hk c a b Y x d) := by
  unfold reorder
  split_ifs
  · exact MoveEquiv.refl d
  · exact moveEquiv_swapOn hcl

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (moveEquiv_reorder)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- After the reordering exchange, the first parallel edge of a digon on an edge of `Y` colored
`x` has the smaller of the two other colors of `Equiv.swap a b x`. -/
theorem reorder_eq_first (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    (Y : Set F.Edge) {x : Fin 3} (hx : x = a ∨ x = b) (d : F'.Edge → Fin k) {e : F'.Edge}
    (he : e ∈ D.fixGroup c Y x)
    (hde : d e = (if (otherTwoD x).1 = Equiv.swap a b x then x else (otherTwoD x).1).castLE hk) :
    D.reorder hk c a b Y x d e = (otherTwoD (Equiv.swap a b x)).1.castLE hk := by
  unfold reorder
  split_ifs with h
  · obtain ⟨h1, -⟩ := h
    rw [hde, h1]
  · rw [swapOn_of_mem he, hde, castLE_swap]
    rcases otherTwoD_reorder' a b x hab hx with h' | h'
    · exact absurd h' h
    · rw [h'.1]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (reorder_eq_first)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- After the reordering exchange, the second parallel edge of a digon on an edge of `Y`
colored `x` has the larger of the two other colors of `Equiv.swap a b x`. -/
theorem reorder_eq_second (hk : 3 ≤ k) (c : F.Edge → Fin 3) {a b : Fin 3} (hab : a ≠ b)
    (Y : Set F.Edge) {x : Fin 3} (hx : x = a ∨ x = b) (d : F'.Edge → Fin k) {e : F'.Edge}
    (he : e ∈ D.fixGroup c Y x)
    (hde : d e = (if (otherTwoD x).2 = Equiv.swap a b x then x else (otherTwoD x).2).castLE hk) :
    D.reorder hk c a b Y x d e = (otherTwoD (Equiv.swap a b x)).2.castLE hk := by
  unfold reorder
  split_ifs with h
  · obtain ⟨-, h2⟩ := h
    rw [hde, h2]
  · rw [swapOn_of_mem he, hde, castLE_swap]
    rcases otherTwoD_reorder' a b x hab hx with h' | h'
    · exact absurd h' h
    · rw [h'.2]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (reorder_eq_second)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- The main exchange followed by the two reordering exchanges gives the lift of the exchange of
`a` and `b` on `Y`, edge by edge: added edges keep their fixed colors, an edge over an edge of
`Y` is exchanged with it, and the parallel edges of a digon on an edge of `Y` end up with the two
other colors in increasing order. -/
theorem reorder_reorder_eq (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {Y : Set F.Edge} (hYcol : ∀ ε ∈ Y, c ε = a ∨ c ε = b) :
    D.reorder hk c a b Y b (D.reorder hk c a b Y a
        (swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y))) =
      D.lift hk (swapOn c a b Y) := by
  funext e
  by_cases hpe : D.IsParallel e
  · have hae := D.not_isAdded_of_isParallel hpe
    have hv := D.vertex_eq_of_isParallel (Or.inl rfl : F'.Incident (F'.ends e).1 e) hpe
    by_cases hεY : D.overEdge e ∈ Y
    · have hx := hYcol _ hεY
      have hsw : swapOn c a b Y (D.overEdge e) = Equiv.swap a b (c (D.overEdge e)) :=
        swapOn_of_mem hεY _ _ _
      by_cases hfe : D.IsFirst e
      · rw [D.lift_of_first hk (swapOn c a b Y) hae hpe hfe, hsw]
        have hd1 := D.swapOn_lift_eq_first hk c hab hv hεY hx (Or.inl rfl) hpe hfe
        rcases hx with hxa | hxb
        · have hnb : e ∉ D.fixGroup c Y b := fun h => hab (hxa.symm.trans h.2.2)
          rw [D.reorder_of_notMem hk c a b Y b _ hnb, hxa]
          rw [hxa] at hd1
          exact D.reorder_eq_first hk c hab Y (Or.inl rfl) _ ⟨hpe, hεY, hxa⟩ hd1
        · have hna : e ∉ D.fixGroup c Y a := fun h => hab (h.2.2.symm.trans hxb)
          rw [hxb]
          rw [hxb] at hd1
          refine D.reorder_eq_first hk c hab Y (Or.inr rfl) _ ⟨hpe, hεY, hxb⟩ ?_
          rw [D.reorder_of_notMem hk c a b Y a _ hna, hd1]
      · rw [D.lift_of_second hk (swapOn c a b Y) hae hpe hfe, hsw]
        have hd1 := D.swapOn_lift_eq_second hk c hab hv hεY hx (Or.inl rfl) hpe hfe
        rcases hx with hxa | hxb
        · have hnb : e ∉ D.fixGroup c Y b := fun h => hab (hxa.symm.trans h.2.2)
          rw [D.reorder_of_notMem hk c a b Y b _ hnb, hxa]
          rw [hxa] at hd1
          exact D.reorder_eq_second hk c hab Y (Or.inl rfl) _ ⟨hpe, hεY, hxa⟩ hd1
        · have hna : e ∉ D.fixGroup c Y a := fun h => hab (h.2.2.symm.trans hxb)
          rw [hxb]
          rw [hxb] at hd1
          refine D.reorder_eq_second hk c hab Y (Or.inr rfl) _ ⟨hpe, hεY, hxb⟩ ?_
          rw [D.reorder_of_notMem hk c a b Y a _ hna, hd1]
    · have hnc : e ∉ D.liftChain hk c a b Y := fun h => hεY h.2.1
      have hng : ∀ x, e ∉ D.fixGroup c Y x := fun x h => hεY h.2.1
      rw [D.reorder_of_notMem hk c a b Y b _ (hng b), D.reorder_of_notMem hk c a b Y a _ (hng a),
        swapOn_of_notMem hnc]
      by_cases hfe : D.IsFirst e
      · rw [D.lift_of_first hk c hae hpe hfe, D.lift_of_first hk (swapOn c a b Y) hae hpe hfe,
          swapOn_of_notMem hεY]
      · rw [D.lift_of_second hk c hae hpe hfe, D.lift_of_second hk (swapOn c a b Y) hae hpe hfe,
          swapOn_of_notMem hεY]
  · have hng : ∀ x, e ∉ D.fixGroup c Y x := fun x h => hpe h.1
    rw [D.reorder_of_notMem hk c a b Y b _ (hng b), D.reorder_of_notMem hk c a b Y a _ (hng a)]
    by_cases hae : D.IsAdded e
    · have hnc : e ∉ D.liftChain hk c a b Y := fun h => h.1 hae
      rw [swapOn_of_notMem hnc, D.lift_eq_of_added hk c (swapOn c a b Y) hae]
    · rw [D.lift_of_not_added_not_parallel hk (swapOn c a b Y) hae hpe]
      by_cases hεY : D.overEdge e ∈ Y
      · have hmem : e ∈ D.liftChain hk c a b Y := by
          refine ⟨hae, hεY, ?_⟩
          rw [D.lift_of_not_added_not_parallel hk c hae hpe]
          rcases hYcol _ hεY with hx | hx
          · exact Or.inl (by rw [hx])
          · exact Or.inr (by rw [hx])
        rw [swapOn_of_mem hmem, D.lift_of_not_added_not_parallel hk c hae hpe, castLE_swap,
          swapOn_of_mem hεY]
      · have hnc : e ∉ D.liftChain hk c a b Y := fun h => hεY h.2.1
        rw [swapOn_of_notMem hnc, D.lift_of_not_added_not_parallel hk c hae hpe,
          swapOn_of_notMem hεY]

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (reorder_reorder_eq)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- **`lem:digon`(b).** The lift of the exchange of `a` and `b` on a closed set `Y` of `F` is a
sequence of moves of `F'`: the exchange on `liftChain`, then at most two reordering exchanges,
one for the digons on the edges of `Y` colored `a` and one for those colored `b`. -/
theorem moveEquiv_lift_swapOn (hk : 3 ≤ k) {c : F.Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {Y : Set F.Edge} (hY : IsClosed (shareGraph F) c a b Y) :
    MoveEquiv (D.lift hk c) (D.lift hk (swapOn c a b Y)) := by
  obtain ⟨hYcol, hYcl⟩ := (isClosed_iff_forall_closedAt c a b Y).1 hY
  have h1 := D.moveEquiv_lift_step1 hk hYcl
  have h2 := D.moveEquiv_reorder hk c a b Y a _ (D.isClosed_fixGroup hk c hab a (Or.inl rfl))
  have h3 := D.moveEquiv_reorder hk c a b Y b (D.reorder hk c a b Y a
      (swapOn (D.lift hk c) (a.castLE hk) (b.castLE hk) (D.liftChain hk c a b Y)))
    (isClosed_of_agree (D.isClosed_fixGroup hk c hab b (Or.inr rfl))
      fun e he v hve f hvf => D.reorder_of_notMem hk c a b Y a _ fun hf =>
        hab (D.eq_of_mem_fixGroup hf he hvf hve))
  rw [← D.reorder_reorder_eq hk hab hYcol]
  exact (h1.trans h2).trans h3

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (moveEquiv_lift_swapOn)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/-- **`lem:digon`**, for one move of `F`: its lift is a sequence of moves of `F'`. -/
theorem moveEquiv_lift_of_isMove (hk : 3 ≤ k) {c c' : F.Edge → Fin 3} (h : IsMove c c') :
    MoveEquiv (D.lift hk c) (D.lift hk c') := by
  obtain ⟨a, b, S, hab, hS, rfl⟩ := h
  exact D.moveEquiv_lift_swapOn hk hab (IsChainOf.isClosed hS)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (moveEquiv_lift_of_isMove)
end KempeClawFree.DigonSeries.Adding.DigonCover

namespace KempeClawFreeProofs.Adding
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Cut
open scoped Classical
variable {F' F : Multipole} {k : ℕ}
namespace DigonCover
variable (D : DigonCover F' F k)

/--
Proves part of Lemma 4.13 (`lem:digon`) of the paper.
The lift of a sequence of moves of `F` is a sequence of moves of `F'`.
-/
theorem moveEquiv_lift (hk : 3 ≤ k) {c c' : F.Edge → Fin 3} (h : MoveEquiv c c') :
    MoveEquiv (D.lift hk c) (D.lift hk c') := by
  unfold MoveEquiv at h
  induction h with
  | refl => exact MoveEquiv.refl _
  | tail _ hm ih => exact ih.trans (D.moveEquiv_lift_of_isMove hk hm)

end DigonCover
end KempeClawFreeProofs.Adding

namespace KempeClawFree.DigonSeries.Adding.DigonCover
export KempeClawFreeProofs.Adding.DigonCover (moveEquiv_lift)
end KempeClawFree.DigonSeries.Adding.DigonCover

