import KempeClawFree.Multipoles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Set

/-!
# The Parity Lemma

Let $F$ be a multipole of degree $k$ and let $c$ be a coloring of $F$ with the colors
$0,\dots,k-1$.
At every internal vertex the $k$ edges receive $k$ distinct colors, so every color occurs on
exactly one edge at every internal vertex.
Counting, for a fixed color $h$, the pairs formed by an internal vertex and an edge of color $h$
at it, every internal edge of color $h$ is counted twice, every dangling edge of color $h$ once,
and every internal vertex once.
Hence the number of dangling edges of color $h$ has the parity of the number of internal vertices.
-/

namespace KempeClawFreeProofs.Parity

open KempeClawFree.Multipoles Finset

variable {F : Multipole} {k : ℕ}

/-- At an internal vertex of a colored multipole of degree `k`, every color occurs on exactly
one edge. -/
lemma existsUnique_incident (hF : F.IsOfDegree k) {c : F.Edge → Fin k} (hc : F.IsColouring k c)
    (v : F.Vertex) (h : Fin k) : ∃! e, F.Incident v e ∧ c e = h := by
  classical
  have hcard : Fintype.card {e // F.Incident v e} = Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hF.2 v
  have hinj : Function.Injective (fun e : {e // F.Incident v e} => c e.1) := by
    intro e f hef
    by_contra hne
    exact hc v e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) hef
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  obtain ⟨e, he⟩ := hbij.2 h
  refine ⟨e.1, ⟨e.2, he⟩, ?_⟩
  rintro f ⟨hf, hfh⟩
  have hfe : (⟨f, hf⟩ : {e // F.Incident v e}) = e := hbij.1 (by simpa [he] using hfh)
  exact congrArg Subtype.val hfe

open scoped Classical in
/-- The number of edges of color `h` at an internal vertex is one. -/
lemma card_filter_incident_colour (hF : F.IsOfDegree k)
    {c : F.Edge → Fin k} (hc : F.IsColouring k c) (v : F.Vertex) (h : Fin k) :
    (univ.filter (fun e => F.Incident v e ∧ c e = h)).card = 1 := by
  obtain ⟨e, he, huniq⟩ := existsUnique_incident hF hc v h
  rw [Finset.card_eq_one]
  exact ⟨e, Finset.eq_singleton_iff_unique_mem.2
    ⟨by simpa using he, fun f hf => huniq f (by simpa using hf)⟩⟩

open scoped Classical in
/-- An edge has one end if it is dangling and two ends otherwise. -/
lemma card_filter_incident_vertex (hF : F.IsOfDegree k) (e : F.Edge) :
    (univ.filter (fun v => F.Incident v e)).card = if F.IsDangling e then 1 else 2 := by
  rcases hends : F.ends e with ⟨a, _ | b⟩
  · have hd : F.IsDangling e := by simp [Multipole.IsDangling, hends]
    rw [ite_eq_left hd]
    have : univ.filter (fun v => F.Incident v e) = {a} := by
      ext v
      simp [Multipole.Incident, hends, eq_comm]
    rw [this, card_singleton]
  · have hd : ¬ F.IsDangling e := by simp [Multipole.IsDangling, hends]
    rw [ite_eq_right hd]
    have hab : a ≠ b := by
      rintro rfl
      exact hF.1 e a hends
    have : univ.filter (fun v => F.Incident v e) = {a, b} := by
      ext v
      simp [Multipole.Incident, hends, eq_comm]
    rw [this, card_pair hab]

/--
Proves Lemma 2.5 (`lem:parity`) of the paper.
Counting, at the internal vertices, the incidences of edges of one color.
-/
theorem parity (F : Multipole) (k : ℕ) (hF : F.IsOfDegree k) (c : F.Edge → Fin k)
    (hc : F.IsColouring k c) (h : Fin k) :
    Nat.card {e // F.IsDangling e ∧ c e = h} % 2 = Nat.card F.Vertex % 2 := by
  classical
  -- `d` dangling edges and `m` internal edges have the color `h`.
  set d := (univ.filter (fun e => F.IsDangling e ∧ c e = h)).card with hd
  set m := (univ.filter (fun e => ¬ F.IsDangling e ∧ c e = h)).card with hm
  have hV : Fintype.card F.Vertex = d + 2 * m := by
    calc Fintype.card F.Vertex
        = ∑ v : F.Vertex, (univ.filter (fun e => F.Incident v e ∧ c e = h)).card := by
          rw [Fintype.card_eq_sum_ones]
          exact sum_congr rfl (fun v _ => (card_filter_incident_colour hF hc v h).symm)
      _ = ∑ v : F.Vertex, ∑ e : F.Edge, if F.Incident v e ∧ c e = h then 1 else 0 := by
          simp only [card_filter]
      _ = ∑ e : F.Edge, ∑ v : F.Vertex, if F.Incident v e ∧ c e = h then 1 else 0 := sum_comm
      _ = ∑ e : F.Edge, if c e = h then (univ.filter (fun v => F.Incident v e)).card else 0 := by
          refine sum_congr rfl (fun e _ => ?_)
          by_cases hce : c e = h <;> simp [hce]
      _ = ∑ e : F.Edge, ((if F.IsDangling e ∧ c e = h then 1 else 0)
            + 2 * (if ¬ F.IsDangling e ∧ c e = h then 1 else 0)) := by
          refine sum_congr rfl (fun e _ => ?_)
          rw [card_filter_incident_vertex hF e]
          by_cases hce : c e = h <;> by_cases hde : F.IsDangling e <;> simp [hce, hde]
      _ = d + 2 * m := by
          rw [sum_add_distrib, ← mul_sum, hd, hm, card_filter, card_filter]
  have hdn : Nat.card {e // F.IsDangling e ∧ c e = h} = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hdn, Nat.card_eq_fintype_card, hV]
  omega

end KempeClawFreeProofs.Parity
