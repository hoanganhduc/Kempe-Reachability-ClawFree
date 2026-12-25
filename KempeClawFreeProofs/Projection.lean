import KempeClawFreeProofs.Gates
import KempeClawFreeProofs.Source.Slotting
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases

/-!
# Lemmas for the Projection

General lemmas that `KempeClawFreeProofs.Protected.Projection` and
`KempeClawFreeProofs.Protected.GateLaws` use for `lem:triangle` and `lem:gate-laws`.

* `exists_colour_iff_notMem_image`: at a vertex of degree `k`, the edges outside a set of edges have
  exactly the colors that do not occur on this set.
* `starSlot_ne` and `exists_starResidual_colour_iff` describe the colors at a vertex that receives
  attached edges.
* `exists_orSlot_eq` is `lem:gate-laws`(a).
-/

namespace KempeClawFreeProofs.Projection

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Source KempeClawFreeProofs.Gates Finset
open scoped Classical

variable {k : ℕ} (hk : 3 ≤ k)

/-! ## Preliminaries -/

/-- At a vertex of a multipole of degree `k`, if the edges incident to `v` are exactly the
elements of a finite set `s` together with the values of a family `r` disjoint from `s`, then,
under a coloring, a color occurs on some `r i` exactly when it does not occur on `s`. This is
the counting step common to `lem:triangle`(a) and `lem:gate-laws`(b). -/
theorem exists_colour_iff_notMem_image {F : Multipole} {k : ℕ} (hF : F.IsOfDegree k)
    {c : F.Edge → Fin k} (hc : F.IsColouring k c) {v : F.Vertex} {s : Finset F.Edge} {n : ℕ}
    {r : Fin n → F.Edge} (hincident : ∀ e, F.Incident v e ↔ e ∈ s ∨ ∃ i, e = r i)
    (hdisj : ∀ i, r i ∉ s) (h : Fin k) :
    (∃ i, c (r i) = h) ↔ h ∉ s.image c := by
  have key := exists_incident_and_iff_not hF hc v (fun e => e ∈ s) h
  have hA : (∃ e, F.Incident v e ∧ e ∈ s ∧ c e = h) ↔ h ∈ s.image c := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨e, _, he, hce⟩ => ⟨e, he, hce⟩,
      fun ⟨e, he, hce⟩ => ⟨e, (hincident e).2 (Or.inl he), he, hce⟩⟩
  have hB : (∃ e, F.Incident v e ∧ e ∉ s ∧ c e = h) ↔ ∃ i, c (r i) = h := by
    constructor
    · rintro ⟨e, hie, hes, hce⟩
      rcases (hincident e).1 hie with h' | ⟨i, rfl⟩
      · exact absurd h' hes
      · exact ⟨i, hce⟩
    · rintro ⟨i, hi⟩
      exact ⟨r i, (hincident (r i)).2 (Or.inr ⟨i, rfl⟩), hdisj i, hi⟩
  rw [hA, hB] at key
  tauto

/-- For an injective function on the three elements of `Fin 3`, the "opposite pairs"
`{x i, x (i + 2)}` are pairwise distinct sets. Used for the three color pairs `Π^z_j` of
`lem:triangle`(a). -/
theorem finset_pair_add_two_ne {α : Type*} [DecidableEq α] {x : Fin 3 → α}
    (hx : Function.Injective x) {i i' : Fin 3} (h : i ≠ i') :
    ({x i, x (i + 2)} : Finset α) ≠ {x i', x (i' + 2)} := by
  intro heq
  have h1 : x i ∈ ({x i', x (i' + 2)} : Finset α) := heq ▸ (by simp)
  have h2 : x (i + 2) ∈ ({x i', x (i' + 2)} : Finset α) := heq ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    replace h1 := hx h1 <;> replace h2 := hx h2 <;>
    revert h h1 h2 <;> fin_cases i <;> fin_cases i' <;> decide

theorem bool_ne_iff (a b : Bool) : a ≠ b ↔ (¬ (a = true) ↔ b = true) := by
  cases a <;> cases b <;> decide

/-! ## `lem:gate-laws` -/

section GateLaws

/-- The vertex `φ.vmap ()` of a star component (a single internal vertex, with every edge
dangling) embedded in an ambient multipole is incident to exactly the images of the star's
edges. -/
theorem star_incident_iff {F : Multipole} (φ : Embedding (star k) F) (e : F.Edge) :
    F.Incident (φ.vmap ()) e ↔ ∃ e', φ.emap e' = e :=
  ⟨φ.exists_emap_eq () e, fun ⟨e', he⟩ => he ▸ (φ.incident_iff () e').1 (Or.inl rfl)⟩

/-- The two edges `Sum.inl false` and `Sum.inl true` of a star component have different colors:
the fact behind properness at the new vertices of the gates in `lem:gate-laws`. -/
theorem starSlot_ne {F : Multipole} {col : F.Edge → Fin k} (hcol : F.IsColouring k col)
    (φ : Embedding (star k) F) :
    col (φ.emap (Sum.inl false)) ≠ col (φ.emap (Sum.inl true)) :=
  hcol _ _ _ ((φ.incident_iff () (Sum.inl false)).1 (Or.inl rfl))
    ((φ.incident_iff () (Sum.inl true)).1 (Or.inl rfl))
    (fun he => Bool.false_ne_true (Sum.inl.inj (φ.emap_injective he)))

/-- At a star component, a color occurs on one of the `Fin (k - 2)`-indexed edges exactly when it
is not one of the two attachment edges `Sum.inl false`, `Sum.inl true`. -/
theorem exists_starResidual_colour_iff {F : Multipole} (hF : F.IsOfDegree k)
    {col : F.Edge → Fin k} (hcol : F.IsColouring k col) (φ : Embedding (star k) F) (x : Fin k) :
    (∃ m, col (φ.emap (Sum.inr m)) = x) ↔
      x ∉ ({col (φ.emap (Sum.inl false)), col (φ.emap (Sum.inl true))} : Finset (Fin k)) := by
  have himg : ({φ.emap (Sum.inl false), φ.emap (Sum.inl true)} : Finset F.Edge).image col
      = {col (φ.emap (Sum.inl false)), col (φ.emap (Sum.inl true))} := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [← himg]
  refine exists_colour_iff_notMem_image hF hcol (v := φ.vmap ()) (fun e => ?_) (fun m => ?_) x
  · rw [star_incident_iff]
    constructor
    · rintro ⟨e', rfl⟩
      rcases e' with b | m
      · cases b <;> simp
      · exact Or.inr ⟨m, rfl⟩
    · rintro (he | ⟨m, rfl⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ⟨Sum.inl false, rfl⟩
        · exact ⟨Sum.inl true, rfl⟩
      · exact ⟨Sum.inr m, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => Sum.inr_ne_inl (φ.emap_injective he),
      fun he => Sum.inr_ne_inl (φ.emap_injective he)⟩

/-- `lem:gate-laws`(a): at an `OR` gate, some slot's connector is equal, that is, some slot
represents `1`. -/
theorem exists_orSlot_eq (col : (orGate hk).Edge → Fin k) (hcol : (orGate hk).IsColouring k col) :
    ∃ j : Fin 3, col (orSlot hk j false) = col (orSlot hk j true) := by
  by_contra hcon
  simp only [not_exists] at hcon
  have hin : ∀ j : Fin 3,
      col ((orNegEmb hk j).emap (inputA hk)) = col ((orNegEmb hk j).emap (inputB hk)) := by
    intro j
    have hcolj : (negator k).IsColouring k ((orNegEmb hk j).restrict col) :=
      (orNegEmb hk j).isColouring_restrict hcol
    have h := (law_a hk _ hcolj).2 (hcon j)
    simpa [Embedding.restrict_apply, orSlot] using h
  have hglue01 : (orNegEmb hk (1 : Fin 3)).emap (inputA hk)
      = (orNegEmb hk (0 : Fin 3)).emap (inputB hk) := (orPairs hk).emb_emap_d (.inl (0 : Fin 2))
  have hglue12 : (orNegEmb hk (2 : Fin 3)).emap (inputA hk)
      = (orNegEmb hk (1 : Fin 3)).emap (inputB hk) := (orPairs hk).emb_emap_d (.inl (1 : Fin 2))
  have hT0 : (orNegEmb hk (0 : Fin 3)).emap (inputA hk)
      = ((orPairs hk).toPairing.emb (.inr ())).emap (Sum.inl false) :=
    ((orPairs hk).emb_emap_d (.inr false)).symm
  have hT1 : (orNegEmb hk (2 : Fin 3)).emap (inputB hk)
      = ((orPairs hk).toPairing.emb (.inr ())).emap (Sum.inl true) :=
    ((orPairs hk).emb_emap_d (.inr true)).symm
  have hchain : col (((orPairs hk).toPairing.emb (.inr () : OrIdx)).emap (Sum.inl false))
      = col (((orPairs hk).toPairing.emb (.inr () : OrIdx)).emap (Sum.inl true)) := by
    rw [← hT0, ← hT1, hin 0, ← hglue01, hin 1, ← hglue12, hin 2]
  exact starSlot_ne hcol ((orPairs hk).toPairing.emb (.inr ())) hchain

end GateLaws

end KempeClawFreeProofs.Projection
