import KempeClawFree.MultipoleOperations
import KempeClawFree.MultipoleKempe
import KempeClawFree.EdgeKempeChanges
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.ModEq

/-!
# Simple Regular Blocks

Every vertex is replaced by a copy of the complete bipartite graph with parts
of orders k and k minus one. Incident edges receive distinct link endpoints.
The prescribed extension colors an internal block edge by a cyclic residue.
-/


/- Definitions re-exported in `KempeClawFreeProofs/Blocks.lean`. -/

namespace KempeClawFree.RegularBlocks.Blocks

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges KempeClawFree.MultipoleOperations.Multipole SimpleGraph

variable {k : ℕ} {G : Multipole}

def IsRegular (G : Multipole) (k : ℕ) : Prop := G.IsOfDegree k ∧ ∀ e, ¬ G.IsDangling e

theorem IsRegular.exists_ends (hG : IsRegular G k) (e : G.Edge) :
    ∃ g g', g ≠ g' ∧ G.ends e = (g, some g') := by
  rcases hends : G.ends e with ⟨g, _ | g'⟩
  · exact absurd (by simp [Multipole.IsDangling, hends]) (hG.2 e)
  · exact ⟨g, g', fun h => by subst h; exact hG.1.1 e g hends, rfl⟩

noncomputable def defaultNum (hG : G.IsOfDegree k) (g : G.Vertex) :
    Fin k ≃ {e // G.Incident g e} := by
  classical
  exact (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hG.2 g)).symm

def underlying (G : Multipole) : SimpleGraph G.Vertex where
  Adj g g' := g ≠ g' ∧ ∃ e, G.Incident g e ∧ G.Incident g' e
  symm := ⟨fun _ _ ⟨h, e, he, he'⟩ => ⟨h.symm, e, he', he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

open scoped Classical in
/-- The end of the edge `e` other than its end `g`: the second end if `g` is the first end, and
the first end otherwise. -/
noncomputable def otherEnd (G : Multipole) (g : G.Vertex) (e : G.Edge) : G.Vertex :=
  if (G.ends e).1 = g then ((G.ends e).2).getD g else (G.ends e).1

theorem otherEnd_of_eq {g : G.Vertex} {e : G.Edge} (h : (G.ends e).1 = g) :
    otherEnd G g e = ((G.ends e).2).getD g := by
  unfold otherEnd; exact ite_eq_left h

theorem otherEnd_of_ne {g : G.Vertex} {e : G.Edge} (h : (G.ends e).1 ≠ g) :
    otherEnd G g e = (G.ends e).1 := by
  unfold otherEnd; exact ite_eq_right h

theorem otherEnd_spec (hG : IsRegular G k) (g : G.Vertex) (e : G.Edge) :
    otherEnd G g e ≠ g ∧ G.Incident (otherEnd G g e) e := by
  obtain ⟨g₁, g₂, hne, hends⟩ := hG.exists_ends e
  have h₁ : (G.ends e).1 = g₁ := by rw [hends]
  have h₂ : (G.ends e).2 = some g₂ := by rw [hends]
  by_cases h : g₁ = g
  · rw [otherEnd_of_eq (h₁.trans h), h₂, Option.getD_some]
    exact ⟨fun h' => hne (h.trans h'.symm), Or.inr h₂⟩
  · rw [otherEnd_of_ne (fun h' => h (h₁.symm.trans h'))]
    exact ⟨fun h' => h (h₁.symm.trans h'), Or.inl rfl⟩

abbrev Vertex (G : Multipole) (k : ℕ) : Type := G.Vertex × (Fin k ⊕ Fin (k - 1))

variable (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e})

def Adj : Vertex G k → Vertex G k → Prop
  | (g, .inl i), (g', .inl i') => g ≠ g' ∧ (num g i).1 = (num g' i').1
  | (g, .inl _), (g', .inr _) => g = g'
  | (g, .inr _), (g', .inl _) => g = g'
  | (_, .inr _), (_, .inr _) => False

def blocks (G : Multipole) (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e}) :
    SimpleGraph (Vertex G k) where
  Adj := Adj num
  symm := ⟨by
    rintro ⟨g, i | j⟩ ⟨g', i' | j'⟩ h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h.elim⟩
  loopless := ⟨by
    rintro ⟨g, i | j⟩ h
    · exact h.1 rfl
    · exact h⟩

noncomputable def otherIdx (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) : Fin k :=
  (num (otherEnd G g (num g i).1)).symm ⟨(num g i).1, (otherEnd_spec hG g (num g i).1).2⟩

theorem num_otherIdx (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) :
    (num (otherEnd G g (num g i).1) (otherIdx num hG g i)).1 = (num g i).1 := by
  unfold otherIdx; rw [Equiv.apply_symm_apply]

noncomputable def outer (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) : Vertex G k :=
  (otherEnd G g (num g i).1, .inl (otherIdx num hG g i))

theorem adj_outer (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) :
    (blocks G num).Adj (g, .inl i) (outer num hG g i) :=
  ⟨(otherEnd_spec hG g (num g i).1).1.symm, (num_otherIdx num hG g i).symm⟩

noncomputable def outerEdge (hG : IsRegular G k) (g : G.Vertex) (i : Fin k) :
    (blocks G num).edgeSet :=
  ⟨s((g, .inl i), outer num hG g i), adj_outer num hG g i⟩

abbrev BlockVertex (k : ℕ) : Type := Fin k ⊕ Fin (k - 1)

abbrev BlockEdge (k : ℕ) : Type := (Fin k × Fin (k - 1)) ⊕ Fin k

abbrev blockMultipole (k : ℕ) : Multipole where
  Vertex := BlockVertex k
  Edge := BlockEdge k
  ends := fun
    | .inl (i, j) => (.inl i, some (.inr j))
    | .inr i => (.inl i, none)

noncomputable def blockEdge (hG : IsRegular G k) (g : G.Vertex) :
    BlockEdge k → (blocks G num).edgeSet
  | .inl (i, j) => ⟨s((g, .inl i), (g, .inr j)), (mem_edgeSet _).2 rfl⟩
  | .inr i => outerEdge num hG g i

noncomputable def pullback (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k)
    (g : G.Vertex) : BlockEdge k → Fin k :=
  fun e => ψ (blockEdge num hG g e)

noncomputable def readG (G : Multipole) (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e})
    (hG : IsRegular G k) (ψ : EdgeColouring (blocks G num) k) (e : G.Edge) : Fin k :=
  ψ (outerEdge num hG (G.ends e).1 ((num (G.ends e).1).symm ⟨e, Or.inl rfl⟩))

def residue (i : Fin k) (j : Fin (k - 1)) : Fin k :=
  ⟨(i.val + (j.val + 1)) % k, Nat.mod_lt _ i.pos⟩

open scoped Classical in
/-- The color under `\overline{φ}` of the pair `x y`, when `x y` is an edge of `B(G)`: the color
`φ(e_i(g))` on the link edge of `e_i(g)`, and `φ(e_m(g))` on `a^g_i b^g_{j+1}` for the residue
`m` of `i + j + 1`. On pairs that are not edges the value is immaterial, and it is chosen so that
the function is symmetric. -/
noncomputable def liftPair (φ : G.Edge → Fin k) : Vertex G k → Vertex G k → Fin k
  | (g, .inl i), (g', .inl i') =>
      if (num g i).1 = (num g' i').1 then φ (num g i).1 else ⟨0, i.pos⟩
  | (g, .inl i), (_, .inr j) => φ (num g (residue i j)).1
  | (_, .inr j), (g, .inl i) => φ (num g (residue i j)).1
  | (_, .inr j), (_, .inr _) => ⟨0, lt_of_lt_of_le j.pos (Nat.sub_le k 1)⟩

theorem liftPair_symm (φ : G.Edge → Fin k) (x y : Vertex G k) :
    liftPair num φ x y = liftPair num φ y x := by
  rcases x with ⟨g, i | j⟩ <;> rcases y with ⟨g', i' | j'⟩
  · simp only [liftPair]
    by_cases h : (num g i).1 = (num g' i').1
    · rw [ite_eq_left h, ite_eq_left h.symm, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rfl
  · rfl
  · rfl

noncomputable def liftSym (φ : G.Edge → Fin k) : Sym2 (Vertex G k) → Fin k :=
  Sym2.lift ⟨liftPair num φ, liftPair_symm num φ⟩

end KempeClawFree.RegularBlocks.Blocks


/- Definitions re-exported in `KempeClawFreeProofs/BlocksProjection.lean`. -/

namespace KempeClawFree.RegularBlocks.BlocksProjection

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole KempeClawFree.MultipoleKempe.Kempe

open KempeClawFree.RegularBlocks.Blocks  SimpleGraph

open KempeClawFree.EdgeKempeChanges

variable {G : Multipole} {k : ℕ}

variable (num : (g : G.Vertex) → Fin k ≃ {e // G.Incident g e}) (hG : IsRegular G k)

noncomputable def link (e : G.Edge) : (blocks G num).edgeSet :=
  outerEdge num hG (G.ends e).1 ((num (G.ends e).1).symm ⟨e, Or.inl rfl⟩)

end KempeClawFree.RegularBlocks.BlocksProjection
