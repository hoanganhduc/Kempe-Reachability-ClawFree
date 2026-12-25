import KempeClawFree.MultipoleKempe
import KempeClawFree.Multipoles
import KempeClawFree.KempeChanges
import KempeClawFree.EdgeKempeChanges
import KempeClawFreeProofs.Multipole
import KempeClawFreeProofs.LineGraph

/-!
# Kempe Chains and Moves of Multipoles

Let `c` be a coloring of a multipole `F` and let `a` and `b` be distinct colors. Two distinct
edges of `F` are *adjacent* for `{a, b}` when both are colored `a` or `b` and they have a common
internal vertex; in the definition `Multipole` every vertex is internal, and a dangling edge has one
end. A *Kempe chain* of `c` for `{a, b}` is the edge set of a component of this adjacency, a
*move* exchanges `a` and `b` on one Kempe chain, and `c ∼_F c'` when `c'` is obtained from `c` by
a finite sequence of moves (`sec:prelim-multipoles`).

The definitions are made once for a coloring of the vertices of any graph `H` on the edges,
namely the line graph: for a multipole, `H` joins two distinct edges with a common vertex
(`shareGraph`), and for a simple graph `G`, `H` is `G.lineGraph`, so that the chains are the
edge-Kempe chains of `EdgeKempeChanges` (`lem:transfer`).

## Results

* A move of a coloring is a coloring (`IsMove.isColouring`). Move equivalence is reflexive and
  transitive, and it preserves colorings (`MoveEquiv.isColouring`).
* Color permutations (unlabeled remark in `sec:encoder`): a permutation of the colors carries
  chains and moves along.
* `lem:closed-set`: if a set `W` of edges colored `a` or `b` contains, with every edge and
  every vertex of it, every other edge colored `a` or `b` at that vertex, then the exchange of
  `a` and `b` on `W` is a sequence of moves. The lemma is proved for the moves of a multipole
  (`moveEquiv_swapOn`) and for the edge-Kempe changes of a simple graph
  (`edgeKempeEquivalent_of_isClosed`), by induction on the size of `W`.
-/

namespace KempeClawFreeProofs.Kempe

open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph

/-! ## The Exchange of Two Colors -/

/-- The exchange of `a` and `b` maps the pair `{a, b}` onto itself. -/
theorem swap_eq_or_eq_iff {k : ℕ} (a b x : Fin k) :
    (Equiv.swap a b x = a ∨ Equiv.swap a b x = b) ↔ (x = a ∨ x = b) := by
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
    Equiv.swap_apply_right, or_comm]


/-! ## Chains, Closed Sets and Exchanges for a Coloring of the Vertices of a Graph -/

section Core

variable {E : Type*} {k : ℕ}

/- The subgraph of `H` induced by the elements colored `a` or `b`, on all elements of `E`;
elements of other colors are isolated. -/
export KempeClawFree.MultipoleKempe.Kempe (twoColour)

/- `S` is a chain of `c` for `{a, b}`: the component, in the subgraph induced by the colors
`a` and `b`, of some element colored `a` or `b`. -/
export KempeClawFree.MultipoleKempe.Kempe (IsChainOf)

/- `W` is closed for `c` and `{a, b}`: its elements are colored `a` or `b`, and it contains
every neighbor, in the subgraph induced by these colors, of each of its elements. -/
export KempeClawFree.MultipoleKempe.Kempe (IsClosed)

/- `c` is proper on `H`: adjacent elements have distinct colors. -/
export KempeClawFree.MultipoleKempe.Kempe (IsProper)

variable {H : SimpleGraph E}

theorem twoColour_adj {c : E → Fin k} {a b : Fin k} {e f : E} :
    (twoColour H c a b).Adj e f ↔ H.Adj e f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b) :=
  Iff.rfl


/-! ### The Exchange on a Set -/

theorem swapOn_of_mem {S : Set E} {e : E} (h : e ∈ S) (c : E → Fin k) (a b : Fin k) :
    swapOn c a b S e = Equiv.swap a b (c e) := by
  unfold swapOn
  exact ite_eq_left h


theorem swapOn_of_notMem {S : Set E} {e : E} (h : e ∉ S) (c : E → Fin k) (a b : Fin k) :
    swapOn c a b S e = c e := by
  unfold swapOn
  exact ite_eq_right h


/-- The exchange keeps the set of elements colored `a` or `b`. -/
theorem swapOn_eq_or_eq_iff (c : E → Fin k) (a b : Fin k) (S : Set E) (e : E) :
    (swapOn c a b S e = a ∨ swapOn c a b S e = b) ↔ (c e = a ∨ c e = b) := by
  by_cases h : e ∈ S
  · rw [swapOn_of_mem h, swap_eq_or_eq_iff]
  · rw [swapOn_of_notMem h]


/-- An exchange does not change the subgraph induced by the two colors. -/
theorem twoColour_swapOn (c : E → Fin k) (a b : Fin k) (S : Set E) :
    twoColour H (swapOn c a b S) a b = twoColour H c a b := by
  ext e f
  simp only [twoColour_adj, swapOn_eq_or_eq_iff]


/-- Two exchanges on the same set cancel. -/
theorem swapOn_swapOn (c : E → Fin k) (a b : Fin k) (S : Set E) :
    swapOn (swapOn c a b S) a b S = c := by
  funext e
  by_cases h : e ∈ S
  · rw [swapOn_of_mem h, swapOn_of_mem h, Equiv.swap_apply_self]
  · rw [swapOn_of_notMem h, swapOn_of_notMem h]


theorem swapOn_self (c : E → Fin k) (a : Fin k) (S : Set E) : swapOn c a a S = c := by
  funext e
  by_cases h : e ∈ S
  · rw [swapOn_of_mem h, Equiv.swap_self, Equiv.refl_apply]
  · rw [swapOn_of_notMem h]


theorem swapOn_empty (c : E → Fin k) (a b : Fin k) : swapOn c a b ∅ = c :=
  funext fun e => swapOn_of_notMem (Set.notMem_empty e) c a b


/-- An exchange on a chain of a closed set `W`, followed by an exchange on the rest of `W`, is
the exchange on `W`. -/
theorem swapOn_swapOn_diff {S W : Set E} (hSW : S ⊆ W) (c : E → Fin k) (a b : Fin k) :
    swapOn (swapOn c a b S) a b (W \ S) = swapOn c a b W := by
  funext e
  by_cases hS : e ∈ S
  · rw [swapOn_of_notMem (S := W \ S) (fun h => h.2 hS), swapOn_of_mem hS,
      swapOn_of_mem (hSW hS)]
  by_cases hW : e ∈ W
  · rw [swapOn_of_mem (S := W \ S) ⟨hW, hS⟩, swapOn_of_notMem hS, swapOn_of_mem hW]
  · rw [swapOn_of_notMem (S := W \ S) (fun h => hW h.1), swapOn_of_notMem hS,
      swapOn_of_notMem hW]


/-! ### Chains -/

namespace IsChainOf

variable {c : E → Fin k} {a b : Fin k} {S : Set E}

/-- Every element of a chain is colored `a` or `b`. -/
theorem colour (hS : IsChainOf H c a b S) {e : E} (he : e ∈ S) : c e = a ∨ c e = b := by
  obtain ⟨e₀, h₀, rfl⟩ := hS
  rw [Set.mem_ofPred_eq, reachable_iff_reflTransGen] at he
  induction he with
  | refl => exact h₀
  | tail _ hadj _ => exact hadj.2.2

end IsChainOf
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsChainOf
export KempeClawFreeProofs.Kempe.IsChainOf (colour)
end KempeClawFree.MultipoleKempe.Kempe.IsChainOf

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
namespace IsChainOf
variable {c : E → Fin k} {a b : Fin k} {S : Set E}

/-- A chain contains every neighbor, in the subgraph induced by the two colors, of each of
its elements. -/
theorem mem_of_adj (hS : IsChainOf H c a b S) {e f : E} (he : e ∈ S)
    (hef : (twoColour H c a b).Adj e f) : f ∈ S := by
  obtain ⟨e₀, -, rfl⟩ := hS
  exact Reachable.trans he hef.reachable

end IsChainOf
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsChainOf
export KempeClawFreeProofs.Kempe.IsChainOf (mem_of_adj)
end KempeClawFree.MultipoleKempe.Kempe.IsChainOf

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
namespace IsChainOf
variable {c : E → Fin k} {a b : Fin k} {S : Set E}

/-- A chain is a closed set. -/
theorem isClosed (hS : IsChainOf H c a b S) : IsClosed H c a b S :=
  ⟨fun _ he => hS.colour he, fun _ he _ hef => hS.mem_of_adj he hef⟩

end IsChainOf
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsChainOf
export KempeClawFreeProofs.Kempe.IsChainOf (isClosed)
end KempeClawFree.MultipoleKempe.Kempe.IsChainOf

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
/-! ### Closed Sets -/

namespace IsClosed

variable {c : E → Fin k} {a b : Fin k} {W : Set E}

/-- The chain of an element of a closed set lies in the set. -/
theorem chain_subset (hW : IsClosed H c a b W) {e₀ : E} (h₀ : e₀ ∈ W) :
    {e | (twoColour H c a b).Reachable e₀ e} ⊆ W := by
  intro e he
  rw [Set.mem_ofPred_eq, reachable_iff_reflTransGen] at he
  induction he with
  | refl => exact h₀
  | tail _ hadj ih => exact hW.2 _ ih _ hadj

end IsClosed
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsClosed
export KempeClawFreeProofs.Kempe.IsClosed (chain_subset)
end KempeClawFree.MultipoleKempe.Kempe.IsClosed

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
namespace IsClosed
variable {c : E → Fin k} {a b : Fin k} {W : Set E}

/-- Removing a chain from a closed set leaves a closed set. -/
theorem diff (hW : IsClosed H c a b W) {S : Set E} (hS : IsChainOf H c a b S) :
    IsClosed H c a b (W \ S) :=
  ⟨fun e he => hW.1 e he.1, fun e he f hef =>
    (Set.mem_sdiff f).2 ⟨hW.2 e he.1 f hef, fun hf => he.2 (hS.mem_of_adj hf hef.symm)⟩⟩

end IsClosed
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsClosed
export KempeClawFreeProofs.Kempe.IsClosed (diff)
end KempeClawFree.MultipoleKempe.Kempe.IsClosed

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
namespace IsClosed
variable {c : E → Fin k} {a b : Fin k} {W : Set E}

/-- The exchange on a closed set of a proper coloring is proper: at a common vertex, two edges
of the set exchange their colors, and an edge of the set has a color in `{a, b}` while an edge
outside the set does not. -/
theorem isProper_swapOn (hW : IsClosed H c a b W) (hc : IsProper H c) :
    IsProper H (swapOn c a b W) := by
  intro e f hef
  by_cases he : e ∈ W <;> by_cases hf : f ∈ W
  · rw [swapOn_of_mem he, swapOn_of_mem hf]
    exact fun h => hc e f hef (Equiv.injective _ h)
  · rw [swapOn_of_mem he, swapOn_of_notMem hf]
    intro h
    have hcf : c f = a ∨ c f = b := by
      rw [← h]
      exact (swap_eq_or_eq_iff a b (c e)).2 (hW.1 e he)
    exact hf (hW.2 e he f (twoColour_adj.2 ⟨hef, hW.1 e he, hcf⟩))
  · rw [swapOn_of_notMem he, swapOn_of_mem hf]
    intro h
    have hce : c e = a ∨ c e = b := by
      rw [h]
      exact (swap_eq_or_eq_iff a b (c f)).2 (hW.1 f hf)
    exact he (hW.2 f hf e (twoColour_adj.2 ⟨hef.symm, hW.1 f hf, hce⟩))
  · rw [swapOn_of_notMem he, swapOn_of_notMem hf]
    exact hc e f hef

end IsClosed
end Core
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsClosed
export KempeClawFreeProofs.Kempe.IsClosed (isProper_swapOn)
end KempeClawFree.MultipoleKempe.Kempe.IsClosed

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Core
variable {E : Type*} {k : ℕ}
variable {H : SimpleGraph E}
/-- A closed set of `c` is a closed set of the coloring obtained by an exchange on any set. -/
theorem isClosed_swapOn {c : E → Fin k} {a b : Fin k} {W : Set E} (hW : IsClosed H c a b W)
    (S : Set E) : IsClosed H (swapOn c a b S) a b W :=
  ⟨fun e he => (swapOn_eq_or_eq_iff c a b S e).2 (hW.1 e he),
    fun e he f hef => hW.2 e he f (by rwa [twoColour_swapOn] at hef)⟩


/-- Removing a set that contains an element of a finite set `W` makes `W` smaller. -/
theorem ncard_diff_lt {W S : Set E} (hW : W.Finite) {e₀ : E} (h₀ : e₀ ∈ W) (hS : e₀ ∈ S) :
    (W \ S).ncard < W.ncard := by
  have hsub : W \ S ⊆ W \ {e₀} :=
    fun e he => ⟨he.1, fun h => he.2 (Set.mem_singleton_iff.1 h ▸ hS)⟩
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub hW.sdiff)
    (Set.ncard_sdiff_singleton_lt_of_mem h₀ hW)


/-! ### A Permutation of the Colors -/

section Perm

variable (σ : Equiv.Perm (Fin k))

theorem twoColour_comp (c : E → Fin k) (a b : Fin k) :
    twoColour H (σ ∘ c) (σ a) (σ b) = twoColour H c a b := by
  ext e f
  simp only [twoColour_adj, Function.comp_apply, σ.injective.eq_iff]


/-- The chains of `σ ∘ c` for `{σ a, σ b}` are the chains of `c` for `{a, b}`. -/
theorem isChainOf_comp_iff (c : E → Fin k) (a b : Fin k) (S : Set E) :
    IsChainOf H (σ ∘ c) (σ a) (σ b) S ↔ IsChainOf H c a b S := by
  unfold IsChainOf
  simp only [Function.comp_apply, σ.injective.eq_iff, twoColour_comp]


/-- The exchange of `σ a` and `σ b` on `σ ∘ c` is `σ` after the exchange of `a` and `b` on `c`. -/
theorem swapOn_comp (c : E → Fin k) (a b : Fin k) (S : Set E) :
    swapOn (σ ∘ c) (σ a) (σ b) S = σ ∘ swapOn c a b S := by
  funext e
  by_cases h : e ∈ S
  · rw [Function.comp_apply, swapOn_of_mem h, swapOn_of_mem h, Function.comp_apply,
      σ.injective.swap_apply]
  · rw [Function.comp_apply, swapOn_of_notMem h, swapOn_of_notMem h, Function.comp_apply]


end Perm

end Core

/-! ## Multipoles -/

section Multipole

variable {F : Multipole} {k : ℕ}

/- Two distinct edges of `F` are adjacent when they have a common vertex. -/
export KempeClawFree.MultipoleKempe.Kempe (shareGraph)

/-- The colorings of `F` are the proper colorings of `shareGraph F`. -/
theorem isColouring_iff_isProper (c : F.Edge → Fin k) :
    F.IsColouring k c ↔ IsProper (shareGraph F) c :=
  ⟨fun hc e f ⟨hef, v, he, hf⟩ => hc v e f he hf hef,
    fun hc v e f he hf hef => hc e f ⟨hef, v, he, hf⟩⟩


/- The two-color adjacency of `c` for `{a, b}`: two distinct edges are adjacent when both are
colored `a` or `b` and they have a common vertex. -/
export KempeClawFree.MultipoleKempe.Kempe (twoColourGraph)

theorem twoColourGraph_adj {c : F.Edge → Fin k} {a b : Fin k} {e f : F.Edge} :
    (twoColourGraph c a b).Adj e f ↔
      e ≠ f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b) ∧ ∃ v, F.Incident v e ∧ F.Incident v f :=
  ⟨fun ⟨⟨hef, hv⟩, he, hf⟩ => ⟨hef, he, hf, hv⟩, fun ⟨hef, he, hf, hv⟩ => ⟨⟨hef, hv⟩, he, hf⟩⟩


/- `S` is a Kempe chain of `c` for `{a, b}`: the edge set of a component of the two-color
adjacency that contains an edge colored `a` or `b`. -/
export KempeClawFree.MultipoleKempe.Kempe (IsChain)

/- `c'` is obtained from `c` by one move: the exchange of two distinct colors on one Kempe
chain. -/
export KempeClawFree.MultipoleKempe.Kempe (IsMove)

/- `c ∼_F c'`: a finite, possibly empty, sequence of moves. -/
export KempeClawFree.MultipoleKempe.Kempe (MoveEquiv)

namespace IsMove

variable {c c' : F.Edge → Fin k}

/-- A move of a coloring is a coloring. -/
theorem isColouring (hc : F.IsColouring k c) (h : IsMove c c') : F.IsColouring k c' := by
  obtain ⟨a, b, S, -, hS, rfl⟩ := h
  exact (isColouring_iff_isProper _).2
    (hS.isClosed.isProper_swapOn ((isColouring_iff_isProper c).1 hc))

end IsMove
end Multipole
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.IsMove
export KempeClawFreeProofs.Kempe.IsMove (isColouring)
end KempeClawFree.MultipoleKempe.Kempe.IsMove

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Multipole
variable {F : Multipole} {k : ℕ}
namespace MoveEquiv

variable {c c' c'' : F.Edge → Fin k}

protected theorem refl (c : F.Edge → Fin k) : MoveEquiv c c :=
  Relation.ReflTransGen.refl

end MoveEquiv
end Multipole
end KempeClawFreeProofs.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.MoveEquiv
export KempeClawFreeProofs.Kempe.MoveEquiv (refl)
end KempeClawFree.MultipoleKempe.Kempe.MoveEquiv

namespace KempeClawFreeProofs.Kempe
open KempeClawFree.Multipoles KempeClawFree.KempeChanges KempeClawFreeProofs.Multipole SimpleGraph
section Multipole
variable {F : Multipole} {k : ℕ}
namespace MoveEquiv
variable {c c' c'' : F.Edge → Fin k}

protected theorem trans (h : MoveEquiv c c') (h' : MoveEquiv c' c'') : MoveEquiv c c'' :=
  Relation.ReflTransGen.trans h h'


/-- Move equivalence preserves colorings. -/
theorem isColouring (hc : F.IsColouring k c) (h : MoveEquiv c c') : F.IsColouring k c' := by
  unfold MoveEquiv at h
  induction h with
  | refl => exact hc
  | tail _ hmove ih => exact hmove.isColouring ih


end MoveEquiv

/-! ### Color Permutations (Unlabeled Remark in `sec:encoder`) -/

section ColourPerm

variable (σ : Equiv.Perm (Fin k))

/-- Color permutations (`sec:encoder`): `σ ∘ c` is a coloring. -/
theorem isColouring_comp {c : F.Edge → Fin k} (hc : F.IsColouring k c) :
    F.IsColouring k (σ ∘ c) :=
  fun v e f he hf hef h => hc v e f he hf hef (σ.injective h)


/-- Color permutations (`sec:encoder`): the Kempe chains of `σ ∘ c` for `{σ a, σ b}` are those of
`c` for
`{a, b}`. -/
theorem isChain_comp_iff (c : F.Edge → Fin k) (a b : Fin k) (S : Set F.Edge) :
    IsChain (σ ∘ c) (σ a) (σ b) S ↔ IsChain c a b S :=
  isChainOf_comp_iff σ c a b S


/-- Color permutations (`sec:encoder`): the exchange of `{σ a, σ b}` on a Kempe chain turns `σ ∘ c`
into
`σ ∘ c'`, where the exchange of `{a, b}` on the chain turns `c` into `c'`. -/
theorem IsMove.comp {c c' : F.Edge → Fin k} (h : IsMove c c') : IsMove (σ ∘ c) (σ ∘ c') := by
  obtain ⟨a, b, S, hab, hS, rfl⟩ := h
  exact ⟨σ a, σ b, S, σ.injective.ne hab, (isChainOf_comp_iff σ c a b S).2 hS,
    (swapOn_comp σ c a b S).symm⟩


end ColourPerm

/-! ### `lem:closed-set` for Multipoles -/

/-- The hypothesis of `lem:closed-set`: `W` is a set of edges colored `a` or `b` that contains,
with every edge and every vertex of it, every other edge colored `a` or `b` at that vertex. -/
theorem isClosed_of_forall {c : F.Edge → Fin k} {a b : Fin k} {W : Set F.Edge}
    (hW : ∀ e ∈ W, c e = a ∨ c e = b)
    (hcl : ∀ e ∈ W, ∀ v, F.Incident v e → ∀ f, F.Incident v f → f ≠ e →
      (c f = a ∨ c f = b) → f ∈ W) :
    IsClosed (shareGraph F) c a b W :=
  ⟨hW, fun e he f ⟨⟨hef, v, hve, hvf⟩, _, hf⟩ => hcl e he v hve f hvf (Ne.symm hef) hf⟩


/-- `lem:closed-set`: the exchange of `a` and `b` on a closed set `W` is a sequence of moves.
The proof is by induction on the size of `W`: the chain of an edge of `W` lies in `W`, the exchange
on it is a move, and the rest of `W` is closed for the new coloring, since a move does not change
the two-color adjacency. The map `c` need not be a coloring; when it is, so is every coloring of
the sequence (`MoveEquiv.isColouring`). -/
theorem moveEquiv_swapOn {c : F.Edge → Fin k} {a b : Fin k} {W : Set F.Edge}
    (hW : IsClosed (shareGraph F) c a b W) : MoveEquiv c (swapOn c a b W) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [swapOn_self]
    exact MoveEquiv.refl c
  suffices key : ∀ n, ∀ (c : F.Edge → Fin k) (W : Set F.Edge), W.ncard ≤ n →
      IsClosed (shareGraph F) c a b W → MoveEquiv c (swapOn c a b W) from
    key _ c W le_rfl hW
  intro n
  induction n with
  | zero =>
    intro c W hn hW
    obtain rfl : W = ∅ := (Set.ncard_eq_zero (Set.toFinite W)).1 (Nat.le_zero.1 hn)
    rw [swapOn_empty]
    exact MoveEquiv.refl c
  | succ n ih =>
    intro c W hn hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨e₀, h₀⟩
    · rw [swapOn_empty]
      exact MoveEquiv.refl c
    · set S : Set F.Edge := {e | (twoColourGraph c a b).Reachable e₀ e} with hSdef
      have hS : IsChain c a b S := ⟨e₀, hW.1 e₀ h₀, hSdef⟩
      have hSW : S ⊆ W := hW.chain_subset h₀
      have h₀S : e₀ ∈ S := Reachable.refl e₀
      have hlt := ncard_diff_lt (Set.toFinite W) h₀ h₀S
      have := ih (swapOn c a b S) (W \ S) (by omega) (isClosed_swapOn (hW.diff hS) S)
      rw [swapOn_swapOn_diff hSW] at this
      exact Relation.ReflTransGen.head ⟨a, b, S, hab, hS, rfl⟩ this


end Multipole

/-! ## `lem:closed-set` for the Edge-Kempe Changes of a Simple Graph -/

section SimpleGraph

open KempeClawFree.EdgeKempeChanges (EdgeColouring IsEdgeKempeChain IsEdgeKempeChange
  EdgeKempeEquivalent)

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- `lem:transfer`: the edge-Kempe chains of `φ` are the chains of `φ` on the line
graph. -/
theorem isEdgeKempeChain_iff (φ : EdgeColouring G k) (a b : Fin k) (S : Set G.edgeSet) :
    IsEdgeKempeChain G φ a b S ↔ IsChainOf G.lineGraph ⇑φ a b S := by
  unfold IsEdgeKempeChain IsChainOf
  refine exists_congr fun e₀ => and_congr_right fun h₀ => ?_
  rw [LineGraph.chain_eq φ a b h₀]
  rfl


/-- The hypothesis of `lem:closed-set` for a graph: `W` is a set of edges colored `a` or `b`
that contains, with every edge and every end of it, every other edge colored `a` or `b` at that
end. -/
theorem isClosed_of_forall_edges {φ : EdgeColouring G k} {a b : Fin k} {W : Set G.edgeSet}
    (hW : ∀ e ∈ W, φ e = a ∨ φ e = b)
    (hcl : ∀ e ∈ W, ∀ v ∈ (e : Sym2 V), ∀ f : G.edgeSet, v ∈ (f : Sym2 V) → f ≠ e →
      (φ f = a ∨ φ f = b) → f ∈ W) :
    IsClosed G.lineGraph ⇑φ a b W := by
  refine ⟨hW, fun e he f hef => ?_⟩
  obtain ⟨hne, v, hve, hvf⟩ := lineGraph_adj_iff_exists.1 hef.1
  exact hcl e he v hve f hvf (Ne.symm hne) hef.2.2


/-- The proper `k`-edge-coloring obtained from `φ` by exchanging `a` and `b` on a closed set. -/
noncomputable def swapColouring (φ : EdgeColouring G k) (a b : Fin k) (W : Set G.edgeSet)
    (hW : IsClosed G.lineGraph ⇑φ a b W) : EdgeColouring G k :=
  Coloring.mk (swapOn ⇑φ a b W)
    (fun {e f} hef => hW.isProper_swapOn (fun _ _ h => φ.valid h) e f hef)

theorem coe_swapColouring (φ : EdgeColouring G k) (a b : Fin k) (W : Set G.edgeSet)
    (hW : IsClosed G.lineGraph ⇑φ a b W) :
    ⇑(swapColouring φ a b W hW) = swapOn ⇑φ a b W :=
  rfl


/-- `lem:closed-set` for the edge-Kempe changes of a simple graph: if `W` is a finite closed set
of `φ` and `ψ` exchanges `a` and `b` on `W`, then `ψ` is obtained from `φ` by a sequence of
edge-Kempe changes. -/
theorem edgeKempeEquivalent_of_isClosed {φ : EdgeColouring G k} {a b : Fin k}
    {W : Set G.edgeSet} (hfin : W.Finite) (hW : IsClosed G.lineGraph ⇑φ a b W)
    (ψ : EdgeColouring G k) (hψ : ⇑ψ = swapOn ⇑φ a b W) : EdgeKempeEquivalent G φ ψ := by
  rcases eq_or_ne a b with rfl | hab
  · rw [swapOn_self] at hψ
    rw [RelHom.ext (congrFun hψ)]
    exact Relation.ReflTransGen.refl
  suffices key : ∀ n, ∀ (φ : EdgeColouring G k) (W : Set G.edgeSet), W.Finite → W.ncard ≤ n →
      IsClosed G.lineGraph ⇑φ a b W → ∀ ψ : EdgeColouring G k, ⇑ψ = swapOn ⇑φ a b W →
      EdgeKempeEquivalent G φ ψ from
    key _ φ W hfin le_rfl hW ψ hψ
  intro n
  induction n with
  | zero =>
    intro φ W hfin hn hW ψ hψ
    obtain rfl : W = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hn)
    rw [swapOn_empty] at hψ
    rw [RelHom.ext (congrFun hψ)]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro φ W hfin hn hW ψ hψ
    rcases W.eq_empty_or_nonempty with rfl | ⟨e₀, h₀⟩
    · rw [swapOn_empty] at hψ
      rw [RelHom.ext (congrFun hψ)]
      exact Relation.ReflTransGen.refl
    · set S : Set G.edgeSet := {e | (twoColour G.lineGraph ⇑φ a b).Reachable e₀ e} with hSdef
      have hS : IsChainOf G.lineGraph ⇑φ a b S := ⟨e₀, hW.1 e₀ h₀, hSdef⟩
      have hSW : S ⊆ W := hW.chain_subset h₀
      have h₀S : e₀ ∈ S := Reachable.refl e₀
      have hlt := ncard_diff_lt hfin h₀ h₀S
      have hchange : IsEdgeKempeChange G φ (swapColouring φ a b S hS.isClosed) :=
        ⟨a, b, S, hab, (isEdgeKempeChain_iff φ a b S).2 hS, rfl⟩
      refine Relation.ReflTransGen.head hchange
        (ih (swapColouring φ a b S hS.isClosed) (W \ S) hfin.sdiff (by omega)
          (isClosed_swapOn (hW.diff hS) S) ψ ?_)
      rw [hψ, coe_swapColouring, swapOn_swapOn_diff hSW]


end SimpleGraph

end KempeClawFreeProofs.Kempe

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.MultipoleKempe.Kempe
export KempeClawFreeProofs.Kempe (swap_eq_or_eq_iff twoColour_adj swapOn_of_mem swapOn_of_notMem swapOn_eq_or_eq_iff twoColour_swapOn swapOn_swapOn swapOn_self swapOn_empty swapOn_swapOn_diff isClosed_swapOn ncard_diff_lt twoColour_comp isChainOf_comp_iff swapOn_comp isColouring_iff_isProper twoColourGraph_adj isColouring_comp isChain_comp_iff isClosed_of_forall moveEquiv_swapOn isEdgeKempeChain_iff isClosed_of_forall_edges coe_swapColouring edgeKempeEquivalent_of_isClosed)
end KempeClawFree.MultipoleKempe.Kempe

namespace KempeClawFree.MultipoleKempe.Kempe.MoveEquiv
export KempeClawFreeProofs.Kempe.MoveEquiv (trans isColouring)
end KempeClawFree.MultipoleKempe.Kempe.MoveEquiv

namespace KempeClawFree.MultipoleKempe.Kempe.IsMove
export KempeClawFreeProofs.Kempe.IsMove (comp)
end KempeClawFree.MultipoleKempe.Kempe.IsMove
