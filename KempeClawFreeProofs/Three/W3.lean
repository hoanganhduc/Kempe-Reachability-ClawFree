import KempeClawFree.CubicNegators
import KempeClawFreeProofs.Glue
import KempeClawFreeProofs.Negator

/-!
# The Negator with Three Colors

With three colors, the negator `W_3` of `def:negator` is the single inverting component `H_1`
of `def:inverting`: every multiple edge has multiplicity one, the internal vertices are
`B, D, M, L, R, A, C`, and there is no vertex `Z`. This module proves the facts of `sec:w3` on
`W_3` that the simulation with three colors uses.

* `vtx` and `edge` name the seven internal vertices and the thirteen edges of `W_3` by the names
  of `def:inverting`, and `isColouring_iff` reduces the coloring condition to the seven triples
  of edges at the internal vertices.
* `pathRule`, that is `lem:path-rule`: the colors along a path through two internal vertices.
* `lem:w3`(a): `w3Colouring a b c d` is a coloring with the connector states `(a, b)` and
  `(c, d)` when exactly one connector is equal (`w3Colouring_isColouring`), and every coloring
  of `W_3` with these connector states is `w3Colouring a b c d` (`eq_w3Colouring`).
* `lem:w3`(b): when the four connector colors lie in a color pair, the edges colored in the
  pair are those of the `firstPath` and of the `secondPath` (`w3Colouring_mem_pair_iff`); the
  second path is closed in the sense of `lem:closed-set` (`secondPath_closed`), and the exchange
  of the two colors on it gives the coloring for the states with the other second colors
  (`swap_secondPath`).
* `lem:reversal`: the automorphism `ρ` of `W_3` that exchanges the two connectors, as an
  isomorphism `rhoIso` of `W_3` with itself built from the involutions `rhoVertex` and
  `rhoEdge`, together with the coloring read through it (`rhoIso_restrict_w3Colouring`).
-/

namespace KempeClawFreeProofs.Three

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator

/-! ## The Vertices and the Edges of `W_3` -/

/- Every multiple edge of `W_3` has multiplicity one. -/
export KempeClawFree.CubicNegators.Three (mult_eq_one)

/- The internal vertex `w` of `H_1` as a vertex of `W_3`. -/
export KempeClawFree.CubicNegators.Three (vtx)

/- The edge of `W_3` in the multiple edge `x` of `H_1`. -/
export KempeClawFree.CubicNegators.Three (edge)

theorem edge_injective : Function.Injective edge := fun _ _ h =>
  congrArg (fun e : (negator 3).Edge => e.1.2) h


/- Every internal vertex of `W_3` is a vertex of `H_1`. -/
export KempeClawFree.CubicNegators.Three (exists_eq_vtx)

/- Every edge of `W_3` is the edge of its multiple edge. -/
export KempeClawFree.CubicNegators.Three (exists_eq_edge)

/-- The edge `x` is at the vertex `w` in `W_3` exactly when the multiple edge `x` is at `w` in
`H_1`. -/
theorem incident_vtx_edge_iff (w : Vtx) (x : Cls) :
    (negator 3).Incident (vtx w) (edge x) ↔ AtVtx w x := by
  revert w x; decide


/- The three multiple edges at each internal vertex of `H_1`. At `B`, `D`, `C` and `A`, the two
edges of the paths `L, B, D, R` and `L, C, A, R` of `lem:w3` come first. -/
export KempeClawFree.CubicNegators.Three (edgesAt)

theorem atVtx_edgesAt (w : Vtx) :
    AtVtx w (edgesAt w).1 ∧ AtVtx w (edgesAt w).2.1 ∧ AtVtx w (edgesAt w).2.2 := by
  revert w; decide


theorem edgesAt_ne (w : Vtx) :
    (edgesAt w).1 ≠ (edgesAt w).2.1 ∧ (edgesAt w).1 ≠ (edgesAt w).2.2 ∧
      (edgesAt w).2.1 ≠ (edgesAt w).2.2 := by
  revert w; decide


theorem eq_edgesAt_of_atVtx (w : Vtx) (x : Cls) (h : AtVtx w x) :
    x = (edgesAt w).1 ∨ x = (edgesAt w).2.1 ∨ x = (edgesAt w).2.2 := by
  revert w x; decide


/-- A coloring of `W_3` is proper exactly when it separates the three edges at each of the
seven internal vertices. -/
theorem isColouring_iff (col : (negator 3).Edge → Fin 3) :
    (negator 3).IsColouring 3 col ↔ ∀ w : Vtx,
      col (edge (edgesAt w).1) ≠ col (edge (edgesAt w).2.1) ∧
      col (edge (edgesAt w).1) ≠ col (edge (edgesAt w).2.2) ∧
      col (edge (edgesAt w).2.1) ≠ col (edge (edgesAt w).2.2) := by
  constructor
  · intro hcol w
    obtain ⟨h₁, h₂, h₃⟩ := atVtx_edgesAt w
    obtain ⟨n₁, n₂, n₃⟩ := edgesAt_ne w
    exact ⟨hcol _ _ _ ((incident_vtx_edge_iff _ _).2 h₁) ((incident_vtx_edge_iff _ _).2 h₂)
        (edge_injective.ne n₁),
      hcol _ _ _ ((incident_vtx_edge_iff _ _).2 h₁) ((incident_vtx_edge_iff _ _).2 h₃)
        (edge_injective.ne n₂),
      hcol _ _ _ ((incident_vtx_edge_iff _ _).2 h₂) ((incident_vtx_edge_iff _ _).2 h₃)
        (edge_injective.ne n₃)⟩
  · intro h v e f he hf hef
    obtain ⟨w, rfl⟩ := exists_eq_vtx v
    obtain ⟨x, rfl⟩ := exists_eq_edge e
    obtain ⟨y, rfl⟩ := exists_eq_edge f
    rw [incident_vtx_edge_iff] at he hf
    have hne : x ≠ y := fun hxy => hef (congrArg edge hxy)
    rcases eq_edgesAt_of_atVtx w x he with rfl | rfl | rfl <;>
      rcases eq_edgesAt_of_atVtx w y hf with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact (h w).1
      | exact (h w).1.symm
      | exact (h w).2.1
      | exact (h w).2.1.symm
      | exact (h w).2.2
      | exact (h w).2.2.symm


/-! ## The Third Color and the Path Rule -/

/- The third color `\overline{xy}` of two distinct colors `x` and `y` of `Fin 3`; as
`0 + 1 + 2 = 0` in `Fin 3`, it is `-(x + y)`. -/
export KempeClawFree.CubicNegators.Three (third)

/-- At an internal vertex with the edge colors `x`, `y` and `z`, the color `y` is the third
color of `x` and `z`. -/
theorem eq_third (x y z : Fin 3) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) : y = third x z := by
  revert x y z; decide


/-- `lem:path-rule`. Along a path `g₀, g₁, g₂, g₃` whose edges have the colors `α`, `β` and
`γ`, let `ξ` and `ξ'` be the colors of the third edges at `g₁` and at `g₂`. If `ξ ≠ ξ'`, then
the path edges have the colors `ξ'`, `\overline{ξξ'}` and `ξ`. If `ξ = ξ'`, then the outer
edges have a common color `α ≠ ξ`, and the middle edge has the color `\overline{ξα}`. -/
theorem pathRule (α β γ ξ ξ' : Fin 3) (h₁ : α ≠ β ∧ α ≠ ξ ∧ β ≠ ξ)
    (h₂ : β ≠ γ ∧ β ≠ ξ' ∧ γ ≠ ξ') :
    (ξ ≠ ξ' → α = ξ' ∧ β = third ξ ξ' ∧ γ = ξ) ∧ (ξ = ξ' → α = γ ∧ α ≠ ξ ∧ β = third ξ α) := by
  revert α β γ ξ ξ'; decide


/-! ## `lem:w3`(a): The Colorings of `W_3` -/

/- The color missing from the unequal connector, for the connector states `(a, b)` and
`(c, d)` of opposite equality types. -/
export KempeClawFree.CubicNegators.Three (missing)

/- The colors of the multiple edges of `W_3` under the coloring of `lem:w3`(a) with the
connector states `(a, b)` and `(c, d)`, where `h` is the color missing from the unequal
connector: `(t, v, u) = (d, b, \overline{bd})` if `b ≠ d` and `(h, h, \overline{bh})` if
`b = d`; `(s, q, r) = (a, c, \overline{ac})` if `a ≠ c` and `(h, h, \overline{ah})` if `a = c`;
`o = \overline{ts}`, `p = \overline{vq}` and `e = h`. -/
export KempeClawFree.CubicNegators.Three (w3Cls)

/- The coloring of `W_3` of `lem:w3`(a) with the connector states `(a, b)` and `(c, d)`. -/
export KempeClawFree.CubicNegators.Three (w3Colouring)

/-- The connector states of `w3Colouring a b c d` are `(a, b)` and `(c, d)`. -/
theorem w3Colouring_inputA (a b c d : Fin 3) : w3Colouring a b c d (inputA le_rfl) = a := rfl


theorem w3Colouring_inputB (a b c d : Fin 3) : w3Colouring a b c d (inputB le_rfl) = b := rfl


theorem w3Colouring_outputC (a b c d : Fin 3) : w3Colouring a b c d (outputC le_rfl) = c := rfl


theorem w3Colouring_outputD (a b c d : Fin 3) : w3Colouring a b c d (outputD le_rfl) = d := rfl


/-- The residual edge has the missing color. -/
theorem w3Colouring_residual (a b c d : Fin 3) (j : Fin (3 - 2)) :
    w3Colouring a b c d (residual j) = missing a b c d := rfl


/-- `lem:w3`(a), existence: when exactly one connector is equal, `w3Colouring a b c d` is a
coloring. -/
theorem w3Colouring_isColouring (a b c d : Fin 3) (h : a = b ↔ c ≠ d) :
    (negator 3).IsColouring 3 (w3Colouring a b c d) := by
  rw [isColouring_iff]
  revert a b c d
  decide


/-- The colors of the eight internal edges and of the residual edge are determined by the four
connector colors: the propagation of `lem:w3`(a) by `lem:path-rule` along the paths `L, B, D, R`
and `L, C, A, R`, followed by the third colors at `L`, `R` and `M`. The hypotheses are the seven
triples of `isColouring_iff`, and the first conclusion is `lem:negator-law`(a) for `k = 3`. -/
theorem w3Cls_unique (a b c d u t v o p q s r e : Fin 3)
    (hB : t ≠ u ∧ t ≠ b ∧ u ≠ b) (hD : u ≠ v ∧ u ≠ d ∧ v ≠ d) (hL : t ≠ o ∧ t ≠ s ∧ o ≠ s)
    (hR : v ≠ p ∧ v ≠ q ∧ p ≠ q) (hM : o ≠ e ∧ o ≠ p ∧ e ≠ p) (hC : s ≠ r ∧ s ≠ c ∧ r ≠ c)
    (hA : r ≠ q ∧ r ≠ a ∧ q ≠ a) :
    (a = b ↔ c ≠ d) ∧ u = w3Cls a b c d .u ∧ t = w3Cls a b c d .t ∧ v = w3Cls a b c d .v ∧
      o = w3Cls a b c d .o ∧ p = w3Cls a b c d .p ∧ q = w3Cls a b c d .q ∧
      s = w3Cls a b c d .s ∧ r = w3Cls a b c d .r ∧ e = w3Cls a b c d .e := by
  obtain ⟨hBD₁, hBD₂⟩ := pathRule t u v b d hB hD
  obtain ⟨hCA₁, hCA₂⟩ := pathRule s r q c a hC hA
  have ho := eq_third t o s hL
  have hp := eq_third v p q hR
  have he := eq_third o e p hM
  -- the remaining constraints are `t ≠ s` at `L`, `v ≠ q` at `R` and `o ≠ p` at `M`
  replace hL := hL.2.1
  replace hR := hR.2.1
  replace hM := hM.2.1
  clear hB hD hC hA
  subst o p e
  by_cases hbd : b = d <;> by_cases hac : a = c
  · -- both connectors equal: `t = v` and `s = q` give `o = p`
    obtain ⟨htv, -, -⟩ := hBD₂ hbd
    obtain ⟨hsq, -, -⟩ := hCA₂ hac.symm
    subst v q
    exact absurd rfl hM
  · obtain ⟨htv, htb, hu⟩ := hBD₂ hbd
    obtain ⟨hs, hr, hq⟩ := hCA₁ (Ne.symm hac)
    clear hBD₁ hBD₂ hCA₁ hCA₂ hM
    subst u r s q v d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert a b c t; decide)
  · obtain ⟨ht, hu, hv⟩ := hBD₁ hbd
    obtain ⟨hsq, hsc, hr⟩ := hCA₂ hac.symm
    clear hBD₁ hBD₂ hCA₁ hCA₂ hM
    subst t u v r q c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert a b d s; decide)
  · obtain ⟨ht, hu, hv⟩ := hBD₁ hbd
    obtain ⟨hs, hr, hq⟩ := hCA₁ (Ne.symm hac)
    clear hBD₁ hBD₂ hCA₁ hCA₂
    subst t u v s r q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert a b c d; decide)


/-- `lem:w3`(a), uniqueness: every coloring of `W_3` with the connector states `(a, b)` and
`(c, d)` is `w3Colouring a b c d`. -/
theorem eq_w3Colouring {a b c d : Fin 3} (col : (negator 3).Edge → Fin 3)
    (hcol : (negator 3).IsColouring 3 col) (ha : col (inputA le_rfl) = a)
    (hb : col (inputB le_rfl) = b) (hc : col (outputC le_rfl) = c)
    (hd : col (outputD le_rfl) = d) : col = w3Colouring a b c d := by
  subst ha hb hc hd
  have h := (isColouring_iff col).1 hcol
  obtain ⟨-, hu, ht, hv, ho, hp, hq, hs, hr, he⟩ :=
    w3Cls_unique (col (edge .a)) (col (edge .b)) (col (edge .c)) (col (edge .d)) (col (edge .u))
      (col (edge .t)) (col (edge .v)) (col (edge .o)) (col (edge .p)) (col (edge .q))
      (col (edge .s)) (col (edge .r)) (col (edge .e)) (h .B) (h .D) (h .L) (h .R) (h .M) (h .C)
      (h .A)
  funext e
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  show col (edge x) = w3Cls (col (edge .a)) (col (edge .b)) (col (edge .c)) (col (edge .d)) x
  cases x <;> first | rfl | assumption


/-! ## `lem:w3`(b): The Two Paths of a Color Pair -/

/- The first path of `W_3` for a color pair containing the four connector colors, in the edge
names of `def:inverting`, `lem:w3`(b): it joins the first edges `a` and `c` of the two
connectors, through `A` and `C` when `a = c`, and through `A`, `R`, `M`, `L` and `C`
otherwise. -/
export KempeClawFree.CubicNegators.Three (firstPath)

/- The second path of `W_3` for a color pair containing the four connector colors,
`lem:w3`(b): it joins the second edges `b` and `d` of the two connectors, through `B`, `L`, `M`,
`R` and `D` when `a = c`, and through `B` and `D` otherwise. -/
export KempeClawFree.CubicNegators.Three (secondPath)

/-- `lem:w3`(b): when the four connector colors lie in the pair `{x, y}` and exactly one
connector is equal, the edges colored in `{x, y}` are exactly the edges of the first and of the
second path. Here `e.1.2` is the multiple edge of the edge `e`. -/
theorem w3Colouring_mem_pair_iff {x y a b c d : Fin 3} (hxy : x ≠ y) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d)
    (e : (negator 3).Edge) :
    (w3Colouring a b c d e = x ∨ w3Colouring a b c d e = y) ↔
      (e.1.2 ∈ firstPath a c ∨ e.1.2 ∈ secondPath a c) := by
  obtain ⟨z, rfl⟩ := exists_eq_edge e
  revert x y a b c d z
  decide


/-- The two paths have no internal vertex in common: an edge that is at a common vertex with an
edge of the second path and lies on one of the two paths lies on the second path. -/
theorem mem_secondPath_of_atVtx (a c : Fin 3) (w : Vtx) (x y : Cls) (hx : AtVtx w x)
    (hy : AtVtx w y) (hxs : x ∈ secondPath a c) (hy' : y ∈ firstPath a c ∨ y ∈ secondPath a c) :
    y ∈ secondPath a c := by
  by_cases hac : a = c
  · simp only [firstPath, secondPath, ite_eq_left hac] at *
    revert w x y; decide
  · simp only [firstPath, secondPath, ite_eq_right hac] at *
    revert w x y; decide


/-- `lem:w3`(b): the second path is closed in the sense of `lem:closed-set`. If an edge of the
second path and an edge colored in the pair are at a common internal vertex, then the latter
edge lies on the second path as well. -/
theorem secondPath_closed {x y a b c d : Fin 3} (hxy : x ≠ y) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d)
    {v : (negator 3).Vertex} {e f : (negator 3).Edge} (he : (negator 3).Incident v e)
    (hf : (negator 3).Incident v f) (hes : e.1.2 ∈ secondPath a c)
    (hfP : w3Colouring a b c d f = x ∨ w3Colouring a b c d f = y) :
    f.1.2 ∈ secondPath a c := by
  obtain ⟨w, rfl⟩ := exists_eq_vtx v
  obtain ⟨z, rfl⟩ := exists_eq_edge e
  obtain ⟨z', rfl⟩ := exists_eq_edge f
  rw [incident_vtx_edge_iff] at he hf
  exact mem_secondPath_of_atVtx a c w z z' he hf hes
    ((w3Colouring_mem_pair_iff hxy ha hb hc hd h (edge z')).1 hfP)


/-- `lem:w3`(b): exchanging the colors `x` and `y` on the second path turns the coloring for
the states `(a, b)` and `(c, d)` into the coloring for the states `(a, b')` and `(c, d')`,
where `b'` and `d'` are the colors of the pair other than `b` and `d`. -/
theorem swap_secondPath {x y a b c d : Fin 3} (hxy : x ≠ y) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) (h : a = b ↔ c ≠ d)
    (e : (negator 3).Edge) :
    (if e.1.2 ∈ secondPath a c then Equiv.swap x y (w3Colouring a b c d e)
      else w3Colouring a b c d e) =
      w3Colouring a (Equiv.swap x y b) c (Equiv.swap x y d) e := by
  obtain ⟨z, rfl⟩ := exists_eq_edge e
  revert x y a b c d z
  decide


/-! ## `lem:reversal`: The Reversal of `W_3` -/

/- The vertex map of the reversal `ρ` of `lem:reversal`: it exchanges `B` and `D`, `L` and `R`,
`A` and `C`, and fixes `M`. -/
export KempeClawFree.CubicNegators.Three (rhoVtx)

/- The map of the multiple edges under `ρ`: it exchanges `t` and `v`, `o` and `p`, `q` and `s`,
`a` and `c`, `b` and `d`, and fixes `u`, `r` and `e`. -/
export KempeClawFree.CubicNegators.Three (rhoCls)

/- The reversal `ρ` on the internal vertices of `W_3`. -/
export KempeClawFree.CubicNegators.Three (rhoVertex)

/- The reversal `ρ` on the edges of `W_3`. -/
export KempeClawFree.CubicNegators.Three (rhoEdge)

export KempeClawFree.CubicNegators.Three (rhoVertex_vtx)

export KempeClawFree.CubicNegators.Three (rhoEdge_edge)

export KempeClawFree.CubicNegators.Three (rhoVtx_involutive)

export KempeClawFree.CubicNegators.Three (rhoCls_involutive)

/- `ρ` is an involution of the internal vertices. -/
export KempeClawFree.CubicNegators.Three (rhoVertex_involutive)

/- `ρ` is an involution of the edges. -/
export KempeClawFree.CubicNegators.Three (rhoEdge_involutive)

/- `ρ` preserves the ends: an edge is at a vertex exactly when its image is at the image
vertex. The ends of an edge are recorded as an ordered pair, and `ρ` reverses this order on the
edges `u`, `r`, `q` and `s`, so incidence is the right form of the statement. -/
export KempeClawFree.CubicNegators.Three (incident_rhoVertex_rhoEdge_iff)

/- `ρ` maps dangling edges to dangling edges. -/
export KempeClawFree.CubicNegators.Three (isDangling_rhoEdge_iff)

/- `lem:reversal`: the reversal `ρ` as an automorphism of `W_3`. Its vertex and edge
bijections are the involutions `rhoVertex` and `rhoEdge`. -/
export KempeClawFree.CubicNegators.Three (rhoIso)

/-- `ρ` fixes the residual edge. -/
theorem rhoEdge_residual (j : Fin (3 - 2)) : rhoEdge (residual j) = residual j := by
  obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; omega)
  rfl


/-- Read through `ρ`, the coloring for the states `(a, b)` and `(c, d)` is the coloring for
the states `(c, d)` and `(a, b)`; here `rhoIso.restrict col = col ∘ rhoEdge`. -/
theorem rhoIso_restrict_w3Colouring (a b c d : Fin 3) (h : a = b ↔ c ≠ d) :
    rhoIso.restrict (w3Colouring a b c d) = w3Colouring c d a b := by
  funext e
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  show w3Cls a b c d (rhoCls x) = w3Cls c d a b x
  revert a b c d x
  decide


end KempeClawFreeProofs.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CubicNegators.Three
export KempeClawFreeProofs.Three (edge_injective incident_vtx_edge_iff atVtx_edgesAt edgesAt_ne eq_edgesAt_of_atVtx isColouring_iff eq_third pathRule w3Colouring_inputA w3Colouring_inputB w3Colouring_outputC w3Colouring_outputD w3Colouring_residual w3Colouring_isColouring w3Cls_unique eq_w3Colouring w3Colouring_mem_pair_iff mem_secondPath_of_atVtx secondPath_closed swap_secondPath rhoEdge_residual rhoIso_restrict_w3Colouring)
end KempeClawFree.CubicNegators.Three
