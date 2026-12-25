import KempeClawFreeProofs.Three.W3Topology

/-! # The Path Clauses for Arbitrary Proper W3 Colorings -/

namespace KempeClawFreeProofs.Three

open KempeClawFree.InvertingComponent KempeClawFreeProofs.Negator KempeClawFreeProofs.Kempe

theorem first_second_disjoint (a c : Fin 3) :
    (firstPath a c).Disjoint (secondPath a c) := by
  by_cases hac : a = c <;> simp [firstPath, secondPath, hac]

/-- Reversal exchanges the connector states of every proper coloring. -/
theorem rhoIso_restrict_arbitrary (col : (negator 3).Edge → Fin 3)
    (hcol : (negator 3).IsColouring 3 col) :
    rhoIso.restrict col = w3Colouring (col (edge .c)) (col (edge .d))
      (col (edge .a)) (col (edge .b)) := by
  have heq := eq_w3Colouring col hcol (a := col (edge .a)) (b := col (edge .b))
    (c := col (edge .c)) (d := col (edge .d)) rfl rfl rfl rfl
  exact (congrArg rhoIso.restrict heq).trans
    (rhoIso_restrict_w3Colouring _ _ _ _ (law_a le_rfl col hcol))

theorem both_paths_of_colouring (col : (negator 3).Edge → Fin 3)
    (hcol : (negator 3).IsColouring 3 col) (x y : Fin 3) (hxy : x ≠ y)
    (ha : col (edge .a) = x ∨ col (edge .a) = y)
    (hb : col (edge .b) = x ∨ col (edge .b) = y)
    (hc : col (edge .c) = x ∨ col (edge .c) = y)
    (hd : col (edge .d) = x ∨ col (edge .d) = y) :
    let S₁ : Set (negator 3).Edge := {e | e.1.2 ∈ firstPath (col (edge .a)) (col (edge .c))}
    let S₂ : Set (negator 3).Edge := {e | e.1.2 ∈ secondPath (col (edge .a)) (col (edge .c))}
    IsChain col x y S₁ ∧ IsChain col x y S₂ ∧
      HasPhysicalPath col x y S₁ .a .c ∧ HasPhysicalPath col x y S₂ .b .d ∧
      (∀ e, (col e = x ∨ col e = y) ↔ e ∈ S₁ ∨ e ∈ S₂) := by
  let a := col (edge .a)
  let b := col (edge .b)
  let c := col (edge .c)
  let d := col (edge .d)
  have hstate : a = b ↔ c ≠ d := law_a le_rfl col hcol
  have heq : col = w3Colouring a b c d := eq_w3Colouring col hcol rfl rfl rfl rfl
  change IsChain col x y {e | e.1.2 ∈ firstPath a c} ∧
    IsChain col x y {e | e.1.2 ∈ secondPath a c} ∧
    HasPhysicalPath col x y {e | e.1.2 ∈ firstPath a c} .a .c ∧
    HasPhysicalPath col x y {e | e.1.2 ∈ secondPath a c} .b .d ∧
    (∀ e, (col e = x ∨ col e = y) ↔
      e.1.2 ∈ firstPath a c ∨ e.1.2 ∈ secondPath a c)
  rw [heq]
  exact ⟨firstPath_isChain hxy ha hb hc hd hstate,
    secondPath_isChain hxy ha hb hc hd hstate,
    firstPath_physical hxy ha hb hc hd hstate,
    secondPath_physical hxy ha hb hc hd hstate,
    w3Colouring_mem_pair_iff hxy ha hb hc hd hstate⟩

/-- If the two colors of a chain do not include all four connector colors and the chain contains a
dangling edge, then it is a path from this edge to a second dangling edge, given by `DanglingPair`,
and it contains no other dangling edge. -/
theorem dangling_chain_path (col : (negator 3).Edge → Fin 3)
    (hcol : (negator 3).IsColouring 3 col) (x y : Fin 3) (hxy : x ≠ y)
    (hnot : ¬ ((col (edge .a) = x ∨ col (edge .a) = y) ∧
      (col (edge .b) = x ∨ col (edge .b) = y) ∧
      (col (edge .c) = x ∨ col (edge .c) = y) ∧
      (col (edge .d) = x ∨ col (edge .d) = y)))
    (S : Set (negator 3).Edge) (hS : IsChain col x y S)
    (s₀ : Cls) (hs : DanglingClass s₀) (hsS : edge s₀ ∈ S) :
    ∃ t₀ : Cls, DanglingPair (col (edge .a)) (col (edge .b))
        (col (edge .c)) (col (edge .d)) x y s₀ t₀ ∧
      HasPhysicalPath col x y S s₀ t₀ ∧
      (∀ u₀, DanglingClass u₀ → (edge u₀ ∈ S ↔ u₀ = s₀ ∨ u₀ = t₀)) := by
  have hsc := IsChainOf.colour hS hsS
  have hsd := (danglingClass_iff s₀).1 hs
  let st : MultipolePaths.Terminal col x y := ⟨⟨edge s₀, hsc⟩, hsd⟩
  obtain ⟨tt, p, hne, hp, hsupp, hends⟩ :=
    MultipolePaths.chain_spanning_path col x y (Negator.isOfDegree le_rfl) hcol hxy hS st hsS
  obtain ⟨t₀, ht⟩ := exists_eq_edge tt.1.1
  have htS : edge t₀ ∈ S := by
    have hmem := (hsupp (MultipolePaths.terminal col x y tt)).1 p.end_mem_support
    change tt.1.1 ∈ S at hmem
    rwa [ht] at hmem
  have htd : (negator 3).IsDangling (edge t₀) := ht ▸ tt.2
  have hst : s₀ ≠ t₀ := by
    intro h
    apply hne
    exact Subtype.ext (Subtype.ext ((congrArg edge h).trans ht.symm))
  refine ⟨t₀, (dangling_chain_classification col hcol x y hxy hnot S hS s₀ t₀ hs
    ((danglingClass_iff t₀).2 htd) hst hsS).1 htS,
    hasPhysicalPath_of_chain hcol hxy hS s₀ t₀ hsS htS hst hsd htd, ?_⟩
  intro u₀ hu
  constructor
  · intro huS
    have h := (hends (edge u₀) huS).1 ((danglingClass_iff u₀).1 hu)
    change edge u₀ = edge s₀ ∨ edge u₀ = tt.1.1 at h
    rw [ht] at h
    rcases h with h | h
    · exact Or.inl (edge_injective h)
    · exact Or.inr (edge_injective h)
  · rintro (rfl | rfl)
    · exact hsS
    · exact htS

end KempeClawFreeProofs.Three
