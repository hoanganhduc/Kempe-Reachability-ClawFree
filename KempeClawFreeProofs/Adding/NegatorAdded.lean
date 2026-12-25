import KempeClawFree.AddedColours
import KempeClawFreeProofs.Negator

/-!
# The Added Edges of One Negator

`def:added-colours` fixes, for `2 ≤ j ≤ k - 2`, one edge of each of the following multiple
edges in the inverting component `H_i` of a negator `W_k`, on which the color `j + 1` is placed: `u`, `o`, `q`
and `c` if `i < j`; `t`, `v`, `r` and `e` if `i = j`; and `u`, `p`, `s` and `a` if `i > j`. This
file fixes these edges explicitly, by their position among the parallel edges of their multiple
edge, and proves the part of `lem:reduct`(a) internal to one negator.

For a copy of index `j : Fin (k - 2)` (so `H_{j+1}`) and a class `x`, the raw index `m` of a
parallel edge of `x` is matched against `j.val`:

* `o`, `q`, `c` are added exactly when `m ≠ 0`, with color `j.val + m + 2` (the edges with
  `i < j'` are exactly those with `m ≠ 0`, since the raw index represents `j' - 1` shifted by
  `j.val`);
* `u`, `p`, `s`, `a` are added exactly when `m ≠ 0` and `m ≠ j.val`, with color `m + 2`;
* `t`, `v`, `r`, `e` are added exactly when `j.val ≠ 0`, with color `j.val + 2`;
* `b` and `d` are never added.
-/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator Finset

variable {k : ℕ}

/-! ## The Added Edges, by Raw Index -/

/- The multiple edge `x` at copy `j`, raw index `m`, is an added edge (`def:added-colours`). -/
export KempeClawFree.AddedColours.Adding (IsAddedRaw)

export KempeClawFree.AddedColours.Adding (addedColourRaw)

theorem addedColourRaw_mem (hk : 3 ≤ k) (j : Fin (k - 2)) (x : Cls) (m : ℕ)
    (hm : m < mult k (j, x)) (ha : IsAddedRaw j x m) :
    3 ≤ addedColourRaw j x m ∧ addedColourRaw j x m < k := by
  have hj := j.2
  cases x <;>
    simp_all only [IsAddedRaw, addedColourRaw, mult, KempeClawFree.InvertingComponent.multiplicity] <;>
    omega

/-! ## The Added Edges, as Edges of the Negator -/

/- The edge `⟨(j, x), m⟩` of `W_k` is an added edge (`def:added-colours`). -/
export KempeClawFree.AddedColours.Adding (IsAdded)

export KempeClawFree.AddedColours.Adding (addedColour)

theorem addedColour_mem (hk : 3 ≤ k) {e : (negator k).Edge} (ha : IsAdded e) :
    3 ≤ addedColour e ∧ addedColour e < k :=
  addedColourRaw_mem hk e.1.1 e.1.2 e.2.val e.2.isLt ha

/-! ## The Connectors and the Residual Edge of `H_1` Are Never Added -/

theorem not_isAdded_inputA (hk : 3 ≤ k) : ¬ IsAdded (inputA (k := k) hk) := by
  unfold IsAdded inputA IsAddedRaw; simp

theorem not_isAdded_inputB (hk : 3 ≤ k) : ¬ IsAdded (inputB (k := k) hk) := by
  unfold IsAdded inputB IsAddedRaw; simp

theorem not_isAdded_outputC (hk : 3 ≤ k) : ¬ IsAdded (outputC (k := k) hk) := by
  unfold IsAdded outputC IsAddedRaw; simp

theorem not_isAdded_outputD (hk : 3 ≤ k) : ¬ IsAdded (outputD (k := k) hk) := by
  unfold IsAdded outputD dEdge IsAddedRaw; simp

/-! ## Every Internal Vertex Has Exactly One Added Edge of Each Color -/

/-- An added edge incident with the vertex `(J, vtx)` of a copy is an edge of the copy `J`
itself: the only other edges at `(J, vtx)` are the identified edges `d` of the preceding copy,
which are never added. -/
theorem isAdded_incident_inl_iff (J : Fin (k - 2)) (vtx : Vtx) {e : (negator k).Edge}
    (ha : IsAdded e) :
    (negator k).Incident (Sum.inl (J, vtx)) e ↔ e.1.1 = J ∧ AtVtx vtx e.1.2 := by
  rw [incident_inl_iff]
  constructor
  · rintro (h | ⟨hd, -, -⟩)
    · exact h
    · exact absurd ha (by simp [IsAdded, hd, IsAddedRaw])
  · exact Or.inl

/-- The witness edge `⟨(J, x), m⟩`, packaged with the bound on `m`. -/
def mkEdge (J : Fin (k - 2)) (x : Cls) (m : ℕ) (hm : m < mult k (J, x)) : (negator k).Edge :=
  ⟨(J, x), ⟨m, hm⟩⟩

@[simp] theorem mkEdge_fst (J : Fin (k - 2)) (x : Cls) (m : ℕ) (hm : m < mult k (J, x)) :
    (mkEdge J x m hm).1 = (J, x) := rfl

@[simp] theorem isAdded_mkEdge (J : Fin (k - 2)) (x : Cls) (m : ℕ) (hm : m < mult k (J, x)) :
    IsAdded (mkEdge J x m hm) = IsAddedRaw J x m := rfl

@[simp] theorem addedColour_mkEdge (J : Fin (k - 2)) (x : Cls) (m : ℕ) (hm : m < mult k (J, x)) :
    addedColour (mkEdge J x m hm) = addedColourRaw J x m := rfl

@[simp] theorem mkEdge_snd_val (J : Fin (k - 2)) (x : Cls) (m : ℕ) (hm : m < mult k (J, x)) :
    (mkEdge J x m hm).2.val = m := rfl

/-- The multiplicity of `u` is always `k - 2`. -/
theorem mult_u (J : Fin (k - 2)) : mult k (J, Cls.u) = k - 2 := by
  simp [mult, KempeClawFree.InvertingComponent.multiplicity]

/-- The `ExistsUnique` fact at a vertex of "shape A" (`B` or `D`): the three multiple edges at
the vertex are `u`, a "single" class (`t` or `v`) and a "never added" class (`b` or `d`). -/
theorem existsUnique_isAdded_of_shapeA (J : Fin (k - 2)) (vtx : Vtx) (single never : Cls)
    (hvtx : ∀ x, AtVtx vtx x ↔ x = .u ∨ x = single ∨ x = never)
    (hsingleM : mult k (J, single) = 1)
    (hsingle : ∀ m, IsAddedRaw J single m ↔ J.val ≠ 0)
    (hsingleC : ∀ m, addedColourRaw J single m = J.val + 2)
    (hnever : ∀ m, ¬ IsAddedRaw J never m)
    (h : Fin k) (hh3 : 3 ≤ h.val) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧ IsAdded e ∧
      addedColour e = h.val := by
  have hJ := J.2
  have hhk := h.isLt
  have hmu := mult_u (k := k) J
  by_cases hJh : J.val = h.val - 2
  · have hm0 : (0 : ℕ) < mult k (J, single) := by omega
    have hadd0 : IsAdded (mkEdge J single 0 hm0) := by
      simpa only [isAdded_mkEdge] using (hsingle 0).2 (by omega)
    refine ⟨mkEdge J single 0 hm0,
      ⟨(isAdded_incident_inl_iff J vtx hadd0).2 (by simp [hvtx]), hadd0, by
        simp only [addedColour_mkEdge, hsingleC]; omega⟩, ?_⟩
    rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
    rw [isAdded_incident_inl_iff J vtx hadd, hvtx] at hinc
    dsimp only at hinc
    obtain ⟨rfl, hx⟩ := hinc
    have hmlt := m.isLt
    simp only [IsAdded, addedColour] at hadd hcol
    rcases hx with hx | hx | hx
    · subst hx
      simp only [IsAddedRaw, addedColourRaw] at hadd hcol
      exfalso; omega
    · subst hx
      simp only [hsingleC] at hcol
      simp only [hsingleM] at hmlt
      exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)
    · subst hx
      exact (hnever m.val hadd).elim
  · have hmh : h.val - 2 < mult k (J, Cls.u) := by omega
    have haddh : IsAdded (mkEdge J .u (h.val - 2) hmh) := by
      simp only [isAdded_mkEdge, IsAddedRaw]; omega
    refine ⟨mkEdge J .u (h.val - 2) hmh,
      ⟨(isAdded_incident_inl_iff J vtx haddh).2 (by simp [hvtx]), haddh, by
        simp only [addedColour_mkEdge, addedColourRaw]; omega⟩, ?_⟩
    rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
    rw [isAdded_incident_inl_iff J vtx hadd, hvtx] at hinc
    dsimp only at hinc
    obtain ⟨rfl, hx⟩ := hinc
    have hmlt := m.isLt
    simp only [IsAdded, addedColour] at hadd hcol
    rcases hx with hx | hx | hx
    · subst hx
      simp only [IsAddedRaw, addedColourRaw] at hadd hcol
      simp only [hmu] at hmlt
      exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)
    · subst hx
      simp only [hsingleC] at hcol
      exfalso; omega
    · subst hx
      exact (hnever m.val hadd).elim

/-- The `ExistsUnique` fact at a vertex of "shape B" (`M`, `L`, `R`, `A` or `C`): the three
multiple edges at the vertex are a "low" class (`o`, `q` or `c`), a "mid" class (`t`, `v`, `r` or
`e`) and a "high" class (`p`, `s` or `a`). -/
theorem existsUnique_isAdded_of_shapeB (J : Fin (k - 2)) (vtx : Vtx) (lo mid hi : Cls)
    (hvtx : ∀ x, AtVtx vtx x ↔ x = lo ∨ x = mid ∨ x = hi)
    (hmidM : mult k (J, mid) = 1)
    (hmid : ∀ m, IsAddedRaw J mid m ↔ J.val ≠ 0)
    (hmidC : ∀ m, addedColourRaw J mid m = J.val + 2)
    (hloM : mult k (J, lo) = k - 2 - J.val)
    (hlo : ∀ m, IsAddedRaw J lo m ↔ m ≠ 0)
    (hloC : ∀ m, addedColourRaw J lo m = J.val + m + 2)
    (hhiM : mult k (J, hi) = J.val + 1)
    (hhi : ∀ m, IsAddedRaw J hi m ↔ m ≠ 0 ∧ m ≠ J.val)
    (hhiC : ∀ m, addedColourRaw J hi m = m + 2)
    (h : Fin k) (hh3 : 3 ≤ h.val) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧ IsAdded e ∧
      addedColour e = h.val := by
  have hJ := J.2
  have hhk := h.isLt
  rcases lt_trichotomy (J.val + 2) h.val with hgt | heq | hlt
  · have hmlo : h.val - J.val - 2 < mult k (J, lo) := by omega
    have haddlo : IsAdded (mkEdge J lo (h.val - J.val - 2) hmlo) := by
      simpa only [isAdded_mkEdge] using (hlo _).2 (by omega)
    refine ⟨mkEdge J lo (h.val - J.val - 2) hmlo,
      ⟨(isAdded_incident_inl_iff J vtx haddlo).2 (by simp [hvtx]), haddlo, by
        simp only [addedColour_mkEdge, hloC]; omega⟩, ?_⟩
    rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
    rw [isAdded_incident_inl_iff J vtx hadd, hvtx] at hinc
    dsimp only at hinc
    obtain ⟨rfl, hx⟩ := hinc
    have hmlt := m.isLt
    simp only [IsAdded, addedColour] at hadd hcol
    rcases hx with hx | hx | hx
    · subst hx
      simp only [hloC] at hcol
      exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)
    · subst hx
      simp only [hmidC] at hcol
      exfalso; omega
    · subst hx
      simp only [hhiC] at hcol
      simp only [hhiM] at hmlt
      exfalso; omega
  · have hm0 : (0 : ℕ) < mult k (J, mid) := by omega
    have hadd0 : IsAdded (mkEdge J mid 0 hm0) := by
      simpa only [isAdded_mkEdge] using (hmid 0).2 (by omega)
    refine ⟨mkEdge J mid 0 hm0,
      ⟨(isAdded_incident_inl_iff J vtx hadd0).2 (by simp [hvtx]), hadd0, by
        simp only [addedColour_mkEdge, hmidC]; omega⟩, ?_⟩
    rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
    rw [isAdded_incident_inl_iff J vtx hadd, hvtx] at hinc
    dsimp only at hinc
    obtain ⟨rfl, hx⟩ := hinc
    have hmlt := m.isLt
    simp only [IsAdded, addedColour] at hadd hcol
    rcases hx with hx | hx | hx
    · subst hx
      simp only [hloC] at hcol
      simp only [hlo] at hadd
      exfalso; omega
    · subst hx
      simp only [hmidC] at hcol
      simp only [hmidM] at hmlt
      exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)
    · subst hx
      simp only [hhiC] at hcol
      simp only [hhi] at hadd
      exfalso; omega
  · have hmhi : h.val - 2 < mult k (J, hi) := by omega
    have haddhi : IsAdded (mkEdge J hi (h.val - 2) hmhi) := by
      simpa only [isAdded_mkEdge] using (hhi _).2 (by omega)
    refine ⟨mkEdge J hi (h.val - 2) hmhi,
      ⟨(isAdded_incident_inl_iff J vtx haddhi).2 (by simp [hvtx]), haddhi, by
        simp only [addedColour_mkEdge, hhiC]; omega⟩, ?_⟩
    rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
    rw [isAdded_incident_inl_iff J vtx hadd, hvtx] at hinc
    dsimp only at hinc
    obtain ⟨rfl, hx⟩ := hinc
    have hmlt := m.isLt
    simp only [IsAdded, addedColour] at hadd hcol
    rcases hx with hx | hx | hx
    · subst hx
      simp only [hloC] at hcol
      exfalso; omega
    · subst hx
      simp only [hmidC] at hcol
      exfalso; omega
    · subst hx
      simp only [hhiC] at hcol
      exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)

/- The `ExistsUnique` fact at a vertex `Z_{i+1}`: the edges `c` of the copy `i` (a "low" family
for the copy `i`) and `a` of the copy `i + 1` (a "high" family for the copy `i + 1`) partition
the colors according to whether `h > i + 2` or `h ≤ i + 2`. -/
theorem existsUnique_isAdded_of_shapeZ (i : Fin (k - 3)) (h : Fin k) (hh3 : 3 ≤ h.val) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inr i) e ∧ IsAdded e ∧
      addedColour e = h.val := by
  have hik := i.2
  have hhk := h.isLt
  by_cases hgt : i.val + 2 < h.val
  · have hJc : i.val < k - 2 := by omega
    have hJa : i.val + 1 < k - 2 := by omega
    have hmc : h.val - i.val - 2 < mult k (⟨i.val, hJc⟩, Cls.c) := by
      simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega
    have haddc : IsAdded (mkEdge ⟨i.val, hJc⟩ .c (h.val - i.val - 2) hmc) := by
      simp only [isAdded_mkEdge, IsAddedRaw]; omega
    refine ⟨mkEdge ⟨i.val, hJc⟩ .c (h.val - i.val - 2) hmc, ⟨?_, haddc, ?_⟩, ?_⟩
    · rw [incident_inr_iff]; exact Or.inl ⟨rfl, rfl⟩
    · simp only [addedColour_mkEdge, addedColourRaw]; omega
    · rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
      rw [incident_inr_iff] at hinc
      dsimp only at hinc
      have hmlt := m.isLt
      rcases hinc with ⟨hJ', hx⟩ | ⟨hJ', hx⟩
      · subst hx
        obtain rfl : J' = ⟨i.val, hJc⟩ := Fin.ext hJ'
        simp only [IsAdded, addedColour, IsAddedRaw, addedColourRaw] at hadd hcol
        exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)
      · subst hx
        obtain rfl : J' = ⟨i.val + 1, hJa⟩ := Fin.ext hJ'
        simp only [IsAdded, addedColour, IsAddedRaw, addedColourRaw, mult,
          KempeClawFree.InvertingComponent.multiplicity] at hadd hcol hmlt
        exfalso; omega
  · have hJa : i.val + 1 < k - 2 := by omega
    have hJc : i.val < k - 2 := by omega
    have hma : h.val - 2 < mult k (⟨i.val + 1, hJa⟩, Cls.a) := by
      simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega
    have hadda : IsAdded (mkEdge ⟨i.val + 1, hJa⟩ .a (h.val - 2) hma) := by
      simp only [isAdded_mkEdge, IsAddedRaw]; omega
    refine ⟨mkEdge ⟨i.val + 1, hJa⟩ .a (h.val - 2) hma, ⟨?_, hadda, ?_⟩, ?_⟩
    · rw [incident_inr_iff]; exact Or.inr ⟨rfl, rfl⟩
    · simp only [addedColour_mkEdge, addedColourRaw]; omega
    · rintro ⟨⟨J', x⟩, m⟩ ⟨hinc, hadd, hcol⟩
      rw [incident_inr_iff] at hinc
      dsimp only at hinc
      rcases hinc with ⟨hJ', hx⟩ | ⟨hJ', hx⟩
      · subst hx
        obtain rfl : J' = ⟨i.val, hJc⟩ := Fin.ext hJ'
        simp only [IsAdded, addedColour, IsAddedRaw, addedColourRaw] at hadd hcol
        exfalso; omega
      · subst hx
        obtain rfl : J' = ⟨i.val + 1, hJa⟩ := Fin.ext hJ'
        simp only [IsAdded, addedColour, IsAddedRaw, addedColourRaw] at hadd hcol
        exact edge_ext rfl (by simp only [mkEdge_snd_val]; omega)

/-! ## `lem:reduct`(a), the Negator Part, Assembled over All Vertices -/

theorem atVtx_B_iff (x : Cls) : AtVtx Vtx.B x ↔ x = .u ∨ x = .t ∨ x = .b := by
  revert x; decide

theorem atVtx_D_iff (x : Cls) : AtVtx Vtx.D x ↔ x = .u ∨ x = .v ∨ x = .d := by
  revert x; decide

theorem atVtx_M_iff (x : Cls) : AtVtx Vtx.M x ↔ x = .o ∨ x = .e ∨ x = .p := by
  revert x; decide

theorem atVtx_L_iff (x : Cls) : AtVtx Vtx.L x ↔ x = .o ∨ x = .t ∨ x = .s := by
  revert x; decide

theorem atVtx_R_iff (x : Cls) : AtVtx Vtx.R x ↔ x = .q ∨ x = .v ∨ x = .p := by
  revert x; decide

theorem atVtx_A_iff (x : Cls) : AtVtx Vtx.A x ↔ x = .q ∨ x = .r ∨ x = .a := by
  revert x; decide

theorem atVtx_C_iff (x : Cls) : AtVtx Vtx.C x ↔ x = .c ∨ x = .r ∨ x = .s := by
  revert x; decide

/- **`lem:reduct`(a), the negator part.** Every internal vertex of `W_k` is incident with
exactly one added edge of each color `h` with `3 ≤ h.val`. -/
theorem existsUnique_isAdded (J : Fin (k - 2)) (vtx : Vtx) (h : Fin k) (hh3 : 3 ≤ h.val) :
    ∃! e : (negator k).Edge, (negator k).Incident (Sum.inl (J, vtx)) e ∧ IsAdded e ∧
      addedColour e = h.val := by
  cases vtx with
  | B =>
    exact existsUnique_isAdded_of_shapeA J .B .t .b atVtx_B_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => by simp [IsAddedRaw]) h hh3
  | D =>
    exact existsUnique_isAdded_of_shapeA J .D .v .d atVtx_D_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => by simp [IsAddedRaw]) h hh3
  | M =>
    exact existsUnique_isAdded_of_shapeB J .M .o .e .p atVtx_M_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (fun _ => Iff.rfl)
      (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]) (fun _ => Iff.rfl)
      (fun _ => rfl) h hh3
  | L =>
    exact existsUnique_isAdded_of_shapeB J .L .o .t .s atVtx_L_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (fun _ => Iff.rfl)
      (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]) (fun _ => Iff.rfl)
      (fun _ => rfl) h hh3
  | R =>
    exact existsUnique_isAdded_of_shapeB J .R .q .v .p atVtx_R_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (fun _ => Iff.rfl)
      (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]) (fun _ => Iff.rfl)
      (fun _ => rfl) h hh3
  | A =>
    exact existsUnique_isAdded_of_shapeB J .A .q .r .a atVtx_A_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (fun _ => Iff.rfl)
      (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]) (fun _ => Iff.rfl)
      (fun _ => rfl) h hh3
  | C =>
    exact existsUnique_isAdded_of_shapeB J .C .c .r .s atVtx_C_iff (by simp [mult, KempeClawFree.InvertingComponent.multiplicity])
      (fun _ => Iff.rfl) (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]; omega) (fun _ => Iff.rfl)
      (fun _ => rfl)
      (by simp only [mult, KempeClawFree.InvertingComponent.multiplicity]) (fun _ => Iff.rfl)
      (fun _ => rfl) h hh3

end KempeClawFreeProofs.Adding
