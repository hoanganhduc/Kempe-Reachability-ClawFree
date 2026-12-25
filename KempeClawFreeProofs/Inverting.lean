import KempeClawFree.InvertingComponent
import KempeClawFreeProofs.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The Law of the Inverting Components

Let $1\le i\le k-2$ and let $c$ be a coloring of the inverting component $H_i$ with the colors
$0,\dots,k-1$.

The multipole $H_i$ has seven internal vertices and $k+2$ dangling edges.
By the Parity Lemma every color occurs on an odd number of dangling edges; since the $k$ counts
add up to $k+2$, one color occurs on three dangling edges and every other color on one.

For the exclusive alternative, write $t,v,b,d,r,e$ also for the colors of the single edges with
these names.
At $B$ and at $D$, the colors not on the multiple edge $u$ are $\{t,b\}=\{v,d\}$.
If $v=t$ and $d=b$, then $t$ is on neither $o$ nor $p$, so $e=t$, and $r=t$ since otherwise $r$
would be on both $o$ and $p$; then $b$ shares a color with $a$ exactly when it is on $p$, and with
$c$ exactly when it is on $o$, and exactly one of these holds.
If $v=b$ and $d=t$, then either $r=t$, and $b$ shares a color with $a$ but $t$ not with $c$, or
$r=b$, and $t$ shares a color with $c$ but $b$ not with $a$; the remaining case $r\notin\{t,b\}$
puts $r$ on both $o$ and $p$.
-/

namespace KempeClawFreeProofs.Inverting

open KempeClawFree.Multipoles KempeClawFree.InvertingComponent Finset

/-- The multiple edge `x` is at the vertex `v`. -/
def AtVtx (v : Vtx) (x : Cls) : Prop := (classEnds x).1 = v ∨ (classEnds x).2 = some v

instance (v : Vtx) : DecidablePred (AtVtx v) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The multiple edge `x` is dangling. -/
def IsDanglingCls (x : Cls) : Prop := (classEnds x).2 = none

instance : DecidablePred IsDanglingCls := fun _ => inferInstanceAs (Decidable (_ = _))

instance (k i : ℕ) (v : Vtx) : DecidablePred ((H k i).Incident v) :=
  fun e => inferInstanceAs (Decidable (AtVtx v e.1))

instance (k i : ℕ) : DecidablePred (H k i).IsDangling :=
  fun e => inferInstanceAs (Decidable (IsDanglingCls e.1))

/-! ## The Degrees and the Dangling Edges -/

/-- The edges whose multiple edge satisfies `Q`, counted by multiplicities. -/
lemma card_filter_fst (k i : ℕ) (Q : Cls → Prop) [DecidablePred Q] :
    (univ.filter (fun e : (H k i).Edge => Q e.1)).card
      = ∑ x ∈ univ.filter Q, multiplicity k i x := by
  have : univ.filter (fun e : (H k i).Edge => Q e.1)
      = (univ.filter Q).sigma (fun x => (univ : Finset (Fin (multiplicity k i x)))) := by
    ext ⟨x, n⟩
    simp
  rw [this, Finset.card_sigma]
  simp

/-- The number of edges at a vertex, by multiplicities. -/
lemma card_incident (k i : ℕ) (v : Vtx) :
    Nat.card {e // (H k i).Incident v e} = ∑ x ∈ univ.filter (AtVtx v), multiplicity k i x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_fst]
  rfl

/-- `H_i` is a multipole of degree `k`. -/
lemma isOfDegree (k i : ℕ) (hi : 1 ≤ i) (hik : i + 2 ≤ k) : (H k i).IsOfDegree k := by
  refine ⟨fun e v => ?_, fun v => ?_⟩
  · exact (by decide : ∀ x : Cls, ∀ v : Vtx, classEnds x ≠ (v, some v)) e.1 v
  · rw [card_incident]
    cases v
    · rw [show univ.filter (AtVtx .B) = {.u, .t, .b} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .D) = {.u, .v, .d} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .M) = {.o, .p, .e} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .L) = {.t, .o, .s} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .R) = {.v, .p, .q} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .A) = {.q, .r, .a} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega
    · rw [show univ.filter (AtVtx .C) = {.s, .r, .c} from by decide]
      simp [KempeClawFree.InvertingComponent.multiplicity]
      omega

/-- `H_i` has `k + 2` dangling edges. -/
lemma card_dangling (k i : ℕ) (hik : i + 2 ≤ k) :
    (univ.filter (fun e : (H k i).Edge => (H k i).IsDangling e)).card = k + 2 := by
  show (univ.filter (fun e : (H k i).Edge => IsDanglingCls e.1)).card = k + 2
  rw [card_filter_fst, show univ.filter IsDanglingCls = {.a, .b, .c, .d, .e} from by decide]
  simp [KempeClawFree.InvertingComponent.multiplicity]
  omega

/-- The dangling edges of `H_i`, counted by color. -/
lemma sum_card_dangling_colour (k i : ℕ) (hik : i + 2 ≤ k) (col : (H k i).Edge → Fin k) :
    ∑ h : Fin k, Nat.card {e // (H k i).IsDangling e ∧ col e = h} = k + 2 := by
  have h1 : ∀ h : Fin k, Nat.card {e // (H k i).IsDangling e ∧ col e = h}
      = ((univ.filter (fun e => (H k i).IsDangling e)).filter (fun e => col e = h)).card := by
    intro h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  rw [Finset.sum_congr rfl (fun h _ => h1 h),
    ← Finset.card_eq_sum_card_fiberwise (f := col) (fun _ _ => Finset.mem_univ _)]
  exact card_dangling k i hik

/-- If `k` odd numbers add up to `k + 2`, then one of them is `3` and the others are `1`. -/
lemma eq_three_and_ones {k : ℕ} (f : Fin k → ℕ) (hodd : ∀ h, f h % 2 = 1)
    (hsum : ∑ h, f h = k + 2) : ∃ h, f h = 3 ∧ ∀ h', h' ≠ h → f h' = 1 := by
  have hpos : ∀ h, 1 ≤ f h := fun h => by have := hodd h; omega
  have hsum' : ∑ h, (f h - 1) = 2 := by
    have : ∑ h, f h = ∑ h, ((f h - 1) + 1) :=
      Finset.sum_congr rfl (fun h _ => (Nat.sub_add_cancel (hpos h)).symm)
    rw [this, Finset.sum_add_distrib] at hsum
    have hk : ∑ _h : Fin k, (1 : ℕ) = k := by rw [← Fintype.card_eq_sum_ones, Fintype.card_fin]
    omega
  obtain ⟨h₀, -, hh₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum']; omega : ∑ h, (f h - 1) ≠ 0)
  have hrest := Finset.add_sum_erase univ (fun h => f h - 1) (Finset.mem_univ h₀)
  rw [hsum'] at hrest
  have hodd₀ := hodd h₀
  have hzero : ∑ x ∈ univ.erase h₀, (f x - 1) = 0 := by omega
  refine ⟨h₀, by omega, fun h' hne => ?_⟩
  have := (Finset.sum_eq_zero_iff.1 hzero) h' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  have := hpos h'
  omega

/-- The boundary counts: one color occurs on three dangling edges and every other color on
one. -/
lemma boundary (k i : ℕ) (hi : 1 ≤ i) (hik : i + 2 ≤ k) (col : (H k i).Edge → Fin k)
    (hcol : (H k i).IsColouring k col) :
    ∃ h : Fin k, Nat.card {e // (H k i).IsDangling e ∧ col e = h} = 3 ∧
      ∀ h' : Fin k, h' ≠ h → Nat.card {e // (H k i).IsDangling e ∧ col e = h'} = 1 :=
  eq_three_and_ones (fun h => Nat.card {e // (H k i).IsDangling e ∧ col e = h})
    (fun h => by
      rw [KempeClawFreeProofs.Parity.parity (H k i) k (isOfDegree k i hi hik) col hcol h]
      show Nat.card Vtx % 2 = 1
      rw [Nat.card_eq_fintype_card]
      decide)
    (sum_card_dangling_colour k i hik col)

/-! ## The Colors of the Multiple Edges -/

/-- Some edge of the multiple edge `x` has the color `h`. -/
def HasColour {k i : ℕ} (col : (H k i).Edge → Fin k) (x : Cls) (h : Fin k) : Prop :=
  ∃ n : Fin (multiplicity k i x), col ⟨x, n⟩ = h

/-- `y` shares a color with `x` exactly when some color occurs on both. -/
lemma sharesColour_iff {k i : ℕ} (col : (H k i).Edge → Fin k) (y x : Cls) :
    SharesColour k i col y x ↔ ∃ h, HasColour col y h ∧ HasColour col x h :=
  ⟨fun ⟨m, n, hmn⟩ => ⟨col ⟨x, n⟩, ⟨m, hmn⟩, ⟨n, rfl⟩⟩,
    fun ⟨_, ⟨m, hm⟩, ⟨n, hn⟩⟩ => ⟨m, n, hm.trans hn.symm⟩⟩

/-- Every color occurs on some multiple edge at every vertex. -/
lemma exists_hasColour {k i : ℕ} (hF : (H k i).IsOfDegree k) {col : (H k i).Edge → Fin k}
    (hcol : (H k i).IsColouring k col) (v : Vtx) (h : Fin k) :
    ∃ x, AtVtx v x ∧ HasColour col x h := by
  obtain ⟨⟨x, n⟩, ⟨hx, hn⟩, -⟩ := KempeClawFreeProofs.Parity.existsUnique_incident hF hcol v h
  exact ⟨x, hx, n, hn⟩

/-- At a vertex with the three multiple edges `x`, `y` and `z`, every color occurs on one of
them. -/
lemma hasColour_or {k i : ℕ} (hF : (H k i).IsOfDegree k) {col : (H k i).Edge → Fin k}
    (hcol : (H k i).IsColouring k col) (v : Vtx) (x y z : Cls)
    (hxyz : ∀ w, AtVtx v w → w = x ∨ w = y ∨ w = z) (h : Fin k) :
    HasColour col x h ∨ HasColour col y h ∨ HasColour col z h := by
  obtain ⟨w, hw, hwh⟩ := exists_hasColour hF hcol v h
  rcases hxyz w hw with rfl | rfl | rfl
  · exact Or.inl hwh
  · exact Or.inr (Or.inl hwh)
  · exact Or.inr (Or.inr hwh)

/-- Two multiple edges at a common vertex have no common color. -/
lemma not_hasColour_both {k i : ℕ} {col : (H k i).Edge → Fin k}
    (hcol : (H k i).IsColouring k col) {v : Vtx} {x y : Cls}
    (hx : AtVtx v x) (hy : AtVtx v y) (hxy : x ≠ y) (h : Fin k) :
    ¬ (HasColour col x h ∧ HasColour col y h) := by
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  exact hcol v ⟨x, m⟩ ⟨y, n⟩ hx hy (fun heq => hxy (congrArg Sigma.fst heq)) (hm.trans hn.symm)

/-- A single edge has only one color. -/
lemma hasColour_unique {k i : ℕ} {col : (H k i).Edge → Fin k} {x : Cls}
    (hx : multiplicity k i x = 1) {h h' : Fin k}
    (hh : HasColour col x h) (hh' : HasColour col x h') : h = h' := by
  obtain ⟨m, rfl⟩ := hh
  obtain ⟨n, rfl⟩ := hh'
  have hm := m.isLt
  have hn := n.isLt
  have : m = n := Fin.ext (by omega)
  rw [this]

/-- A single edge has a color. -/
lemma exists_hasColour_single {k i : ℕ} (col : (H k i).Edge → Fin k) (x : Cls)
    (hx : 0 < multiplicity k i x) : ∃ h, HasColour col x h :=
  ⟨col ⟨x, ⟨0, hx⟩⟩, ⟨0, hx⟩, rfl⟩

/-- The exclusive alternative: `b` shares a color with `a`, or `d` shares a color with `c`, but
not both. -/
lemma alternative (k i : ℕ) (hi : 1 ≤ i) (hik : i + 2 ≤ k) (col : (H k i).Edge → Fin k)
    (hcol : (H k i).IsColouring k col) :
    SharesColour k i col .b .a ↔ ¬ SharesColour k i col .d .c := by
  have hF := isOfDegree k i hi hik
  -- the colors of the single edges
  obtain ⟨ct, hct⟩ := exists_hasColour_single col .t Nat.one_pos
  obtain ⟨cb, hcb⟩ := exists_hasColour_single col .b Nat.one_pos
  obtain ⟨cv, hcv⟩ := exists_hasColour_single col .v Nat.one_pos
  obtain ⟨cd, hcd⟩ := exists_hasColour_single col .d Nat.one_pos
  obtain ⟨cr, hcr⟩ := exists_hasColour_single col .r Nat.one_pos
  obtain ⟨ce, hce⟩ := exists_hasColour_single col .e Nat.one_pos
  have ut : ∀ {h h'}, HasColour col .t h → HasColour col .t h' → h = h' := hasColour_unique rfl
  have ub : ∀ {h h'}, HasColour col .b h → HasColour col .b h' → h = h' := hasColour_unique rfl
  have uv : ∀ {h h'}, HasColour col .v h → HasColour col .v h' → h = h' := hasColour_unique rfl
  have ud : ∀ {h h'}, HasColour col .d h → HasColour col .d h' → h = h' := hasColour_unique rfl
  have ur : ∀ {h h'}, HasColour col .r h → HasColour col .r h' → h = h' := hasColour_unique rfl
  have ue : ∀ {h h'}, HasColour col .e h → HasColour col .e h' → h = h' := hasColour_unique rfl
  -- every color occurs at every vertex
  have exB := hasColour_or hF hcol .B .u .t .b (by decide)
  have exM := hasColour_or hF hcol .M .o .p .e (by decide)
  have exL := hasColour_or hF hcol .L .t .o .s (by decide)
  have exR := hasColour_or hF hcol .R .v .p .q (by decide)
  have exA := hasColour_or hF hcol .A .q .r .a (by decide)
  have exC := hasColour_or hF hcol .C .s .r .c (by decide)
  -- distinct multiple edges at a vertex have no common color
  have ntb := not_hasColour_both hcol (v := .B) (x := .t) (y := .b) (by decide) (by decide) (by decide)
  have nuv := not_hasColour_both hcol (v := .D) (x := .u) (y := .v) (by decide) (by decide) (by decide)
  have nud := not_hasColour_both hcol (v := .D) (x := .u) (y := .d) (by decide) (by decide) (by decide)
  have nvd := not_hasColour_both hcol (v := .D) (x := .v) (y := .d) (by decide) (by decide) (by decide)
  have nop := not_hasColour_both hcol (v := .M) (x := .o) (y := .p) (by decide) (by decide) (by decide)
  have nto := not_hasColour_both hcol (v := .L) (x := .t) (y := .o) (by decide) (by decide) (by decide)
  have nts := not_hasColour_both hcol (v := .L) (x := .t) (y := .s) (by decide) (by decide) (by decide)
  have nos := not_hasColour_both hcol (v := .L) (x := .o) (y := .s) (by decide) (by decide) (by decide)
  have nvp := not_hasColour_both hcol (v := .R) (x := .v) (y := .p) (by decide) (by decide) (by decide)
  have nvq := not_hasColour_both hcol (v := .R) (x := .v) (y := .q) (by decide) (by decide) (by decide)
  have npq := not_hasColour_both hcol (v := .R) (x := .p) (y := .q) (by decide) (by decide) (by decide)
  have nqr := not_hasColour_both hcol (v := .A) (x := .q) (y := .r) (by decide) (by decide) (by decide)
  have nqa := not_hasColour_both hcol (v := .A) (x := .q) (y := .a) (by decide) (by decide) (by decide)
  have nra := not_hasColour_both hcol (v := .A) (x := .r) (y := .a) (by decide) (by decide) (by decide)
  have nsr := not_hasColour_both hcol (v := .C) (x := .s) (y := .r) (by decide) (by decide) (by decide)
  have nsc := not_hasColour_both hcol (v := .C) (x := .s) (y := .c) (by decide) (by decide) (by decide)
  have nrc := not_hasColour_both hcol (v := .C) (x := .r) (y := .c) (by decide) (by decide) (by decide)
  -- the claim in terms of the colors of `b` and `d`
  have hb_iff : ∀ h, HasColour col .b h ↔ h = cb :=
    fun h => ⟨fun hh => ub hh hcb, fun hh => hh ▸ hcb⟩
  have hd_iff : ∀ h, HasColour col .d h ↔ h = cd :=
    fun h => ⟨fun hh => ud hh hcd, fun hh => hh ▸ hcd⟩
  rw [sharesColour_iff, sharesColour_iff]
  simp only [hb_iff, hd_iff, exists_eq_left]
  -- the colors not on `u` are `{t, b} = {v, d}`
  have hv' : ct = cv ∨ cb = cv := by
    rcases exB cv with h | h | h
    · exact (nuv cv ⟨h, hcv⟩).elim
    · exact Or.inl (ut hct h)
    · exact Or.inr (ub hcb h)
  have hd' : ct = cd ∨ cb = cd := by
    rcases exB cd with h | h | h
    · exact (nud cd ⟨h, hcd⟩).elim
    · exact Or.inl (ut hct h)
    · exact Or.inr (ub hcb h)
  have hvd : cv ≠ cd := fun h => by subst h; exact nvd _ ⟨hcv, hcd⟩
  have hbt : cb ≠ ct := fun h => by subst h; exact ntb _ ⟨hct, hcb⟩
  rcases hv' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact absurd rfl hvd
  · -- `v = t` and `d = b`: first `e = t` and `r = t`
    have hce' : ct = ce := by
      rcases exM ct with h | h | h
      · exact (nto ct ⟨hct, h⟩).elim
      · exact (nvp ct ⟨hcv, h⟩).elim
      · exact ue h hce
    subst hce'
    have hr' : ct = cr := by
      by_contra hne
      have hro : HasColour col .o cr := by
        rcases exL cr with h | h | h
        · exact (hne (ut hct h)).elim
        · exact h
        · exact (nsr cr ⟨h, hcr⟩).elim
      have hrp : HasColour col .p cr := by
        rcases exR cr with h | h | h
        · exact (hne (uv hcv h)).elim
        · exact h
        · exact (nqr cr ⟨h, hcr⟩).elim
      exact nop cr ⟨hro, hrp⟩
    subst hr'
    constructor
    · intro hba hbc
      have hbp : HasColour col .p cb := by
        rcases exR cb with h | h | h
        · exact (hbt (uv hcv h).symm).elim
        · exact h
        · exact (nqa cb ⟨h, hba⟩).elim
      have hbo : HasColour col .o cb := by
        rcases exL cb with h | h | h
        · exact (hbt (ut hct h).symm).elim
        · exact h
        · exact (nsc cb ⟨h, hbc⟩).elim
      exact nop cb ⟨hbo, hbp⟩
    · intro hbc
      by_contra hba
      have hbq : HasColour col .q cb := by
        rcases exA cb with h | h | h
        · exact h
        · exact (hbt (ur hcr h).symm).elim
        · exact (hba h).elim
      have hbs : HasColour col .s cb := by
        rcases exC cb with h | h | h
        · exact h
        · exact (hbt (ur hcr h).symm).elim
        · exact (hbc h).elim
      rcases exM cb with h | h | h
      · exact nos cb ⟨h, hbs⟩
      · exact npq cb ⟨h, hbq⟩
      · exact hbt (ue hce h).symm
  · -- `v = b` and `d = t`
    by_cases hr' : ct = cr
    · subst hr'
      have hba : HasColour col .a cb := by
        rcases exA cb with h | h | h
        · exact (nvq cb ⟨hcv, h⟩).elim
        · exact (hbt (ur hcr h).symm).elim
        · exact h
      exact ⟨fun _ hc => nrc ct ⟨hcr, hc⟩, fun _ => hba⟩
    · have hro : HasColour col .o cr := by
        rcases exL cr with h | h | h
        · exact (hr' (ut hct h)).elim
        · exact h
        · exact (nsr cr ⟨h, hcr⟩).elim
      by_cases hrb : cb = cr
      · subst hrb
        have hct' : HasColour col .c ct := by
          rcases exC ct with h | h | h
          · exact (nts ct ⟨hct, h⟩).elim
          · exact (hr' (ur h hcr)).elim
          · exact h
        exact ⟨fun ha => (nra cb ⟨hcr, ha⟩).elim, fun hn => (hn hct').elim⟩
      · exfalso
        have hrp : HasColour col .p cr := by
          rcases exR cr with h | h | h
          · exact (hrb (uv hcv h)).elim
          · exact h
          · exact (nqr cr ⟨h, hcr⟩).elim
        exact nop cr ⟨hro, hrp⟩
  · exact absurd rfl hvd

/--
Proves Lemma 3.2 (`lem:inverting`) of the paper.
The boundary counts follow from the Parity Lemma, and the exclusive alternative from the
partitions of the colors at the seven internal vertices.
-/
theorem law (k i : ℕ) (hi : 1 ≤ i) (hik : i + 2 ≤ k) (col : (H k i).Edge → Fin k)
    (hcol : (H k i).IsColouring k col) :
    (∃ h : Fin k, Nat.card {e // (H k i).IsDangling e ∧ col e = h} = 3 ∧
      ∀ h' : Fin k, h' ≠ h → Nat.card {e // (H k i).IsDangling e ∧ col e = h'} = 1) ∧
    (SharesColour k i col .b .a ↔ ¬ SharesColour k i col .d .c) :=
  ⟨boundary k i hi hik col hcol, alternative k i hi hik col hcol⟩

end KempeClawFreeProofs.Inverting
