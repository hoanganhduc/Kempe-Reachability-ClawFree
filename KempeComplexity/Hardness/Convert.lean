import KempeComplexity.Hardness.Marks

/-!
# From port data to a slotted source

`fConv P m seed` keeps the connected component of `seed` and writes it as a flat slotted source
(`KempeComplexity.Reduction.FlatS`): the marked vertices `fVs` and the edges `fEs` with a marked
end, renumbered in increasing order; each vertex lists its ports in slot order. `fConvX` restricts
an orientation to these edges. `decodeS` reads well-shaped flat data back as a slotted source, and
`flatS_decodeS` shows that it inverts `flatS`.
-/

namespace KempeComplexity.Hardness

open KempeComplexity.Reduction KempeClawFree.Executable

section Defs

variable (P : PortData) (m seed : ℕ)

/-- The marked vertices, in increasing order. -/
def fVs : List ℕ := (List.range P.length).filter fun v => (marks P seed).getD v false

/-- The edges whose `false` end is marked, in increasing order. -/
def fEs : List ℕ := (List.range m).filter fun e => (marks P seed).getD (holder P e false) false

/-- **The component of `seed` as a flat slotted source.** -/
def fConv : FlatS :=
  ((fVs P seed).length,
    (fEs P m seed).map (fun e =>
      ((fVs P seed).idxOf (holder P e false), (fVs P seed).idxOf (holder P e true))),
    (fVs P seed).map (isOrV P),
    (fEs P m seed).map (fun e => wtE P e - 1),
    (fEs P m seed).map (fun e =>
      (slotOf P (holder P e false) e false, slotOf P (holder P e true) e true)),
    (fVs P seed).map (fun v => (slotPorts P v).map fun p => ((fEs P m seed).idxOf p.1, p.2.1)))

/-- An orientation, as a list of bits, restricted to the edges of the component. -/
def fConvX (s : List Bool) : List Bool := (fEs P m seed).map fun e => s.getD e false

end Defs

/-! ## Decoding flat slotted sources -/

/-- Flat data with the lengths and bounds of `flatS`. -/
structure Shaped (S : FlatS) : Prop where
  kinds : S.kinds.length = S.n
  weights : S.weights.length = S.ends.length
  slots : S.slots.length = S.ends.length
  slotAt : S.slotAt.length = S.n
  ends_lt : ∀ p ∈ S.ends, p.1 < S.n ∧ p.2 < S.n
  weights_lt : ∀ w ∈ S.weights, w < 2
  slots_lt : ∀ p ∈ S.slots, p.1 < 3 ∧ p.2 < 3
  slotAt_len : ∀ l ∈ S.slotAt, l.length = 3
  slotAt_lt : ∀ l ∈ S.slotAt, ∀ q ∈ l, q.1 < S.ends.length

/-- Well-shaped flat data as a slotted source. -/
def decodeS (S : FlatS) (h : Shaped S) : SlottedSourceData where
  n := S.n
  m := S.ends.length
  ends := Vector.ofFn fun e =>
    (⟨(S.ends[e.val]'e.isLt).1, (h.ends_lt _ (List.getElem_mem _)).1⟩,
      ⟨(S.ends[e.val]'e.isLt).2, (h.ends_lt _ (List.getElem_mem _)).2⟩)
  kind := Vector.ofFn fun v =>
    if S.kinds[v.val]'(by rw [h.kinds]; exact v.isLt) then .or else .and
  weight := Vector.ofFn fun e =>
    ⟨S.weights[e.val]'(by rw [h.weights]; exact e.isLt), h.weights_lt _ (List.getElem_mem _)⟩
  slots := Vector.ofFn fun e =>
    (⟨(S.slots[e.val]'(by rw [h.slots]; exact e.isLt)).1, (h.slots_lt _ (List.getElem_mem _)).1⟩,
      ⟨(S.slots[e.val]'(by rw [h.slots]; exact e.isLt)).2, (h.slots_lt _ (List.getElem_mem _)).2⟩)
  slotAt := Vector.ofFn fun v => Vector.ofFn fun j =>
    (⟨((S.slotAt[v.val]'(by rw [h.slotAt]; exact v.isLt))[j.val]'(by
        rw [h.slotAt_len _ (List.getElem_mem _)]; exact j.isLt)).1,
      h.slotAt_lt _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
      ((S.slotAt[v.val]'(by rw [h.slotAt]; exact v.isLt))[j.val]'(by
        rw [h.slotAt_len _ (List.getElem_mem _)]; exact j.isLt)).2)

/-- **Decoding inverts `flatS`.** -/
theorem flatS_decodeS (S : FlatS) (h : Shaped S) : flatS (decodeS S h) = S := by
  obtain ⟨n, ends, kinds, weights, slots, slotAt⟩ := S
  have hk : kinds.length = n := h.kinds
  have hw : weights.length = ends.length := h.weights
  have hs : slots.length = ends.length := h.slots
  have ha : slotAt.length = n := h.slotAt
  have hl : ∀ l ∈ slotAt, l.length = 3 := h.slotAt_len
  simp only [flatS, decodeS, FlatS.n, FlatS.ends]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> dsimp only
  · exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  · refine List.ext_getElem (by simp [FlatS.kinds, hk]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, vector_get_ofFn, FlatS.kinds]
    split_ifs with hk' <;> simp_all
  · exact List.ext_getElem (by simp [FlatS.weights, hw]) fun i h₁ h₂ => by
      simp [FlatS.weights]
  · exact List.ext_getElem (by simp [FlatS.slots, hs]) fun i h₁ h₂ => by
      simp [FlatS.slots]
  · refine List.ext_getElem (by simp [FlatS.slotAt, ha]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, vector_get_ofFn, FlatS.slotAt]
    refine List.ext_getElem (by simp [hl _ (List.getElem_mem _)]) fun j h₃ h₄ => ?_
    simp

/-! ## The marked vertices and edges -/

variable {P : PortData} {m : ℕ}

theorem mem_fVs {seed v : ℕ} : v ∈ fVs P seed ↔ v < P.length ∧ (marks P seed).getD v false = true := by
  simp [fVs]

theorem mem_fEs {seed e : ℕ} :
    e ∈ fEs P m seed ↔ e < m ∧ (marks P seed).getD (holder P e false) false = true := by
  simp [fEs]

theorem nodup_fVs (seed : ℕ) : (fVs P seed).Nodup := (List.nodup_range).filter _

theorem nodup_fEs (seed : ℕ) : (fEs P m seed).Nodup := (List.nodup_range).filter _

section Component

variable (hG : Good P m) (s : Fin P.length)
include hG

/-- Both ends of an edge of the component are marked. -/
theorem marked_holder {e : ℕ} (he : e ∈ fEs P m s.val) (b : Bool) :
    (marks P s.val).getD (holder P e b) false = true := by
  obtain ⟨hem, hmk⟩ := mem_fEs.1 he
  cases b
  · exact hmk
  · obtain ⟨hv, hh⟩ := holder_spec hG hem false
    obtain ⟨p, hp, hpe, hpb⟩ := (holds_iff _ e false).1 hh
    have := marks_closed hG s hmk ⟨p, hp, rfl⟩
    rwa [hpe, hpb] at this

theorem holder_mem_fVs {e : ℕ} (he : e ∈ fEs P m s.val) (b : Bool) : holder P e b ∈ fVs P s.val :=
  mem_fVs.2 ⟨(holder_spec hG (mem_fEs.1 he).1 b).1, marked_holder hG s he b⟩

/-- Every port of a marked vertex names an edge of the component. -/
theorem port_mem_fEs {v : ℕ} (hv : v ∈ fVs P s.val) {p : ℕ × Bool × ℕ} (hp : p ∈ P.getD v []) :
    p.1 ∈ fEs P m s.val := by
  obtain ⟨hvl, hmk⟩ := mem_fVs.1 hv
  have hpe : p.1 < m := hG.bound _ (getD_mem hvl) p hp
  refine mem_fEs.2 ⟨hpe, ?_⟩
  rcases hb : p.2.1 with _ | _
  · have h0 := holder_of_mem hG hvl hp
    rw [hb] at h0
    rw [h0]
    exact hmk
  · have := marks_closed hG s hmk ⟨p, hp, rfl⟩
    rwa [hb] at this

theorem wtE_pos {e : ℕ} (he : e < m) : 1 ≤ wtE P e ∧ wtE P e ≤ 2 := by
  obtain ⟨hv, hh⟩ := holder_spec hG he false
  obtain ⟨p, hp, hpe, -⟩ := (holds_iff _ e false).1 hh
  have hw := wtE_eq hG he (List.mem_flatten.2 ⟨_, getD_mem hv, hp⟩) hpe
  rw [hw]
  rcases (hG.shape _ (getD_mem hv)).2 with ho | ⟨-, ha⟩
  · have := List.all_eq_true.1 ho p hp
    simp at this
    omega
  · rcases ha p hp with h | h <;> omega

/-- **The conversion is well shaped.** -/
theorem shaped_fConv : Shaped (fConv P m s.val) where
  kinds := by simp [fConv, FlatS.kinds, FlatS.n]
  weights := by simp [fConv, FlatS.weights, FlatS.ends]
  slots := by simp [fConv, FlatS.slots, FlatS.ends]
  slotAt := by simp [fConv, FlatS.slotAt, FlatS.n]
  ends_lt := by
    intro p hp
    simp only [fConv, FlatS.ends, FlatS.n, List.mem_map] at hp ⊢
    obtain ⟨e, he, rfl⟩ := hp
    exact ⟨List.idxOf_lt_length_of_mem (holder_mem_fVs hG s he false),
      List.idxOf_lt_length_of_mem (holder_mem_fVs hG s he true)⟩
  weights_lt := by
    intro w hw
    simp only [fConv, FlatS.weights, List.mem_map] at hw
    obtain ⟨e, he, rfl⟩ := hw
    have := wtE_pos hG (mem_fEs.1 he).1
    omega
  slots_lt := by
    intro p hp
    simp only [fConv, FlatS.slots, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    have hem := (mem_fEs.1 he).1
    exact ⟨slotOf_lt hG (holder_spec hG hem false).1 (holder_spec hG hem false).2,
      slotOf_lt hG (holder_spec hG hem true).1 (holder_spec hG hem true).2⟩
  slotAt_len := by
    intro l hl
    simp only [fConv, FlatS.slotAt, List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    rw [List.length_map, length_slotPorts hG (mem_fVs.1 hv).1]
  slotAt_lt := by
    intro l hl q hq
    simp only [fConv, FlatS.slotAt, FlatS.ends, List.mem_map, List.length_map] at hl ⊢
    obtain ⟨v, hv, rfl⟩ := hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact List.idxOf_lt_length_of_mem (port_mem_fEs hG s hv (mem_slotPorts.1 hp))

end Component

theorem idxOf_inj_of_mem {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [h] at h1
  exact h1.symm.trans h2

/-! ## The slotted source of the component -/

section Source

variable (hG : Good P m) (s : Fin P.length)

/-- **The connected component of `s` as a slotted source.** -/
abbrev srcOf : SlottedSourceData := decodeS (fConv P m s.val) (shaped_fConv hG s)

theorem srcOf_n : (srcOf hG s).n = (fVs P s.val).length := rfl

theorem srcOf_m : (srcOf hG s).m = (fEs P m s.val).length := by
  show (FlatS.ends (fConv P m s.val)).length = _
  simp [fConv, FlatS.ends]

theorem flatS_srcOf : flatS (srcOf hG s) = fConv P m s.val := flatS_decodeS _ _

include hG

theorem srcOf_incidence (k : Fin (srcOf hG s).m) (b : Bool) :
    ((srcOf hG s).incidence (k, b)).1.val =
        (fVs P s.val).idxOf (holder P ((fEs P m s.val).getD k.val 0) b) ∧
      ((srcOf hG s).incidence (k, b)).2.val =
        slotOf P (holder P ((fEs P m s.val).getD k.val 0) b) ((fEs P m s.val).getD k.val 0) b := by
  have hk : k.val < (fEs P m s.val).length := by rw [← srcOf_m hG s]; exact k.isLt
  rw [List.getD_eq_getElem _ _ hk]
  cases b
  · simp only [SlottedSourceData.incidence, Bool.false_eq_true, ite_false]
    erw [vector_get_ofFn, vector_get_ofFn]
    simp [fConv, FlatS.ends, FlatS.slots]
  · simp only [SlottedSourceData.incidence, ite_true]
    erw [vector_get_ofFn, vector_get_ofFn]
    simp [fConv, FlatS.ends, FlatS.slots]

theorem srcOf_incidenceInv (q : Fin (srcOf hG s).n × Fin 3) :
    ((srcOf hG s).incidenceInv q).1.val = (fEs P m s.val).idxOf
        ((slotPorts P ((fVs P s.val).getD q.1.val 0)).getD q.2.val (0, false, 0)).1 ∧
      ((srcOf hG s).incidenceInv q).2 =
        ((slotPorts P ((fVs P s.val).getD q.1.val 0)).getD q.2.val (0, false, 0)).2.1 := by
  obtain ⟨i, j⟩ := q
  have hi : i.val < (fVs P s.val).length := i.isLt
  have hv : (fVs P s.val)[i.val] ∈ fVs P s.val := List.getElem_mem _
  have hj : j.val < (slotPorts P ((fVs P s.val)[i.val])).length := by
    rw [length_slotPorts hG (mem_fVs.1 hv).1]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  simp only [SlottedSourceData.incidenceInv]
  erw [vector_get_ofFn, vector_get_ofFn]
  simp [fConv, FlatS.slotAt]

theorem srcOf_kind (i : Fin (srcOf hG s).n) :
    (srcOf hG s).kind.get i = kindV P ((fVs P s.val).getD i.val 0) := by
  rw [List.getD_eq_getElem _ _ i.isLt]
  erw [vector_get_ofFn]
  simp only [fConv, FlatS.kinds, kindV, List.getElem_map]
  rfl

theorem srcOf_weight (k : Fin (srcOf hG s).m) :
    ((srcOf hG s).weight.get k).val = wtE P ((fEs P m s.val).getD k.val 0) - 1 := by
  have hk : k.val < (fEs P m s.val).length := by rw [← srcOf_m hG s]; exact k.isLt
  rw [List.getD_eq_getElem _ _ hk]
  erw [vector_get_ofFn]
  simp [fConv, FlatS.weights]

/-- **The slotted source of the component is valid.** -/
theorem srcOf_valid : (srcOf hG s).Valid := by
  refine ⟨fun p => ?_, fun q => ?_, fun p => ?_⟩
  · obtain ⟨k, b⟩ := p
    have hk : k.val < (fEs P m s.val).length := by rw [← srcOf_m hG s]; exact k.isLt
    set e := (fEs P m s.val).getD k.val 0 with he_def
    have he : e ∈ fEs P m s.val := by rw [he_def, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have hem := (mem_fEs.1 he).1
    have hv := holder_mem_fVs hG s he b
    obtain ⟨hvl, hh⟩ := holder_spec hG hem b
    obtain ⟨h1, h2⟩ := srcOf_incidence hG s k b
    obtain ⟨h3, h4⟩ := srcOf_incidenceInv hG s ((srcOf hG s).incidence (k, b))
    have hvi : (fVs P s.val).getD ((srcOf hG s).incidence (k, b)).1.val 0 = holder P e b := by
      rw [h1, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]
    rw [hvi, h2] at h3 h4
    have hsl := slotOf_lt hG hvl hh
    have hsp := slotPorts_slotOf hG hvl hh
    rw [List.getD_eq_getElem _ _ (by rw [length_slotPorts hG hvl]; exact hsl)] at h3 h4
    rw [hsp.1] at h3
    rw [hsp.2] at h4
    refine Prod.ext (Fin.ext ?_) h4
    rw [h3, he_def, List.getD_eq_getElem _ _ hk]
    exact (nodup_fEs s.val).idxOf_getElem _ hk
  · obtain ⟨i, j⟩ := q
    have hi : i.val < (fVs P s.val).length := i.isLt
    set v := (fVs P s.val).getD i.val 0 with hv_def
    have hv : v ∈ fVs P s.val := by rw [hv_def, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hvl := (mem_fVs.1 hv).1
    have hj : j.val < (slotPorts P v).length := by rw [length_slotPorts hG hvl]; exact j.isLt
    set p := (slotPorts P v).getD j.val (0, false, 0) with hp_def
    have hpm : p ∈ P.getD v [] := by
      rw [hp_def, List.getD_eq_getElem _ _ hj]; exact mem_slotPorts.1 (List.getElem_mem _)
    have hpe := port_mem_fEs hG s hv hpm
    obtain ⟨h3, h4⟩ := srcOf_incidenceInv hG s (i, j)
    generalize hq : (srcOf hG s).incidenceInv (i, j) = q at h3 h4 ⊢
    obtain ⟨k, b⟩ := q
    simp only at h3 h4
    subst h4
    obtain ⟨h1, h2⟩ := srcOf_incidence hG s k p.2.1
    have hke : (fEs P m s.val).getD k.val 0 = p.1 := by
      rw [h3, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hpe), List.getElem_idxOf]
    have hhol : holder P p.1 p.2.1 = v := holder_of_mem hG hvl hpm
    rw [hke, hhol] at h1 h2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only
      rw [h1, hv_def, List.getD_eq_getElem _ _ hi]
      exact (nodup_fVs s.val).idxOf_getElem _ hi
    · simp only
      rw [h2, hp_def, List.getD_eq_getElem _ _ hj]
      exact slotOf_getElem hG hvl j.isLt
  · obtain ⟨k, b⟩ := p
    have hk : k.val < (fEs P m s.val).length := by rw [← srcOf_m hG s]; exact k.isLt
    set e := (fEs P m s.val).getD k.val 0 with he_def
    have he : e ∈ fEs P m s.val := by rw [he_def, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have hem := (mem_fEs.1 he).1
    have hv := holder_mem_fVs hG s he b
    obtain ⟨hvl, hh⟩ := holder_spec hG hem b
    obtain ⟨h1, h2⟩ := srcOf_incidence hG s k b
    have hvi : (fVs P s.val).getD ((srcOf hG s).incidence (k, b)).1.val 0 = holder P e b := by
      rw [h1, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]
    have hsl := slotOf_lt hG hvl hh
    have hw := weight_slotPorts hG hvl hsl
    have hsp := slotPorts_slotOf hG hvl hh
    rw [srcOf_kind, hvi]
    have hj : ((srcOf hG s).incidence (k, b)).2 = ⟨slotOf P (holder P e b) e b, hsl⟩ := Fin.ext h2
    rw [hj, ← hw]
    simp only [SourceData.edgeWeight]
    rw [srcOf_weight, ← he_def]
    have hwe := wtE_eq hG hem (List.mem_flatten.2 ⟨_, getD_mem hvl,
      mem_slotPorts.1 (List.getElem_mem (l := slotPorts P (holder P e b))
        (by rw [length_slotPorts hG hvl]; exact hsl))⟩) hsp.1
    have := wtE_pos hG hem
    omega

/-- **The slotted source of the component has no loops.** -/
theorem srcOf_loopless : ((srcOf hG s).graph (srcOf_valid hG s)).Loopless := by
  intro k
  have hk : k.val < (fEs P m s.val).length := by rw [← srcOf_m hG s]; exact k.isLt
  have he : (fEs P m s.val).getD k.val 0 ∈ fEs P m s.val := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  intro h
  have h' : ((srcOf hG s).incidence (k, false)).1.val = ((srcOf hG s).incidence (k, true)).1.val :=
    congrArg Fin.val h
  rw [(srcOf_incidence hG s k false).1, (srcOf_incidence hG s k true).1] at h'
  exact holder_ne hG (mem_fEs.1 he).1
    (idxOf_inj_of_mem (holder_mem_fVs hG s he false) (holder_mem_fVs hG s he true) h')

/-- The new number of a marked vertex. -/
def vIdx {v : ℕ} (hv : v ∈ fVs P s.val) : Fin (srcOf hG s).n :=
  ⟨(fVs P s.val).idxOf v, List.idxOf_lt_length_of_mem hv⟩

/-- Neighboring marked vertices are adjacent in the underlying graph of the slotted source. -/
theorem srcOf_adj {v u : ℕ} (hv : v ∈ fVs P s.val) (hu : u ∈ fVs P s.val) (h : Nb P v u) :
    ((srcOf hG s).graph (srcOf_valid hG s)).underlying.Adj (vIdx hG s hv) (vIdx hG s hu) := by
  obtain ⟨p, hp, rfl⟩ := h
  have hvl := (mem_fVs.1 hv).1
  have hpe := port_mem_fEs hG s hv hp
  have hk : (fEs P m s.val).idxOf p.1 < (srcOf hG s).m := by
    rw [srcOf_m]; exact List.idxOf_lt_length_of_mem hpe
  set k : Fin (srcOf hG s).m := ⟨_, hk⟩
  have hke : (fEs P m s.val).getD k.val 0 = p.1 := by
    simp only [k]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hpe), List.getElem_idxOf]
  have hval : ∀ b : Bool, (((srcOf hG s).graph (srcOf_valid hG s)).endV k b).val =
      (fVs P s.val).idxOf (holder P p.1 b) := fun b => by
    show ((srcOf hG s).incidence (k, b)).1.val = _
    rw [(srcOf_incidence hG s k b).1, hke]
  have hown : holder P p.1 p.2.1 = v := holder_of_mem hG hvl hp
  refine ⟨fun h => Nb.ne hG hvl ⟨p, hp, rfl⟩ (idxOf_inj_of_mem hv hu (congrArg Fin.val h)), k, ?_⟩
  by_cases hb : p.2.1 = false
  · left
    constructor
    · apply Fin.ext
      rw [hval]
      simp only [vIdx]
      rw [← hown, hb]
    · apply Fin.ext
      rw [hval]
      simp only [vIdx]
      rw [hb]
      rfl
  · have hb' : p.2.1 = true := by simpa using hb
    right
    constructor
    · apply Fin.ext
      rw [hval]
      simp only [vIdx]
      rw [hb']
      rfl
    · apply Fin.ext
      rw [hval]
      simp only [vIdx]
      rw [← hown, hb']

theorem walk_reach {a b : Fin P.length} (w : (portGraph P).Walk a b) (ha : a.val ∈ fVs P s.val) :
    ∃ hb : b.val ∈ fVs P s.val,
      ((srcOf hG s).graph (srcOf_valid hG s)).underlying.Reachable (vIdx hG s ha) (vIdx hG s hb) := by
  induction w with
  | nil => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons a c b h w ih =>
    have hNb := (portGraph_adj hG).1 h
    have hc : c.val ∈ fVs P s.val :=
      mem_fVs.2 ⟨c.isLt, marks_closed hG s (mem_fVs.1 ha).2 hNb⟩
    obtain ⟨hb, r⟩ := ih hc
    exact ⟨hb, (srcOf_adj hG s ha hc hNb).reachable.trans r⟩

/-- **The slotted source of the component is connected.** -/
theorem srcOf_connected : ((srcOf hG s).graph (srcOf_valid hG s)).Connected := by
  have hs : s.val ∈ fVs P s.val := mem_fVs.2 ⟨s.isLt, marks_seed hG s⟩
  have reach : ∀ i : Fin (srcOf hG s).n,
      ((srcOf hG s).graph (srcOf_valid hG s)).underlying.Reachable i (vIdx hG s hs) := by
    intro i
    have hi : i.val < (fVs P s.val).length := i.isLt
    have hv : (fVs P s.val)[i.val] ∈ fVs P s.val := List.getElem_mem _
    have hvi : vIdx hG s hv = i := Fin.ext ((nodup_fVs s.val).idxOf_getElem _ hi)
    obtain ⟨w⟩ := (marks_iff hG s ⟨_, (mem_fVs.1 hv).1⟩).1 (mem_fVs.1 hv).2
    obtain ⟨hb, r⟩ := walk_reach hG s w hv
    rw [hvi] at r
    exact r
  exact (SimpleGraph.connected_iff _).2
    ⟨fun a b => (reach a).trans (reach b).symm, ⟨vIdx hG s hs⟩⟩

end Source

end KempeComplexity.Hardness
