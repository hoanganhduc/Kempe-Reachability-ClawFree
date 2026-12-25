import KempeClawFree.NetworkProjection
import KempeClawFreeProofs.Protected.Network
import KempeClawFreeProofs.Protected.GateLaws
import KempeClawFreeProofs.Protected.Source.Reach

/-!
# Projection and Reflection for Arbitrary Protected-Network Colorings

For every coloring of the network with `k` colors, this file proves `lem:triangle`, reads a legal
configuration from the coloring (`lem:projection`), proves `lem:guard`, and shows that a move of the
coloring changes this configuration only by legal reversals (`lem:reflection`).
-/

namespace KempeClawFreeProofs.Protected.Projection

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Source
  KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Protected.Network
  KempeClawFreeProofs.Protected.Network.Input Finset
open KempeClawFreeProofs.Gates (triangle side pendant input output)
open KempeClawFreeProofs.Projection (exists_colour_iff_notMem_image finset_pair_add_two_ne
  bool_ne_iff)
open scoped Classical

variable {k : ℕ} (hk : 3 ≤ k) (I : Network.Input)

section Triangle

/-- The sides of the triangle at distinct vertices are distinct edges. -/
theorem side_ne {j j' : Fin 3} (h : j ≠ j') : (side j : (triangle k).Edge) ≠ side j' := fun he => by
  obtain ⟨h1, -⟩ := Sigma.mk.inj_iff.1 he
  exact h (Sum.inl.inj h1)


/-- A side and a pendant edge of the triangle are always distinct. -/
theorem side_ne_pendant (j j' : Fin 3) (m : Fin (k - 2)) :
    (side j : (triangle k).Edge) ≠ pendant j' m := fun he =>
  Sum.inl_ne_inr (congrArg Sigma.fst he)


theorem ne_add_two (j : Fin 3) : j ≠ j + 2 := by fin_cases j <;> decide


variable (c : (I.network hk).Edge → Fin k)

/-- The two triangle edges at `S^z_j` have different colors. -/
theorem sideEdge_ne (hc : (I.network hk).IsColouring k c) (z : I.X.V) (j : Fin 3) :
    c (I.sideEdge hk z j) ≠ c (I.sideEdge hk z (j + 2)) :=
  hc _ _ _ ((I.incident_triVertex_iff hk z j _).2 (Or.inl rfl))
    ((I.incident_triVertex_iff hk z j _).2 (Or.inr (Or.inl rfl)))
    (fun he => side_ne (ne_add_two j) ((I.triEmb hk z).emap_injective he))


theorem sideEdge_ne_pendantEdge (z : I.X.V) (j j' : Slot) (m : Fin (k - 2)) :
    I.sideEdge hk z j ≠ I.pendantEdge hk z j' m := fun he =>
  side_ne_pendant j j' m ((I.triEmb hk z).emap_injective he)


/- The set `Π^z_j` of `lem:triangle`: the colors of the two triangle edges at `S^z_j`. -/
export KempeClawFree.NetworkProjection.Protected.Projection (piSet)

theorem mem_piSet_iff (z : I.X.V) (j : Fin 3) (h : Fin k) :
    h ∈ piSet hk I c z j ↔ h = c (I.sideEdge hk z j) ∨ h = c (I.sideEdge hk z (j + 2)) := by
  simp [piSet]


/-- `lem:triangle`(a), first half: `Π^z_0`, `Π^z_1` and `Π^z_2` are sets of two colors. -/
theorem card_piSet (hc : (I.network hk).IsColouring k c) (z : I.X.V) (j : Fin 3) :
    (piSet hk I c z j).card = 2 := by
  rw [piSet, Finset.card_insert_of_notMem (by simp [sideEdge_ne hk I c hc z j]),
    Finset.card_singleton]


/-- `lem:triangle`(a), first half: `Π^z_0`, `Π^z_1` and `Π^z_2` are pairwise distinct. -/
theorem piSet_ne (hc : (I.network hk).IsColouring k c) (z : I.X.V) {j j' : Fin 3}
    (hjj' : j ≠ j') : piSet hk I c z j ≠ piSet hk I c z j' := by
  apply finset_pair_add_two_ne (x := fun i => c (I.sideEdge hk z i)) ?_ hjj'
  apply slot_injective_of_ne
  · simpa using (sideEdge_ne hk I c hc z 1).symm
  · simpa using sideEdge_ne hk I c hc z 0
  · simpa using (sideEdge_ne hk I c hc z 2).symm


/-- `lem:triangle`(a), second half: the `k - 2` residual edges at `S^z_j` have the `k - 2` colors
outside `Π^z_j`. -/
theorem exists_pendantEdge_colour_iff (hc : (I.network hk).IsColouring k c) (z : I.X.V) (j : Slot)
    (h : Fin k) :
    (∃ m, c (I.pendantEdge hk z j m) = h) ↔ h ∉ piSet hk I c z j := by
  have himg : ({I.sideEdge hk z j, I.sideEdge hk z (j + 2)} : Finset (I.network hk).Edge).image c
      = piSet hk I c z j := by
    rw [piSet, Finset.image_insert, Finset.image_singleton]
  rw [← himg]
  exact exists_colour_iff_notMem_image (I.network_isOfDegree hk) hc
    (fun e => by
      rw [I.incident_triVertex_iff hk z j e, Finset.mem_insert, Finset.mem_singleton]; tauto)
    (fun m => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(sideEdge_ne_pendantEdge hk I z j j m).symm,
        (sideEdge_ne_pendantEdge hk I z (j + 2) j m).symm⟩) h


/-- If the connector at coordinate `e` (`false` for the input, `true` for the output) of the end
negator of the wire of `f` is unequal under a coloring, then `unequalConnector` names this exact
connector. -/
theorem unequalConnector_eq_of_ne (_f : I.X.E) (e : Bool)
    (col : (negator k).Edge → Fin k) (hcol : (negator k).IsColouring k col)
    (hne : col (endConnector hk e false) ≠ col (endConnector hk e true)) :
    unequalConnector hk col = (endConnector hk e false, endConnector hk e true) := by
  cases e
  · exact ite_eq_right hne
  · have heq : col (inputA hk) = col (inputB hk) := (law_a hk col hcol).2 hne
    exact ite_eq_left heq


/-- `lem:triangle`(b): if the connector at slot `j` of the gate at `z` is unequal, then the
colors of its two edges form the set `Π^z_j`. -/
theorem piSet_eq_of_ne (hc : (I.network hk).IsColouring k c) (z : I.X.V) (j : Slot)
    (hne : c (I.slotEdge hk z j false) ≠ c (I.slotEdge hk z j true)) :
    piSet hk I c z j = {c (I.slotEdge hk z j false), c (I.slotEdge hk z j true)} := by
  obtain ⟨f, e, hz, hj⟩ := I.exists_end z j
  subst hz; subst hj
  set col : (negator k).Edge → Fin k := (I.wireEmb hk f (I.endNeg f e)).restrict c with hcoldef
  have hcol : (negator k).IsColouring k col :=
    (I.wireEmb hk f (I.endNeg f e)).isColouring_restrict hc
  have hslot : ∀ b, c (I.slotEdge hk (I.endV f e) (I.endSlot f e) b) = col (endConnector hk e b) :=
    fun b => by rw [hcoldef, Embedding.restrict_apply, I.wireEmb_emap_endConnector hk f e b]
  rw [hslot, hslot] at hne
  have hueq := unequalConnector_eq_of_ne hk I f e col hcol hne
  have hres : ∀ m, col (residual m) = c (I.pendantEdge hk (I.endV f e) (I.endSlot f e) m) :=
    fun m => by rw [hcoldef, Embedding.restrict_apply, I.wireEmb_emap_residual hk f e m]
  apply Finset.ext
  intro h
  have h1 := (law_b hk col hcol).2 h
  rw [hueq] at h1
  simp only [hres] at h1
  rw [exists_pendantEdge_colour_iff hk I c hc (I.endV f e) (I.endSlot f e) h, mem_piSet_iff] at h1
  rw [mem_piSet_iff, Finset.mem_insert, Finset.mem_singleton, hslot, hslot]
  tauto


end Triangle

/-- Every gate of an arbitrary proper coloring represents an ordinary legal state. -/
theorem isLegalState_gateState (z : I.X.V) (c : (I.network hk).Edge → Fin k)
    (hc : (I.network hk).IsColouring k c) :
    IsLegalState (I.X.vertexType z)
      (gateState hk (I.X.vertexType z) ((I.gateEmb hk z).restrict c)) := by
  exact gateState_isLegal hk (I.X.vertexType z) ((I.gateEmb hk z).restrict c)
    ((I.gateEmb hk z).isColouring_restrict hc) (piSet hk I c z)
    (fun j j' h => piSet_ne hk I c hc z h)
    (fun j h => piSet_eq_of_ne hk I c hc z j h)


section ProjectionMap

variable (c : (I.network hk).Edge → Fin k)

/- Whether the connector `κ_i` of the wire of `f` is equal, for `0 ≤ i ≤ q_f` (`lem:projection`).
-/
export KempeClawFree.NetworkProjection.Protected.Projection (ConnectorEq)

theorem connectorEq_iff (f : I.X.E) (i : Fin (I.wireLength f + 1)) :
    ConnectorEq hk I c f i ↔ c (I.connector hk f i false) = c (I.connector hk f i true) := Iff.rfl


theorem restrict_wireEmb_input (f : I.X.E) (i : Fin (I.wireLength f)) (b : Bool) :
    (I.wireEmb hk f i).restrict c (input hk b) = c (I.connector hk f ⟨i.val, by omega⟩ b) := by
  rw [Embedding.restrict_apply, I.wireEmb_emap_input hk f i b]


theorem restrict_wireEmb_output (f : I.X.E) (i : Fin (I.wireLength f)) (b : Bool) :
    (I.wireEmb hk f i).restrict c (output hk b) = c (I.connector hk f ⟨i.val + 1, by omega⟩ b) := by
  rw [Embedding.restrict_apply, I.wireEmb_emap_output hk f i b]


theorem restrict_gateEmb_slot (z : I.X.V) (j : Slot) (b : Bool) :
    (I.gateEmb hk z).restrict c (slot hk (I.X.vertexType z) j b) = c (I.slotEdge hk z j b) := rfl


theorem connectorEq_iff_not_succ (hc : (I.network hk).IsColouring k c) (f : I.X.E)
    (i : Fin (I.wireLength f)) :
    ConnectorEq hk I c f ⟨i.val, by omega⟩ ↔ ¬ ConnectorEq hk I c f ⟨i.val + 1, by omega⟩ := by
  have hcoli : (negator k).IsColouring k ((I.wireEmb hk f i).restrict c) :=
    (I.wireEmb hk f i).isColouring_restrict hc
  have hlaw : (I.wireEmb hk f i).restrict c (input hk false)
        = (I.wireEmb hk f i).restrict c (input hk true) ↔
      (I.wireEmb hk f i).restrict c (output hk false)
        ≠ (I.wireEmb hk f i).restrict c (output hk true) :=
    law_a hk _ hcoli
  rw [restrict_wireEmb_input, restrict_wireEmb_input, restrict_wireEmb_output,
    restrict_wireEmb_output] at hlaw
  rw [connectorEq_iff, connectorEq_iff]
  exact hlaw


/-- The equality type of the connectors of a wire alternates: `lem:projection` chains
`lem:negator-law`(a) along the wire. -/
theorem connectorEq_iff_even (hc : (I.network hk).IsColouring k c) (f : I.X.E) :
    ∀ n (hn : n ≤ I.wireLength f),
      (ConnectorEq hk I c f ⟨n, by omega⟩ ↔ ConnectorEq hk I c f ⟨0, by omega⟩) ↔ Even n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hswap : ConnectorEq hk I c f ⟨n + 1, by omega⟩ ↔ ¬ ConnectorEq hk I c f ⟨n, by omega⟩ := by
      have := connectorEq_iff_not_succ hk I c hc f ⟨n, by omega⟩
      tauto
    rw [Nat.even_add_one, ← ih (by omega), hswap]
    tauto


set_option maxHeartbeats 1000000 in
/-- `lem:projection`, first part: for every edge `f` of `X`, exactly one of the two slots at its
ends represents `1`. -/
theorem slotBit_ne (hc : (I.network hk).IsColouring k c) (f : I.X.E) :
    slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ((I.gateEmb hk (I.endV f false)).restrict c) ≠
      slotBit hk (I.X.vertexType (I.endV f true)) (I.endSlot f true)
        ((I.gateEmb hk (I.endV f true)).restrict c) := by
  have hA : ((I.gateEmb hk (I.endV f false)).restrict c)
        (slot hk (I.X.vertexType (I.endV f false)) (I.endSlot f false) false)
      = ((I.gateEmb hk (I.endV f false)).restrict c)
        (slot hk (I.X.vertexType (I.endV f false)) (I.endSlot f false) true) ↔
      ConnectorEq hk I c f ⟨0, by omega⟩ := by
    rw [restrict_gateEmb_slot, restrict_gateEmb_slot, connectorEq_iff, I.connector_zero,
      I.connector_zero]
  have hB : ((I.gateEmb hk (I.endV f true)).restrict c)
        (slot hk (I.X.vertexType (I.endV f true)) (I.endSlot f true) false)
      = ((I.gateEmb hk (I.endV f true)).restrict c)
        (slot hk (I.X.vertexType (I.endV f true)) (I.endSlot f true) true) ↔
      ConnectorEq hk I c f ⟨I.wireLength f, by omega⟩ := by
    rw [restrict_gateEmb_slot, restrict_gateEmb_slot, connectorEq_iff, I.connector_last,
      I.connector_last]
  have hchain := connectorEq_iff_even hk I c hc f (I.wireLength f) le_rfl
  have hEven : Even (I.wireLength f) ↔
      pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ≠ pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) := by
    show Even (if pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        = pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) then 3 else 2) ↔ _
    split_ifs with h
    · exact ⟨fun he => absurd he (by decide), fun hne => absurd h hne⟩
    · exact ⟨fun _ => h, fun _ => by decide⟩
  intro hcon
  have hut := slotBit_eq_true_iff hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
    ((I.gateEmb hk (I.endV f false)).restrict c)
  have hvt := slotBit_eq_true_iff hk (I.X.vertexType (I.endV f true)) (I.endSlot f true)
    ((I.gateEmb hk (I.endV f true)).restrict c)
  rw [hcon] at hut
  have main1 : (ConnectorEq hk I c f ⟨0, by omega⟩ ↔
      pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) = false) ↔
      (ConnectorEq hk I c f ⟨I.wireLength f, by omega⟩ ↔
      pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) = false) := by
    rw [← hA, ← hB]; exact hut.symm.trans hvt
  have main2 : (ConnectorEq hk I c f ⟨I.wireLength f, by omega⟩ ↔ ConnectorEq hk I c f ⟨0, by omega⟩)
      ↔ pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ≠ pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) := hchain.trans hEven
  clear hA hB hchain hEven hut hvt hcon
  generalize pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) = pu at main1 main2
  generalize pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) = pv at main1 main2
  revert main1 main2
  cases pu <;> cases pv <;> tauto


/- The head incidence is opposite to the inward bit at the first end. -/
export KempeClawFree.NetworkProjection.Protected.Projection (project)

/-- The incidence-based source reads exactly the equality bit of each gate slot. -/
theorem localState_project_eq (hc : (I.network hk).IsColouring k c) (z : I.X.V) (j : Slot) :
    I.X.localState (project hk I c) z j =
      gateState hk (I.X.vertexType z) ((I.gateEmb hk z).restrict c) j := by
  obtain ⟨f, e, hz, hj⟩ := I.exists_end z j
  subst hz
  subst hj
  rw [I.X.localState_end]
  cases e
  · change decide (Bool.not (slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ((I.gateEmb hk (I.endV f false)).restrict c)) = false) =
      slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ((I.gateEmb hk (I.endV f false)).restrict c)
    cases slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
      ((I.gateEmb hk (I.endV f false)).restrict c) <;> rfl
  · have hne := slotBit_ne hk I c hc f
    change decide (Bool.not (slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
        ((I.gateEmb hk (I.endV f false)).restrict c)) = true) =
      slotBit hk (I.X.vertexType (I.endV f true)) (I.endSlot f true)
        ((I.gateEmb hk (I.endV f true)).restrict c)
    generalize slotBit hk (I.X.vertexType (I.endV f false)) (I.endSlot f false)
      ((I.gateEmb hk (I.endV f false)).restrict c) = b0 at hne ⊢
    generalize slotBit hk (I.X.vertexType (I.endV f true)) (I.endSlot f true)
      ((I.gateEmb hk (I.endV f true)).restrict c) = b1 at hne ⊢
    cases b0 <;> cases b1 <;> simp_all


theorem project_isLegal (hc : (I.network hk).IsColouring k c) :
    I.X.IsLegal (project hk I c) := by
  intro z
  rw [show I.X.localState (project hk I c) z =
      gateState hk (I.X.vertexType z) ((I.gateEmb hk z).restrict c) from
    funext (localState_project_eq hk I c hc z)]
  exact isLegalState_gateState hk I z c hc


end ProjectionMap

section Guard

/-- If `d` and `d'` are `P`-related for `P = {a, b}` and `Π^z_j` under `d` is `P`, then it is also
`P` under `d'`: the residual edges at `S^z_j` avoid `P` (`lem:triangle`(a)) and are therefore
unchanged by the exchange. -/
theorem piSet_eq_of_piSet_eq_pair (a b : Fin k) (d d' : (I.network hk).Edge → Fin k)
    (hd : (I.network hk).IsColouring k d) (hd' : (I.network hk).IsColouring k d')
    (hdd' : PRelated a b d d') (z : I.X.V) (j : Slot) (hPj : piSet hk I d z j = {a, b}) :
    piSet hk I d' z j = {a, b} := by
  have hunchanged : ∀ m, d (I.pendantEdge hk z j m) = d' (I.pendantEdge hk z j m) := by
    intro m
    have hnotP : d (I.pendantEdge hk z j m) ∉ ({a, b} : Finset (Fin k)) := by
      rw [← hPj]
      exact (exists_pendantEdge_colour_iff hk I d hd z j _).1 ⟨m, rfl⟩
    rcases hdd' (I.pendantEdge hk z j m) with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h.symm
    · exact absurd (Finset.mem_insert.2 (Or.inl h1)) hnotP
    · exact absurd (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h1))) hnotP
  have hcompl : ∀ h : Fin k, h ∉ piSet hk I d' z j ↔ h ∉ piSet hk I d z j := by
    intro h
    rw [← exists_pendantEdge_colour_iff hk I d' hd' z j h,
      ← exists_pendantEdge_colour_iff hk I d hd z j h]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, (hunchanged m).trans hm⟩,
      fun ⟨m, hm⟩ => ⟨m, (hunchanged m).symm.trans hm⟩⟩
  have heq : piSet hk I d' z j = piSet hk I d z j := by
    apply Finset.ext
    intro h
    have := hcompl h
    tauto
  rw [heq]
  exact hPj


/-- The heart of `lem:guard`: if the connector at slot `j` of the gate at `z` changes its equality
type between two `P`-related colorings, then `Π^z_j` is `P` under both. -/
theorem piSet_eq_pair_of_change (a b : Fin k) (hab : a ≠ b) (c c' : (I.network hk).Edge → Fin k)
    (hc : (I.network hk).IsColouring k c) (hc' : (I.network hk).IsColouring k c')
    (hcc' : PRelated a b c c') (z : I.X.V) (j : Slot)
    (hchange : ¬ (c (I.slotEdge hk z j false) = c (I.slotEdge hk z j true) ↔
        c' (I.slotEdge hk z j false) = c' (I.slotEdge hk z j true))) :
    piSet hk I c z j = {a, b} ∧ piSet hk I c' z j = {a, b} := by
  set f1 := I.slotEdge hk z j false with hf1
  set f2 := I.slotEdge hk z j true with hf2
  have main : piSet hk I c z j = {a, b} ∨ piSet hk I c' z j = {a, b} := by
    rcases hcc' f1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hcc' f2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    -- (A, A'): both unchanged, impossible.
    · exact absurd (by rw [h1, h2]) hchange
    -- (A, B'): f1 unchanged, f2 : c = a, c' = b
    · by_cases hx : c f1 = a
      · refine Or.inr ?_
        have hne' : c' f1 ≠ c' f2 := by rw [h1, hx, h2b]; exact hab
        have := piSet_eq_of_ne hk I c' hc' z j hne'
        rwa [h1, hx, h2b] at this
      · have hxb : c f1 = b := by
          by_contra hxb
          apply hchange
          constructor
          · intro he; rw [h2a] at he; exact absurd he hx
          · intro he; rw [h1, h2b] at he; exact absurd he hxb
        refine Or.inl ?_
        have hne : c f1 ≠ c f2 := by rw [hxb, h2a]; exact hab.symm
        have := piSet_eq_of_ne hk I c hc z j hne
        rw [hxb, h2a] at this
        exact this.trans (Finset.pair_comm b a)
    -- (A, C'): f1 unchanged, f2 : c = b, c' = a
    · by_cases hx : c f1 = b
      · refine Or.inr ?_
        have hne' : c' f1 ≠ c' f2 := by rw [h1, hx, h2b]; exact hab.symm
        have := piSet_eq_of_ne hk I c' hc' z j hne'
        rw [h1, hx, h2b] at this
        exact this.trans (Finset.pair_comm b a)
      · have hxa : c f1 = a := by
          by_contra hxa
          apply hchange
          constructor
          · intro he; rw [h2a] at he; exact absurd he hx
          · intro he; rw [h1, h2b] at he; exact absurd he hxa
        refine Or.inl ?_
        have hne : c f1 ≠ c f2 := by rw [hxa, h2a]; exact hab
        have := piSet_eq_of_ne hk I c hc z j hne
        rwa [hxa, h2a] at this
    -- (B, A'): f1 : c = a, c' = b, f2 unchanged
    · by_cases hy : c f2 = a
      · refine Or.inr ?_
        have hne' : c' f1 ≠ c' f2 := by rw [h1b, h2, hy]; exact hab.symm
        have := piSet_eq_of_ne hk I c' hc' z j hne'
        rw [h1b, h2, hy] at this
        exact this.trans (Finset.pair_comm b a)
      · have hyb : c f2 = b := by
          by_contra hyb
          apply hchange
          constructor
          · intro he; rw [h1a] at he; exact absurd he.symm hy
          · intro he; rw [h1b, h2] at he; exact absurd he.symm hyb
        refine Or.inl ?_
        have hne : c f1 ≠ c f2 := by rw [h1a, hyb]; exact hab
        have := piSet_eq_of_ne hk I c hc z j hne
        rwa [h1a, hyb] at this
    -- (B, B'): both swapped to the same color, impossible.
    · exact absurd (by rw [h1a, h2a, h1b, h2b]; exact iff_of_true rfl rfl) hchange
    -- (B, C'): both swapped, impossible (the equality types are both false).
    · exact absurd (by rw [h1a, h2a, h1b, h2b]; exact iff_of_false hab hab.symm) hchange
    -- (C, A'): f1 : c = b, c' = a, f2 unchanged
    · by_cases hy : c f2 = b
      · refine Or.inr ?_
        have hne' : c' f1 ≠ c' f2 := by rw [h1b, h2, hy]; exact hab
        have := piSet_eq_of_ne hk I c' hc' z j hne'
        rwa [h1b, h2, hy] at this
      · have hya : c f2 = a := by
          by_contra hya
          apply hchange
          constructor
          · intro he; rw [h1a] at he; exact absurd he.symm hy
          · intro he; rw [h1b, h2] at he; exact absurd he.symm hya
        refine Or.inl ?_
        have hne : c f1 ≠ c f2 := by rw [h1a, hya]; exact hab.symm
        have := piSet_eq_of_ne hk I c hc z j hne
        rw [h1a, hya] at this
        exact this.trans (Finset.pair_comm b a)
    -- (C, B'): both swapped, impossible (the equality types are both false).
    · exact absurd (by rw [h1a, h2a, h1b, h2b]; exact iff_of_false hab.symm hab) hchange
    -- (C, C'): both swapped to the same color, impossible.
    · exact absurd (by rw [h1a, h2a, h1b, h2b]; exact iff_of_true rfl rfl) hchange
  rcases main with hp | hp'
  · exact ⟨hp, piSet_eq_of_piSet_eq_pair hk I a b c c' hc hc' hcc' z j hp⟩
  · exact ⟨piSet_eq_of_piSet_eq_pair hk I a b c' c hc' hc hcc'.symm z j hp', hp'⟩


/-- A slot's bit changes exactly when its connector's equality type changes. -/
theorem slotBit_ne_iff (t : VertexType) (j : Slot) (c1 c2 : (gate hk t).Edge → Fin k) :
    slotBit hk t j c1 ≠ slotBit hk t j c2 ↔
      ¬ ((c1 (slot hk t j false) = c1 (slot hk t j true)) ↔
         (c2 (slot hk t j false) = c2 (slot hk t j true))) := by
  have h1 := slotBit_eq_true_iff hk t j c1
  have h2 := slotBit_eq_true_iff hk t j c2
  rw [bool_ne_iff]
  generalize hp : pBit t j = p at h1 h2
  cases p <;> simp_all <;> tauto


/-- `lem:guard`: for `P`-related colorings `c` and `c'` of `F^k_X`, at most one slot of the gate
at any vertex of `X` represents different bits under `c` and under `c'`. -/
theorem slotBit_change_unique (a b : Fin k) (hab : a ≠ b) (c c' : (I.network hk).Edge → Fin k)
    (hc : (I.network hk).IsColouring k c) (hc' : (I.network hk).IsColouring k c')
    (hcc' : PRelated a b c c') (z : I.X.V) {j j' : Slot}
    (hj : slotBit hk (I.X.vertexType z) j ((I.gateEmb hk z).restrict c) ≠
        slotBit hk (I.X.vertexType z) j ((I.gateEmb hk z).restrict c'))
    (hj' : slotBit hk (I.X.vertexType z) j' ((I.gateEmb hk z).restrict c) ≠
        slotBit hk (I.X.vertexType z) j' ((I.gateEmb hk z).restrict c')) :
    j = j' := by
  by_contra hne
  have hchj : ¬ (c (I.slotEdge hk z j false) = c (I.slotEdge hk z j true) ↔
      c' (I.slotEdge hk z j false) = c' (I.slotEdge hk z j true)) := by
    rw [← restrict_gateEmb_slot hk I c, ← restrict_gateEmb_slot hk I c,
      ← restrict_gateEmb_slot hk I c', ← restrict_gateEmb_slot hk I c']
    exact (slotBit_ne_iff hk (I.X.vertexType z) j _ _).1 hj
  have hchj' : ¬ (c (I.slotEdge hk z j' false) = c (I.slotEdge hk z j' true) ↔
      c' (I.slotEdge hk z j' false) = c' (I.slotEdge hk z j' true)) := by
    rw [← restrict_gateEmb_slot hk I c, ← restrict_gateEmb_slot hk I c,
      ← restrict_gateEmb_slot hk I c', ← restrict_gateEmb_slot hk I c']
    exact (slotBit_ne_iff hk (I.X.vertexType z) j' _ _).1 hj'
  have hPj := (piSet_eq_pair_of_change hk I a b hab c c' hc hc' hcc' z j hchj).1
  have hPj' := (piSet_eq_pair_of_change hk I a b hab c c' hc hc' hcc' z j' hchj').1
  exact piSet_ne hk I c hc z hne (hPj.trans hPj'.symm)


end Guard

/-- One pair-related proper step projects to a source path, without fixing any palette. -/
theorem reachable_project_step (c c' : (I.network hk).Edge → Fin k)
    (a b : Fin k) (hab : a ≠ b) (hc : (I.network hk).IsColouring k c)
    (hc' : (I.network hk).IsColouring k c') (hcc' : PRelated a b c c') :
    I.X.Reachable ⟨project hk I c, project_isLegal hk I c hc⟩
      ⟨project hk I c', project_isLegal hk I c' hc'⟩ := by
  apply I.X.reachable_of_local_change_unique
  intro z j j' hj hj'
  rw [localState_project_eq hk I c hc, localState_project_eq hk I c' hc'] at hj hj'
  exact slotBit_change_unique hk I a b hab c c' hc hc' hcc' z hj hj'


/-- Reflection for the sequence relation supplied by doubling and simple blocks. -/
theorem reachable_project_chain (c c' : (I.network hk).Edge → Fin k)
    (hchain : Relation.ReflTransGen (fun d d' => ∃ a b, a ≠ b ∧
      (I.network hk).IsColouring k d ∧ (I.network hk).IsColouring k d' ∧ PRelated a b d d') c c')
    (hc : (I.network hk).IsColouring k c) :
    ∀ hc' : (I.network hk).IsColouring k c',
      I.X.Reachable ⟨project hk I c, project_isLegal hk I c hc⟩
        ⟨project hk I c', project_isLegal hk I c' hc'⟩ := by
  induction hchain with
  | refl => intro hc'; exact Relation.ReflTransGen.refl
  | tail _ hlast ih =>
    intro hc'
    obtain ⟨a, b, hab, hcb, hcb', hcc'⟩ := hlast
    exact Relation.ReflTransGen.trans (ih hcb)
      (reachable_project_step hk I _ _ a b hab hcb hcb' hcc')


end KempeClawFreeProofs.Protected.Projection

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.NetworkProjection.Protected.Projection
export KempeClawFreeProofs.Protected.Projection (side_ne side_ne_pendant ne_add_two sideEdge_ne sideEdge_ne_pendantEdge mem_piSet_iff card_piSet piSet_ne exists_pendantEdge_colour_iff unequalConnector_eq_of_ne piSet_eq_of_ne isLegalState_gateState connectorEq_iff restrict_wireEmb_input restrict_wireEmb_output restrict_gateEmb_slot connectorEq_iff_not_succ connectorEq_iff_even slotBit_ne localState_project_eq project_isLegal piSet_eq_of_piSet_eq_pair piSet_eq_pair_of_change slotBit_ne_iff slotBit_change_unique reachable_project_step reachable_project_chain)
end KempeClawFree.NetworkProjection.Protected.Projection
