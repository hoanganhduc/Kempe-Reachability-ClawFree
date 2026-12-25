import KempeComplexity.Hardness.Time

/-!
# `PSPACE`-hardness of Kempe Reachability on line graphs

The composite reduction `hardRed k hk` maps a formula `x` to an instance of Kempe Reachability
with `k` colors:

1. `QBF.Reduction.toConfig x` (cslib-frontier): an AND/OR NCL instance, true exactly when the
   formula is true;
2. `convert`: the connected component of the output memory as a slotted source, with the initial
   and target orientations;
3. `KempeComplexity.Reduction.fReduce k hk`: the reduction of the paper.

`mem_hardRed_iff` shows that the output is a yes-instance exactly when the formula is true;
`hardRed_mem_class` that every output is a well-formed instance whose graph is the line graph of a
connected simple `k`-regular graph. With `TQBFCNF_pspaceHard`, this gives
`kempeReachability_lineGraph_hard`, the first hardness statement of `thm:main`.

The other direction of the reduction (a yes-instance gives a true formula) does not need the
component to contain every edge where the two orientations differ: a path in the component to the
target reverses the output memory, which cslib-frontier characterizes (`mem_iff_canReverse`).
-/

open Turing.MultiTapeTM Cslib.Encoding Cslib.Complexity Cslib.Complexity.NCL Cslib.Complexity.NCL.QBF

namespace KempeComplexity.Hardness

open KempeComplexity.Reduction KempeClawFree.Executable

theorem weight_le {P : PortData} {m : ℕ} (hG : Good P m) {ps : List (ℕ × Bool × ℕ)} (hps : ps ∈ P) {p : ℕ × Bool × ℕ}
    (hp : p ∈ ps) : p.2.2 ≤ 2 := by
  rcases (hG.shape ps hps).2 with ho | ⟨-, ha⟩
  · have := List.all_eq_true.1 ho p hp
    simp at this
    omega
  · rcases ha p hp with h | h <;> omega

/-! ## The generic correctness of the composite -/

section Generic

variable {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) (hG : Good (rawPorts G) m)
  (sd : Fin (rawPorts G).length) (hmin : ∀ v, (G v).minInflow = 2) {k : ℕ} (hk : 3 ≤ k)
  {s t : Fin m → Bool} (hs : G.Legal s) (ht : G.Legal t)

/-- The output of the reduction on the component of `sd`. -/
noncomputable abbrev outOf : Instance :=
  fReduce k hk (flatS (srcOf hG sd), bools (projX G hG sd s), bools (projX G hG sd t))

include hmin hs ht in
theorem mem_outOf_iff : outOf G hG sd hk (s := s) (t := t) ∈ KempeReachability k ↔
    ((srcOf hG sd).graph (srcOf_valid hG sd)).Reachable (projC G hG sd hmin hs)
      (projC G hG sd hmin ht) :=
  (reachable_iff_mem (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk _ _
    (legal_projX G hG sd hmin hs) (legal_projX G hG sd hmin ht)).symm

include hmin hs ht in
theorem outOf_mem_class : outOf G hG sd hk (s := s) (t := t) ∈ LineGraphClass k ∩ VertexInstance k :=
  ⟨fReduce_mem_lineGraphClass (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk
      (srcOf_connected hG sd) _ _,
    fReduce_mem_vertexInstance (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk _ _
      (legal_projX G hG sd hmin hs) (legal_projX G hG sd hmin ht)⟩

include hmin hs ht in
theorem outOf_mem_clawFree :
    outOf G hG sd hk (s := s) (t := t) ∈ ClawFreeClass (2 * k - 2) ∩ VertexInstance k :=
  ⟨fReduce_mem_clawFreeClass (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk
      (srcOf_connected hG sd) _ _,
    fReduce_mem_vertexInstance (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk _ _
      (legal_projX G hG sd hmin hs) (legal_projX G hG sd hmin ht)⟩

/-- The output of the edge reduction on the component of `sd`. -/
noncomputable abbrev outEdgeOf : Instance :=
  fReduceEdge k hk (flatS (srcOf hG sd), bools (projX G hG sd s), bools (projX G hG sd t))

include hmin hs ht in
theorem mem_outEdgeOf_iff : outEdgeOf G hG sd hk (s := s) (t := t) ∈ EdgeKempeReachability k ↔
    ((srcOf hG sd).graph (srcOf_valid hG sd)).Reachable (projC G hG sd hmin hs)
      (projC G hG sd hmin ht) :=
  (reachable_iff_mem_edge (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk _ _
    (legal_projX G hG sd hmin hs) (legal_projX G hG sd hmin ht)).symm

include hmin hs ht in
theorem outEdgeOf_mem_class :
    outEdgeOf G hG sd hk (s := s) (t := t) ∈ RegularClass k ∩ EdgeInstance k :=
  ⟨fReduceEdge_mem_regularClass (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk
      (srcOf_connected hG sd) _ _,
    fReduceEdge_mem_edgeInstance (srcOf hG sd) (srcOf_valid hG sd) (srcOf_loopless hG sd) hk _ _
      (legal_projX G hG sd hmin hs) (legal_projX G hG sd hmin ht)⟩

include hmin hs ht in
/-- A path in the component from `s` to `t` reverses every edge of the component on which `s` and
`t` differ. -/
theorem canReverse_of_reachable {e : Fin m} (he : e.val ∈ fEs (rawPorts G) m sd.val)
    (hne : s e ≠ t e)
    (h : ((srcOf hG sd).graph (srcOf_valid hG sd)).Reachable (projC G hG sd hmin hs)
      (projC G hG sd hmin ht)) : G.CanReverse s e := by
  obtain ⟨u, hu, hut⟩ := exists_reachable_lift G hG sd hmin hs h
  refine ⟨u, hu, ?_⟩
  have := congrFun hut ⟨_, eIdx_lt G hG sd he⟩
  simp only [projC] at this
  rw [projX_get, projX_get] at this
  simp only [getD_eIdx G sd he] at this
  rw [this]
  exact fun h' => hne h'.symm

end Generic

section Agreement

variable (x : PrenexCNF)

theorem portCount_toConfig : portCount (Reduction.toConfig x) = 2 * Numbered.width x := by
  have hw := (Numbered.wellFormed x).card_portMultiset
  rw [portMultiset_eq, Multiset.coe_card, Fintype.card_fin] at hw
  show ((List.ofFn fun i => (Numbered.graph x i).map Fin.val).flatMap Vertex.ports).length = _
  rw [← hw, List.ofFn_eq_map, List.flatMap_map, List.length_flatMap, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Vertex.map]

theorem readM_toConfig : readM (Reduction.toConfig x) = Numbered.width x := by
  show min (portCount (Reduction.toConfig x)) (Numbered.width x) = _
  rw [portCount_toConfig]
  omega

theorem readPorts_toConfig : readPorts (Reduction.toConfig x) = rawPorts (Numbered.graph x) := by
  have hpc := portCount_toConfig x
  have hG := numbered_good x
  show (List.ofFn fun i => (Numbered.graph x i).map Fin.val).map (fun v => v.ports.map fun p =>
    (min (portCount (Reduction.toConfig x)) p.port.edge, p.port.dir, min 3 p.weight)) = _
  rw [hpc, List.ofFn_eq_map, List.map_map]
  simp only [rawPorts]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Vertex.map, List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply, WeightedPort.map, Port.map]
  have he : q.port.edge.val < 2 * Numbered.width x := by have := q.port.edge.isLt; omega
  have hw : q.weight ≤ 2 := by
    have hmem : (q.port.edge.val, q.port.dir, q.weight) ∈ (rawPorts (Numbered.graph x)).getD i.val [] := by
      rw [getD_rawPorts]
      exact List.mem_map_of_mem hq
    exact weight_le hG (getD_mem (by rw [length_rawPorts]; exact i.isLt)) hmem
  rw [min_eq_right he.le, min_eq_right (by omega : q.weight ≤ 3)]

theorem sd_lt : holder (rawPorts (Numbered.graph x)) 4 false < (rawPorts (Numbered.graph x)).length :=
  (holder_spec (numbered_good x) (four_lt' x) false).1

/-- The seed: the vertex holding the port `(4, false)`. -/
def sdOf : Fin (rawPorts (Numbered.graph x)).length := ⟨_, sd_lt x⟩

theorem sdOf_val : (sdOf x).val = holder (rawPorts (Numbered.graph x)) 4 false := by
  unfold sdOf
  rfl

/-- The output memory is an edge of the component of the seed. -/
theorem four_mem : 4 ∈ fEs (rawPorts (Numbered.graph x)) (Numbered.width x) (sdOf x).val := by
  have hm := marks_seed (numbered_good x) (sdOf x)
  rw [mem_fEs]
  refine ⟨four_lt' x, ?_⟩
  rw [← sdOf_val]
  exact hm

theorem bools_projX {n m : ℕ} (G : ConstraintGraph (Fin n) (Fin m)) (hG : Good (rawPorts G) m)
    (sd : Fin (rawPorts G).length) (l : List Bool) (s : Fin m → Bool)
    (hs : ∀ i : Fin m, s i = l.getD i.val false) :
    bools (projX G hG sd s) = fConvX (rawPorts G) m sd.val l := by
  refine List.ext_getElem (by simp [bools, fConvX, srcOf_m]) fun k h₁ h₂ => ?_
  have hk : k < (fEs (rawPorts G) m sd.val).length := by simpa [fConvX] using h₂
  simp only [bools, List.getElem_map, List.getElem_finRange, fConvX]
  rw [projX_get, hs]
  simp only [Fin.val_cast]
  rw [List.getD_eq_getElem _ _ hk]

theorem convert_toConfig : convert (Reduction.toConfig x) =
    (flatS (srcOf (numbered_good x) (sdOf x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.initialConfig x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.targetConfig x))) := by
  have hi : ∀ i : Fin (Numbered.width x), Numbered.initialConfig x i =
      (Numbered.initial x).getD i.val false := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [Numbered.length_initial]; exact i.isLt)]
    rfl
  have ht : ∀ i : Fin (Numbered.width x), Numbered.targetConfig x i =
      (Numbered.target x).getD i.val false := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [Numbered.length_target]; exact i.isLt)]
    rfl
  rw [flatS_srcOf, bools_projX _ _ _ _ _ hi, bools_projX _ _ _ _ _ ht]
  show (fConv (readPorts (Reduction.toConfig x)) (readM (Reduction.toConfig x))
      (seedOf (Reduction.toConfig x)),
    fConvX (readPorts (Reduction.toConfig x)) (readM (Reduction.toConfig x))
      (seedOf (Reduction.toConfig x)) (Numbered.initial x),
    fConvX (readPorts (Reduction.toConfig x)) (readM (Reduction.toConfig x))
      (seedOf (Reduction.toConfig x)) (Numbered.target x)) = _
  simp only [seedOf, readPorts_toConfig, readM_toConfig]
  rfl

end Agreement

theorem numbered_initial_output' (x : PrenexCNF) :
    Numbered.initialConfig x ⟨4, four_lt' x⟩ = false := by
  rw [← output_eq']
  exact numbered_initial_output x

theorem numbered_target_output' (x : PrenexCNF) :
    Numbered.targetConfig x ⟨4, four_lt' x⟩ = true := by
  rw [← output_eq']
  exact numbered_target_output x

section Hard

variable (k : ℕ) (hk : 3 ≤ k)

/-- **The composite reduction**: TQBF → AND/OR NCL (cslib-frontier) → slotted source → Kempe
Reachability with `k` colors. -/
noncomputable def hardRed (x : PrenexCNF) : Instance := fReduce k hk (convert (Reduction.toConfig x))

theorem computableInPolyTime_hardRed : ComputableInPolyTime (hardRed k hk) encPrenexCNF encInstance :=
  (computableInPolyTime_fReduce k hk).comp
    (computableInPolyTime_convert.comp Reduction.computableInPolyTime_toConfig)

variable (x : PrenexCNF)

theorem hardRed_eq : hardRed k hk x = fReduce k hk
    (flatS (srcOf (numbered_good x) (sdOf x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.initialConfig x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.targetConfig x))) := by
  rw [hardRed, convert_toConfig]

/-- **The composite reduction is correct.** -/
theorem mem_hardRed_iff : hardRed k hk x ∈ KempeReachability k ↔ x ∈ TQBFCNF := by
  rw [hardRed_eq]
  refine (mem_outOf_iff (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x) hk
    (numbered_initial_legal x) (numbered_target_legal x)).trans ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_iff_canReverse, output_eq']
    refine canReverse_of_reachable (Numbered.graph x) (numbered_good x) (sdOf x)
      (numbered_minInflow x) (numbered_initial_legal x) (numbered_target_legal x)
      (four_mem x) ?_ h
    rw [numbered_initial_output' x, numbered_target_output' x]
    decide
  · exact reachable_projX (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x)
      (numbered_initial_legal x) ((mem_iff_reachable x).1 h)

/-- **Every output is a well-formed instance on the line graph of a connected simple `k`-regular
graph.** -/
theorem hardRed_mem_class : hardRed k hk x ∈ LineGraphClass k ∩ VertexInstance k := by
  rw [hardRed_eq]
  exact outOf_mem_class (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x) hk
    (numbered_initial_legal x) (numbered_target_legal x)

theorem hardRed_mem_clawFree : hardRed k hk x ∈ ClawFreeClass (2 * k - 2) ∩ VertexInstance k := by
  rw [hardRed_eq]
  exact outOf_mem_clawFree (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x) hk
    (numbered_initial_legal x) (numbered_target_legal x)

/-- **The composite reduction to the edge version.** -/
noncomputable def hardRedEdge (x : PrenexCNF) : Instance :=
  fReduceEdge k hk (convert (Reduction.toConfig x))

theorem computableInPolyTime_hardRedEdge :
    ComputableInPolyTime (hardRedEdge k hk) encPrenexCNF encInstance :=
  (computableInPolyTime_fReduceEdge k hk).comp
    (computableInPolyTime_convert.comp Reduction.computableInPolyTime_toConfig)

theorem hardRedEdge_eq : hardRedEdge k hk x = fReduceEdge k hk
    (flatS (srcOf (numbered_good x) (sdOf x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.initialConfig x)),
      bools (projX (Numbered.graph x) (numbered_good x) (sdOf x) (Numbered.targetConfig x))) := by
  rw [hardRedEdge, convert_toConfig]

/-- **The composite edge reduction is correct.** -/
theorem mem_hardRedEdge_iff : hardRedEdge k hk x ∈ EdgeKempeReachability k ↔ x ∈ TQBFCNF := by
  rw [hardRedEdge_eq]
  refine (mem_outEdgeOf_iff (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x) hk
    (numbered_initial_legal x) (numbered_target_legal x)).trans ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_iff_canReverse, output_eq']
    refine canReverse_of_reachable (Numbered.graph x) (numbered_good x) (sdOf x)
      (numbered_minInflow x) (numbered_initial_legal x) (numbered_target_legal x)
      (four_mem x) ?_ h
    rw [numbered_initial_output' x, numbered_target_output' x]
    decide
  · exact reachable_projX (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x)
      (numbered_initial_legal x) ((mem_iff_reachable x).1 h)

theorem hardRedEdge_mem_class : hardRedEdge k hk x ∈ RegularClass k ∩ EdgeInstance k := by
  rw [hardRedEdge_eq]
  exact outEdgeOf_mem_class (Numbered.graph x) (numbered_good x) (sdOf x) (numbered_minInflow x) hk
    (numbered_initial_legal x) (numbered_target_legal x)

end Hard

/-- **Hardness from TQBF**: a polynomial-time map from prenex CNF formulas whose outputs lie in `C`
and are in `L` exactly for true formulas makes `L` restricted to `C` `PSPACE`-hard. -/
theorem promisePSPACEHard_of {β : Type} {encB : β ↪ List Bool} {L C : Set β}
    (g : PrenexCNF → β) (hg : ComputableInPolyTime g encPrenexCNF encB)
    (hmem : ∀ x, g x ∈ L ↔ x ∈ TQBFCNF) (hC : ∀ x, g x ∈ C) :
    PromisePSPACEHard encB ((PromiseProblem.ofSet L).restrict C) := by
  intro α enc A hA
  obtain ⟨f, hf, hfA⟩ := TQBFCNF_pspaceHard enc A hA
  refine ⟨g ∘ f, hg.comp hf, ?_, ?_⟩
  · intro a ha
    exact ⟨(hmem (f a)).2 ((hfA a).1 ha), hC (f a)⟩
  · intro a ha
    exact ⟨fun h => ha ((hfA a).2 ((hmem (f a)).1 h)), hC (f a)⟩

/-- **Kempe Reachability with `k ≥ 3` colors is `PSPACE`-hard on line graphs of connected simple
`k`-regular graphs** (the first hardness statement of `thm:main`, `h₁` of `mainTheorem_of_hard`). -/
theorem kempeReachability_lineGraph_hard (k : ℕ) (hk : 3 ≤ k) :
    PromisePSPACEHard encInstance
      ((PromiseProblem.ofSet (KempeReachability k)).restrict (LineGraphClass k ∩ VertexInstance k)) :=
  promisePSPACEHard_of (hardRed k hk) (computableInPolyTime_hardRed k hk) (mem_hardRed_iff k hk)
    (hardRed_mem_class k hk)

/-- **Kempe Reachability with `k ≥ 3` colors is `PSPACE`-hard on connected `(2k - 2)`-regular
claw-free graphs** (`h₂` of `mainTheorem_of_hard`). -/
theorem kempeReachability_clawFree_hard (k : ℕ) (hk : 3 ≤ k) :
    PromisePSPACEHard encInstance ((PromiseProblem.ofSet (KempeReachability k)).restrict
      (ClawFreeClass (2 * k - 2) ∩ VertexInstance k)) :=
  promisePSPACEHard_of (hardRed k hk) (computableInPolyTime_hardRed k hk) (mem_hardRed_iff k hk)
    (hardRed_mem_clawFree k hk)

/-- **Edge-Kempe Reachability with `k ≥ 3` colors is `PSPACE`-hard on connected simple
`k`-regular graphs** (`h₃` of `mainTheorem_of_hard`). -/
theorem edgeKempeReachability_regular_hard (k : ℕ) (hk : 3 ≤ k) :
    PromisePSPACEHard encInstance ((PromiseProblem.ofSet (EdgeKempeReachability k)).restrict
      (RegularClass k ∩ EdgeInstance k)) :=
  promisePSPACEHard_of (hardRedEdge k hk) (computableInPolyTime_hardRedEdge k hk)
    (mem_hardRedEdge_iff k hk) (hardRedEdge_mem_class k hk)

end KempeComplexity.Hardness
