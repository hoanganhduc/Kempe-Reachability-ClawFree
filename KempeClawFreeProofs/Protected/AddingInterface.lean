import KempeClawFree.AddedColours
import KempeClawFreeProofs.Protected.AddingSeries
import KempeClawFreeProofs.Protected.Simulation

/-! # The Cover of the Network Has the Explicit Added-Edge Data -/

namespace KempeClawFreeProofs.Protected.AddingInterface

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.AddedColours
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Kempe
open KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Adding (DigonCover SeriesWitness)

theorem matches_lift {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k}
    {R : RawCoverData F' F} (h : Matches D R) (hk : 3 ≤ k) (c : F.Edge → Fin 3) :
    D.lift hk c = rawLift R hk c := by
  rcases h with ⟨hA, hC, hO, hP, hF, _⟩
  funext e
  apply Fin.ext
  by_cases he : D.IsAdded e
  · have hR : R.IsAdded e := hA ▸ he
    simp only [KempeClawFreeProofs.Adding.DigonCover.lift, rawLift, dite_eq_left he, ite_eq_left hR]
    rw [← congrFun hC e, Nat.mod_eq_of_lt (D.addedColour_mem he).2]
  · have hR : ¬ R.IsAdded e := hA ▸ he
    simp only [KempeClawFreeProofs.Adding.DigonCover.lift, rawLift, dite_eq_right he, ite_eq_right hR]
    rw [← hO, ← hP, ← hF]

theorem matches_liftChain {F' F : Multipole} {k : ℕ} {D : DigonCover F' F k}
    {R : RawCoverData F' F} (h : Matches D R) (hk : 3 ≤ k) (c : F.Edge → Fin 3)
    (a b : Fin 3) (Y : Set F.Edge) :
    D.liftChain hk c a b Y = rawLiftChain R hk c a b Y := by
  simp only [KempeClawFreeProofs.Adding.DigonCover.liftChain, rawLiftChain, h.1, h.2.2.1, matches_lift h]

theorem glue_matches {ι : Type} [Fintype ι] {A' A : ι → Multipole} {k : ℕ}
    {D : ∀ i, DigonCover (A' i) (A i) k} {R : ∀ i, RawCoverData (A' i) (A i)}
    (p' : Pairing A') (p : Pairing A) (h : KempeClawFreeProofs.Adding.DigonCover.PairCompat D p' p)
    (hR : ∀ i, Matches (D i) (R i)) :
    Matches (KempeClawFreeProofs.Adding.DigonCover.ofGlue h) (glueData R p' p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext e
    exact congrFun (hR e.val.1).1 e.val.2
  · funext e
    exact congrFun (hR e.val.1).2.1 e.val.2
  · funext e
    exact congrArg (p.emb e.val.1).emap (congrFun (hR e.val.1).2.2.1 e.val.2)
  · funext e
    exact congrFun (hR e.val.1).2.2.2.1 e.val.2
  · funext e
    exact congrFun (hR e.val.1).2.2.2.2.1 e.val.2
  · funext v
    exact congrArg (Sum.map (p.emb v.1).vmap (p.emb v.1).emap)
      (congrFun (hR v.1).2.2.2.2.2 v.2)

theorem negator_matches {k : ℕ} (hk : 3 ≤ k) :
    Matches (KempeClawFreeProofs.Adding.negatorCover hk) (negatorData k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem star_matches {k : ℕ} (hk : 3 ≤ k) :
    Matches (KempeClawFreeProofs.Adding.starCover hk) (starData k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem triangle_matches {k : ℕ} (hk : 3 ≤ k) :
    Matches (KempeClawFreeProofs.Adding.triangleCover hk) (triangleData k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem or_matches {k : ℕ} (hk : 3 ≤ k) :
    Matches (KempeClawFreeProofs.Adding.orGateCover
      (KempeClawFreeProofs.Adding.negatorCover_negIface hk)) (orData hk) := by
  apply glue_matches _ _ (KempeClawFreeProofs.Adding.orPairCompat
    (KempeClawFreeProofs.Adding.negatorCover_negIface hk))
  rintro (i | i)
  · exact negator_matches hk
  · exact star_matches hk

theorem and_matches {k : ℕ} (hk : 3 ≤ k) :
    Matches (Adding.andGateCover (KempeClawFreeProofs.Adding.negatorCover_negIface hk))
      (andData hk) := by
  apply glue_matches _ _ (Adding.andPairCompat (KempeClawFreeProofs.Adding.negatorCover_negIface hk))
  rintro (i | i)
  · exact negator_matches hk
  · exact star_matches hk

theorem gate_matches {k : ℕ} (hk : 3 ≤ k) (t : VertexType) :
    Matches (Adding.gateCover (KempeClawFreeProofs.Adding.negatorCover_negIface hk) t)
      (gateData hk t) := by
  cases t
  · exact and_matches hk
  · exact or_matches hk

/-- All six fields agree; in particular this includes the first-parallel-edge tag. -/
theorem cover_matches (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    Matches (Adding.cover I hk) (networkData I hk) := by
  apply glue_matches _ _ (Adding.netPairCompat (I := I)
    (KempeClawFreeProofs.Adding.negatorCover_negIface hk))
  rintro ((z | z) | i)
  · exact gate_matches hk (I.X.vertexType z)
  · exact triangle_matches hk
  · exact negator_matches hk

theorem hat_eq_rawHat (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    Adding.hat I hk τ x = rawHat I hk τ x :=
  matches_lift (cover_matches I hk) hk _

/--
The network has a digon cover with the explicit data `networkData` and a series structure of it.
Lifting a coloring by the cover is `rawLift`, and every chain of a lifted coloring for two of the
colors 0, 1 and 2 is a lifted chain or the two parallel edges of exactly one digon.
-/
theorem network_reduct (I : Input) {k : ℕ} (hk : 3 ≤ k) :
    ∃ (D : DigonCover (I.network hk) (I.network (le_refl 3)) k)
      (W : SeriesWitness D (Adding.seriesCount I k)),
      Matches D (networkData I hk) ∧
      (∀ c, D.lift hk c = rawLift (networkData I hk) hk c) ∧
      (∀ c (a b : Fin 3), a ≠ b → ∀ S,
        IsChain (rawLift (networkData I hk) hk c) (a.castLE hk) (b.castLE hk) S →
        (∃ Y, IsChain c a b Y ∧ S = rawLiftChain (networkData I hk) hk c a b Y) ∨
          ∃! d : Adding.PhysicalDigon I k,
            ¬ (c (Adding.physicalDigonEquiv I k d).1 = a ∨
              c (Adding.physicalDigonEquiv I k d).1 = b) ∧
            S = W.parallelPair (Adding.physicalDigonEquiv I k d)) := by
  refine ⟨Adding.cover I hk, Adding.seriesWitness I hk, cover_matches I hk,
    matches_lift (cover_matches I hk) hk, ?_⟩
  intro c a b hab S hS
  rw [← matches_lift (cover_matches I hk) hk] at hS
  rcases Adding.chain_classification_physical I hk hab hS with h | h
  · left
    obtain ⟨Y, hY, hSY⟩ := h
    exact ⟨Y, hY, hSY.trans (matches_liftChain (cover_matches I hk) hk c a b Y)⟩
  · exact Or.inr h

/--
Every internal vertex has exactly one edge of each prescribed added color.
-/
theorem network_added_incidence (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (v : (I.network hk).Vertex) (h : Fin k) (hh : 3 ≤ h.val) :
    ∃! e, (I.network hk).Incident v e ∧ (networkData I hk).IsAdded e ∧
      (networkData I hk).addedColour e = h.val := by
  rw [← (cover_matches I hk).1, ← (cover_matches I hk).2.1]
  exact (Adding.cover I hk).existsUnique_added v h hh

/--
The slot edges of the gates are neither added nor parallel edges, and each lies over the same slot
edge of the cubic network.
-/
theorem network_slots_retained (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (z : I.X.V) (j : KempeClawFree.ProtectedSource.Slot) (b : Bool) :
    ¬ (networkData I hk).IsAdded (I.slotEdge hk z j b) ∧
      ¬ (networkData I hk).IsParallel (I.slotEdge hk z j b) ∧
      (networkData I hk).overEdge (I.slotEdge hk z j b) = I.slotEdge (le_refl 3) z j b := by
  rw [← (cover_matches I hk).1, ← (cover_matches I hk).2.2.2.1,
    ← (cover_matches I hk).2.2.1]
  exact Adding.networkCover_slotEdge (KempeClawFreeProofs.Adding.negatorCover_negIface hk) z j b

/--
The lift of a chain of the network for three colors is one chain of the network for `k` colors.
-/
theorem network_lift_chain (I : Input) {k : ℕ} (hk : 3 ≤ k)
    {c : (I.network (le_refl 3)).Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {Y : Set (I.network (le_refl 3)).Edge} (hY : IsChain c a b Y) :
    IsChain (rawLift (networkData I hk) hk c) (a.castLE hk) (b.castLE hk)
      (rawLiftChain (networkData I hk) hk c a b Y) := by
  rw [← matches_lift (cover_matches I hk) hk, ← matches_liftChain (cover_matches I hk) hk]
  exact Adding.isChain_liftChain I hk hab hY

/--
The coloring `rawHat` of a legal configuration is proper.
-/
theorem rawHat_isColouring (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (I.network hk).IsColouring k (rawHat I hk τ x) := by
  rw [← hat_eq_rawHat]
  exact Adding.hat_isColouring I hk τ x

/--
The projection of the coloring `rawHat` of a legal configuration is this configuration.
-/
theorem rawHat_project (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    Projection.project hk I (rawHat I hk τ x) = x.val := by
  rw [← hat_eq_rawHat]
  exact Adding.project_hat I hk τ x

/--
If `y` is reachable from `x`, then the colorings `rawHat` of `x` and `y` are joined by moves: the
moves for three colors (`Simulation.simulation_reachable`) are lifted.
-/
theorem rawHat_simulation (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x y : I.X.LegalConfiguration) (h : I.X.Reachable x y) :
    MoveEquiv (rawHat I hk τ x) (rawHat I hk τ y) := by
  rw [← hat_eq_rawHat, ← hat_eq_rawHat]
  exact Adding.lift_reachable I hk τ x y
    (Simulation.simulation_reachable I (le_refl 3) τ x y h)

theorem gate_negator_isAdded {k : ℕ} (hk : 3 ≤ k) (t : VertexType)
    (i : Fin (KempeClawFree.AddedColours.Protected.Adding.gateNegatorCount t))
    (e : (negator k).Edge) :
    (Adding.gateCover (KempeClawFreeProofs.Adding.negatorCover_negIface hk) t).IsAdded
      ((gateNegatorEmbedding hk t i).emap e) ↔
      (KempeClawFreeProofs.Adding.negatorCover hk).IsAdded e := by
  cases t
  · exact KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded
      (Adding.andPairCompat (KempeClawFreeProofs.Adding.negatorCover_negIface hk)) (.inl i) e
  · exact KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded
      (KempeClawFreeProofs.Adding.orPairCompat (KempeClawFreeProofs.Adding.negatorCover_negIface hk)) (.inl i) e

theorem occurrence_isAdded (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (o : NegatorOccurrence I) (e : (negator k).Edge) :
    (Adding.cover I hk).IsAdded ((occurrenceEmbedding I hk o).emap e) ↔
      (KempeClawFreeProofs.Adding.negatorCover hk).IsAdded e := by
  rcases o with ⟨z, i⟩ | ⟨f, i⟩
  · exact (KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded
      (Adding.netPairCompat (I := I) (KempeClawFreeProofs.Adding.negatorCover_negIface hk))
      (I.gateIdx z) ((gateNegatorEmbedding hk (I.X.vertexType z) i).emap e)).trans
      (gate_negator_isAdded hk (I.X.vertexType z) i e)
  · exact KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded
      (Adding.netPairCompat (I := I) (KempeClawFreeProofs.Adding.negatorCover_negIface hk)) (I.wire f i) e

/--
The first component's residual edge never receives an added color.
-/
theorem residual_first_retained {k : ℕ} (m : Fin (k - 2)) (hm : m.val = 0) :
    ¬ KempeClawFreeProofs.Adding.IsAdded (residual m) := by
  simpa only [KempeClawFreeProofs.Adding.IsAdded, KempeClawFreeProofs.Adding.IsAddedRaw, residual]
    using not_not_intro hm

/--
In every negator of the network, inside a gate or on a wire, the connector edges and the first
residual edge are not added.
-/
theorem network_interfaces_retained (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (o : NegatorOccurrence I) (e : (negator k).Edge) (he : IsNegatorInterface hk e) :
    ¬ (networkData I hk).IsAdded ((occurrenceEmbedding I hk o).emap e) := by
  rw [← (cover_matches I hk).1, occurrence_isAdded]
  rcases he with rfl | rfl | rfl | rfl | ⟨m, hm, rfl⟩
  · exact KempeClawFreeProofs.Adding.not_isAdded_inputA hk
  · exact KempeClawFreeProofs.Adding.not_isAdded_inputB hk
  · exact KempeClawFreeProofs.Adding.not_isAdded_outputC hk
  · exact KempeClawFreeProofs.Adding.not_isAdded_outputD hk
  · exact residual_first_retained m hm

/--
The three side edges of every triangle of the network are not added.
-/
theorem network_triangles_retained (I : Input) {k : ℕ} (hk : 3 ≤ k)
    (z : I.X.V) (j : Fin 3) : ¬ (networkData I hk).IsAdded (I.sideEdge hk z j) := by
  rw [← (cover_matches I hk).1]
  change ¬ (KempeClawFreeProofs.Adding.DigonCover.ofGlue (Adding.netPairCompat (I := I)
    (KempeClawFreeProofs.Adding.negatorCover_negIface hk))).IsAdded
      (((I.netPairs hk).toPairing.emb (I.triIdx z)).emap (KempeClawFreeProofs.Gates.side j))
  rw [KempeClawFreeProofs.Adding.DigonCover.ofGlue_isAdded]
  exact id

end KempeClawFreeProofs.Protected.AddingInterface
