import KempeClawFreeProofs.Adding.SeriesNegatorWitness
import KempeClawFreeProofs.Adding.SeriesComponents
import KempeClawFreeProofs.Adding.SeriesGlueTags
import KempeClawFreeProofs.Adding.SeriesNetworkPairs
import KempeClawFreeProofs.Adding.SeriesPhysicalCounts
import KempeClawFreeProofs.Protected.Adding

/-! # The Explicit Serial-Digon Structure of the Protected Network -/

namespace KempeClawFreeProofs.Adding

open KempeClawFree.Multipoles KempeClawFreeProofs.Gates

variable {k : ℕ}

noncomputable def orLocalSeriesWitness (hk : 3 ≤ k) :
    ∀ i, SeriesWitness (orCovers hk (negatorCover hk) i) (orLocalSeriesCount k i)
  | .inl _ => negatorSeriesWitness hk
  | .inr _ => starSeriesWitness hk

/-- The series structures of the three negators and of the star give the series structure of the
cover of the OR gate. -/
noncomputable def orSeriesWitness (hk : 3 ≤ k) :
    SeriesWitness (orGateCover (negatorCover_negIface hk)) (orSeriesCount k) :=
  (orExactPairs (negatorCover_negIface hk)).seriesWitness (orLocalSeriesWitness hk)

end KempeClawFreeProofs.Adding

namespace KempeClawFreeProofs.Protected.Adding

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Kempe KempeClawFreeProofs.Adding KempeClawFreeProofs.Glue
  KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open scoped Classical

variable {k : ℕ}

noncomputable def andLocalSeriesWitness (hk : 3 ≤ k) :
    ∀ i, SeriesWitness (andCovers hk (negatorCover hk) i) (andLocalSeriesCount k i)
  | .inl _ => negatorSeriesWitness hk
  | .inr _ => starSeriesWitness hk

/-- The series structures of the two negators and of the three stars give the series structure of
the cover of the AND gate. -/
noncomputable def andSeriesWitness (hk : 3 ≤ k) :
    SeriesWitness (andGateCover (negatorCover_negIface hk)) (andSeriesCount k) :=
  (andExactPairs (negatorCover_negIface hk)).seriesWitness (andLocalSeriesWitness hk)

noncomputable def gateSeriesWitness (hk : 3 ≤ k) :
    ∀ t, SeriesWitness (gateCover (negatorCover_negIface hk) t) (gateSeriesCount k t)
  | .and => andSeriesWitness hk
  | .or => orSeriesWitness hk

noncomputable def networkLocalSeriesWitness (I : Network.Input) (hk : 3 ≤ k) :
    ∀ i, SeriesWitness (netCovers I (negatorCover_negIface hk) i)
      (networkLocalSeriesCount I k i)
  | .inl (.inl z) => gateSeriesWitness hk (I.X.vertexType z)
  | .inl (.inr _) => triangleSeriesWitness hk
  | .inr _ => negatorSeriesWitness hk

/-- The series structure of the cover of the network, with the counts `seriesCount`. -/
noncomputable def seriesWitness (I : Network.Input) (hk : 3 ≤ k) :
    SeriesWitness (cover I hk) (seriesCount I k) :=
  (networkExactPairs I (negatorCover_negIface hk)).seriesWitness
    (networkLocalSeriesWitness I hk)

/-- Read through the series structure, the lift of a coloring by the cover is `seriesLift`. -/
theorem lift_eq_seriesLift (I : Network.Input) (hk : 3 ≤ k)
    (c : (I.network (le_refl 3)).Edge → Fin 3)
    (e : (SeriesExpansion (I.network (le_refl 3)) (seriesCount I k)).Edge) :
    (cover I hk).lift hk c ((seriesWitness I hk).iso.edgeEquiv e).val =
      (SeriesExpansion.seriesLift c e).castLE hk :=
  (seriesWitness I hk).lift_eq_seriesLift hk c e

/-- Read through the series structure, `hat` is the `seriesLift` of the canonical coloring with
three colors. -/
theorem hat_eq_seriesLift (I : Network.Input) (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (e : (SeriesExpansion (I.network (le_refl 3)) (seriesCount I k)).Edge) :
    hat I hk τ x ((seriesWitness I hk).iso.edgeEquiv e).val =
      (SeriesExpansion.seriesLift (Three.canonical I (le_refl 3) τ x) e).castLE hk :=
  lift_eq_seriesLift I hk _ e

/-- The lift of a chain of the network for three colors is one chain of the network for `k`
colors. -/
theorem isChain_liftChain (I : Network.Input) (hk : 3 ≤ k)
    {c : (I.network (le_refl 3)).Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {Y : Set (I.network (le_refl 3)).Edge} (hY : IsChain c a b Y) :
    IsChain ((cover I hk).lift hk c) (a.castLE hk) (b.castLE hk)
      ((cover I hk).liftChain hk c a b Y) :=
  (seriesWitness I hk).isChain_liftChain hk hab hY

/-- Every other chain for these two colors is the pair of parallel edges of exactly one digon. -/
theorem chain_classification (I : Network.Input) (hk : 3 ≤ k)
    {c : (I.network (le_refl 3)).Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {S : Set (I.network hk).Edge}
    (hS : IsChain ((cover I hk).lift hk c) (a.castLE hk) (b.castLE hk) S) :
    (∃ Y, IsChain c a b Y ∧ S = (cover I hk).liftChain hk c a b Y) ∨
      ∃! d : SeriesExpansion.Digon (I.network (le_refl 3)) (seriesCount I k),
        ¬ (c d.1 = a ∨ c d.1 = b) ∧ S = (seriesWitness I hk).parallelPair d :=
  (seriesWitness I hk).chain_classification hk hab hS

/-- The chain classification for the canonical colorings `hat`. -/
theorem hat_chain_classification (I : Network.Input) (hk : 3 ≤ k)
    (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    {a b : Fin 3} (hab : a ≠ b) {S : Set (I.network hk).Edge}
    (hS : IsChain (hat I hk τ x) (a.castLE hk) (b.castLE hk) S) :
    (∃ Y, IsChain (Three.canonical I (le_refl 3) τ x) a b Y ∧
      S = (cover I hk).liftChain hk (Three.canonical I (le_refl 3) τ x) a b Y) ∨
      ∃! d : SeriesExpansion.Digon (I.network (le_refl 3)) (seriesCount I k),
        ¬ (Three.canonical I (le_refl 3) τ x d.1 = a ∨
          Three.canonical I (le_refl 3) τ x d.1 = b) ∧
        S = (seriesWitness I hk).parallelPair d :=
  chain_classification I hk hab hS

/-- The two parallel edges of a digon that is given by its place inside a component of the
network. -/
noncomputable def physicalParallelPair (I : Network.Input) (hk : 3 ≤ k)
    (d : PhysicalDigon I k) : Set (I.network hk).Edge :=
  (seriesWitness I hk).parallelPair (physicalDigonEquiv I k d)

theorem physicalParallelPair_injective (I : Network.Input) (hk : 3 ≤ k) :
    Function.Injective (physicalParallelPair I hk) :=
  (seriesWitness I hk).parallelPair_injective.comp (physicalDigonEquiv I k).injective

/-- The two parallel edges of a digon are distinct. -/
theorem physicalParallelPair_ncard (I : Network.Input) (hk : 3 ≤ k)
    (d : PhysicalDigon I k) : (physicalParallelPair I hk d).ncard = 2 := by
  rw [physicalParallelPair, (seriesWitness I hk).parallelPair_eq]
  exact Set.ncard_pair ((seriesWitness I hk).parallelPair_ne _)

/-- The same classification, with the digons given by their places inside the components. -/
theorem chain_classification_physical (I : Network.Input) (hk : 3 ≤ k)
    {c : (I.network (le_refl 3)).Edge → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    {S : Set (I.network hk).Edge}
    (hS : IsChain ((cover I hk).lift hk c) (a.castLE hk) (b.castLE hk) S) :
    (∃ Y, IsChain c a b Y ∧ S = (cover I hk).liftChain hk c a b Y) ∨
      ∃! d : PhysicalDigon I k,
        ¬ (c (physicalDigonEquiv I k d).1 = a ∨ c (physicalDigonEquiv I k d).1 = b) ∧
        S = physicalParallelPair I hk d := by
  rcases chain_classification I hk hab hS with h | ⟨d, hd, hu⟩
  · exact Or.inl h
  · refine Or.inr ⟨(physicalDigonEquiv I k).symm d, ?_, ?_⟩
    · simpa only [physicalParallelPair, Equiv.apply_symm_apply] using hd
    · intro d' hd'
      apply (physicalDigonEquiv I k).injective
      rw [Equiv.apply_symm_apply]
      exact hu _ hd'

end KempeClawFreeProofs.Protected.Adding
