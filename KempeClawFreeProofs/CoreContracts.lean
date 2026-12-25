import KempeClawFreeProofs.Protected.GateResidual
import KempeClawFreeProofs.Protected.ReachOrder
import KempeClawFreeProofs.Protected.Simulation
import KempeClawFreeProofs.Three.W3TopologyExports

/-! The order of the reversals in Lemma 3.11 (`lem:reflection`) of the paper. -/

namespace KempeClawFreeProofs.CoreContracts

/--
Proves part of Lemma 3.11 (`lem:reflection`) of the paper.
If two legal configurations differ in at most one slot at every vertex (in a loopless graph: if no
two edges on which they differ share an end), then taking the second configuration on a
prefix of any list of edges and the first one elsewhere gives a legal configuration.
-/
theorem NetworkProjection.every_order_prefix_legal :
  ∀ (X : KempeClawFree.ProtectedSource.Graph) (x y : X.LegalConfiguration),
    X.LocalChangeUnique ↑x ↑y →
      ∀ (order : List.{0} X.E) (n : ℕ), X.IsLegal (X.mix (↑x) (↑y) (List.toFinset.{0} (List.take.{0} n order))) :=
  @KempeClawFreeProofs.Protected.Source.Graph.mix_list_prefix_isLegal

end KempeClawFreeProofs.CoreContracts

namespace KempeClawFreeProofs.CoreContracts.NetworkProjection
open KempeClawFree.ProtectedNetworks.Protected.Network
open KempeClawFree.NetworkProjection.Protected.Projection
open KempeClawFree.MultipoleOperations.Multipole

/--
Proves part of Lemma 3.11 (`lem:reflection`) of the paper.
Let `c` and `c'` be proper colorings of the network such that `c'` arises from `c` by exchanging two
colors on some edges. No two edges of the source graph that the projections of `c` and `c'` direct
differently share an end. Reversing these edges one at a time, in any order, goes from the first
projection to the second through legal reversals, so the second projection is reachable from the
first.
-/
theorem pair_related_reflection :
  ∀ {k : ℕ} (hk : 3 ≤ k) (I : Input)
    (c c' : (I.network hk).Edge → Fin k) (a b : Fin k),
    a ≠ b → (I.network hk).IsColouring k c → (I.network hk).IsColouring k c' →
    PRelated a b c c' →
    ∃ x y : I.X.LegalConfiguration,
      x.1 = project hk I c ∧ y.1 = project hk I c' ∧
      ∃ h : I.X.LocalChangeUnique x.1 y.1,
        I.X.Reachable x y ∧
        ∀ order : List I.X.E, order.Nodup →
          (∀ e ∈ order, x.1 e ≠ y.1 e) →
          (∀ e, x.1 e ≠ y.1 e → e ∈ order) →
          (∀ i : Fin order.length,
            I.X.IsLegalReversal
              (I.X.mixedConfiguration x y h (order.take i.val).toFinset)
              (I.X.mixedConfiguration x y h (order.take (i.val + 1)).toFinset)) ∧
          I.X.mixedConfiguration x y h order.toFinset = y :=
  by
    intro k hk I c c' a b hab hc hc' hcc'
    let x : I.X.LegalConfiguration :=
      ⟨project hk I c, KempeClawFreeProofs.Protected.Projection.project_isLegal hk I c hc⟩
    let y : I.X.LegalConfiguration :=
      ⟨project hk I c', KempeClawFreeProofs.Protected.Projection.project_isLegal hk I c' hc'⟩
    have h : I.X.LocalChangeUnique x.1 y.1 := by
      intro z j j' hj hj'
      change I.X.localState (project hk I c) z j ≠ I.X.localState (project hk I c') z j at hj
      change I.X.localState (project hk I c) z j' ≠ I.X.localState (project hk I c') z j' at hj'
      rw [KempeClawFreeProofs.Protected.Projection.localState_project_eq hk I c hc,
        KempeClawFreeProofs.Protected.Projection.localState_project_eq hk I c' hc'] at hj hj'
      exact KempeClawFreeProofs.Protected.Projection.slotBit_change_unique
        hk I a b hab c c' hc hc' hcc' z hj hj'
    refine ⟨x, y, rfl, rfl, h, ?_, ?_⟩
    · exact KempeClawFreeProofs.Protected.Projection.reachable_project_step hk I c c' a b hab hc hc' hcc'
    · intro order hnodup hchanged hcover
      exact ⟨fun i => KempeClawFreeProofs.Protected.Source.Graph.mixedConfiguration_prefix_step
        I.X x y h order hnodup hchanged i,
        KempeClawFreeProofs.Protected.Source.Graph.mixedConfiguration_list_eq I.X x y h order hcover⟩

end KempeClawFreeProofs.CoreContracts.NetworkProjection
