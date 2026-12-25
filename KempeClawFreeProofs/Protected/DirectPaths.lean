import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Protected.DirectPathModel
import KempeClawFreeProofs.Protected.DirectChecks.Or001_011
import KempeClawFreeProofs.Protected.DirectChecks.Or011_010
import KempeClawFreeProofs.Protected.DirectChecks.Or010_110
import KempeClawFreeProofs.Protected.DirectChecks.Or110_100
import KempeClawFreeProofs.Protected.DirectChecks.And011_111
import KempeClawFreeProofs.Protected.DirectChecks.And100_110
import KempeClawFreeProofs.Protected.DirectChecks.And101_111
import KempeClawFreeProofs.Protected.DirectChecks.And100_101
import KempeClawFreeProofs.Protected.DirectChecks.And110_111

namespace KempeClawFreeProofs.Protected.DirectPaths

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFree.InvertingComponent
  KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Protected.Gates KempeClawFreeProofs.Protected.Three
  KempeClawFreeProofs.Protected.ChainTools
open KempeClawFreeProofs.Source (Slot State)

/-- The finite checks of the nine transitions, in both directions. -/
theorem checked (r : Transition) (rev : Bool) : Certificate r rev := by
  cases r
  · exact Cert.checked_or001_011 rev
  · exact Cert.checked_or011_010 rev
  · exact Cert.checked_or010_110 rev
  · exact Cert.checked_or110_100 rev
  · exact Cert.checked_and011_111 rev
  · exact Cert.checked_and100_110 rev
  · exact Cert.checked_and101_111 rev
  · exact Cert.checked_and100_101 rev
  · exact Cert.checked_and110_111 rev


theorem checked_chain (r : Transition) (rev : Bool) :
    IsChain (cSigma r.kind (r.source rev)) r.leftColour r.rightColour
      (difference (cSigma r.kind (r.source rev)) (cSigma r.kind (r.target rev))) := by
  have cert := checked r rev
  have hc := cSigma_proper r.kind (r.source rev) cert.before_allowed
  have hd := cSigma_proper r.kind (r.target rev) cert.after_allowed
  apply KempeClawFreeProofs.Cut.isChain_of_isClosed (difference_closed hc hd cert.related)
    (e₀ := cSlot r.kind r.slot true)
  · exact (cert.support _).2 List.mem_cons_self
  · intro e he
    exact reachable_of_follows cert.follows ((cert.support e).1 he)


theorem preimage_difference (t : VertexType) (β β' : State) :
    (cGateIso t).edgeEquiv ⁻¹' difference (sigma (le_refl 3) t β) (sigma (le_refl 3) t β') =
      difference (cSigma t β) (cSigma t β') := by
  ext e
  change (sigma (le_refl 3) t β ((cGateIso t).edgeEquiv e) ≠
    sigma (le_refl 3) t β' ((cGateIso t).edgeEquiv e)) ↔ _
  rw [cSigma_apply, cSigma_apply]
  rfl


/-- The edges that change in a transition form one chain of the gate. -/
theorem gate_chain (r : Transition) (rev : Bool) :
    IsChain (sigma (le_refl 3) r.kind (r.source rev)) r.leftColour r.rightColour
      (difference (sigma (le_refl 3) r.kind (r.source rev)) (sigma (le_refl 3) r.kind (r.target rev))) := by
  apply (KempeClawFreeProofs.IsoMoves.isChain_restrict_iff (cGateIso r.kind)
    (sigma (le_refl 3) r.kind (r.source rev)) r.leftColour r.rightColour _).1
  rw [cSigma_restrict, preimage_difference]
  exact checked_chain r rev


theorem gate_related (r : Transition) (rev : Bool) :
    PRelated r.leftColour r.rightColour (sigma (le_refl 3) r.kind (r.source rev))
      (sigma (le_refl 3) r.kind (r.target rev)) := by
  intro e
  obtain ⟨e, rfl⟩ := (cGateIso r.kind).edgeEquiv.surjective e
  simpa only [cSigma_apply] using (checked r rev).related e


theorem gate_slots (r : Transition) (rev : Bool) (j : Slot) (b : Bool) :
    slot (le_refl 3) r.kind j b ∈
      difference (sigma (le_refl 3) r.kind (r.source rev)) (sigma (le_refl 3) r.kind (r.target rev)) ↔
        j = r.slot ∧ b = true := by
  rw [← cSlot_apply]
  change (sigma (le_refl 3) r.kind (r.source rev) ((cGateIso r.kind).edgeEquiv (cSlot r.kind j b)) ≠
    sigma (le_refl 3) r.kind (r.target rev) ((cGateIso r.kind).edgeEquiv (cSlot r.kind j b))) ↔ _
  rw [cSigma_apply, cSigma_apply, (checked r rev).support]
  exact (checked r rev).slots j b



theorem exhaustive_vectors (t : VertexType) (s : Slot)
    (b0 b1 b2 c0 c1 c2 : Bool)
    (h : IsTransition t s ![b0,b1,b2] ![c0,c1,c2]) :
    ∃ r : Transition, ∃ rev : Bool, r.kind = t ∧ r.slot = s ∧
      r.source rev = ![b0,b1,b2] ∧ r.target rev = ![c0,c1,c2] := by
  cases t <;> fin_cases s <;> cases b0 <;> cases b1 <;> cases b2 <;>
    cases c0 <;> cases c1 <;> cases c2 <;> revert h <;> decide


theorem exhaustive (t : VertexType) (s : Slot) (β β' : State)
    (h : IsTransition t s β β') :
    ∃ r : Transition, ∃ rev : Bool, r.kind = t ∧ r.slot = s ∧
      r.source rev = β ∧ r.target rev = β' := by
  have hb : ![β 0,β 1,β 2] = β := funext (KempeClawFreeProofs.Three.vec_apply β)
  have hc : ![β' 0,β' 1,β' 2] = β' := funext (KempeClawFreeProofs.Three.vec_apply β')
  have hvec : IsTransition t s ![β 0,β 1,β 2] ![β' 0,β' 1,β' 2] := by
    simpa only [hb, hc] using h
  simpa only [hb, hc] using exhaustive_vectors t s (β 0) (β 1) (β 2)
    (β' 0) (β' 1) (β' 2) hvec


export KempeClawFree.CanonicalColourings.Protected.DirectPaths (GateRoute)
namespace GateRoute
export KempeClawFree.CanonicalColourings.Protected.DirectPaths.GateRoute (casesOn chain mk rec recOn related slots)
end GateRoute

/-- Every one-bit transition admitted by the globally protected source has one bare-gate chain. -/
theorem gateRoute_of_transition (t : VertexType) (s : Slot) (β β' : State)
    (h : IsTransition t s β β') : GateRoute t s β β' := by
  obtain ⟨r, rev, rfl, rfl, rfl, rfl⟩ := exhaustive t s β β' h
  exact ⟨gate_related r rev, gate_chain r rev, gate_slots r rev⟩


end KempeClawFreeProofs.Protected.DirectPaths

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Protected.DirectPaths
export KempeClawFreeProofs.Protected.DirectPaths (checked checked_chain preimage_difference gate_chain gate_related gate_slots exhaustive_vectors exhaustive gateRoute_of_transition)
end KempeClawFree.CanonicalColourings.Protected.DirectPaths
