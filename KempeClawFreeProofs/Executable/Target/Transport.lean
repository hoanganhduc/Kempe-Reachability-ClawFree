import KempeClawFreeProofs.Executable.Target.ClosureInterface
import KempeClawFreeProofs.IsoMoves

namespace KempeClawFreeProofs.Executable.Target.Transport

open KempeClawFree.Multipoles KempeClawFree.KempeChanges
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
open KempeClawFreeProofs.Executable.Target.ClosureInterface

variable {F F' : Multipole} {k : Nat} (θ : Iso F F')

theorem proper {c : F'.Edge → Fin k} (hc : F'.IsColouring k c) :
    F.IsColouring k (θ.restrict c) :=
  Embedding.isColouring_restrict θ.toEmbedding hc

theorem move {c d : F'.Edge → Fin k} (h : IsMove c d) :
    IsMove (θ.restrict c) (θ.restrict d) := by
  obtain ⟨a, b, S, hab, hS, rfl⟩ := h
  exact ⟨a, b, θ.edgeEquiv ⁻¹' S, hab,
    (IsoMoves.isChain_restrict_iff θ c a b S).2 hS,
    (IsoMoves.swapOn_restrict θ c a b S).symm⟩

theorem moveEquiv {c d : F'.Edge → Fin k} (h : MoveEquiv c d) :
    MoveEquiv (θ.restrict c) (θ.restrict d) := by
  exact h.lift θ.restrict (fun _ _ h => move θ h)

theorem pChain {c d : F'.Edge → Fin k} (h : PChain F' k c d) :
    PChain F k (θ.restrict c) (θ.restrict d) := by
  apply h.lift θ.restrict
  rintro c d ⟨a, b, hab, hc, hd, hP⟩
  exact ⟨a, b, hab, proper θ hc, proper θ hd,
    Embedding.pRelated_restrict θ.toEmbedding hP⟩

@[simp] theorem inverse_restrict (c : F'.Edge → Fin k) :
    θ.symm.restrict (θ.restrict c) = c :=
  funext fun e => congrArg c (θ.edgeEquiv.apply_symm_apply e)

def simulation {State : Type} {Reach : State → State → Prop}
    (S : Simulation F' k State Reach) : Simulation F k State Reach where
  encode x := θ.restrict (S.encode x)
  proper x := proper θ (S.proper x)
  forward h := moveEquiv θ (S.forward h)
  reflect x y h := S.reflect x y (by
    have hp := pChain θ.symm h
    simpa only [inverse_restrict] using hp)

@[simp] theorem simulation_encode {State : Type} {Reach : State → State → Prop}
    (S : Simulation F' k State Reach) (x : State) :
    (simulation θ S).encode x = θ.restrict (S.encode x) := rfl

include θ in
theorem loopless (h : F'.Loopless) : F.Loopless := by
  intro e v he
  have hnot : ¬F'.IsDangling (θ.edgeEquiv e) := by
    intro hd
    have hd' := (θ.isDangling_iff e).2 hd
    simp [Multipole.IsDangling, he] at hd'
  cases hp : F'.ends (θ.edgeEquiv e) with
  | mk u o =>
    cases o with
    | none => exact hnot (by simp [Multipole.IsDangling, hp])
    | some w =>
      have ends_eq (z : F'.Vertex) (hz : F'.Incident z (θ.edgeEquiv e)) :
          z = θ.vertexEquiv v := by
        have hi : F.Incident (θ.vertexEquiv.symm z) e :=
          (θ.incident_iff _ e).2 (by simpa using hz)
        have hv : v = θ.vertexEquiv.symm z := by
          simpa [Multipole.Incident, he] using hi
        simpa using (congrArg θ.vertexEquiv hv).symm
      have hu := ends_eq u (by simp [Multipole.Incident, hp])
      have hw := ends_eq w (by simp [Multipole.Incident, hp])
      exact h (θ.edgeEquiv e) (θ.vertexEquiv v) (by simpa [hu, hw] using hp)

include θ in
theorem degree (h : F'.IsOfDegree k) : F.IsOfDegree k := by
  refine ⟨loopless θ h.1, fun v => ?_⟩
  rw [← Embedding.card_incident θ.toEmbedding v]
  exact h.2 (θ.vertexEquiv v)

def adjIso : adjGraph F ≃g adjGraph F' where
  toEquiv := θ.vertexEquiv
  map_rel_iff' := by
    intro v w
    simp only [adjGraph_adj, θ.vertexEquiv.injective.ne_iff]
    rw [θ.edgeEquiv.surjective.exists]
    simp only [← θ.incident_iff]

include θ in
theorem connected (h : Connected F') : Connected F :=
  (adjIso θ).connected_iff.mpr h

include θ in
theorem dangling (h : ∃ e, F'.IsDangling e) : ∃ e, F.IsDangling e := by
  obtain ⟨e, he⟩ := h
  exact ⟨θ.edgeEquiv.symm e, (θ.isDangling_iff _).2 (by simpa using he)⟩

end KempeClawFreeProofs.Executable.Target.Transport
