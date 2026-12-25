import KempeClawFreeProofs.Protected.Source

/-! # Serializing Independent Changes of Source Incidences -/

namespace KempeClawFreeProofs.Protected.Source.Graph

open KempeClawFreeProofs.Source (Slot State IsLegalState)

variable (X : KempeClawFreeProofs.Protected.Source.Graph)

theorem localState_eq_iff (x y : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j = X.localState y v j ↔ x (X.edgeAt v j) = y (X.edgeAt v j) := by
  unfold localState
  cases x (X.edgeAt v j) <;> cases y (X.edgeAt v j) <;> cases X.endAt v j <;> decide

theorem localState_ne_iff (x y : X.Orientation) (v : X.V) (j : Slot) :
    X.localState x v j ≠ X.localState y v j ↔ x (X.edgeAt v j) ≠ y (X.edgeAt v j) :=
  not_congr (X.localState_eq_iff x y v j)

theorem orientation_ext {x y : X.Orientation}
    (h : ∀ v j, X.localState x v j = X.localState y v j) : x = y := by
  funext e
  have he := (X.localState_eq_iff x y (X.endV e false) (X.endSlot e false)).1
    (h (X.endV e false) (X.endSlot e false))
  simpa using he

theorem localState_eq_of_edge_eq {x y : X.Orientation} (v : X.V)
    (h : ∀ j, x (X.edgeAt v j) = y (X.edgeAt v j)) :
    X.localState x v = X.localState y v :=
  funext fun j => (X.localState_eq_iff x y v j).2 (h j)

/- Every changed slot at a vertex is the same slot. -/
export KempeClawFree.ProtectedSource.Graph (LocalChangeUnique)

export KempeClawFree.ProtectedSource.Graph (mix)

theorem mix_localState_eq (x y : X.Orientation) (h : X.LocalChangeUnique x y)
    (S : Finset X.E) (v : X.V) :
    X.localState (X.mix x y S) v = X.localState x v ∨
      X.localState (X.mix x y S) v = X.localState y v := by
  classical
  by_cases hex : ∃ j, x (X.edgeAt v j) ≠ y (X.edgeAt v j) ∧ X.edgeAt v j ∈ S
  · obtain ⟨j₀, hj₀, hj₀S⟩ := hex
    right
    apply X.localState_eq_of_edge_eq
    intro j
    by_cases he : X.edgeAt v j ∈ S
    · simp [mix, he]
    · have hsame : x (X.edgeAt v j) = y (X.edgeAt v j) := by
        by_contra hne
        have hj : j = j₀ := h v j j₀
          ((X.localState_ne_iff x y v j).2 hne)
          ((X.localState_ne_iff x y v j₀).2 hj₀)
        exact he (hj ▸ hj₀S)
      simp [mix, he, hsame]
  · left
    apply X.localState_eq_of_edge_eq
    intro j
    by_cases he : X.edgeAt v j ∈ S
    · have hsame : x (X.edgeAt v j) = y (X.edgeAt v j) := by
        by_contra hne
        exact hex ⟨j, hne, he⟩
      simp [mix, he, hsame]
    · simp [mix, he]

theorem mix_isLegal (x y : X.LegalConfiguration) (h : X.LocalChangeUnique x.1 y.1)
    (S : Finset X.E) : X.IsLegal (X.mix x.1 y.1 S) := by
  intro v
  rcases X.mix_localState_eq x.1 y.1 h S v with hv | hv
  · rw [hv]
    exact x.2 v
  · rw [hv]
    exact y.2 v

export KempeClawFree.ProtectedSource.Graph (mixedConfiguration)

theorem reachable_mix (x y : X.LegalConfiguration) (h : X.LocalChangeUnique x.1 y.1)
    (S : Finset X.E) : X.Reachable x (X.mixedConfiguration x y h S) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have heq : X.mixedConfiguration x y h ∅ = x := by
      apply Subtype.ext
      funext e
      simp [mixedConfiguration, mix]
    rw [heq]
    exact Relation.ReflTransGen.refl
  | @insert e S heS ih =>
    by_cases hsame : y.1 e = x.1 e
    · have heq : X.mixedConfiguration x y h (insert e S) =
          X.mixedConfiguration x y h S := by
        apply Subtype.ext
        funext f
        by_cases hfe : f = e
        · subst f
          simp [mixedConfiguration, mix, heS, hsame]
        · simp [mixedConfiguration, mix, hfe]
      rw [heq]
      exact ih
    · apply Relation.ReflTransGen.tail ih
      refine ⟨e, ?_, ?_⟩
      · change X.mix x.1 y.1 (insert e S) e = !(X.mix x.1 y.1 S e)
        simp only [mix, Finset.mem_insert_self, ite_true, heS, ite_false]
        cases hx : x.1 e <;> cases hy : y.1 e <;> simp_all
      · intro f hfe
        change X.mix x.1 y.1 (insert e S) f = X.mix x.1 y.1 S f
        simp [mix, hfe]

/-- The matching serialization argument, independent of target colorings. -/
theorem reachable_of_local_change_unique (x y : X.LegalConfiguration)
    (h : ∀ v j l, X.localState x.1 v j ≠ X.localState y.1 v j →
      X.localState x.1 v l ≠ X.localState y.1 v l → j = l) : X.Reachable x y := by
  have hr := reachable_mix X x y h Finset.univ
  have heq : X.mixedConfiguration x y h Finset.univ = y := by
    apply Subtype.ext
    funext e
    simp [mixedConfiguration, mix]
  rwa [heq] at hr

end KempeClawFreeProofs.Protected.Source.Graph

namespace KempeClawFree.ProtectedSource.Graph
export KempeClawFreeProofs.Protected.Source.Graph
  (reachable_mix reachable_of_local_change_unique)
end KempeClawFree.ProtectedSource.Graph
