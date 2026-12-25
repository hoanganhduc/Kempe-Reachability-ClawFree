import KempeClawFreeProofs.Protected.Source.Reach

/-! # Every Order of Independent Source Reversals -/

namespace KempeClawFreeProofs.Protected.Source.Graph

variable (X : KempeClawFreeProofs.Protected.Source.Graph)

/-- A prefix of any prescribed order gives a legal intermediate orientation. -/
theorem mix_list_prefix_isLegal (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (order : List X.E) (n : ℕ) :
    X.IsLegal (X.mix x.1 y.1 (order.take n).toFinset) := by
  classical
  exact X.mix_isLegal x y h _

/-- Every prescribed prefix is reachable, even when the list repeats an edge. -/
theorem reachable_list_prefix (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (order : List X.E) (n : ℕ) :
    X.Reachable x (X.mixedConfiguration x y h (order.take n).toFinset) := by
  classical
  exact X.reachable_mix x y h _

/-- Appending one changed edge not already processed performs exactly that reversal. -/
theorem mixedConfiguration_append_step (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (processed : List X.E) (e : X.E)
    (he : e ∉ processed) (hne : x.1 e ≠ y.1 e) :
    X.IsLegalReversal (X.mixedConfiguration x y h processed.toFinset)
      (X.mixedConfiguration x y h (processed ++ [e]).toFinset) := by
  classical
  refine ⟨e, ?_, ?_⟩
  · change X.mix x.1 y.1 (processed ++ [e]).toFinset e =
      !(X.mix x.1 y.1 processed.toFinset e)
    simp only [mix, List.mem_toFinset, List.mem_append, List.mem_singleton,
      or_true, ite_true, he, ite_false]
    cases hx : x.1 e <;> cases hy : y.1 e <;> simp_all
  · intro f hfe
    change X.mix x.1 y.1 (processed ++ [e]).toFinset f =
      X.mix x.1 y.1 processed.toFinset f
    simp [mix, hfe]

/-- Consecutive prefixes of any nonrepeating order of changed edges are legal reversals. -/
theorem mixedConfiguration_prefix_step (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (order : List X.E) (hnodup : order.Nodup)
    (hchanged : ∀ e ∈ order, x.1 e ≠ y.1 e) (i : Fin order.length) :
    X.IsLegalReversal (X.mixedConfiguration x y h (order.take i.val).toFinset)
      (X.mixedConfiguration x y h (order.take (i.val + 1)).toFinset) := by
  classical
  rw [List.take_succ_eq_append_getElem i.2]
  apply KempeClawFreeProofs.Protected.Source.Graph.mixedConfiguration_append_step X x y h (order.take i.val) order[i.val]
  · intro he
    obtain ⟨j, hj, heq⟩ := List.mem_take_iff_getElem.1 he
    have hji : j = i.val := (List.Nodup.getElem_inj hnodup).1 heq
    omega
  · exact hchanged _ (List.getElem_mem i.2)

/-- Processing a list containing every difference reaches the specified endpoint. -/
theorem mixedConfiguration_list_eq (x y : X.LegalConfiguration)
    (h : X.LocalChangeUnique x.1 y.1) (order : List X.E)
    (hcover : ∀ e, x.1 e ≠ y.1 e → e ∈ order) :
    X.mixedConfiguration x y h order.toFinset = y := by
  classical
  apply Subtype.ext
  funext e
  by_cases he : e ∈ order
  · simp [mixedConfiguration, mix, he]
  · have heq : x.1 e = y.1 e := by
      by_contra hne
      exact he (hcover e hne)
    simp [mixedConfiguration, mix, he, heq]

end KempeClawFreeProofs.Protected.Source.Graph

namespace KempeClawFree.ProtectedSource.Graph
export KempeClawFreeProofs.Protected.Source.Graph
  (mix_list_prefix_isLegal reachable_list_prefix mixedConfiguration_append_step
    mixedConfiguration_prefix_step mixedConfiguration_list_eq)
end KempeClawFree.ProtectedSource.Graph
