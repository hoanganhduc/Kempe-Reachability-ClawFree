import KempeClawFree.Executable

namespace KempeClawFreeProofs.Executable.GraphData
open KempeClawFree.Executable
open KempeClawFree.Executable.GraphData
open SimpleGraph

def edgeMap (X : GraphData) (h : X.Simple) (e : Fin X.m) :
    X.graph.edgeSet :=
  ⟨X.edgeSymm e, (X.graph.mem_edgeSet).mpr
    ⟨h.1 e, e, Or.inl rfl⟩⟩

theorem edgeMap_injective (X : GraphData) (h : X.Simple) :
    Function.Injective (edgeMap X h) := by
  intro e f hef
  exact h.2 (congrArg Subtype.val hef)

theorem edgeMap_surjective (X : GraphData) (h : X.Simple) :
    Function.Surjective (edgeMap X h) := by
  rintro ⟨z, hz⟩
  induction z using Sym2.ind with
  | mk u v =>
    obtain ⟨hne, e, he | he⟩ := (X.graph.mem_edgeSet).mp hz
    · refine ⟨e, Subtype.ext ?_⟩
      change X.edgeSymm e = s(u, v)
      simp [edgeSymm, he]
    · refine ⟨e, Subtype.ext ?_⟩
      change X.edgeSymm e = s(u, v)
      simp [edgeSymm, he, Sym2.eq_swap]

noncomputable def edgeEquiv (X : GraphData) (h : X.Simple) :
    Fin X.m ≃ X.graph.edgeSet :=
  Equiv.ofBijective (edgeMap X h) ⟨edgeMap_injective X h, edgeMap_surjective X h⟩

theorem edgeEquiv_apply (X : GraphData) (h : X.Simple) (e : Fin X.m) :
    edgeEquiv X h e = edgeMap X h e := rfl

@[simp] theorem edgeEquiv_symm_ends (X : GraphData) (h : X.Simple)
    (e : X.graph.edgeSet) : X.edgeSymm ((edgeEquiv X h).symm e) = e.val :=
  congrArg Subtype.val ((edgeEquiv X h).apply_symm_apply e)


end KempeClawFreeProofs.Executable.GraphData
