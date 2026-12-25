import KempeClawFreeProofs.Executable.Target.Blocks
import KempeClawFreeProofs.Executable.Target.Transport

namespace KempeClawFreeProofs.Executable.Target.BlocksIso

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole
open KempeClawFree.RegularBlocks.Blocks

variable {F F' : Multipole} {k : Nat} (θ : Iso F F')
  (num : (v : F.Vertex) → Fin k ≃ {e // F.Incident v e})

def incidentEquiv (v : F'.Vertex) :
    {e // F.Incident (θ.vertexEquiv.symm v) e} ≃ {e // F'.Incident v e} where
  toFun e := ⟨θ.edgeEquiv e.val, by
    simpa only [Equiv.apply_symm_apply] using (θ.incident_iff _ _).mp e.property⟩
  invFun e := ⟨θ.edgeEquiv.symm e.val, by
    apply (θ.incident_iff _ _).mpr
    simpa only [Equiv.apply_symm_apply] using e.property⟩
  left_inv e := Subtype.ext (θ.edgeEquiv.symm_apply_apply e.val)
  right_inv e := Subtype.ext (θ.edgeEquiv.apply_symm_apply e.val)

def numbering (v : F'.Vertex) : Fin k ≃ {e // F'.Incident v e} :=
  (num (θ.vertexEquiv.symm v)).trans (incidentEquiv θ v)

@[simp] theorem numbering_apply (v : F.Vertex) (i : Fin k) :
    (numbering θ num (θ.vertexEquiv v) i).val = θ.edgeEquiv (num v i).val := by
  change θ.edgeEquiv (num (θ.vertexEquiv.symm (θ.vertexEquiv v)) i).val = _
  exact congrArg (fun w => θ.edgeEquiv (num w i).val) (θ.vertexEquiv.symm_apply_apply v)

def graphIso : blocks F num ≃g blocks F' (numbering θ num) where
  toEquiv := Equiv.prodCongr θ.vertexEquiv (Equiv.refl _)
  map_rel_iff' := by
    rintro ⟨v,i | j⟩ ⟨w,i' | j'⟩
    · change (θ.vertexEquiv v ≠ θ.vertexEquiv w ∧
        (numbering θ num (θ.vertexEquiv v) i).val =
          (numbering θ num (θ.vertexEquiv w) i').val) ↔ _
      rw [numbering_apply, numbering_apply]
      exact and_congr θ.vertexEquiv.injective.ne_iff θ.edgeEquiv.injective.eq_iff
    · exact θ.vertexEquiv.injective.eq_iff
    · exact θ.vertexEquiv.injective.eq_iff
    · exact Iff.rfl

@[simp] theorem graphIso_apply (v : F.Vertex) (i : Fin k ⊕ Fin (k-1)) :
    graphIso θ num (v,i) = (θ.vertexEquiv v,i) := rfl

theorem liftPair_eq (c : F'.Edge → Fin k) (x y : Vertex F k) :
    liftPair num (θ.restrict c) x y =
      liftPair (numbering θ num) c (graphIso θ num x) (graphIso θ num y) := by
  classical
  rcases x with ⟨v,i | j⟩ <;> rcases y with ⟨w,i' | j'⟩
  · change (if (num v i).val = (num w i').val then c (θ.edgeEquiv (num v i).val) else _) = _
    simp only [graphIso_apply, liftPair,
      numbering_apply, θ.edgeEquiv.injective.eq_iff]
  · change c (θ.edgeEquiv (num v (residue i j')).val) = _
    simp [graphIso, liftPair]
  · change c (θ.edgeEquiv (num w (residue i' j)).val) = _
    simp [graphIso, liftPair]
  · rfl

theorem liftSym_eq (c : F'.Edge → Fin k) (e : (blocks F num).edgeSet) :
    liftSym num (θ.restrict c) e.val =
      liftSym (numbering θ num) c ((graphIso θ num).mapEdgeSet e).val := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | mk x y => exact liftPair_eq θ num c x y

end KempeClawFreeProofs.Executable.Target.BlocksIso
