import KempeClawFreeProofs.Protected.Source

/-! # Reachability-Preserving Source Maps -/

namespace KempeClawFreeProofs.Protected.Source

/- Explicit maps and elementary simulation proofs for a source preprocessing step. -/
export KempeClawFree.ProtectedSource (Reduction)

namespace Reduction
export KempeClawFree.ProtectedSource.Reduction (mk)
export KempeClawFree.ProtectedSource.Reduction (up)
export KempeClawFree.ProtectedSource.Reduction (down)
export KempeClawFree.ProtectedSource.Reduction (forward)
export KempeClawFree.ProtectedSource.Reduction (backward)
export KempeClawFree.ProtectedSource.Reduction (recover)
end Reduction

namespace Reduction

variable {X Y Z : Graph} (R : Reduction X Y)

theorem reachable_up {x y : X.LegalConfiguration} (h : X.Reachable x y) :
    Y.Reachable (R.up x) (R.up y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (R.forward hstep)

theorem reachable_down {x y : Y.LegalConfiguration} (h : Y.Reachable x y) :
    X.Reachable (R.down x) (R.down y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans ih (R.backward hstep)

theorem reachable_iff (x y : X.LegalConfiguration) :
    X.Reachable x y ↔ Y.Reachable (R.up x) (R.up y) := by
  constructor
  · exact reachable_up R
  · intro h
    exact Relation.ReflTransGen.trans (R.recover x)
      (Relation.ReflTransGen.trans (reachable_down R h) (Graph.Reachable.symm X (R.recover y)))

def refl (X : Graph) : Reduction X X where
  up := id
  down := id
  forward h := Relation.ReflTransGen.single h
  backward h := Relation.ReflTransGen.single h
  recover _ := Relation.ReflTransGen.refl

def trans (S : Reduction Y Z) : Reduction X Z where
  up := S.up ∘ R.up
  down := R.down ∘ S.down
  forward h := reachable_up S (R.forward h)
  backward h := reachable_down R (S.backward h)
  recover x := Relation.ReflTransGen.trans (R.recover x)
    (reachable_down R (S.recover (R.up x)))

end Reduction
end KempeClawFreeProofs.Protected.Source

namespace KempeClawFree.ProtectedSource.Reduction
export KempeClawFreeProofs.Protected.Source.Reduction
  (reachable_up reachable_down reachable_iff refl trans)
end KempeClawFree.ProtectedSource.Reduction
