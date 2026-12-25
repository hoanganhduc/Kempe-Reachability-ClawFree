import KempeClawFree.Executable
import KempeClawFreeProofs.Executable.Target.Correctness

namespace KempeClawFreeProofs.Executable.Target.Prepared

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.KempeChanges KempeClawFree.ClawFree

variable (X : SlottedSourceData) (hX : X.Valid) (hloop : (X.graph hX).Loopless)
  (hprotected : (X.graph hX).Protected) {k : Nat} (hk : 3 ≤ k)

abbrev input := KempeClawFree.Executable.Target.Prepared.input X hX hloop hprotected
abbrev graph := KempeClawFree.Executable.Target.Prepared.graph X hX hloop hprotected hk
abbrev regular := KempeClawFree.Executable.Target.Prepared.regular X hX hloop hprotected hk
abbrev network := KempeClawFree.Executable.Target.Prepared.network X hX hloop hprotected hk
abbrev encode := KempeClawFree.Executable.Target.Prepared.encode X hX hloop hprotected hk

variable (τ : (X.graph hX).TaitColouring) (τv : Vector (Fin 3) X.m) (hτ : τv.get = τ.colour)

include τ hτ in
theorem proper (x : Vector Bool X.m) (hx : (X.graph hX).IsLegal x.get) :
    (graph X hX hloop hprotected hk).Proper (encode X hX hloop hprotected hk τv x) := by
  change (Compiler.graph (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk).Proper
    (Compiler.encode (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk τv.get x.get)
  rw [hτ]
  exact Reduction.proper (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk τ ⟨x.get,hx⟩

theorem reachable_iff (x y : Vector Bool X.m)
    (hx : (X.graph hX).IsLegal x.get) (hy : (X.graph hX).IsLegal y.get) :
    (X.graph hX).Reachable ⟨x.get,hx⟩ ⟨y.get,hy⟩ ↔
      KempeEquivalent (graph X hX hloop hprotected hk).graph
        ((graph X hX hloop hprotected hk).coloring (encode X hX hloop hprotected hk τv x)
          (proper X hX hloop hprotected hk τ τv hτ x hx))
        ((graph X hX hloop hprotected hk).coloring (encode X hX hloop hprotected hk τv y)
          (proper X hX hloop hprotected hk τ τv hτ y hy)) := by
  have h := Reduction.reachable_iff (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m)
    hk τ ⟨x.get,hx⟩ ⟨y.get,hy⟩
  simp only [encode, KempeClawFree.Executable.Target.Prepared.encode, hτ]
  exact h

theorem simple : (graph X hX hloop hprotected hk).Simple :=
  Reduction.simple (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

theorem regular_simple : (regular X hX hloop hprotected hk).Simple :=
  Reduction.regular_simple (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

theorem connected (hc : (X.graph hX).Connected) : (graph X hX hloop hprotected hk).graph.Connected :=
  Reduction.connected (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk hc

theorem regular_connected (hc : (X.graph hX).Connected) :
    (regular X hX hloop hprotected hk).graph.Connected :=
  Reduction.regular_connected (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk hc

theorem degree (v : Fin (graph X hX hloop hprotected hk).n) :
    Nat.card ((graph X hX hloop hprotected hk).graph.neighborSet v) = 2*k-2 :=
  Reduction.degree (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk v

theorem regular_degree (v : Fin (regular X hX hloop hprotected hk).n) :
    Nat.card ((regular X hX hloop hprotected hk).graph.neighborSet v) = k :=
  Reduction.regular_degree (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk v

theorem clawFree : IsClawFree (graph X hX hloop hprotected hk).graph :=
  Reduction.clawFree (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

theorem regular_order : (regular X hX hloop hprotected hk).n = 2*(2*k-1)*(network X hX hloop hprotected hk).n :=
  Reduction.regular_order (input X hX hloop hprotected) (Enumeration.fin X.n) (Enumeration.fin X.m) hk

end KempeClawFreeProofs.Executable.Target.Prepared
