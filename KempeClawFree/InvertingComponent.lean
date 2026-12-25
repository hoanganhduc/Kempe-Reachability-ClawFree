import KempeClawFree.Multipoles
import Mathlib.Data.Fintype.Sigma

/-!
# Inverting Components

For $1\le i\le k-2$, the *inverting component* $H_i$ of Leven and Galil (1983, Figure 4) is the
multipole of degree $k$ with the internal vertices $B,D,M,L,R,A,C$, the multiple edges
$u=BD$, $t=BL$, $v=DR$, $o=ML$, $p=MR$, $q=AR$, $s=LC$ and $r=AC$ of the multiplicities
$k-2$, $1$, $1$, $k-1-i$, $i$, $k-1-i$, $i$ and $1$, and the multiple dangling edges $a$ at $A$,
$b$ at $B$, $c$ at $C$, $d$ at $D$ and $e$ at $M$ of the multiplicities $i$, $1$, $k-1-i$, $1$
and $1$.
A multiple edge of multiplicity $m$ consists of $m$ parallel edges with the same ends.
-/

namespace KempeClawFree.InvertingComponent

open KempeClawFree.Multipoles

/-- The internal vertices of `H_i`. -/
inductive Vtx
  | B | D | M | L | R | A | C
  deriving DecidableEq

instance : Fintype Vtx where
  elems := {.B, .D, .M, .L, .R, .A, .C}
  complete := fun x => by cases x <;> decide

/-- The multiple edges of `H_i`: eight internal ones and five dangling ones. -/
inductive Cls
  | u | t | v | o | p | q | s | r | a | b | c | d | e
  deriving DecidableEq

instance : Fintype Cls where
  elems := {.u, .t, .v, .o, .p, .q, .s, .r, .a, .b, .c, .d, .e}
  complete := fun x => by cases x <;> decide

/-- The multiplicity of each multiple edge of `H_i` for `k` colors. -/
def multiplicity (k i : ℕ) : Cls → ℕ
  | .u => k - 2 | .t => 1 | .v => 1 | .o => k - 1 - i | .p => i | .q => k - 1 - i
  | .s => i | .r => 1 | .a => i | .b => 1 | .c => k - 1 - i | .d => 1 | .e => 1

/-- The ends of each multiple edge; a dangling edge has only one end. -/
def classEnds : Cls → Vtx × Option Vtx
  | .u => (.B, some .D) | .t => (.B, some .L) | .v => (.D, some .R) | .o => (.M, some .L)
  | .p => (.M, some .R) | .q => (.A, some .R) | .s => (.L, some .C) | .r => (.A, some .C)
  | .a => (.A, none) | .b => (.B, none) | .c => (.C, none) | .d => (.D, none)
  | .e => (.M, none)

/-- The inverting component `H_i` for `k` colors. -/
abbrev H (k i : ℕ) : Multipole where
  Vertex := Vtx
  Edge := Σ x : Cls, Fin (multiplicity k i x)
  ends e := classEnds e.1

/-- Some edge of the multiple edge `y` has the color of some edge of the multiple edge `x`;
for a single edge `y`, this says that `y` shares a color with `x`. -/
def SharesColour (k i : ℕ) (col : (H k i).Edge → Fin k) (y x : Cls) : Prop :=
  ∃ m : Fin (multiplicity k i y), ∃ n : Fin (multiplicity k i x), col ⟨y, m⟩ = col ⟨x, n⟩

end KempeClawFree.InvertingComponent
