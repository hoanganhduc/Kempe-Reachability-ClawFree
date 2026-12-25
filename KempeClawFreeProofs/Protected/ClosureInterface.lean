import Mathlib.Tactic.Ring
import KempeClawFreeProofs.ClosureMoves
import KempeClawFreeProofs.BlocksMoves
import KempeClawFreeProofs.LineGraph

/-!
# Closure of an Arbitrary Multipole Simulation

This interface uses no constraint graph and no network: the set of states and its reachability
relation are arbitrary.
Its reflection hypothesis concerns arbitrary proper intermediate multipole
colorings related by one color pair, not merely canonical colorings.
`KempeClawFreeProofs.Protected.Final` supplies these fields for the network of a
protected source.
-/

namespace KempeClawFreeProofs.Protected.ClosureInterface

open KempeClawFree.Multipoles KempeClawFree.EdgeKempeChanges KempeClawFree.KempeChanges
  KempeClawFree.ClawFree
open KempeClawFreeProofs.Multipole KempeClawFreeProofs.Kempe
  KempeClawFreeProofs.Closure KempeClawFreeProofs.ClosureMoves
  KempeClawFreeProofs.Blocks KempeClawFreeProofs.BlocksMoves

variable (F : Multipole) (k : ℕ) (hdeg : F.IsOfDegree k)

/-- A path of proper colorings whose steps exchange a single pair on possibly
several components. This is the relation produced by closure projections. -/
def PChain (c d : F.Edge → Fin k) : Prop :=
  Relation.ReflTransGen (fun c d => ∃ a b, a ≠ b ∧
    F.IsColouring k c ∧ F.IsColouring k d ∧ PRelated a b c d) c d

noncomputable def numbering : (v : (double F).Vertex) →
    Fin k ≃ {e // (double F).Incident v e} :=
  defaultNum (isOfDegree_double F hdeg)

theorem regular_double (hdeg : F.IsOfDegree k) : IsRegular (double F) k :=
  ⟨isOfDegree_double F hdeg, not_isDangling_double F⟩

noncomputable def graph : SimpleGraph (Blocks.Vertex (double F) k) :=
  blocks (double F) (numbering F k hdeg)

noncomputable def read (c : EdgeColouring (graph F k hdeg) k) : F.Edge → Fin k :=
  pr F 0 (readG (double F) (numbering F k hdeg) (regular_double F k hdeg) c)

theorem read_proper (c : EdgeColouring (graph F k hdeg) k) :
    F.IsColouring k (read F k hdeg c) :=
  isColouring_pr F 0 (isColouring_readG (numbering F k hdeg) (regular_double F k hdeg) c)

theorem read_path {c d : EdgeColouring (graph F k hdeg) k}
    (h : EdgeKempeEquivalent (graph F k hdeg) c d) :
    PChain F k (read F k hdeg c) (read F k hdeg d) := by
  unfold EdgeKempeEquivalent at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hlast ih =>
    obtain ⟨a, b, hab, hP⟩ :=
      pRelated_readG (numbering F k hdeg) (regular_double F k hdeg) hlast
    exact ih.tail ⟨a, b, hab, read_proper F k hdeg _, read_proper F k hdeg _,
      pRelated_pr F 0 hP⟩

/-- An encoding of states by proper colorings of `F`: if `Reach x y`, then the colorings of `x` and
`y` are joined by moves (`forward`), and if a `PChain` joins these colorings, then `Reach x y`
(`reflect`). -/
structure Simulation (State : Type) (Reach : State → State → Prop) where
  encode : State → F.Edge → Fin k
  proper : ∀ x, F.IsColouring k (encode x)
  forward : ∀ {x y}, Reach x y → MoveEquiv (encode x) (encode y)
  reflect : ∀ x y, PChain F k (encode x) (encode y) → Reach x y

variable {State : Type} {Reach : State → State → Prop}

noncomputable def Simulation.closedEncoding (S : Simulation F k State Reach)
    (x : State) : EdgeColouring (graph F k hdeg) k :=
  lift (double F) (numbering F k hdeg) (isColouring_diag F (S.proper x))

theorem Simulation.read_closedEncoding (S : Simulation F k State Reach) (x : State) :
    read F k hdeg (S.closedEncoding F k hdeg x) = S.encode x := by
  unfold read Simulation.closedEncoding
  rw [readG_lift, pr_diag]

theorem Simulation.reachable_iff (S : Simulation F k State Reach) (x y : State) :
    Reach x y ↔ EdgeKempeEquivalent (graph F k hdeg)
      (S.closedEncoding F k hdeg x) (S.closedEncoding F k hdeg y) := by
  constructor
  · intro h
    exact edgeKempeEquivalent_lift (numbering F k hdeg)
      (isColouring_diag F (S.proper x)) (isColouring_diag F (S.proper y))
      (moveEquiv_diag F (S.forward h))
  · intro h
    have hp := read_path F k hdeg h
    rw [S.read_closedEncoding, S.read_closedEncoding] at hp
    exact S.reflect x y hp

theorem graph_connected (hk : 1 ≤ k) (hconn : Connected F)
    (hdangling : ∃ e, F.IsDangling e) : (graph F k hdeg).Connected :=
  Blocks.connected (numbering F k hdeg) hk (connected_double F hconn hdangling)

theorem graph_degree (v : Blocks.Vertex (double F) k) :
    Nat.card ((graph F k hdeg).neighborSet v) = k :=
  card_neighborSet (numbering F k hdeg) (regular_double F k hdeg) v

theorem graph_order : Nat.card (Blocks.Vertex (double F) k) =
    2 * (2 * k - 1) * Nat.card F.Vertex := by
  rw [Blocks.card_vertex, card_vertex_double]
  ring

theorem Simulation.line_reachable_iff (S : Simulation F k State Reach) (x y : State) :
    Reach x y ↔ KempeEquivalent (graph F k hdeg).lineGraph
      (S.closedEncoding F k hdeg x) (S.closedEncoding F k hdeg y) :=
  (S.reachable_iff F k hdeg x y).trans
    (KempeClawFreeProofs.LineGraph.transfer (graph F k hdeg) k
      (S.closedEncoding F k hdeg x) (S.closedEncoding F k hdeg y)).symm

theorem line_clawFree : IsClawFree (graph F k hdeg).lineGraph :=
  KempeClawFreeProofs.LineGraph.clawFree (graph F k hdeg)

theorem line_degree (hk : 1 ≤ k) (e : (graph F k hdeg).edgeSet) :
    Nat.card ((graph F k hdeg).lineGraph.neighborSet e) = 2 * k - 2 :=
  KempeClawFreeProofs.LineGraph.regular (graph F k hdeg) k hk (graph_degree F k hdeg) e

theorem line_connected (hk : 1 ≤ k) (hconn : Connected F)
    (hdangling : ∃ e, F.IsDangling e) : (graph F k hdeg).lineGraph.Connected := by
  have hc := graph_connected F k hdeg hk hconn hdangling
  obtain ⟨v⟩ := hc.nonempty
  have hpos : 0 < Nat.card ((graph F k hdeg).neighborSet v) := by
    rw [graph_degree]
    omega
  obtain ⟨⟨w, hw⟩, _⟩ := Nat.card_pos_iff.mp hpos
  have he : (graph F k hdeg).edgeSet.Nonempty :=
    ⟨s(v, w), ((graph F k hdeg).mem_edgeSet).mpr
      (((graph F k hdeg).mem_neighborSet v w).mp hw)⟩
  exact KempeClawFreeProofs.LineGraph.connected (graph F k hdeg) hc he

end KempeClawFreeProofs.Protected.ClosureInterface
