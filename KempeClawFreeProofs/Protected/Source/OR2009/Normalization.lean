import KempeClawFree.SourcePreprocessing
import KempeClawFreeProofs.Protected.Source.OR2009.Certificates

namespace KempeClawFreeProofs.Protected.Source.OR2009

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- A finite rank/parent certificate; every entry is checked by the kernel. -/
def normalizationData (β : Boundary) (x : Interior) : ℕ × ℕ :=
  match β 0, β 1, β 2, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10 with
  | true, false, false, true, false, true, false, false, true, true, false, false, true, false => (0, 613)
  | true, false, false, true, false, true, true, false, true, true, false, false, true, false => (1, 613)
  | false, true, false, true, false, false, true, false, false, false, false, true, false, true => (0, 1289)
  | false, true, false, true, false, true, true, false, false, false, false, true, false, true => (1, 1289)
  | true, true, false, true, false, true, false, false, true, true, false, false, true, false => (0, 613)
  | true, true, false, true, false, true, true, false, true, true, false, false, true, false => (1, 613)
  | true, true, false, true, false, false, true, false, false, false, false, true, false, true => (7, 1801)
  | true, true, false, true, false, true, true, false, false, false, false, true, false, true => (6, 1805)
  | true, true, false, true, false, true, false, false, true, true, false, false, true, true => (1, 613)
  | true, true, false, true, false, true, true, false, true, true, false, false, true, true => (2, 621)
  | true, true, false, true, false, false, true, false, false, false, false, true, true, true => (6, 1805)
  | true, true, false, true, false, true, true, false, false, false, false, true, true, true => (5, 1837)
  | true, true, false, true, false, true, true, false, true, false, false, true, true, true => (4, 1901)
  | true, true, false, true, false, true, true, false, true, true, false, true, true, true => (3, 1645)
  | false, false, true, false, false, false, false, true, false, true, false, false, false, false => (0, 80)
  | false, false, true, false, true, false, false, true, false, true, false, false, false, false => (1, 80)
  | false, false, true, false, false, false, true, true, false, true, false, false, false, false => (1, 80)
  | false, false, true, false, true, false, true, true, false, true, false, false, false, false => (2, 82)
  | false, false, true, false, true, false, false, false, false, false, true, false, false, false => (4, 146)
  | false, false, true, true, true, false, false, false, false, false, true, false, false, false => (5, 130)
  | false, false, true, false, true, true, false, false, false, false, true, false, false, false => (5, 130)
  | false, false, true, true, true, true, false, false, false, false, true, false, false, false => (6, 131)
  | false, false, true, false, true, false, false, true, false, false, true, false, false, false => (3, 210)
  | false, false, true, false, true, false, false, true, false, true, true, false, false, false => (2, 82)
  | true, false, true, false, false, false, false, true, false, true, false, false, false, false => (0, 80)
  | true, false, true, false, true, false, false, true, false, true, false, false, false, false => (1, 80)
  | true, false, true, false, false, false, true, true, false, true, false, false, false, false => (1, 80)
  | true, false, true, false, true, false, true, true, false, true, false, false, false, false => (2, 82)
  | true, false, true, false, true, false, false, false, false, false, true, false, false, false => (4, 146)
  | true, false, true, true, true, false, false, false, false, false, true, false, false, false => (5, 130)
  | true, false, true, false, true, true, false, false, false, false, true, false, false, false => (5, 130)
  | true, false, true, true, true, true, false, false, false, false, true, false, false, false => (6, 131)
  | true, false, true, false, true, false, false, true, false, false, true, false, false, false => (3, 210)
  | true, false, true, false, true, false, false, true, false, true, true, false, false, false => (2, 82)
  | true, false, true, false, false, false, false, true, false, true, false, false, true, false => (1, 80)
  | true, false, true, false, true, false, false, true, false, true, false, false, true, false => (2, 82)
  | true, false, true, false, false, false, true, true, false, true, false, false, true, false => (2, 88)
  | true, false, true, false, true, false, true, true, false, true, false, false, true, false => (3, 90)
  | true, false, true, false, false, true, false, false, true, true, false, false, true, false => (10, 614)
  | true, false, true, true, false, true, false, false, true, true, false, false, true, false => (11, 615)
  | true, false, true, false, true, true, false, false, true, true, false, false, true, false => (9, 742)
  | true, false, true, true, true, true, false, false, true, true, false, false, true, false => (10, 743)
  | true, false, true, false, false, true, true, false, true, true, false, false, true, false => (11, 612)
  | true, false, true, true, false, true, true, false, true, true, false, false, true, false => (12, 613)
  | true, false, true, false, true, true, true, false, true, true, false, false, true, false => (10, 614)
  | true, false, true, true, true, true, true, false, true, true, false, false, true, false => (11, 615)
  | true, false, true, false, true, false, false, false, false, false, true, false, true, false => (5, 130)
  | true, false, true, true, true, false, false, false, false, false, true, false, true, false => (6, 131)
  | true, false, true, false, true, true, false, false, false, false, true, false, true, false => (6, 134)
  | true, false, true, true, true, true, false, false, false, false, true, false, true, false => (7, 135)
  | true, false, true, false, true, false, false, true, false, false, true, false, true, false => (4, 146)
  | true, false, true, false, true, true, false, false, true, false, true, false, true, false => (7, 646)
  | true, false, true, true, true, true, false, false, true, false, true, false, true, false => (8, 647)
  | true, false, true, false, true, false, false, true, false, true, true, false, true, false => (3, 210)
  | true, false, true, false, true, true, false, false, true, true, true, false, true, false => (8, 678)
  | true, false, true, true, true, true, false, false, true, true, true, false, true, false => (9, 679)
  | false, true, true, false, false, false, false, true, false, true, false, false, false, false => (0, 80)
  | false, true, true, false, true, false, false, true, false, true, false, false, false, false => (1, 80)
  | false, true, true, false, false, false, true, true, false, true, false, false, false, false => (1, 80)
  | false, true, true, false, true, false, true, true, false, true, false, false, false, false => (2, 82)
  | false, true, true, false, true, false, false, false, false, false, true, false, false, false => (4, 146)
  | false, true, true, true, true, false, false, false, false, false, true, false, false, false => (5, 130)
  | false, true, true, false, true, true, false, false, false, false, true, false, false, false => (5, 130)
  | false, true, true, true, true, true, false, false, false, false, true, false, false, false => (6, 131)
  | false, true, true, false, true, false, false, true, false, false, true, false, false, false => (3, 210)
  | false, true, true, false, true, false, false, true, false, true, true, false, false, false => (2, 82)
  | false, true, true, false, false, false, false, true, false, true, false, false, false, true => (1, 80)
  | false, true, true, false, true, false, false, true, false, true, false, false, false, true => (2, 82)
  | false, true, true, false, false, false, true, true, false, true, false, false, false, true => (2, 88)
  | false, true, true, false, true, false, true, true, false, true, false, false, false, true => (3, 90)
  | false, true, true, false, true, false, false, false, false, false, true, false, false, true => (5, 130)
  | false, true, true, true, true, false, false, false, false, false, true, false, false, true => (6, 131)
  | false, true, true, false, true, true, false, false, false, false, true, false, false, true => (6, 134)
  | false, true, true, true, true, true, false, false, false, false, true, false, false, true => (7, 135)
  | false, true, true, false, true, false, false, true, false, false, true, false, false, true => (4, 146)
  | false, true, true, false, true, false, false, true, false, true, true, false, false, true => (3, 210)
  | false, true, true, false, false, false, true, false, false, false, false, true, false, true => (5, 1304)
  | false, true, true, true, false, false, true, false, false, false, false, true, false, true => (6, 1288)
  | false, true, true, false, true, false, true, false, false, false, false, true, false, true => (6, 1306)
  | false, true, true, true, true, false, true, false, false, false, false, true, false, true => (7, 1290)
  | false, true, true, false, false, true, true, false, false, false, false, true, false, true => (6, 1288)
  | false, true, true, true, false, true, true, false, false, false, false, true, false, true => (7, 1289)
  | false, true, true, false, true, true, true, false, false, false, false, true, false, true => (7, 1290)
  | false, true, true, true, true, true, true, false, false, false, false, true, false, true => (8, 1291)
  | false, true, true, false, false, false, true, true, false, false, false, true, false, true => (4, 1368)
  | false, true, true, false, true, false, true, true, false, false, false, true, false, true => (5, 1370)
  | false, true, true, false, false, false, true, true, false, true, false, true, false, true => (3, 1112)
  | false, true, true, false, true, false, true, true, false, true, false, true, false, true => (4, 1114)
  | true, true, true, false, false, false, false, true, false, true, false, false, false, false => (0, 80)
  | true, true, true, false, true, false, false, true, false, true, false, false, false, false => (1, 80)
  | true, true, true, false, false, false, true, true, false, true, false, false, false, false => (1, 80)
  | true, true, true, false, true, false, true, true, false, true, false, false, false, false => (2, 82)
  | true, true, true, false, true, false, false, false, false, false, true, false, false, false => (4, 146)
  | true, true, true, true, true, false, false, false, false, false, true, false, false, false => (5, 130)
  | true, true, true, false, true, true, false, false, false, false, true, false, false, false => (5, 130)
  | true, true, true, true, true, true, false, false, false, false, true, false, false, false => (6, 131)
  | true, true, true, false, true, false, false, true, false, false, true, false, false, false => (3, 210)
  | true, true, true, false, true, false, false, true, false, true, true, false, false, false => (2, 82)
  | true, true, true, false, false, false, false, true, false, true, false, false, true, false => (1, 80)
  | true, true, true, false, true, false, false, true, false, true, false, false, true, false => (2, 82)
  | true, true, true, false, false, false, true, true, false, true, false, false, true, false => (2, 88)
  | true, true, true, false, true, false, true, true, false, true, false, false, true, false => (3, 90)
  | true, true, true, false, false, true, false, false, true, true, false, false, true, false => (10, 614)
  | true, true, true, true, false, true, false, false, true, true, false, false, true, false => (11, 615)
  | true, true, true, false, true, true, false, false, true, true, false, false, true, false => (9, 742)
  | true, true, true, true, true, true, false, false, true, true, false, false, true, false => (10, 743)
  | true, true, true, false, false, true, true, false, true, true, false, false, true, false => (11, 612)
  | true, true, true, true, false, true, true, false, true, true, false, false, true, false => (12, 613)
  | true, true, true, false, true, true, true, false, true, true, false, false, true, false => (10, 614)
  | true, true, true, true, true, true, true, false, true, true, false, false, true, false => (11, 615)
  | true, true, true, false, true, false, false, false, false, false, true, false, true, false => (5, 130)
  | true, true, true, true, true, false, false, false, false, false, true, false, true, false => (6, 131)
  | true, true, true, false, true, true, false, false, false, false, true, false, true, false => (6, 134)
  | true, true, true, true, true, true, false, false, false, false, true, false, true, false => (7, 135)
  | true, true, true, false, true, false, false, true, false, false, true, false, true, false => (4, 146)
  | true, true, true, false, true, true, false, false, true, false, true, false, true, false => (7, 646)
  | true, true, true, true, true, true, false, false, true, false, true, false, true, false => (8, 647)
  | true, true, true, false, true, false, false, true, false, true, true, false, true, false => (3, 210)
  | true, true, true, false, true, true, false, false, true, true, true, false, true, false => (8, 678)
  | true, true, true, true, true, true, false, false, true, true, true, false, true, false => (9, 679)
  | true, true, true, false, false, false, false, true, false, true, false, false, false, true => (1, 80)
  | true, true, true, false, true, false, false, true, false, true, false, false, false, true => (2, 82)
  | true, true, true, false, false, false, true, true, false, true, false, false, false, true => (2, 88)
  | true, true, true, false, true, false, true, true, false, true, false, false, false, true => (3, 90)
  | true, true, true, false, true, false, false, false, false, false, true, false, false, true => (5, 130)
  | true, true, true, true, true, false, false, false, false, false, true, false, false, true => (6, 131)
  | true, true, true, false, true, true, false, false, false, false, true, false, false, true => (6, 134)
  | true, true, true, true, true, true, false, false, false, false, true, false, false, true => (7, 135)
  | true, true, true, false, true, false, false, true, false, false, true, false, false, true => (4, 146)
  | true, true, true, false, true, false, false, true, false, true, true, false, false, true => (3, 210)
  | true, true, true, false, false, false, true, false, false, false, false, true, false, true => (5, 1304)
  | true, true, true, true, false, false, true, false, false, false, false, true, false, true => (6, 1288)
  | true, true, true, false, true, false, true, false, false, false, false, true, false, true => (6, 1306)
  | true, true, true, true, true, false, true, false, false, false, false, true, false, true => (7, 1290)
  | true, true, true, false, false, true, true, false, false, false, false, true, false, true => (6, 1288)
  | true, true, true, true, false, true, true, false, false, false, false, true, false, true => (7, 1289)
  | true, true, true, false, true, true, true, false, false, false, false, true, false, true => (7, 1290)
  | true, true, true, true, true, true, true, false, false, false, false, true, false, true => (8, 1291)
  | true, true, true, false, false, false, true, true, false, false, false, true, false, true => (4, 1368)
  | true, true, true, false, true, false, true, true, false, false, false, true, false, true => (5, 1370)
  | true, true, true, false, false, false, true, true, false, true, false, true, false, true => (3, 1112)
  | true, true, true, false, true, false, true, true, false, true, false, true, false, true => (4, 1114)
  | true, true, true, false, false, false, false, true, false, true, false, false, true, true => (2, 592)
  | true, true, true, false, true, false, false, true, false, true, false, false, true, true => (3, 594)
  | true, true, true, false, false, false, true, true, false, true, false, false, true, true => (3, 600)
  | true, true, true, false, true, false, true, true, false, true, false, false, true, true => (4, 602)
  | true, true, true, false, false, true, false, false, true, true, false, false, true, true => (11, 612)
  | true, true, true, true, false, true, false, false, true, true, false, false, true, true => (12, 613)
  | true, true, true, false, true, true, false, false, true, true, false, false, true, true => (10, 614)
  | true, true, true, true, true, true, false, false, true, true, false, false, true, true => (11, 615)
  | true, true, true, false, false, true, true, false, true, true, false, false, true, true => (10, 1900)
  | true, true, true, true, false, true, true, false, true, true, false, false, true, true => (11, 1901)
  | true, true, true, false, true, true, true, false, true, true, false, false, true, true => (11, 1902)
  | true, true, true, true, true, true, true, false, true, true, false, false, true, true => (12, 1903)
  | true, true, true, false, true, false, false, false, false, false, true, false, true, true => (6, 642)
  | true, true, true, true, true, false, false, false, false, false, true, false, true, true => (7, 643)
  | true, true, true, false, true, true, false, false, false, false, true, false, true, true => (7, 646)
  | true, true, true, true, true, true, false, false, false, false, true, false, true, true => (8, 647)
  | true, true, true, false, true, false, false, true, false, false, true, false, true, true => (5, 658)
  | true, true, true, false, true, true, false, false, true, false, true, false, true, true => (8, 678)
  | true, true, true, true, true, true, false, false, true, false, true, false, true, true => (9, 679)
  | true, true, true, false, true, false, false, true, false, true, true, false, true, true => (4, 722)
  | true, true, true, false, true, true, false, false, true, true, true, false, true, true => (9, 742)
  | true, true, true, true, true, true, false, false, true, true, true, false, true, true => (10, 743)
  | true, true, true, false, false, false, true, false, false, false, false, true, true, true => (6, 1816)
  | true, true, true, true, false, false, true, false, false, false, false, true, true, true => (7, 1800)
  | true, true, true, false, true, false, true, false, false, false, false, true, true, true => (7, 1818)
  | true, true, true, true, true, false, true, false, false, false, false, true, true, true => (8, 1802)
  | true, true, true, false, false, true, true, false, false, false, false, true, true, true => (7, 1800)
  | true, true, true, true, false, true, true, false, false, false, false, true, true, true => (8, 1801)
  | true, true, true, false, true, true, true, false, false, false, false, true, true, true => (8, 1802)
  | true, true, true, true, true, true, true, false, false, false, false, true, true, true => (9, 1803)
  | true, true, true, false, false, false, true, true, false, false, false, true, true, true => (5, 1880)
  | true, true, true, false, true, false, true, true, false, false, false, true, true, true => (6, 1882)
  | true, true, true, false, false, true, true, false, true, false, false, true, true, true => (8, 1804)
  | true, true, true, true, false, true, true, false, true, false, false, true, true, true => (9, 1805)
  | true, true, true, false, true, true, true, false, true, false, false, true, true, true => (9, 1806)
  | true, true, true, true, true, true, true, false, true, false, false, true, true, true => (10, 1807)
  | true, true, true, false, false, false, true, true, false, true, false, true, true, true => (4, 1624)
  | true, true, true, false, true, false, true, true, false, true, false, true, true, true => (5, 1626)
  | true, true, true, false, false, true, true, false, true, true, false, true, true, true => (9, 1836)
  | true, true, true, true, false, true, true, false, true, true, false, true, true, true => (10, 1837)
  | true, true, true, false, true, true, true, false, true, true, false, true, true, true => (10, 1838)
  | true, true, true, true, true, true, true, false, true, true, false, true, true, true => (11, 1839)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => (0, 0)

def normalizationRank (β : Boundary) (x : Interior) : ℕ := (normalizationData β x).1
def normalizationParent (β : Boundary) (x : Interior) : Interior := bits (normalizationData β x).2

local instance (x y : Interior) : Decidable (InteriorStep x y) :=
  inferInstanceAs (Decidable (∃ e, y e = !(x e) ∧ ∀ f, f ≠ e → y f = x f))

private theorem normalization_certificate :
  ∀ b0 b1 b2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool,
    let β : Boundary := ![b0, b1, b2]
    let x : Interior := ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10]
    IntermediateLegal β x → x = canonical β ∨
      (IntermediateLegal β (normalizationParent β x) ∧
        InteriorStep x (normalizationParent β x) ∧
        normalizationRank β (normalizationParent β x) < normalizationRank β x) := by
  decide

theorem normalization_step (β : Boundary) (x : Interior) (hx : IntermediateLegal β x) :
    x = canonical β ∨ (IntermediateLegal β (normalizationParent β x) ∧
      InteriorStep x (normalizationParent β x) ∧
      normalizationRank β (normalizationParent β x) < normalizationRank β x) := by
  have hb : ![β 0, β 1, β 2] = β := by funext j; fin_cases j <;> rfl
  have hi : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10] = x := by
    funext e; fin_cases e <;> rfl
  have h := normalization_certificate (β 0) (β 1) (β 2)
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)
  rw [hb, hi] at h
  exact h hx

/--
Proves part of Lemma 2.7 (`lem:protected-endpoint-completion`) of the paper.
Legal reversals of interior edges lead from every legal intermediate orientation to the canonical
one with the same boundary.
-/
theorem normalize (β : Boundary) (x : Interior) (hx : IntermediateLegal β x) :
    IntermediateReachable β x (canonical β) := by
  generalize hr : normalizationRank β x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases normalization_step β x hx with heq | ⟨hlegal, hstep, hlt⟩
    · rw [heq]
      exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single ⟨hx, hlegal, hstep⟩).trans
        (ih _ (by simpa [hr] using hlt) _ hlegal rfl)

end KempeClawFreeProofs.Protected.Source.OR2009
