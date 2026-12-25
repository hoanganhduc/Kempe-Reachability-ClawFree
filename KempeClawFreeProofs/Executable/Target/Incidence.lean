import KempeClawFree.Executable
import KempeClawFree.RegularBlocks

namespace KempeClawFreeProofs.Executable.Target

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles

namespace Incidence

def Incident (G : GraphData) (v : Fin G.n) (e : Fin G.m) : Prop :=
  (G.ends.get e).1 = v ∨ (G.ends.get e).2 = v

instance (G : GraphData) (v : Fin G.n) (e : Fin G.m) : Decidable (Incident G v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

def insert (G : GraphData) (buckets : Vector (List (Fin G.m)) G.n) (e : Fin G.m) :=
  let p := G.ends.get e
  let buckets := buckets.set p.1 (e :: buckets.get p.1)
  if p.1 = p.2 then buckets else buckets.set p.2 (e :: buckets.get p.2)

theorem get_set {α : Type} {n : Nat} (s : Vector α n) (v w : Fin n) (x : α) :
    (s.set v x).get w = if w = v then x else s.get w := by
  change (s.set v x)[w.val] = _
  simp [Vector.getElem_set, Vector.get, Fin.ext_iff, eq_comm]

theorem get_map {α β : Type} {n : Nat} (s : Vector α n) (f : α → β) (i : Fin n) :
    (s.map f).get i = f (s.get i) := by
  change (s.map f)[i.val] = f s[i.val]
  simp

theorem get_replicate {α : Type} {n : Nat} (x : α) (i : Fin n) :
    (Vector.replicate n x).get i = x := by
  change (Vector.replicate n x)[i.val] = x
  simp

theorem insert_get (G : GraphData) (buckets : Vector (List (Fin G.m)) G.n)
    (e : Fin G.m) (v : Fin G.n) :
    (insert G buckets e).get v =
      if Incident G v e then e :: buckets.get v else buckets.get v := by
  unfold insert Incident
  by_cases h1 : (G.ends.get e).1 = v <;>
    by_cases h2 : (G.ends.get e).2 = v <;>
    by_cases he : (G.ends.get e).1 = (G.ends.get e).2 <;>
    simp_all [get_set, eq_comm]

theorem fold_get (G : GraphData) (es : List (Fin G.m))
    (buckets : Vector (List (Fin G.m)) G.n) (v : Fin G.n) :
    (es.foldl (insert G) buckets).get v =
      (es.reverse.filter (Incident G v)) ++ buckets.get v := by
  induction es generalizing buckets with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, insert_get, List.reverse_cons, List.filter_append]
    by_cases h : Incident G v e <;> simp [h, List.append_assoc]

theorem get_eq_filter (G : GraphData) (v : Fin G.n) :
    (incidence G).get v = (List.finRange G.m).filter (Incident G v) := by
  change (((List.finRange G.m).foldl (insert G) (Vector.replicate G.n [])).map List.reverse).get v = _
  rw [get_map, fold_get, get_replicate]
  simp

theorem mem_iff (G : GraphData) (v : Fin G.n) (e : Fin G.m) :
    e ∈ (incidence G).get v ↔ (graphMultipole G).Incident v e := by
  rw [get_eq_filter]
  simp [Incident, Multipole.Incident]
  exact decide_eq_true_iff

theorem nodup (G : GraphData) (v : Fin G.n) : ((incidence G).get v).Nodup := by
  rw [get_eq_filter]
  exact (List.nodup_finRange G.m).filter _

def equivalence (G : GraphData) (v : Fin G.n) :
    Fin ((incidence G).get v).length ≃ {e // (graphMultipole G).Incident v e} :=
  ((nodup G v).getEquiv _).trans
    (Equiv.subtypeEquivRight (mem_iff G v))

theorem length_eq (G : GraphData) {k : Nat} (h : (graphMultipole G).IsOfDegree k)
    (v : Fin G.n) : ((incidence G).get v).length = k := by
  have hc := Nat.card_congr (equivalence G v)
  simpa only [Nat.card_fin, h.2 v] using hc

def numbering (G : GraphData) {k : Nat} (h : (graphMultipole G).IsOfDegree k)
    (v : Fin G.n) : Fin k ≃ {e // (graphMultipole G).Incident v e} :=
  (finCongr (length_eq G h v).symm).trans (equivalence G v)

end Incidence

end KempeClawFreeProofs.Executable.Target
