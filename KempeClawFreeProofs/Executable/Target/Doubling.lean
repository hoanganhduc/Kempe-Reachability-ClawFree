import KempeClawFree.Executable
import KempeClawFreeProofs.Closure
import Mathlib.Logic.Equiv.Fin.Basic

namespace KempeClawFreeProofs.Executable.Target

open KempeClawFree.Executable KempeClawFree.Executable.Target
open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole
open KempeClawFree.MultipoleOperations.Glue
open KempeClawFreeProofs.Closure

namespace Doubling

def localTags (F : MultipoleData) (e : Fin F.m) : List (Fin 2 × Fin F.m) :=
  match (F.ends.get e).2 with
  | none => [(0,e)]
  | some _ => [(0,e),(1,e)]

theorem localTags_snd (F : MultipoleData) (e : Fin F.m) (t : Fin 2 × Fin F.m)
    (h : t ∈ localTags F e) : t.2 = e := by
  unfold localTags at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl

theorem tags_nodup (F : MultipoleData) : (doubleTags F).Nodup := by
  change ((List.finRange F.m).flatMap (localTags F)).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro e _
    unfold localTags
    split <;> simp
  · exact (List.nodup_finRange F.m).imp fun {e f} hne t he hf =>
      hne ((localTags_snd F e t he).symm.trans (localTags_snd F f t hf))

theorem mem_tags (F : MultipoleData) (t : Fin 2 × Fin F.m) :
    t ∈ doubleTags F ↔ (pairing (multipole F)).Kept ⟨t.1,t.2⟩ := by
  rcases t with ⟨b,e⟩
  change (b,e) ∈ ((List.finRange F.m).flatMap (localTags F)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨f, _, h⟩
    have hf := localTags_snd F f (b,e) h
    dsimp at hf
    subst f
    unfold localTags at h
    split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · cases h
      exact (doubleDrop_eq_none_iff (multipole F) (e := ⟨0,e⟩)).mpr (by simp)
    · rcases h with h | h <;> cases h
      · exact (doubleDrop_eq_none_iff (multipole F) (e := ⟨0,e⟩)).mpr (by simp)
      · exact (doubleDrop_eq_none_iff (multipole F) (e := ⟨1,e⟩)).mpr (by simp [Multipole.IsDangling, *])
  · intro h
    refine ⟨e, List.mem_finRange _, ?_⟩
    have hk := (doubleDrop_eq_none_iff (multipole F)).mp h
    fin_cases b <;> cases he : (F.ends.get e).2 <;>
      simp [localTags, Multipole.IsDangling, he] at hk ⊢

def tagsEquiv (F : MultipoleData) : Fin (doubleTags F).length ≃ (double (multipole F)).Edge :=
  ((tags_nodup F).getEquiv _).trans {
    toFun t := ⟨⟨t.val.1,t.val.2⟩, (mem_tags F t.val).mp t.property⟩
    invFun t := ⟨(t.val.1,t.val.2), (mem_tags F _).mpr t.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def vertexEquiv (F : MultipoleData) : Fin (2 * F.n) ≃ (double (multipole F)).Vertex :=
  (finProdFinEquiv (m := 2) (n := F.n)).symm.trans {
    toFun t := ⟨t.1,t.2⟩
    invFun t := (t.1,t.2)
    left_inv _ := rfl
    right_inv _ := rfl }

@[simp] theorem vertex_copy (F : MultipoleData) (b : Fin 2) (v : Fin F.n) :
    vertexEquiv F (copyVertex b v) = ⟨b,v⟩ := by
  have h : copyVertex b v = finProdFinEquiv (b,v) := by
    apply Fin.ext
    simp [copyVertex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp [vertexEquiv]

theorem partner_internal (F : MultipoleData) (b : Fin 2) (e : Fin F.m)
    (v : Fin F.n) (h : (F.ends.get e).2 = some v) :
    (pairing (multipole F)).partner ⟨b,e⟩ = none := by
  apply (pairing (multipole F)).partner_eq_none_iff.mpr
  rintro ⟨b',e'⟩ hr
  obtain ⟨_, hd, he⟩ := (doubleDrop_eq_some_iff (multipole F)).mp hr
  have hee : e = e' := congrArg (fun t : Edge (copies (multipole F)) => t.2) he
  change (F.ends.get e').2 = none at hd
  rw [← hee, h] at hd
  cases hd

theorem partner_dangling (F : MultipoleData) (e : Fin F.m)
    (h : (F.ends.get e).2 = none) :
    (pairing (multipole F)).partner ⟨0,e⟩ = some ⟨1,e⟩ := by
  apply (pairing (multipole F)).partner_eq_some_iff.mpr
  exact (doubleDrop_eq_some_iff (multipole F)).mpr ⟨rfl, h, rfl⟩

theorem semantic_ends (F : MultipoleData) (t : Fin 2 × Fin F.m)
    (ht : t ∈ doubleTags F) :
    (double (multipole F)).ends ⟨⟨t.1,t.2⟩, (mem_tags F t).mp ht⟩ =
      (vertexEquiv F (doubleEnds F t).1, some (vertexEquiv F (doubleEnds F t).2)) := by
  rcases t with ⟨b,e⟩
  cases he : (F.ends.get e).2 with
  | none =>
    have hb : b = 0 := by
      have hk := (doubleDrop_eq_none_iff (multipole F)).mp ((mem_tags F (b,e)).mp ht)
      fin_cases b
      · rfl
      · exact (hk ⟨rfl,he⟩).elim
    subst b
    change (firstEnd (F := copies (multipole F)) ⟨0,e⟩, ((pairing (multipole F)).partner ⟨0,e⟩).elim
      (secondEnd (F := copies (multipole F)) ⟨0,e⟩) (fun x => some (firstEnd (F := copies (multipole F)) x))) = _
    rw [partner_dangling F e he]
    simp [doubleEnds, he, firstEnd]
    exact ⟨(vertex_copy F 0 _).symm, (vertex_copy F 1 _).symm⟩
  | some v =>
    change (firstEnd (F := copies (multipole F)) ⟨b,e⟩, ((pairing (multipole F)).partner ⟨b,e⟩).elim
      (secondEnd (F := copies (multipole F)) ⟨b,e⟩) (fun x => some (firstEnd (F := copies (multipole F)) x))) = _
    rw [partner_internal F b e v he]
    simp [doubleEnds, he, firstEnd, secondEnd]
    exact ⟨(vertex_copy F b _).symm, (vertex_copy F b _).symm⟩

def edgeEquiv (F : MultipoleData) : Fin (KempeClawFree.Executable.Target.double F).m ≃
    (double (multipole F)).Edge :=
  (finCongr (by simp [KempeClawFree.Executable.Target.double, graphOfList])).trans (tagsEquiv F)

theorem table_ends (F : MultipoleData) (e : Fin (KempeClawFree.Executable.Target.double F).m) :
    (KempeClawFree.Executable.Target.double F).ends.get e =
      doubleEnds F ((doubleTags F).get (Fin.cast (by simp [KempeClawFree.Executable.Target.double, graphOfList]) e)) := by
  calc _ = ((doubleTags F).map (doubleEnds F)).get e := graphOfList_ends _ _ e
    _ = _ := by
      change ((doubleTags F).map (doubleEnds F))[e.val] = _
      rw [List.getElem_map]
      rfl

theorem mapped_ends (F : MultipoleData) (e : Fin (KempeClawFree.Executable.Target.double F).m) :
    (double (multipole F)).ends (edgeEquiv F e) =
      (vertexEquiv F ((KempeClawFree.Executable.Target.double F).ends.get e).1,
        some (vertexEquiv F ((KempeClawFree.Executable.Target.double F).ends.get e).2)) := by
  rw [table_ends]
  exact semantic_ends F _ (List.get_mem _ _)

def iso (F : MultipoleData) :
    Iso (graphMultipole (KempeClawFree.Executable.Target.double F)) (double (multipole F)) where
  vertexEquiv := vertexEquiv F
  edgeEquiv := edgeEquiv F
  incident_iff v e := by
    change (_ = v ∨ some _ = some v) ↔ _
    unfold Multipole.Incident
    rw [mapped_ends]
    exact (or_congr (vertexEquiv F).injective.eq_iff (by simp only [Option.some.injEq]; exact (vertexEquiv F).injective.eq_iff)).symm
  isDangling_iff e := by
    change some _ = none ↔ _
    unfold Multipole.IsDangling
    rw [mapped_ends]
    simp

theorem colours_get (F : MultipoleData) {k : Nat} (c : Vector (Fin k) F.m)
    (e : Fin (KempeClawFree.Executable.Target.double F).m) :
    (doubleColours F c).get e = diag (multipole F) c.get (edgeEquiv F e) := by
  change (Vector.ofFn _).get e = _
  rw [KempeClawFree.Executable.Target.vector_get_ofFn, listVector_get]
  rfl

end Doubling

end KempeClawFreeProofs.Executable.Target
