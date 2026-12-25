import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import KempeClawFree.Multipoles

/-!
# Multipole Operations

Incidence-preserving embeddings, multipole isomorphisms, and gluing along pairs of dangling edges. Distinct parallel edges retain their identities.
-/

namespace KempeClawFree.MultipoleOperations.Multipole

open KempeClawFree.Multipoles Finset

variable {F F' F'' : Multipole} {k : ℕ}

def PRelated (a b : Fin k) (c c' : F.Edge → Fin k) : Prop :=
  ∀ e, c' e = c e ∨ (c e = a ∧ c' e = b) ∨ (c e = b ∧ c' e = a)

theorem PRelated.symm {a b : Fin k} {c c' : F.Edge → Fin k} (h : PRelated a b c c') :
    PRelated a b c' c := by
  intro e
  rcases h e with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨h₂, h₁⟩)
  · exact Or.inr (Or.inl ⟨h₂, h₁⟩)

structure Embedding (F' F : Multipole) where
  /-- The map of the internal vertices. -/
  vmap : F'.Vertex → F.Vertex
  /-- The map of the edges. -/
  emap : F'.Edge → F.Edge
  vmap_injective : Function.Injective vmap
  emap_injective : Function.Injective emap
  incident_iff : ∀ v e, F'.Incident v e ↔ F.Incident (vmap v) (emap e)
  exists_emap_eq : ∀ v e, F.Incident (vmap v) e → ∃ e', emap e' = e

namespace Embedding

variable (φ : Embedding F' F)

def restrict (c : F.Edge → Fin k) : F'.Edge → Fin k := fun e => c (φ.emap e)

def comp (ψ : Embedding F F'') (φ : Embedding F' F) : Embedding F' F'' where
  vmap := ψ.vmap ∘ φ.vmap
  emap := ψ.emap ∘ φ.emap
  vmap_injective := ψ.vmap_injective.comp φ.vmap_injective
  emap_injective := ψ.emap_injective.comp φ.emap_injective
  incident_iff v e := (φ.incident_iff v e).trans (ψ.incident_iff _ _)
  exists_emap_eq v e he := by
    obtain ⟨e₁, rfl⟩ := ψ.exists_emap_eq _ e he
    obtain ⟨e₂, rfl⟩ := φ.exists_emap_eq v e₁ ((ψ.incident_iff _ _).2 he)
    exact ⟨e₂, rfl⟩

end Embedding

theorem existsUnique_incident (hF : F.IsOfDegree k) {c : F.Edge → Fin k}
    (hc : F.IsColouring k c) (v : F.Vertex) (h : Fin k) :
    ∃! e, F.Incident v e ∧ c e = h := by
  classical
  have hcard : Fintype.card {e // F.Incident v e} = Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hF.2 v
  have hinj : Function.Injective (fun e : {e // F.Incident v e} => c e.1) := by
    intro e f hef
    by_contra hne
    exact hc v e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) hef
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  obtain ⟨e, he⟩ := hbij.2 h
  refine ⟨e.1, ⟨e.2, he⟩, ?_⟩
  rintro f ⟨hf, hfh⟩
  exact congrArg Subtype.val (hbij.1 (show c (⟨f, hf⟩ : {e // F.Incident v e}).1 = c e.1 from
    hfh.trans he.symm))

end KempeClawFree.MultipoleOperations.Multipole


namespace KempeClawFree.MultipoleOperations.Multipole

open KempeClawFree.Multipoles

variable {F F' F'' : Multipole} {k : ℕ}

namespace Embedding

variable (φ : Embedding F' F)

theorem incident_vmap_iff (v : F'.Vertex) (e : F.Edge) :
    F.Incident (φ.vmap v) e ↔ ∃ e', F'.Incident v e' ∧ φ.emap e' = e := by
  constructor
  · intro he
    obtain ⟨e', rfl⟩ := φ.exists_emap_eq v e he
    exact ⟨e', (φ.incident_iff v e').2 he, rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact (φ.incident_iff v e').1 he'

theorem ext {φ ψ : Embedding F' F} (hv : φ.vmap = ψ.vmap) (he : φ.emap = ψ.emap) : φ = ψ := by
  cases φ with
  | mk φv φe _ _ _ _ =>
    cases ψ with
    | mk ψv ψe _ _ _ _ =>
      obtain rfl : φv = ψv := hv
      obtain rfl : φe = ψe := he
      rfl

end Embedding

def adjGraph (F : Multipole) : SimpleGraph F.Vertex where
  Adj v w := v ≠ w ∧ ∃ e, F.Incident v e ∧ F.Incident w e
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem adjGraph_adj (v w : F.Vertex) :
    (adjGraph F).Adj v w ↔ v ≠ w ∧ ∃ e, F.Incident v e ∧ F.Incident w e :=
  Iff.rfl

def Connected (F : Multipole) : Prop := (adjGraph F).Connected

def Embedding.adjHom (φ : Embedding F' F) : adjGraph F' →g adjGraph F where
  toFun := φ.vmap
  map_rel' := fun {v w} h => by
    rw [adjGraph_adj] at h ⊢
    obtain ⟨hne, e, hv, hw⟩ := h
    exact ⟨fun h' => hne (φ.vmap_injective h'), φ.emap e, (φ.incident_iff v e).1 hv,
      (φ.incident_iff w e).1 hw⟩

structure Iso (F F' : Multipole) where
  /-- The bijection of the internal vertices. -/
  vertexEquiv : F.Vertex ≃ F'.Vertex
  /-- The bijection of the edges. -/
  edgeEquiv : F.Edge ≃ F'.Edge
  incident_iff : ∀ v e, F.Incident v e ↔ F'.Incident (vertexEquiv v) (edgeEquiv e)
  isDangling_iff : ∀ e, F.IsDangling e ↔ F'.IsDangling (edgeEquiv e)

namespace Iso

variable (θ : Iso F F')

def toEmbedding : Embedding F F' where
  vmap := θ.vertexEquiv
  emap := θ.edgeEquiv
  vmap_injective := θ.vertexEquiv.injective
  emap_injective := θ.edgeEquiv.injective
  incident_iff := θ.incident_iff
  exists_emap_eq _ e _ := ⟨θ.edgeEquiv.symm e, θ.edgeEquiv.apply_symm_apply e⟩

def refl (F : Multipole) : Iso F F where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  incident_iff _ _ := Iff.rfl
  isDangling_iff _ := Iff.rfl

def symm : Iso F' F where
  vertexEquiv := θ.vertexEquiv.symm
  edgeEquiv := θ.edgeEquiv.symm
  incident_iff v e := by
    rw [θ.incident_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  isDangling_iff e := by rw [θ.isDangling_iff, Equiv.apply_symm_apply]

def trans (θ' : Iso F' F'') : Iso F F'' where
  vertexEquiv := θ.vertexEquiv.trans θ'.vertexEquiv
  edgeEquiv := θ.edgeEquiv.trans θ'.edgeEquiv
  incident_iff v e := (θ.incident_iff v e).trans (θ'.incident_iff _ _)
  isDangling_iff e := (θ.isDangling_iff e).trans (θ'.isDangling_iff _)

def restrict (c : F'.Edge → Fin k) : F.Edge → Fin k := θ.toEmbedding.restrict c

end Iso

end KempeClawFree.MultipoleOperations.Multipole

namespace KempeClawFree.MultipoleOperations.Glue

open KempeClawFree.Multipoles KempeClawFree.MultipoleOperations.Multipole Finset

variable {ι : Type} {F : ι → Multipole} {k : ℕ}

theorem false_of_eq_none_of_eq_some {α : Type} {o : Option α} {a : α} (h₁ : o = none)
    (h₂ : o = some a) : False :=
  Option.some_ne_none a (h₂.symm.trans h₁)

theorem sigma_mk_inj {β : ι → Type} {i : ι} {a b : β i} (h : (⟨i, a⟩ : Σ i, β i) = ⟨i, b⟩) :
    a = b :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

abbrev Vertex (F : ι → Multipole) : Type := Σ i, (F i).Vertex

abbrev Edge (F : ι → Multipole) : Type := Σ i, (F i).Edge

def firstEnd (e : Edge F) : Vertex F := ⟨e.1, ((F e.1).ends e.2).1⟩

def secondEnd (e : Edge F) : Option (Vertex F) := ((F e.1).ends e.2).2.map (Sigma.mk e.1)

theorem firstEnd_mk_eq_mk_iff {i : ι} {e : (F i).Edge} {v : (F i).Vertex} :
    firstEnd (F := F) ⟨i, e⟩ = ⟨i, v⟩ ↔ ((F i).ends e).1 = v :=
  sigma_mk_injective.eq_iff

theorem secondEnd_mk_eq_some_mk_iff {i : ι} {e : (F i).Edge} {v : (F i).Vertex} :
    secondEnd (F := F) ⟨i, e⟩ = some ⟨i, v⟩ ↔ ((F i).ends e).2 = some v := by
  simp only [secondEnd, Option.map_eq_some_iff, sigma_mk_injective.eq_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨v, h, rfl⟩

theorem fst_eq_of_firstEnd_eq {e : Edge F} {i : ι} {v : (F i).Vertex}
    (h : firstEnd e = ⟨i, v⟩) : e.1 = i :=
  congrArg Sigma.fst h

theorem fst_eq_of_secondEnd_eq {e : Edge F} {i : ι} {v : (F i).Vertex}
    (h : secondEnd e = some ⟨i, v⟩) : e.1 = i := by
  simp only [secondEnd, Option.map_eq_some_iff] at h
  obtain ⟨w, -, hw⟩ := h
  exact congrArg Sigma.fst hw

abbrev subfamily (F : ι → Multipole) (S : ι → Prop) : {i // S i} → Multipole := fun i => F i.1

def total (S : ι → Prop) (e : Edge (subfamily F S)) : Edge F := ⟨e.1.1, e.2⟩

theorem total_injective (S : ι → Prop) : Function.Injective (total (F := F) S) := by
  rintro ⟨⟨i, hi⟩, e⟩ ⟨⟨i', hi'⟩, e'⟩ h
  simp only [total, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

structure Pairing (F : ι → Multipole) where
  /-- The edge naming the pair of `e`, if `e` is dropped. -/
  drop : Edge F → Option (Edge F)
  dropped_isDangling : ∀ e r, drop e = some r → (F e.1).IsDangling e.2
  rep_isDangling : ∀ e r, drop e = some r → (F r.1).IsDangling r.2
  rep_ne : ∀ e r, drop e = some r → e.1 ≠ r.1
  rep_kept : ∀ e r, drop e = some r → drop r = none
  drop_injective : ∀ e e' r, drop e = some r → drop e' = some r → e = e'

namespace Pairing

variable (p : Pairing F)

def Kept (e : Edge F) : Prop := p.drop e = none

instance : DecidablePred p.Kept := fun e => inferInstanceAs (Decidable (p.drop e = none))

variable {p} in
/-- A kept edge is not dropped. -/
theorem Kept.not_drop {e : Edge F} (h : p.Kept e) (r : Edge F) : p.drop e ≠ some r :=
  fun h' => false_of_eq_none_of_eq_some h h'

def rep (e : Edge F) : Edge F := (p.drop e).getD e

theorem rep_of_kept {e : Edge F} (h : p.Kept e) : p.rep e = e := by
  unfold rep
  rw [show p.drop e = none from h]
  rfl

theorem rep_of_drop {e r : Edge F} (h : p.drop e = some r) : p.rep e = r := by
  unfold rep
  rw [h]
  rfl

theorem kept_rep (e : Edge F) : p.Kept (p.rep e) := by
  cases h : p.drop e with
  | none => rw [p.rep_of_kept h]; exact h
  | some r => rw [p.rep_of_drop h]; exact p.rep_kept e r h

def Paired (e r : Edge F) : Prop := p.drop e = some r ∨ p.drop r = some e

open Classical in
/-- The dropped edge of the pair named by `r`, if `r` names a pair. -/
noncomputable def partner (r : Edge F) : Option (Edge F) :=
  if h : ∃ e, p.drop e = some r then some h.choose else none

theorem partner_eq_some_iff {r e : Edge F} : p.partner r = some e ↔ p.drop e = some r := by
  unfold partner
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun he => p.drop_injective _ _ _ h.choose_spec he⟩
  · simp only [false_iff]
    exact fun he => h ⟨e, he⟩

theorem partner_eq_none_iff {r : Edge F} : p.partner r = none ↔ ∀ e, p.drop e ≠ some r := by
  unfold partner
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact fun e he => h ⟨e, he⟩

section Part

variable (S : ι → Prop) [DecidablePred S]

def restrictDrop (e : Edge (subfamily F S)) : Option (Edge (subfamily F S)) :=
  (p.drop (total S e)).bind fun r => if h : S r.1 then some ⟨⟨r.1, h⟩, r.2⟩ else none

theorem restrictDrop_eq_some_iff {e r : Edge (subfamily F S)} :
    p.restrictDrop S e = some r ↔ p.drop (total S e) = some (total S r) := by
  unfold restrictDrop
  cases p.drop (total S e) with
  | none => simp
  | some r₀ =>
    rw [Option.bind_some, Option.some.injEq]
    by_cases hS : S r₀.1
    · rw [dite_eq_left hS, Option.some.injEq]
      constructor
      · rintro rfl
        rfl
      · intro h
        obtain ⟨⟨j, hj⟩, g⟩ := r
        subst h
        rfl
    · rw [dite_eq_right hS]
      simp only [reduceCtorEq, false_iff]
      intro h
      apply hS
      rw [h]
      exact r.1.2

theorem restrictDrop_eq_none_iff {e : Edge (subfamily F S)} :
    p.restrictDrop S e = none ↔
      p.Kept (total S e) ∨ ∃ r, p.drop (total S e) = some r ∧ ¬ S r.1 := by
  unfold restrictDrop Kept
  cases p.drop (total S e) with
  | none => simp
  | some r₀ =>
    rw [Option.bind_some]
    simp only [reduceCtorEq, false_or, Option.some.injEq]
    by_cases hS : S r₀.1
    · rw [dite_eq_left hS]
      simp only [reduceCtorEq, false_iff, not_exists, not_and, not_not]
      rintro r rfl
      exact hS
    · rw [dite_eq_right hS]
      simp only [true_iff]
      exact ⟨r₀, rfl, hS⟩

def restrict : Pairing (subfamily F S) where
  drop := p.restrictDrop S
  dropped_isDangling e r h := p.dropped_isDangling _ _ ((p.restrictDrop_eq_some_iff S).1 h)
  rep_isDangling e r h := p.rep_isDangling _ _ ((p.restrictDrop_eq_some_iff S).1 h)
  rep_ne e r h h' :=
    p.rep_ne _ _ ((p.restrictDrop_eq_some_iff S).1 h) (congrArg Subtype.val h')
  rep_kept e r h := by
    have := p.rep_kept _ _ ((p.restrictDrop_eq_some_iff S).1 h)
    unfold restrictDrop
    rw [this]
    rfl
  drop_injective e e' r h h' :=
    total_injective S (p.drop_injective _ _ _ ((p.restrictDrop_eq_some_iff S).1 h)
      ((p.restrictDrop_eq_some_iff S).1 h'))

theorem restrict_kept_iff (e : Edge (subfamily F S)) :
    (p.restrict S).Kept e ↔ p.Kept (total S e) ∨ ∃ r, p.drop (total S e) = some r ∧ ¬ S r.1 :=
  p.restrictDrop_eq_none_iff S

theorem rep_total_rep (e : Edge (subfamily F S)) :
    p.rep (total S ((p.restrict S).rep e)) = p.rep (total S e) := by
  cases hd : p.drop (total S e) with
  | none =>
    rw [(p.restrict S).rep_of_kept ((p.restrict_kept_iff S e).2 (Or.inl hd))]
  | some r =>
    by_cases hS : S r.1
    · have h : (p.restrict S).drop e = some ⟨⟨r.1, hS⟩, r.2⟩ :=
        (p.restrictDrop_eq_some_iff S).2 hd
      rw [(p.restrict S).rep_of_drop h, p.rep_of_drop hd]
      exact p.rep_of_kept (p.rep_kept _ _ hd)
    · rw [(p.restrict S).rep_of_kept ((p.restrict_kept_iff S e).2 (Or.inr ⟨r, hd, hS⟩))]

end Part

def componentGraph : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ e r, p.drop e = some r ∧ ((e.1 = i ∧ r.1 = j) ∨ (e.1 = j ∧ r.1 = i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Pairing

section Carries

variable {ι' : Type} {F' : ι' → Multipole} (σ : ι ≃ ι') (θ : ∀ i, Iso (F i) (F' (σ i)))

def mapVertex : Vertex F ≃ Vertex F' := Equiv.sigmaCongr σ fun i => (θ i).vertexEquiv

def mapEdge : Edge F ≃ Edge F' := Equiv.sigmaCongr σ fun i => (θ i).edgeEquiv

@[simp] theorem mapEdge_mk (i : ι) (e : (F i).Edge) :
    mapEdge σ θ ⟨i, e⟩ = ⟨σ i, (θ i).edgeEquiv e⟩ := rfl

variable (p : Pairing F) (p' : Pairing F')

def Carries : Prop := ∀ e r, p.Paired e r ↔ p'.Paired (mapEdge σ θ e) (mapEdge σ θ r)

variable {σ θ p p'}

theorem rep_mapEdge_rep (hc : Carries σ θ p p') (x : Edge F) :
    p'.rep (mapEdge σ θ (p.rep x)) = p'.rep (mapEdge σ θ x) := by
  cases hd : p.drop x with
  | none => rw [p.rep_of_kept hd]
  | some x₀ =>
    rw [p.rep_of_drop hd]
    rcases (hc x x₀).1 (Or.inl hd) with h | h
    · rw [p'.rep_of_drop h, p'.rep_of_kept (p'.rep_kept _ _ h)]
    · rw [p'.rep_of_drop h, p'.rep_of_kept (p'.rep_kept _ _ h)]

theorem rep_mapEdge_injective (hc : Carries σ θ p p') {r r' : Edge F} (hr : p.Kept r)
    (hr' : p.Kept r') (h : p'.rep (mapEdge σ θ r) = p'.rep (mapEdge σ θ r')) : r = r' := by
  cases hd : p'.drop (mapEdge σ θ r) with
  | none =>
    rw [p'.rep_of_kept hd] at h
    cases hd' : p'.drop (mapEdge σ θ r') with
    | none =>
      rw [p'.rep_of_kept hd'] at h
      exact (mapEdge σ θ).injective h
    | some s =>
      rw [p'.rep_of_drop hd'] at h
      subst h
      rcases (hc r' r).2 (Or.inl hd') with h | h
      · exact (hr'.not_drop _ h).elim
      · exact (hr.not_drop _ h).elim
  | some s =>
    rw [p'.rep_of_drop hd] at h
    cases hd' : p'.drop (mapEdge σ θ r') with
    | none =>
      rw [p'.rep_of_kept hd'] at h
      subst h
      rcases (hc r r').2 (Or.inl hd) with h | h
      · exact (hr.not_drop _ h).elim
      · exact (hr'.not_drop _ h).elim
    | some s' =>
      rw [p'.rep_of_drop hd'] at h
      subst h
      exact (mapEdge σ θ).injective (p'.drop_injective _ _ _ hd hd')

theorem exists_kept_rep_mapEdge_eq (hc : Carries σ θ p p') {s : Edge F'} (hs : p'.Kept s) :
    ∃ r, p.Kept r ∧ p'.rep (mapEdge σ θ r) = s := by
  obtain ⟨r, rfl⟩ := (mapEdge σ θ).surjective s
  cases hd : p.drop r with
  | none => exact ⟨r, hd, p'.rep_of_kept hs⟩
  | some r₀ =>
    refine ⟨r₀, p.rep_kept _ _ hd, ?_⟩
    rcases (hc r r₀).1 (Or.inl hd) with h | h
    · exact (hs.not_drop _ h).elim
    · exact p'.rep_of_drop h

end Carries

variable [Fintype ι]

noncomputable abbrev glue (p : Pairing F) : Multipole where
  Vertex := Vertex F
  Edge := {e : Edge F // p.Kept e}
  ends e := (firstEnd e.1, (p.partner e.1).elim (secondEnd e.1) fun e' => some (firstEnd e'))

namespace Pairing

variable (p : Pairing F)

theorem incident_glue_iff (v : Vertex F) {r : Edge F} (hr : p.Kept r) :
    (glue p).Incident v ⟨r, hr⟩ ↔
      firstEnd r = v ∨ (p.partner r).elim (secondEnd r) (fun e => some (firstEnd e)) = some v :=
  Iff.rfl

theorem isDangling_glue_iff {r : Edge F} (hr : p.Kept r) :
    (glue p).IsDangling ⟨r, hr⟩ ↔ (F r.1).IsDangling r.2 ∧ p.partner r = none := by
  show (p.partner r).elim (secondEnd r) (fun e => some (firstEnd e)) = none ↔ _
  cases p.partner r with
  | none => simp [secondEnd, Multipole.IsDangling]
  | some e => simp

noncomputable def emb (i : ι) : Embedding (F i) (glue p) where
  vmap v := ⟨i, v⟩
  emap e := ⟨p.rep ⟨i, e⟩, p.kept_rep _⟩
  vmap_injective _ _ h := sigma_mk_inj h
  emap_injective e e' h := by
    have h' : p.rep ⟨i, e⟩ = p.rep ⟨i, e'⟩ := congrArg Subtype.val h
    cases hd : p.drop ⟨i, e⟩ with
    | none =>
      rw [p.rep_of_kept hd] at h'
      cases hd' : p.drop ⟨i, e'⟩ with
      | none =>
        rw [p.rep_of_kept hd'] at h'
        exact sigma_mk_inj h'
      | some r =>
        rw [p.rep_of_drop hd'] at h'
        exact absurd (congrArg Sigma.fst h') (p.rep_ne ⟨i, e'⟩ r hd')
    | some r =>
      rw [p.rep_of_drop hd] at h'
      cases hd' : p.drop ⟨i, e'⟩ with
      | none =>
        rw [p.rep_of_kept hd'] at h'
        exact absurd (congrArg Sigma.fst h').symm (p.rep_ne ⟨i, e⟩ r hd)
      | some r' =>
        rw [p.rep_of_drop hd'] at h'
        subst h'
        exact sigma_mk_inj (p.drop_injective _ _ _ hd hd')
  incident_iff v e := by
    show (F i).Incident v e ↔ (glue p).Incident ⟨i, v⟩ ⟨p.rep ⟨i, e⟩, p.kept_rep _⟩
    rw [p.incident_glue_iff]
    cases hd : p.drop ⟨i, e⟩ with
    | none =>
      rw [p.rep_of_kept hd]
      cases hp : p.partner ⟨i, e⟩ with
      | none =>
        rw [Option.elim_none, firstEnd_mk_eq_mk_iff, secondEnd_mk_eq_some_mk_iff]
        exact Iff.rfl
      | some e' =>
        have hd' := p.partner_eq_some_iff.1 hp
        have hdang : ((F i).ends e).2 = none := p.rep_isDangling _ _ hd'
        rw [Option.elim_some, Option.some.injEq, firstEnd_mk_eq_mk_iff]
        show ((F i).ends e).1 = v ∨ ((F i).ends e).2 = some v ↔ _
        rw [hdang]
        simp only [reduceCtorEq, or_false]
        exact ⟨Or.inl, fun h => h.elim id fun h =>
          absurd (fst_eq_of_firstEnd_eq h) (p.rep_ne e' ⟨i, e⟩ hd')⟩
    | some r =>
      rw [p.rep_of_drop hd, p.partner_eq_some_iff.2 hd, Option.elim_some, Option.some.injEq,
        firstEnd_mk_eq_mk_iff]
      have hdang : ((F i).ends e).2 = none := p.dropped_isDangling _ _ hd
      show ((F i).ends e).1 = v ∨ ((F i).ends e).2 = some v ↔ _
      rw [hdang]
      simp only [reduceCtorEq, or_false]
      exact ⟨Or.inr, fun h => h.elim
        (fun h => absurd (fst_eq_of_firstEnd_eq h).symm (p.rep_ne ⟨i, e⟩ r hd)) id⟩
  exists_emap_eq := by
    intro v r hr
    obtain ⟨⟨j, g⟩, hkept⟩ := r
    change (glue p).Incident ⟨i, v⟩ ⟨⟨j, g⟩, hkept⟩ at hr
    rw [p.incident_glue_iff] at hr
    cases hp : p.partner ⟨j, g⟩ with
    | none =>
      rw [hp, Option.elim_none] at hr
      obtain rfl : j = i := hr.elim fst_eq_of_firstEnd_eq fst_eq_of_secondEnd_eq
      exact ⟨g, Subtype.ext (p.rep_of_kept hkept)⟩
    | some e' =>
      rw [hp, Option.elim_some, Option.some.injEq] at hr
      rcases hr with h | h
      · obtain rfl : j = i := fst_eq_of_firstEnd_eq h
        exact ⟨g, Subtype.ext (p.rep_of_kept hkept)⟩
      · obtain ⟨j', g'⟩ := e'
        obtain rfl : j' = i := fst_eq_of_firstEnd_eq h
        exact ⟨g', Subtype.ext (p.rep_of_drop (p.partner_eq_some_iff.1 hp))⟩

theorem emb_emap_of_kept {i : ι} {e : (F i).Edge} (h : p.Kept ⟨i, e⟩) :
    ((p.emb i).emap e).1 = ⟨i, e⟩ :=
  p.rep_of_kept h

theorem incident_mk_iff (i : ι) (v : (F i).Vertex) (r : (glue p).Edge) :
    (glue p).Incident ⟨i, v⟩ r ↔ ∃ e, (F i).Incident v e ∧ (p.emb i).emap e = r :=
  (p.emb i).incident_vmap_iff v r

theorem loopless (hF : ∀ i, (F i).Loopless) : (glue p).Loopless := by
  rintro ⟨⟨j, g⟩, hkept⟩ w h
  change (firstEnd ⟨j, g⟩, (p.partner ⟨j, g⟩).elim (secondEnd ⟨j, g⟩)
    (fun e => some (firstEnd e))) = (w, some w) at h
  rw [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases hp : p.partner ⟨j, g⟩ with
  | none =>
    rw [hp, Option.elim_none] at h
    exact hF j g _ (Prod.ext rfl (secondEnd_mk_eq_some_mk_iff.1 h))
  | some e' =>
    rw [hp, Option.elim_some, Option.some.injEq] at h
    exact p.rep_ne _ _ (p.partner_eq_some_iff.1 hp) (fst_eq_of_firstEnd_eq h)

def colouring (c : ∀ i, (F i).Edge → Fin k) (r : (glue p).Edge) : Fin k := c r.1.1 r.1.2

section Part

variable (S : ι → Prop) [DecidablePred S]

noncomputable def partEmap (e : (glue (p.restrict S)).Edge) : (glue p).Edge :=
  ⟨p.rep (total S e.1), p.kept_rep _⟩

theorem partEmap_emb_emap (i : {i // S i}) (e : (F i.1).Edge) :
    p.partEmap S (((p.restrict S).emb i).emap e) = (p.emb i.1).emap e :=
  Subtype.ext (p.rep_total_rep S ⟨i, e⟩)

theorem partEmap_injective : Function.Injective (p.partEmap S) := by
  rintro ⟨e, he⟩ ⟨e', he'⟩ h
  have h' : p.rep (total S e) = p.rep (total S e') := congrArg Subtype.val h
  have he₂ := (p.restrict_kept_iff S e).1 he
  have he₂' := (p.restrict_kept_iff S e').1 he'
  apply Subtype.ext
  show e = e'
  rcases he₂ with hk | ⟨r, hd, hS⟩ <;> rcases he₂' with hk' | ⟨r', hd', hS'⟩
  · rw [p.rep_of_kept hk, p.rep_of_kept hk'] at h'
    exact total_injective S h'
  · rw [p.rep_of_kept hk, p.rep_of_drop hd'] at h'
    refine absurd ?_ hS'
    rw [← h']
    exact e.1.2
  · rw [p.rep_of_drop hd, p.rep_of_kept hk'] at h'
    refine absurd ?_ hS
    rw [h']
    exact e'.1.2
  · rw [p.rep_of_drop hd, p.rep_of_drop hd'] at h'
    subst h'
    exact total_injective S (p.drop_injective _ _ _ hd hd')

noncomputable def partEmb : Embedding (glue (p.restrict S)) (glue p) where
  vmap v := ⟨v.1.1, v.2⟩
  emap := p.partEmap S
  vmap_injective := by
    rintro ⟨⟨i, hi⟩, v⟩ ⟨⟨i', hi'⟩, v'⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  emap_injective := p.partEmap_injective S
  incident_iff := by
    rintro ⟨⟨i, hi⟩, v⟩ r
    show (glue (p.restrict S)).Incident ⟨⟨i, hi⟩, v⟩ r ↔ (glue p).Incident ⟨i, v⟩ (p.partEmap S r)
    rw [(p.restrict S).incident_mk_iff, p.incident_mk_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, (p.partEmap_emb_emap S ⟨i, hi⟩ e).symm⟩
    · rintro ⟨e, he, h⟩
      refine ⟨e, he, p.partEmap_injective S ?_⟩
      rw [p.partEmap_emb_emap S ⟨i, hi⟩ e]
      exact h
  exists_emap_eq := by
    rintro ⟨⟨i, hi⟩, v⟩ r hr
    obtain ⟨e, -, rfl⟩ := (p.incident_mk_iff i v r).1 hr
    exact ⟨((p.restrict S).emb ⟨i, hi⟩).emap e, p.partEmap_emb_emap S ⟨i, hi⟩ e⟩

end Part

end Pairing

section Iso

variable {ι' : Type} [Fintype ι'] {F' : ι' → Multipole} {σ : ι ≃ ι'}
  {θ : ∀ i, Iso (F i) (F' (σ i))} {p : Pairing F} {p' : Pairing F'}

noncomputable def glueIso (hc : Carries σ θ p p') : Iso (glue p) (glue p') where
  vertexEquiv := mapVertex σ θ
  edgeEquiv := Equiv.ofBijective
    (fun r : (glue p).Edge => (⟨p'.rep (mapEdge σ θ r.1), p'.kept_rep _⟩ : (glue p').Edge))
    ⟨fun r r' h => Subtype.ext (rep_mapEdge_injective hc r.2 r'.2 (congrArg Subtype.val h)),
      fun s => by
        obtain ⟨r, hr, hrs⟩ := exists_kept_rep_mapEdge_eq hc s.2
        exact ⟨⟨r, hr⟩, Subtype.ext hrs⟩⟩
  incident_iff := by
    rintro ⟨i, v⟩ r
    show (glue p).Incident ⟨i, v⟩ r ↔
      (glue p').Incident ⟨σ i, (θ i).vertexEquiv v⟩ ⟨p'.rep (mapEdge σ θ r.1), p'.kept_rep _⟩
    rw [p.incident_mk_iff, p'.incident_mk_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨(θ i).edgeEquiv e, ((θ i).incident_iff v e).1 he, Subtype.ext ?_⟩
      show p'.rep ⟨σ i, (θ i).edgeEquiv e⟩ = p'.rep (mapEdge σ θ (p.rep ⟨i, e⟩))
      rw [rep_mapEdge_rep hc]
      rfl
    · rintro ⟨e', he', h⟩
      obtain ⟨e, rfl⟩ := (θ i).edgeEquiv.surjective e'
      refine ⟨e, ((θ i).incident_iff v e).2 he', Subtype.ext ?_⟩
      have h' : p'.rep (mapEdge σ θ ⟨i, e⟩) = p'.rep (mapEdge σ θ r.1) := congrArg Subtype.val h
      rw [← rep_mapEdge_rep hc ⟨i, e⟩] at h'
      exact rep_mapEdge_injective hc (p.kept_rep _) r.2 h'
  isDangling_iff := by
    rintro ⟨r, hr⟩
    show (glue p).IsDangling ⟨r, hr⟩ ↔
      (glue p').IsDangling ⟨p'.rep (mapEdge σ θ r), p'.kept_rep _⟩
    rw [p.isDangling_glue_iff, p'.isDangling_glue_iff]
    cases hd : p'.drop (mapEdge σ θ r) with
    | none =>
      rw [p'.rep_of_kept hd]
      obtain ⟨j, g⟩ := r
      rw [mapEdge_mk]
      refine and_congr ((θ j).isDangling_iff g) ?_
      rw [p.partner_eq_none_iff, p'.partner_eq_none_iff]
      constructor
      · intro h e' he'
        obtain ⟨e, rfl⟩ := (mapEdge σ θ).surjective e'
        rcases (hc e ⟨j, g⟩).2 (Or.inl he') with h' | h'
        · exact h e h'
        · exact hr.not_drop _ h'
      · intro h e he
        rcases (hc e ⟨j, g⟩).1 (Or.inl he) with h' | h'
        · exact h _ h'
        · exact false_of_eq_none_of_eq_some hd h'
    | some s =>
      rw [p'.rep_of_drop hd]
      have h1 : p'.partner s = some (mapEdge σ θ r) := p'.partner_eq_some_iff.2 hd
      have h2 : p.partner r ≠ none := fun hn => by
        obtain ⟨e, rfl⟩ := (mapEdge σ θ).surjective s
        rcases (hc r e).2 (Or.inl hd) with h' | h'
        · exact hr.not_drop _ h'
        · exact p.partner_eq_none_iff.1 hn e h'
      constructor
      · rintro ⟨-, h⟩
        exact absurd h h2
      · rintro ⟨-, h⟩
        exact (false_of_eq_none_of_eq_some h h1).elim

end Iso

end KempeClawFree.MultipoleOperations.Glue

