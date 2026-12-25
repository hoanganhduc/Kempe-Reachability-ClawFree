import KempeClawFree.AddedColours
import KempeClawFreeProofs.Adding.SeriesGlueExpansion

/-! # Additive Series Indices Under Terminal Gluing -/

namespace KempeClawFreeProofs.Adding.SeriesGlue

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Glue
open scoped Classical

variable {ι : Type} [Fintype ι] {A : ι → Multipole}
  (n : ∀ i, (A i).Edge → ℕ) (p : Pairing A)

export KempeClawFree.AddedColours.Adding.SeriesGlue (localCount)

export KempeClawFree.AddedColours.Adding.SeriesGlue (count)

export KempeClawFree.AddedColours.Adding.SeriesGlue (count_none)

export KempeClawFree.AddedColours.Adding.SeriesGlue (count_some)

theorem count_emb_of_drop (e r : Edge A) (hd : p.drop e = some r) :
    count n p ((p.emb e.1).emap e.2) = localCount n r + localCount n e := by
  have he : (p.emb e.1).emap e.2 = ⟨r, p.rep_kept e r hd⟩ :=
    Subtype.ext (p.rep_of_drop hd)
  rw [he]
  exact count_some n p _ e (p.partner_eq_some_iff.mpr hd)

theorem count_emb_rep_of_drop (e r : Edge A) (hd : p.drop e = some r) :
    count n p ((p.emb r.1).emap r.2) = localCount n r + localCount n e := by
  have he : (p.emb r.1).emap r.2 = ⟨r, p.rep_kept e r hd⟩ :=
    Subtype.ext (p.rep_of_kept (p.rep_kept e r hd))
  rw [he]
  exact count_some n p _ e (p.partner_eq_some_iff.mpr hd)

theorem count_emb_unpaired (e : Edge A) (hd : p.drop e = none) (hp : p.partner e = none) :
    count n p ((p.emb e.1).emap e.2) = localCount n e := by
  have he : (p.emb e.1).emap e.2 = ⟨e, hd⟩ := Subtype.ext (p.rep_of_kept hd)
  rw [he]
  exact count_none n p _ hp

export KempeClawFree.AddedColours.Adding.SeriesGlue (LocalDigon)

export KempeClawFree.AddedColours.Adding.SeriesGlue (GlobalDigon)

export KempeClawFree.AddedColours.Adding.SeriesGlue (digonToGlobal)

export KempeClawFree.AddedColours.Adding.SeriesGlue (digonToLocal)

export KempeClawFree.AddedColours.Adding.SeriesGlue (digonToLocal_toGlobal)

export KempeClawFree.AddedColours.Adding.SeriesGlue (digonToGlobal_toLocal)

export KempeClawFree.AddedColours.Adding.SeriesGlue (digonEquiv)

theorem sum_count : ∑ r : (glue p).Edge, count n p r = ∑ e : Edge A, localCount n e := by
  have h := Fintype.card_congr (digonEquiv n p)
  simpa only [LocalDigon, GlobalDigon, Fintype.card_sigma, Fintype.card_fin] using h.symm

/-- The global count is the sum of the component counts. -/
theorem sum_count_components :
    ∑ r : (glue p).Edge, count n p r = ∑ i, ∑ e : (A i).Edge, n i e := by
  rw [sum_count]
  exact Fintype.sum_sigma (fun e : Edge A => localCount n e)

end KempeClawFreeProofs.Adding.SeriesGlue
