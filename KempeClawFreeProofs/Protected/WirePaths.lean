import KempeClawFreeProofs.Protected.DirectPathModel
import KempeClawFreeProofs.Three.W3

/-! # Whole Second Paths of Three-Color Wire Negators -/

namespace KempeClawFreeProofs.Protected.WirePaths

open KempeClawFree.Multipoles KempeClawFreeProofs.Multipole KempeClawFreeProofs.Negator
  KempeClawFreeProofs.Kempe KempeClawFreeProofs.Protected.ChainTools
  KempeClawFreeProofs.Protected.DirectPaths
open KempeClawFreeProofs.Three (third w3Colouring w3Colouring_isColouring edge exists_eq_edge)

def Data (h a b c d : Fin 3) : Prop :=
  a ≠ h ∧ b ≠ h ∧ c ≠ h ∧ d ≠ h ∧ (a = b ↔ c ≠ d)

instance dataDecidable (h a b c d : Fin 3) : Decidable (Data h a b c d) := by
  unfold Data
  infer_instance

def changed (h a b c d : Fin 3) : (negator 3).Edge → Fin 3 :=
  w3Colouring a (third h b) c (third h d)

def pathTail (a c : Fin 3) : List (negator 3).Edge :=
  if a = c then [edge .t, edge .o, edge .p, edge .v, edge .d]
  else [edge .u, edge .d]

def path (a c : Fin 3) : List (negator 3).Edge := inputB (le_refl 3) :: pathTail a c

instance incidentDecidable (v : (negator 3).Vertex) (e : (negator 3).Edge) :
    Decidable ((negator 3).Incident v e) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

instance shareDecidable : DecidableRel (shareGraph (negator 3)).Adj :=
  fun e f => inferInstanceAs (Decidable
    (e ≠ f ∧ ∃ v, (negator 3).Incident v e ∧ (negator 3).Incident v f))

instance twoColourDecidable (c : (negator 3).Edge → Fin 3) (a b : Fin 3) :
    DecidableRel (twoColourGraph c a b).Adj :=
  fun e f => inferInstanceAs (Decidable
    ((shareGraph (negator 3)).Adj e f ∧ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b)))

theorem changed_legal (h a b c d : Fin 3) (hD : Data h a b c d) :
    a = third h b ↔ c ≠ third h d := by
  revert h a b c d
  decide

theorem related (h a b c d : Fin 3) (hD : Data h a b c d) :
    PRelated (pairLeft h) (pairRight h) (w3Colouring a b c d) (changed h a b c d) := by
  intro e
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  revert h a b c d x
  decide

theorem support (h a b c d : Fin 3) (hD : Data h a b c d) (e : (negator 3).Edge) :
    w3Colouring a b c d e ≠ changed h a b c d e ↔ e ∈ path a c := by
  obtain ⟨x, rfl⟩ := exists_eq_edge e
  revert h a b c d x
  decide

theorem follows (h a b c d : Fin 3) (hD : Data h a b c d) :
    Follows (twoColourGraph (w3Colouring a b c d) (pairLeft h) (pairRight h)).Adj
      (inputB (le_refl 3)) (pathTail a c) := by
  revert h a b c d
  decide

theorem output_mem_path (a c : Fin 3) : outputD (le_refl 3) ∈ path a c := by
  revert a c
  decide

theorem chain (h a b c d : Fin 3) (hD : Data h a b c d) :
    IsChain (w3Colouring a b c d) (pairLeft h) (pairRight h)
      (difference (w3Colouring a b c d) (changed h a b c d)) := by
  have hc := w3Colouring_isColouring a b c d hD.2.2.2.2
  have hd := w3Colouring_isColouring a (third h b) c (third h d) (changed_legal h a b c d hD)
  apply KempeClawFreeProofs.Cut.isChain_of_isClosed
    (difference_closed hc hd (related h a b c d hD)) (e₀ := inputB (le_refl 3))
  · exact (support h a b c d hD _).2 List.mem_cons_self
  · intro e he
    exact reachable_of_follows (follows h a b c d hD) ((support h a b c d hD e).1 he)

theorem input_changed (h a b c d : Fin 3) (hD : Data h a b c d) :
    inputB (le_refl 3) ∈ difference (w3Colouring a b c d) (changed h a b c d) :=
  (support h a b c d hD _).2 List.mem_cons_self

theorem output_changed (h a b c d : Fin 3) (hD : Data h a b c d) :
    outputD (le_refl 3) ∈ difference (w3Colouring a b c d) (changed h a b c d) :=
  (support h a b c d hD _).2 (output_mem_path a c)

end KempeClawFreeProofs.Protected.WirePaths
