import KempeClawFree.Executable
import KempeClawFreeProofs.Protected.Source.Reduction

namespace KempeClawFreeProofs.Executable.SourceView

open KempeClawFree.Executable
open KempeClawFree.Executable.SourceView

open KempeClawFree.ProtectedSource
open KempeClawFree.ConstraintLogic

variable {G : Graph} [DecidableEq G.V] [DecidableEq G.E] (D : SourceView G)

theorem bitWeight_value (K : VertexType) (j : Slot) :
    1 + (bitWeight K j).val = slotWeight K j := by
  cases K <;> fin_cases j <;> decide

theorem data_incidence (p : Fin D.data.m × Bool) :
    D.data.incidence p =
      (D.vertices.equiv.symm (G.incidence (D.edges.equiv p.1, p.2)).1,
       (G.incidence (D.edges.equiv p.1, p.2)).2) := by
  rcases p with ⟨e,b⟩
  cases b <;> simp [SlottedSourceData.incidence, data, D.inc_eq]

theorem data_incidenceInv (p : Fin D.data.n × Slot) :
    D.data.incidenceInv p =
      (D.edges.equiv.symm (G.incidence.symm (D.vertices.equiv p.1,p.2)).1,
       (G.incidence.symm (D.vertices.equiv p.1,p.2)).2) := by
  simp [SlottedSourceData.incidenceInv, data, D.slotAt_eq]

theorem data_kind (v : Fin D.data.n) :
    D.data.kind.get v = G.vertexType (D.vertices.equiv v) := by
  simp only [data, KempeClawFree.Executable.Target.vector_get_ofFn, D.kind_eq]

theorem data_weight (e : Fin D.data.m) :
    D.data.toSourceData.edgeWeight e = G.weight (D.edges.equiv e) := by
  simp only [SourceData.edgeWeight, data, KempeClawFree.Executable.Target.vector_get_ofFn, D.kind_eq, D.inc_eq,
    bitWeight_value]
  rfl

theorem valid : D.data.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e,b⟩
    simp [data_incidence, data_incidenceInv]
  · rintro ⟨v,j⟩
    simp [data_incidence, data_incidenceInv]
  · rintro ⟨e,b⟩
    rw [data_incidence, data_kind, data_weight, Equiv.apply_symm_apply]
    exact (G.weight_end (D.edges.equiv e) b).symm

theorem localState_data (x : G.Orientation) (v : Fin D.data.n) (j : Slot) :
    (D.data.graph (valid D)).localState (fun e => x (D.edges.equiv e)) v j =
      G.localState x (D.vertices.equiv v) j := by
  simp [Graph.localState, Graph.edgeAt, Graph.endAt, SlottedSourceData.graph,
    data_incidenceInv]
  rfl

theorem legal_data_iff (x : G.Orientation) :
    (D.data.graph (valid D)).IsLegal (fun e => x (D.edges.equiv e)) ↔ G.IsLegal x := by
  have hs (v : Fin D.data.n) := funext (localState_data D x v)
  constructor
  · intro h v
    have hv := h (D.vertices.equiv.symm v)
    change IsLegalState (D.data.kind.get (D.vertices.equiv.symm v)) _ at hv
    rw [data_kind, hs, Equiv.apply_symm_apply] at hv
    exact hv
  · intro h v
    change IsLegalState (D.data.kind.get v) _
    rw [data_kind, hs]
    exact h _

def encode (x : G.LegalConfiguration) : (D.data.graph (valid D)).LegalConfiguration :=
  ⟨fun e => x.1 (D.edges.equiv e), ((legal_data_iff D) x.1).mpr x.2⟩

def decode (x : (D.data.graph (valid D)).LegalConfiguration) : G.LegalConfiguration :=
  ⟨fun e => x.1 (D.edges.equiv.symm e), ((legal_data_iff D) _).mp (by simpa using x.2)⟩

@[simp] theorem decode_encode (x : G.LegalConfiguration) : (decode D) ((encode D) x) = x := by
  apply Subtype.ext
  funext e
  simp [decode, encode]

@[simp] theorem encode_decode (x : (D.data.graph (valid D)).LegalConfiguration) :
    (encode D) ((decode D) x) = x := by
  apply Subtype.ext
  funext e
  simp [decode, encode]

def reduction : Reduction G (D.data.graph (valid D)) where
  up := (encode D)
  down := (decode D)
  forward := by
    rintro x y ⟨e,he,hrest⟩
    apply Relation.ReflTransGen.single
    refine ⟨D.edges.equiv.symm e, ?_, ?_⟩
    · simpa [encode] using he
    · intro f hf
      apply hrest
      intro heq
      exact hf ((D.edges.equiv.eq_symm_apply).mpr heq)
  backward := by
    rintro x y ⟨e,he,hrest⟩
    apply Relation.ReflTransGen.single
    refine ⟨D.edges.equiv e, ?_, ?_⟩
    · simpa [decode] using he
    · intro f hf
      apply hrest
      intro heq
      exact hf ((D.edges.equiv.symm_apply_eq).mp heq)
  recover x := by rw [decode_encode]; exact Relation.ReflTransGen.refl

theorem reachable_iff (x y : G.LegalConfiguration) :
    G.Reachable x y ↔ (D.data.graph (valid D)).Reachable ((encode D) x) ((encode D) y) :=
  (reduction D).reachable_iff x y

end KempeClawFreeProofs.Executable.SourceView

namespace KempeClawFree.Executable.SourceView
export KempeClawFreeProofs.Executable.SourceView (bitWeight_value data_incidence data_incidenceInv data_kind data_weight valid localState_data legal_data_iff encode decode decode_encode encode_decode reduction reachable_iff)
end KempeClawFree.Executable.SourceView
