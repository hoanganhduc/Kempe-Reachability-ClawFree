import KempeClawFree.CanonicalColourings
import KempeClawFreeProofs.Protected.Network
import KempeClawFreeProofs.Protected.GateColouring
import KempeClawFreeProofs.Protected.Projection
import KempeClawFreeProofs.Three.Canonical

/-! # Canonical Colorings of the Network -/

namespace KempeClawFreeProofs.Protected.Three

open KempeClawFree.Multipoles KempeClawFree.ConstraintLogic KempeClawFreeProofs.Multipole
  KempeClawFreeProofs.Glue KempeClawFreeProofs.Negator KempeClawFreeProofs.Protected.Gates
  KempeClawFreeProofs.Protected.Network
open KempeClawFreeProofs.Gates (input output)
open KempeClawFreeProofs.Source (Slot State IsLegalState)
open KempeClawFreeProofs.Three (third missing w3Colouring w3Colouring_isColouring
  w3Colouring_inputA w3Colouring_inputB w3Colouring_outputC w3Colouring_outputD
  w3Colouring_residual ne_third perm_third xor_eq_true_iff xor_parity_bool
  decide_succ_mod_two secondPath swap_secondPath third_third_left)

variable (I : Input)

export KempeClawFree.CanonicalColourings.Protected.Three (tauZ)

export KempeClawFree.CanonicalColourings.Protected.Three (tauZ_injective)

export KempeClawFree.CanonicalColourings.Protected.Three (tauZ_bijective)

export KempeClawFree.CanonicalColourings.Protected.Three (tauZPerm)

theorem tauZ_third (τ : I.X.TaitColouring) (z : I.X.V) (a b : Fin 3) :
    tauZ I τ z (third a b) = third (tauZ I τ z a) (tauZ I τ z b) :=
  perm_third (tauZPerm I τ z) a b


/-! ## The Triangle -/

/- The coloring of the triangle at `z` (`def:encoder`(a)): the side joining the two slots other
than `j` and the residual edge at slot `j` both have the color `τ_z(j)`. -/
export KempeClawFree.CanonicalColourings.Protected.Three (triComp)

theorem triComp_side (τ : I.X.TaitColouring) (z : I.X.V) (j : Fin 3) :
    triComp I τ z (KempeClawFreeProofs.Gates.side j) = tauZ I τ z (j + 2) := rfl


theorem triComp_pendant (τ : I.X.TaitColouring) (z : I.X.V) (j : Fin 3) (m : Fin (3 - 2)) :
    triComp I τ z (KempeClawFreeProofs.Gates.pendant j m) = tauZ I τ z j := rfl


/-- The triangle is properly colored: the labels `j`, `j + 2` and `j + 1` of its three edges at
`S_j` are pairwise distinct, so `τ_z` gives them distinct colors. -/
theorem triComp_isColouring (τ : I.X.TaitColouring) (z : I.X.V) :
    (KempeClawFreeProofs.Gates.triangle 3).IsColouring 3 (triComp I τ z) := by
  have hinj := tauZ_injective I τ z
  have hne1 : ∀ v : Fin 3, v ≠ v + 2 := by decide
  have hne2 : ∀ v : Fin 3, v ≠ v + 2 + 2 := by decide
  have hne3 : ∀ v : Fin 3, v + 2 ≠ v + 2 + 2 := by decide
  rintro v e f he hf hef
  rw [KempeClawFreeProofs.Gates.incident_triangle_iff] at he hf
  rcases he with rfl | rfl | ⟨m, rfl⟩ <;> rcases hf with rfl | rfl | ⟨m', rfl⟩ <;>
    simp only [triComp_side, triComp_pendant] <;>
    first
      | exact absurd rfl hef
      | exact hinj.ne (hne1 v)
      | exact hinj.ne (hne1 v).symm
      | exact hinj.ne (hne2 v)
      | exact hinj.ne (hne2 v).symm
      | exact hinj.ne (hne3 v)
      | exact hinj.ne (hne3 v).symm
      | exact absurd (congrArg (KempeClawFreeProofs.Gates.pendant v) (Fin.ext (by have := m.2; have := m'.2; omega)))
          hef


/-! ## The Ends of a Wire -/

/-- The bit `p_z(j)` differs at the two ends of an edge exactly when the wire has an even number
of negators (`def:network`). -/
theorem wireLength_mod_two_eq_one_iff (f : I.X.E) :
    I.wireLength f % 2 = 1 ↔
      pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) =
        pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) := by
  show (if pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
      = pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) then 3 else 2) % 2 = 1 ↔ _
  split_ifs with h
  · exact iff_of_true (by decide) h
  · exact iff_of_false (by decide) h


/-- The local state at the second end of an edge, at its slot, is the complement of the local
state at the first end, at its slot: a legal configuration directs every edge towards exactly one
end. -/
theorem localState_endV_true (x : I.X.LegalConfiguration) (f : I.X.E) :
    I.X.localState x.1 (I.endV f true) (I.endSlot f true) =
      !(I.X.localState x.1 (I.endV f false) (I.endSlot f false)) := by
  simp only [I.X.localState_end]
  cases x.1 f <;> rfl


/-- `τ_z(s_z(f)) = τ(f)`: the color that `τ_z` assigns to the slot of `f` at an end `z` is the
Tait color of `f`. -/
theorem tauZ_endSlot (τ : I.X.TaitColouring) (f : I.X.E) (e : Bool) :
    tauZ I τ (I.endV f e) (I.endSlot f e) = τ f := by
  show τ (I.X.edgeAt (I.endV f e) (I.endSlot f e)) = τ f
  rw [I.edgeAt_endSlot]


/-! ## The States of the Wire Connectors -/

/- The first coordinate of the connector `κ_i` of the wire of `f` (`def:encoder`(b)): the color
`τ_u(γ_{θ(u)}(s_u(f)))` before the last connector, and `τ_v(γ_{θ(v)}(s_v(f)))` at the last
connector. -/
export KempeClawFree.CanonicalColourings.Protected.Three (kappaFirst)

/- Whether the connector `κ_i` of the wire of `f` is equal (`def:encoder`(b)): the equality type
of `κ_0`, read from the slot rule at the first end, alternates along the wire. -/
export KempeClawFree.CanonicalColourings.Protected.Three (kappaEqual)

/- The second coordinate of the connector `κ_i` of the wire of `f` (`def:encoder`(b)): the first
coordinate if `κ_i` is equal, and otherwise the color of `P_f` other than the first
coordinate. -/
export KempeClawFree.CanonicalColourings.Protected.Three (kappaSecond)

/- The coloring of the negator `w_i` of the wire of `f` (`def:encoder`(b)): the coloring of
`lem:w3`(a) for the states of `κ_i` and `κ_{i+1}`. -/
export KempeClawFree.CanonicalColourings.Protected.Three (wireComp)

/-- `κ_i` is equal exactly when its two coordinates agree: the first coordinate always lies
outside `P_f`'s complement, so it never equals the alternative second coordinate. -/
theorem kappaFirst_eq_kappaSecond_iff (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f + 1)) :
    kappaFirst I τ f i = kappaSecond I τ x f i ↔ kappaEqual I x f i = true := by
  have hne : kappaFirst I τ f i ≠ τ f := by
    unfold kappaFirst
    split_ifs with h
    · rw [← tauZ_endSlot I τ f false]
      exact (tauZ_injective I τ _).ne (gamma_ne _ _)
    · rw [← tauZ_endSlot I τ f true]
      exact (tauZ_injective I τ _).ne (gamma_ne _ _)
  unfold kappaSecond
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (ne_third (Ne.symm hne)).2 h


/-! ## The Connector at the First End Matches the Gate -/

theorem kappaEqual_zero (x : I.X.LegalConfiguration) (f : I.X.E) :
    kappaEqual I x f 0 =
      xor (I.X.localState x.1 (I.endV f false) (I.endSlot f false))
        (pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)) := by
  unfold kappaEqual
  simp


theorem kappaFirst_zero (τ : I.X.TaitColouring) (f : I.X.E) :
    kappaFirst I τ f 0 = tauZ I τ (I.endV f false) (gamma (I.X.vertexType (I.endV f false)) (I.endSlot f false)) := by
  unfold kappaFirst
  rw [ite_eq_left (by have := I.two_le_wireLength f; simp only [Fin.val_zero]; omega)]


/-- `κ_0` is the connector at slot `s_u(f)` of the gate at the first end `u`
(`lem:encoder-local`): the two coordinates match the slot rule of `def:gate-colouring`,
read through `τ_u`. -/
theorem kappaSecond_zero (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) :
    kappaSecond I τ x f 0 =
      tauZ I τ (I.endV f false)
        (slotSecond (I.X.vertexType (I.endV f false)) (I.endSlot f false)
          (I.X.localState x.1 (I.endV f false) (I.endSlot f false))) := by
  unfold kappaSecond slotSecond
  rw [kappaFirst_zero]
  by_cases hb : I.X.localState x.1 (I.endV f false) (I.endSlot f false) =
      pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)
  · rw [ite_eq_left hb, ite_eq_right (by
        rw [kappaEqual_zero, hb]
        cases pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false) <;> decide),
      ← tauZ_endSlot I τ f false, ← tauZ_third]
  · rw [ite_eq_right hb, ite_eq_left (by rw [kappaEqual_zero]; exact (xor_eq_true_iff _ _).2 hb)]


/-! ## The Connector at the Second End Matches the Gate -/

theorem kappaFirst_last (τ : I.X.TaitColouring) (f : I.X.E) :
    kappaFirst I τ f (Fin.last _) = tauZ I τ (I.endV f true) (gamma (I.X.vertexType (I.endV f true)) (I.endSlot f true)) := by
  unfold kappaFirst
  rw [ite_eq_right (by rw [Fin.val_last]; have := I.two_le_wireLength f; omega)]


theorem kappaEqual_last (x : I.X.LegalConfiguration) (f : I.X.E) :
    kappaEqual I x f (Fin.last _) =
      xor (xor (I.X.localState x.1 (I.endV f false) (I.endSlot f false))
            (pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false)))
        (decide (I.wireLength f % 2 = 1)) := by
  unfold kappaEqual
  rw [Fin.val_last]


/-- `κ_q`'s equality type, read from `κ_0`'s and the parity of `q`, is the equality type that the
slot rule gives directly at the second end (`lem:encoder-local`): the choice of `q_f` in
`def:network` is exactly what makes the two parts of `def:encoder` agree. -/
theorem kappaEqual_last_eq (x : I.X.LegalConfiguration) (f : I.X.E) :
    kappaEqual I x f (Fin.last _) =
      xor (I.X.localState x.1 (I.endV f true) (I.endSlot f true))
        (pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true)) := by
  rw [kappaEqual_last, localState_endV_true I x f,
    (decide_eq_decide).2 (wireLength_mod_two_eq_one_iff I f)]
  exact xor_parity_bool _ _ _


/-- `κ_q` is the connector at slot `s_v(f)` of the gate at the second end `v`
(`lem:encoder-local`). -/
theorem kappaSecond_last (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) :
    kappaSecond I τ x f (Fin.last _) =
      tauZ I τ (I.endV f true)
        (slotSecond (I.X.vertexType (I.endV f true)) (I.endSlot f true)
          (I.X.localState x.1 (I.endV f true) (I.endSlot f true))) := by
  unfold kappaSecond slotSecond
  rw [kappaFirst_last]
  by_cases hb : I.X.localState x.1 (I.endV f true) (I.endSlot f true) =
      pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true)
  · rw [ite_eq_left hb, ite_eq_right (by
        rw [kappaEqual_last_eq, hb]
        cases pBit (I.X.vertexType (I.endV f true)) (I.endSlot f true) <;> decide),
      ← tauZ_endSlot I τ f true, ← tauZ_third]
  · rw [ite_eq_right hb, ite_eq_left (by rw [kappaEqual_last_eq]; exact (xor_eq_true_iff _ _).2 hb)]


/-! ## Consecutive Connectors Alternate -/


/-- Consecutive connectors of a wire have opposite equality types (`lem:encoder-local`): the
type of `κ_0` alternates along the wire. -/
theorem kappaEqual_castSucc_ne_succ (x : I.X.LegalConfiguration) (f : I.X.E)
    (i : Fin (I.wireLength f)) :
    kappaEqual I x f i.castSucc ≠ kappaEqual I x f i.succ := by
  have hval : (i.succ : Fin (I.wireLength f + 1)).val = i.castSucc.val + 1 := by simp
  unfold kappaEqual
  rw [hval, decide_succ_mod_two]
  cases (xor (I.X.localState x.1 (I.endV f false) (I.endSlot f false))
      (pBit (I.X.vertexType (I.endV f false)) (I.endSlot f false))) <;>
    cases (decide (i.castSucc.val % 2 = 1)) <;> decide


/-- The two connectors of every wire negator have opposite equality types (part of
`lem:encoder-local`, the hypothesis of `lem:w3`(a) for `wireComp`). -/
theorem wireComp_isColouring_aux (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f)) :
    kappaFirst I τ f i.castSucc = kappaSecond I τ x f i.castSucc ↔
      kappaFirst I τ f i.succ ≠ kappaSecond I τ x f i.succ := by
  have h1 := kappaFirst_eq_kappaSecond_iff I τ x f i.castSucc
  have h2 := kappaFirst_eq_kappaSecond_iff I τ x f i.succ
  have h3 := kappaEqual_castSucc_ne_succ I x f i
  constructor
  · intro heq hne
    exact h3 ((h1.1 heq).trans (h2.1 hne).symm)
  · intro hne
    rw [h1]
    rcases Bool.eq_false_or_eq_true (kappaEqual I x f i.castSucc) with hct | hcf
    · exact hct
    · exfalso
      apply hne
      rw [h2]
      rcases Bool.eq_false_or_eq_true (kappaEqual I x f i.succ) with hst | hsf
      · exact hst
      · exact absurd (hcf.trans hsf.symm) h3


/-- `κ_0`'s and `κ_q`'s first coordinate is never the Tait color of `f` itself. -/
theorem tauZ_gamma_ne (τ : I.X.TaitColouring) (f : I.X.E) (e : Bool) :
    tauZ I τ (I.endV f e) (gamma (I.X.vertexType (I.endV f e)) (I.endSlot f e)) ≠ τ f := by
  rw [← tauZ_endSlot I τ f e]
  exact (tauZ_injective I τ _).ne (gamma_ne _ _)


/-- `κ_i`'s first coordinate is never the Tait color of `f`, at either end of the wire. -/
theorem kappaFirst_ne_tau (τ : I.X.TaitColouring) (f : I.X.E)
    (i : Fin (I.wireLength f + 1)) : kappaFirst I τ f i ≠ τ f := by
  unfold kappaFirst
  split_ifs with h
  · exact tauZ_gamma_ne I τ f false
  · exact tauZ_gamma_ne I τ f true


/-- Both second coordinates also avoid the omitted Tait color. -/
theorem kappaSecond_ne_tau (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f + 1)) : kappaSecond I τ x f i ≠ τ f := by
  unfold kappaSecond
  split_ifs
  · exact kappaFirst_ne_tau I τ f i
  · exact (ne_third (kappaFirst_ne_tau I τ f i).symm).1.symm


/-- If `a`, `b`, `c`, `d` avoid the color `h` and exactly one of `a = b` and `c = d` holds, then
`missing a b c d = h`. -/
theorem missing_of_avoid (h a b c d : Fin 3) (ha : a ≠ h) (hb : b ≠ h)
    (hc : c ≠ h) (hd : d ≠ h) (halt : a = b ↔ c ≠ d) : missing a b c d = h := by
  revert h a b c d
  decide


theorem wireComp_residual (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (f : I.X.E) (i : Fin (I.wireLength f)) (m : Fin (3 - 2)) :
    wireComp I τ x f i (residual m) = τ f :=
  missing_of_avoid _ _ _ _ _ (kappaFirst_ne_tau I τ f i.castSucc)
    (kappaSecond_ne_tau I τ x f i.castSucc) (kappaFirst_ne_tau I τ f i.succ)
    (kappaSecond_ne_tau I τ x f i.succ) (wireComp_isColouring_aux I τ x f i)


/-- The source's global promise supplies precisely the gate-table domain. -/
theorem allowed_localState (x : I.X.LegalConfiguration) (z : I.X.V) :
    Allowed (I.X.vertexType z) (I.X.localState x.1 z) :=
  ⟨x.2 z, fun hz => I.isProtected x.1 x.2 z hz⟩


/-! ## The Coloring of the Network -/

variable (hk : 3 ≤ 3)

/- The coloring of the components of the network (`def:encoder`): the gate at `z` by
`τ_z ∘ Σ_{θ(z)}(x|_z)`, the triangle at `z` by `triComp`, and the negator `w_i` of the wire of `f`
by `wireComp`. -/
export KempeClawFree.CanonicalColourings.Protected.Three (netComp)

/-- The two components of every pair of the network agree (`lem:encoder-local`): this is what
makes `def:encoder` well defined. -/
theorem netComp_agree (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    ∀ e r, (I.netPairs hk).toPairing.drop e = some r →
      netComp I hk τ x e.1 e.2 = netComp I hk τ x r.1 r.2 :=
  (I.netPairs hk).agree (netComp I hk τ x) (by
    rintro ⟨f, ⟨i, b⟩ | ⟨e, b⟩ | ⟨e, m⟩⟩
    · -- The output connector of `w_i` is the input connector of `w_{i+1}`.
      show wireComp I τ x f ⟨i.val + 1, by omega⟩ (input hk b) =
        wireComp I τ x f ⟨i.val, by omega⟩ (output hk b)
      have hidx : (⟨i.val + 1, by omega⟩ : Fin (I.wireLength f)).castSucc =
          (⟨i.val, by omega⟩ : Fin (I.wireLength f)).succ := Fin.ext (by simp)
      unfold wireComp input output
      cases b
      · rw [w3Colouring_inputA, w3Colouring_outputC, hidx]
      · rw [w3Colouring_inputB, w3Colouring_outputD, hidx]
    · -- The connector of the end negator is the slot of the gate at that end.
      cases e
      · show wireComp I τ x f (I.endNeg f false) (Input.endConnector hk false b) =
          tauZ I τ (I.endV f false)
            (sigma hk (I.X.vertexType (I.endV f false))
              (I.X.localState x.1 (I.endV f false)) (slot hk _ (I.endSlot f false) b))
        rw [sigma_slot]
        have h0 : (I.endNeg f false : Fin (I.wireLength f)).castSucc
            = (0 : Fin (I.wireLength f + 1)) := Fin.ext (by simp [Input.endNeg])
        unfold wireComp Input.endConnector input output
        cases b
        · rw [w3Colouring_inputA, h0, kappaFirst_zero]; rfl
        · rw [w3Colouring_inputB, h0, kappaSecond_zero]; rfl
      · show wireComp I τ x f (I.endNeg f true) (Input.endConnector hk true b) =
          tauZ I τ (I.endV f true)
            (sigma hk (I.X.vertexType (I.endV f true))
              (I.X.localState x.1 (I.endV f true)) (slot hk _ (I.endSlot f true) b))
        rw [sigma_slot]
        have hq : (I.endNeg f true : Fin (I.wireLength f)).succ = Fin.last (I.wireLength f) := by
          refine Fin.ext ?_
          simp only [Fin.val_succ, Input.endNeg, Fin.val_last]
          have := I.two_le_wireLength f
          omega
        unfold wireComp Input.endConnector input output
        cases b
        · rw [w3Colouring_outputC, hq, kappaFirst_last]; rfl
        · rw [w3Colouring_outputD, hq, kappaSecond_last]; rfl
    · show wireComp I τ x f (I.endNeg f e) (residual m) =
        triComp I τ (I.endV f e) (KempeClawFreeProofs.Gates.pendant (I.endSlot f e) m)
      rw [triComp_pendant, tauZ_endSlot]
      exact wireComp_residual I τ x f (I.endNeg f e) m)


/-! ## The Canonical Coloring -/

/- `C_x`, the canonical coloring of `def:encoder`. -/
export KempeClawFree.CanonicalColourings.Protected.Three (canonical)

/-- `C_x` restricts to the gate at `z` as `τ_z ∘ Σ_{θ(z)}(x|_z)` (part of
`lem:encoder-local`). -/
theorem gateEmb_restrict_canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration)
    (z : I.X.V) :
    (I.gateEmb hk z).restrict (canonical I hk τ x) =
      fun e => tauZ I τ z (sigma hk (I.X.vertexType z) (I.X.localState x.1 z) e) :=
  (I.netPairs hk).toPairing.restrict_colouring (netComp I hk τ x) (netComp_agree I hk τ x)
    (I.gateIdx z)


/-- `C_x` is a coloring of `F^3_X` (`lem:encoder-local`). -/
theorem canonical_isColouring (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    (I.network hk).IsColouring 3 (canonical I hk τ x) :=
  (I.netPairs hk).toPairing.isColouring_colouring (netComp I hk τ x) (netComp_agree I hk τ x) (by
    rintro ((z | z) | ⟨f, i⟩)
    · exact fun v e g he hg heg => (tauZ_injective I τ z).ne
        (sigma_isColouring hk (I.X.vertexType z) (I.X.localState x.1 z)
          (allowed_localState I x z) v e g he hg heg)
    · exact triComp_isColouring I τ z
    · exact w3Colouring_isColouring _ _ _ _ (wireComp_isColouring_aux I τ x f i))


/-- The gate at `z` represents the local state of `x` at `z` (`lem:encoder-local`). -/
theorem gateState_canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) (z : I.X.V) :
    gateState hk (I.X.vertexType z) ((I.gateEmb hk z).restrict (canonical I hk τ x)) =
      I.X.localState x.1 z := by
  rw [gateEmb_restrict_canonical]
  have hinj := tauZ_injective I τ z
  funext j
  show slotBit hk (I.X.vertexType z) j
    (fun e => tauZ I τ z (sigma hk (I.X.vertexType z) (I.X.localState x.1 z) e))
    = I.X.localState x.1 z j
  unfold slotBit
  simp only [hinj.eq_iff]
  exact congrFun (gateState_sigma hk (I.X.vertexType z) (I.X.localState x.1 z)) j



/-- Reading the canonical coloring recovers the exact edge-direction function. -/
theorem project_canonical (τ : I.X.TaitColouring) (x : I.X.LegalConfiguration) :
    Projection.project hk I (canonical I hk τ x) = x.1 := by
  apply I.X.orientation_ext
  intro z j
  rw [Projection.localState_project_eq hk I _ (canonical_isColouring I hk τ x),
    gateState_canonical]


end KempeClawFreeProofs.Protected.Three

/-! The names of this file in the namespaces of `KempeClawFree`, for use with dot notation. -/
namespace KempeClawFree.CanonicalColourings.Protected.Three
export KempeClawFreeProofs.Protected.Three (tauZ_third triComp_side triComp_pendant triComp_isColouring wireLength_mod_two_eq_one_iff localState_endV_true tauZ_endSlot kappaFirst_eq_kappaSecond_iff kappaEqual_zero kappaFirst_zero kappaSecond_zero kappaFirst_last kappaEqual_last kappaEqual_last_eq kappaSecond_last kappaEqual_castSucc_ne_succ wireComp_isColouring_aux tauZ_gamma_ne kappaFirst_ne_tau kappaSecond_ne_tau missing_of_avoid wireComp_residual allowed_localState netComp_agree gateEmb_restrict_canonical canonical_isColouring gateState_canonical project_canonical)
end KempeClawFree.CanonicalColourings.Protected.Three
