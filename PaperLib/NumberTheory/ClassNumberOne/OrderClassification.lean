module

public import PaperLib.NumberTheory.Zsqrtd.EulerRabinowitsch
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.RingClassField
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerQuartic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo

import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.NumberTheory.ClassNumberOne.SingularValue
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.ClassNumberOne
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Imaginary Quadratic Orders of Picard Number One, Reduced Forms, and Singular Moduli

This module formalizes the form-theoretic, ring-class-field, Hilbert-class-polynomial, and
conductor-index characterizations of imaginary quadratic orders of Picard number one, together with
the thirteen imaginary quadratic order discriminants of Picard number one and the Heegner–Stark
end-to-end singular-modulus bridge for integer fourth-power $\gamma_2$-cubics:

1. **Reducedness of the principal form**: for every positive
   integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1 \pmod 4$, one has
   $\Delta \ge 3$, the principal form `BinaryQuadraticForm.principalForm (-\Delta)` is reduced and
   belongs to `primitiveReducedForms \Delta`, `#(primitiveReducedForms \Delta) \ge 1`, and
   `#(primitiveReducedForms \Delta) = 1` holds if and only if
   `primitiveReducedForms \Delta = {BinaryQuadraticForm.principalForm (-\Delta)}`.
2. **Equivalent characterizations of Picard number one**:
   defines the upper-half-plane root `BinaryQuadraticForm.principalRoot` of the principal form of
   discriminant $-\Delta$, proves unconditional reality
   `(ModularForm.j (principalRoot \Delta h\Delta)).im = 0`, and establishes the seven-way
   equivalence (`BinaryQuadraticForm.tfae_card_pic_eq_one`) between
   `Nat.card (Pic (QuadraticOrder.numberFieldOrder (-\Delta) h\Delta)) = 1`,
   `#(primitiveReducedForms \Delta) = 1`,
   `primitiveReducedForms \Delta = {principalForm (-\Delta)}`,
   `Module.finrank (QuadraticAlgebra \mathbb{Q} (-\Delta) 0) (ringClassField...) = 1`,
   `ringClassField (QuadraticOrder.numberFieldOrder (-\Delta) h\Delta) = \bot`,
   `(hilbertClassPolynomial \Delta).degree = 1`, and
   `hilbertClassPolynomial \Delta = X - C (ModularForm.j (principalRoot \Delta h\Delta))`.
3. **The thirteen order discriminants of Picard number one
**:
   defines `TauCeti.heegnerOrderDiscriminants` ($13$ elements) and
   `TauCeti.nonFundamentalOrderDiscriminants` ($\{12, 16, 27, 28\}$), proves their disjoint-union
   decomposition with `TauCeti.heegnerDiscriminants`, conductor-square factorizations, soundness of
   Picard number one across all $13$ discriminants (plus explicit class-number-two negative
   witnesses at $\Delta = 15, 20$), conductor classification for `intAddMulOrder K f` in quadratic
   fields with `n \in heegnerDiscriminants` ($f \in \{1, 2, 3\}$), unconditional small-discriminant
   completeness for $0 < \Delta < 51$, and conditional global order classification from field
   completeness.
4. **Heegner–Stark end-to-end bridge**: connects integer
   cubics whose fourth-power Tschirnhaus transform equals $X^3 - \gamma_2(\tau_n) X - 16$ at the
   principal root $\tau_n$ ($n \ge 3$, $(-n) \equiv 1 \pmod 4$) to the unique singular value
   $v \in \{0, -32, -96, -960, -5280, -640320\}$, the six-pair correspondence $(n, v)$, class number
   one of $\mathbb{Q}(\sqrt{-n})$, the Euler–Rabinowitsch prime-generating property, and the linear
   Hilbert class polynomial $H_{-n}(X) = X - v^3$.

## Main declarations

- `TauCeti.three_le_of_neg_emod_four_eq_zero_or_one`,
  `TauCeti.isReducedForm_principalForm_neg`,
  `TauCeti.principalForm_neg_mem_primitiveReducedForms`,
  `TauCeti.primitiveReducedForms_nonempty`,
  `TauCeti.one_le_card_primitiveReducedForms`,
  `TauCeti.card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm`.
- `TauCeti.BinaryQuadraticForm.principalRoot`,
  `TauCeti.BinaryQuadraticForm.im_j_principalRoot`,
  `TauCeti.BinaryQuadraticForm.tfae_card_pic_eq_one`,
  `TauCeti.BinaryQuadraticForm.card_pic_eq_one_iff_eq_singleton_principalForm`,
  `TauCeti.BinaryQuadraticForm.card_pic_eq_one_iff_ringClassField_eq_bot`,
  `TauCeti.BinaryQuadraticForm.card_pic_eq_one_iff_degree_hilbertClassPolynomial_eq_one`,
  `TauCeti.BinaryQuadraticForm.card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C`.
- `TauCeti.heegnerOrderDiscriminants`,
  `TauCeti.nonFundamentalOrderDiscriminants`,
  `TauCeti.disjoint_heegnerDiscriminants_nonFundamentalOrderDiscriminants`,
  `TauCeti.heegnerDiscriminants_union_nonFundamentalOrderDiscriminants`,
  `TauCeti.heegnerOrderDiscriminants_sdiff_heegnerDiscriminants`,
  `TauCeti.isFundamentalDiscr_neg_iff_of_mem_heegnerOrderDiscriminants`,
  `TauCeti.exists_conductor_sq_mul_of_mem_nonFundamentalOrderDiscriminants`,
  `TauCeti.card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants`,
  `primitiveReducedForms_eq_singleton_principalForm_of_mem_heegnerOrderDiscriminants`,
  `TauCeti.card_pic_eq_one_of_mem_heegnerOrderDiscriminants`,
  `TauCeti.card_pic_eq_one_iff_mem_heegnerOrderDiscriminants_of_lt_fifty_one`,
  `card_pic_intAddMulOrder_eq_one_iff_mem_heegnerOrderDiscriminants`,
  `mem_conductor_set_of_card_pic_intAddMulOrder_eq_one`,
  `card_pic_intAddMulOrder_eq_one_iff_of_classNumber_eq_one_imp`.
- `existsUnique_gammaTwo_principalRoot_of_tschirnhausPolynomial_X_pow_four_eq`,
  `heegner_stark_bridge_of_tschirnhausPolynomial_X_pow_four_eq`.
-/

@[expose] public section

open Finset Polynomial UpperHalfPlane
open scoped Real NumberField

private lemma eq_X_sub_C_of_monic_of_natDegree_eq_one {R : Type*} [CommRing R] {p : R[X]}
    (hm : p.Monic) (hd : p.natDegree = 1) {r : R} (hr : p.IsRoot r) :
    p = X - C r := by
  have hdeg : p = C (p.coeff 1) * X + C (p.coeff 0) :=
    eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hd.le)
  have hc1 : p.coeff 1 = 1 := by
    rw [← hd]
    exact hm.leadingCoeff
  rw [hc1, map_one, one_mul] at hdeg
  have hr0 : r + p.coeff 0 = 0 := by
    have h := hr.eq_zero
    rw [hdeg] at h
    simpa using h
  rw [hdeg, eq_neg_of_add_eq_zero_right hr0, map_neg, sub_eq_add_neg]

namespace TauCeti

/-! ### 1. Reducedness of the Principal Form -/

section PrincipalFormReduced

variable {Δ : ℕ} [NeZero Δ]

/-- Every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$ is at least $3$. -/
theorem three_le_of_neg_emod_four_eq_zero_or_one
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) : 3 ≤ Δ := by
  have hpos : 0 < Δ := NeZero.pos Δ
  omega

/-- For every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$, the principal binary quadratic form of discriminant $-\Delta$ is reduced. -/
theorem isReducedForm_principalForm_neg
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    IsReducedForm (BinaryQuadraticForm.principalForm (-Δ)) := by
  have h3 : 3 ≤ Δ := three_le_of_neg_emod_four_eq_zero_or_one hΔ
  rw [isReducedForm_iff, BinaryQuadraticForm.principalForm_a,
    BinaryQuadraticForm.principalForm_b, BinaryQuadraticForm.principalForm_c]
  rcases Int.emod_two_eq_zero_or_one (-Δ : ℤ) with h2 | h2
  · rw [h2]
    have h4 : 4 ≤ Δ := by omega
    refine ⟨by norm_num, by omega, fun _ ↦ by norm_num⟩
  · rw [h2]
    refine ⟨by norm_num, by omega, fun _ ↦ by norm_num⟩

/-- For every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$, the principal form of discriminant $-\Delta$ belongs to `primitiveReducedForms Δ`. -/
theorem principalForm_neg_mem_primitiveReducedForms
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    BinaryQuadraticForm.principalForm (-Δ) ∈ primitiveReducedForms Δ :=
  (mem_primitiveReducedForms (NeZero.ne Δ)).mpr
    ⟨BinaryQuadraticForm.discrim_principalForm hΔ, isReducedForm_principalForm_neg hΔ,
      BinaryQuadraticForm.isPrimitive_principalForm (-Δ)⟩

/-- For every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$, the finite set `primitiveReducedForms Δ` is nonempty. -/
theorem primitiveReducedForms_nonempty
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    (primitiveReducedForms Δ).Nonempty :=
  ⟨BinaryQuadraticForm.principalForm (-Δ), principalForm_neg_mem_primitiveReducedForms hΔ⟩

/-- For every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$, there is at least one primitive reduced form of discriminant $-\Delta$. -/
theorem one_le_card_primitiveReducedForms
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    1 ≤ #(primitiveReducedForms Δ) :=
  Finset.card_pos.mpr (primitiveReducedForms_nonempty hΔ)

/-- For every positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1
\pmod 4$, there is a unique primitive reduced form of discriminant $-\Delta$ if and only if
`primitiveReducedForms Δ` is the singleton `{principalForm (-Δ)}`. -/
theorem card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    #(primitiveReducedForms Δ) = 1 ↔
      primitiveReducedForms Δ = {BinaryQuadraticForm.principalForm (-Δ)} := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ by rw [h, Finset.card_singleton]⟩
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
  have hmem := principalForm_neg_mem_primitiveReducedForms hΔ
  rw [hf, Finset.mem_singleton] at hmem
  rw [hf, ← hmem]

end PrincipalFormReduced

/-! ### 2. Characterizations of Picard Number One -/

namespace BinaryQuadraticForm

open GlobalNumberFields ClassFieldTheory

/-- The root $\tau_{-\Delta} = \frac{-((-\Delta) \bmod 2) + i\sqrt{\Delta}}{2} \in \mathfrak{H}$ in
the upper half-plane of the principal binary quadratic form of discriminant $-\Delta$. -/
noncomputable def principalRoot (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) : ℍ :=
  root ⟨principalForm (-Δ),
    inf_le_left (b := primitiveForms (-Δ)) (principalForm_mem_posDef_inf_primitiveForms Δ hΔ)⟩

/-- Definitional formula for `TauCeti.BinaryQuadraticForm.principalRoot`. -/
theorem principalRoot_def (Δ : ℕ) [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    principalRoot Δ hΔ =
      root ⟨principalForm (-Δ),
        inf_le_left (b := primitiveForms (-Δ))
          (principalForm_mem_posDef_inf_primitiveForms Δ hΔ)⟩ :=
  rfl

/-- The real part of the principal root $\tau_{-\Delta}$ equals $-((-\Delta) \bmod 2) / 2$. -/
@[simp, grind =]
theorem re_principalRoot (Δ : ℕ) [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    (principalRoot Δ hΔ).re = -(((-Δ : ℤ) % 2 : ℤ) : ℝ) / 2 := by
  rw [principalRoot_def, re_root, principalForm_a, principalForm_b]
  norm_num

/-- The imaginary part of the principal root $\tau_{-\Delta}$ equals $\sqrt{\Delta} / 2$. -/
@[simp, grind =]
theorem im_principalRoot (Δ : ℕ) [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    (principalRoot Δ hΔ).im = √(Δ : ℝ) / 2 := by
  rw [principalRoot_def, im_root, principalForm_a]
  norm_num

/-- When $(-\Delta) \equiv 1 \pmod 4$, the principal root $\tau_{-\Delta}$ has real part $-1/2$. -/
theorem re_principalRoot_of_neg_emod_four_eq_one {Δ : ℕ} [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 1) : (principalRoot Δ (Or.inr hΔ)).re = -1 / 2 := by
  rw [re_principalRoot]
  have h2 : (-Δ : ℤ) % 2 = 1 := by omega
  rw [h2]
  norm_num

/-- For every valid negative discriminant $-\Delta$, the singular modulus $j(\tau_{-\Delta})$ at the
principal root is unconditionally real (its imaginary part vanishes), since the principal Picard
ideal class is trivial. -/
theorem im_j_principalRoot (Δ : ℕ) [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    (ModularForm.j (principalRoot Δ hΔ)).im = 0 := by
  let f₀ : ↥(posDef Δ ⊓ primitiveForms (-Δ)) :=
    ⟨principalForm (-Δ), principalForm_mem_posDef_inf_primitiveForms Δ hΔ⟩
  have hsm : ModularForm.j (principalRoot Δ hΔ) = singularModulus Δ (Quotient.mk _ f₀) := by
    rw [singularModulus_mk, principalRoot_def]
  rw [hsm, im_singularModulus_eq_zero_iff hΔ, posDefProperClassToPic_principalForm, one_pow]

/-- **Equivalent characterizations of Picard number one for imaginary quadratic orders**: for a
positive integer $\Delta \in \mathbb{N}$ satisfying $(-\Delta) \equiv 0 \text{ or } 1 \pmod 4$,
triviality of the Picard group of the quadratic order $\mathcal{O}_{-\Delta}$ is equivalent to
having a single primitive reduced form, to `primitiveReducedForms Δ` being the singleton of the
principal form, to triviality of the ring class field over $\mathbb{Q}(\sqrt{-\Delta})$ (both in
degree and as the bottom intermediate field), to the Hilbert class polynomial having degree $1$, and
to the explicit linear formula $H_{-\Delta}(X) = X - j(\tau_{-\Delta})$. -/
theorem tfae_card_pic_eq_one (Δ : ℕ) [NeZero Δ] (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    List.TFAE [
      Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1,
      #(primitiveReducedForms Δ) = 1,
      primitiveReducedForms Δ = {principalForm (-Δ)},
      Module.finrank (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)
        (ringClassField (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1,
      ringClassField (QuadraticOrder.numberFieldOrder (-Δ) hΔ) = ⊥,
      (hilbertClassPolynomial Δ).degree = 1,
      hilbertClassPolynomial Δ = X - C (ModularForm.j (principalRoot Δ hΔ))] := by
  tfae_have 1 ↔ 2 := by rw [nat_card_pic]
  tfae_have 2 ↔ 3 := card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm hΔ
  tfae_have 2 ↔ 4 := by rw [finrank_ringClassField_eq_card_primitiveReducedForms]
  tfae_have 4 ↔ 5 := IntermediateField.finrank_eq_one_iff
  tfae_have 2 ↔ 6 := by
    rw [degree_eq_natDegree (monic_hilbertClassPolynomial Δ).ne_zero,
      natDegree_hilbertClassPolynomial]
    norm_cast
  tfae_have 2 → 7 := by
    intro h2
    let f₀ : ↥(posDef Δ ⊓ primitiveForms (-Δ)) :=
      ⟨principalForm (-Δ), principalForm_mem_posDef_inf_primitiveForms Δ hΔ⟩
    have hroot : (hilbertClassPolynomial Δ).IsRoot (ModularForm.j (principalRoot Δ hΔ)) := by
      have hsm : ModularForm.j (principalRoot Δ hΔ) = singularModulus Δ (Quotient.mk _ f₀) := by
        rw [singularModulus_mk, principalRoot_def]
      rw [hsm]
      exact isRoot_hilbertClassPolynomial_singularModulus Δ (Quotient.mk _ f₀)
    exact eq_X_sub_C_of_monic_of_natDegree_eq_one (monic_hilbertClassPolynomial Δ)
      ((natDegree_hilbertClassPolynomial Δ).trans h2) hroot
  tfae_have 7 → 6 := by
    intro h7
    rw [h7, degree_X_sub_C]
  tfae_finish

/-- The Picard group of $\mathcal{O}_{-\Delta}$ has order $1$ if and only if the principal form is
the sole primitive reduced form of discriminant $-\Delta$. -/
theorem card_pic_eq_one_iff_eq_singleton_principalForm (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      primitiveReducedForms Δ = {principalForm (-Δ)} :=
  (tfae_card_pic_eq_one Δ hΔ).out 1 3

/-- The Picard group of $\mathcal{O}_{-\Delta}$ has order $1$ if and only if the ring class field of
$\mathcal{O}_{-\Delta}$ has degree $1$ over $\mathbb{Q}(\sqrt{-\Delta})$. -/
theorem card_pic_eq_one_iff_finrank_ringClassField_eq_one (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      Module.finrank (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)
        (ringClassField (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 :=
  (tfae_card_pic_eq_one Δ hΔ).out 1 4

/-- The Picard group of $\mathcal{O}_{-\Delta}$ has order $1$ if and only if the ring class field of
$\mathcal{O}_{-\Delta}$ equals the bottom intermediate field over $\mathbb{Q}(\sqrt{-\Delta})$. -/
theorem card_pic_eq_one_iff_ringClassField_eq_bot (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      ringClassField (QuadraticOrder.numberFieldOrder (-Δ) hΔ) = ⊥ :=
  (tfae_card_pic_eq_one Δ hΔ).out 1 5

/-- The Picard group of $\mathcal{O}_{-\Delta}$ has order $1$ if and only if the Hilbert class
polynomial of discriminant $-\Delta$ has degree $1$. -/
theorem card_pic_eq_one_iff_degree_hilbertClassPolynomial_eq_one (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      (hilbertClassPolynomial Δ).degree = 1 :=
  (tfae_card_pic_eq_one Δ hΔ).out 1 6

/-- The Picard group of $\mathcal{O}_{-\Delta}$ has order $1$ if and only if the Hilbert class
polynomial of discriminant $-\Delta$ equals $X - j(\tau_{-\Delta})$. -/
theorem card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C (Δ : ℕ) [NeZero Δ]
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      hilbertClassPolynomial Δ = X - C (ModularForm.j (principalRoot Δ hΔ)) :=
  (tfae_card_pic_eq_one Δ hΔ).out 1 7

end BinaryQuadraticForm

/-! ### 3. The Thirteen Order Discriminants -/

/-- The thirteen absolute values $\{3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163\}$ of the
discriminants $-\Delta$ of imaginary quadratic orders of Picard number one. -/
def heegnerOrderDiscriminants : Finset ℕ :=
  {3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163}

/-- Definitional formula for `TauCeti.heegnerOrderDiscriminants`. -/
theorem heegnerOrderDiscriminants_def :
    heegnerOrderDiscriminants = {3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163} := rfl

/-- Membership characterization of `TauCeti.heegnerOrderDiscriminants`. -/
@[simp, grind =]
theorem mem_heegnerOrderDiscriminants {Δ : ℕ} :
    Δ ∈ heegnerOrderDiscriminants ↔
      Δ = 3 ∨ Δ = 4 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 11 ∨ Δ = 12 ∨ Δ = 16 ∨ Δ = 19 ∨ Δ = 27 ∨ Δ = 28 ∨
        Δ = 43 ∨ Δ = 67 ∨ Δ = 163 := by
  simp [heegnerOrderDiscriminants]

/-- `TauCeti.heegnerOrderDiscriminants` has cardinality $13$. -/
@[simp]
theorem card_heegnerOrderDiscriminants : #heegnerOrderDiscriminants = 13 := by decide

/-- The four absolute values $\{12, 16, 27, 28\}$ of the non-fundamental imaginary quadratic order
discriminants of Picard number one. -/
def nonFundamentalOrderDiscriminants : Finset ℕ := {12, 16, 27, 28}

/-- Definitional formula for `TauCeti.nonFundamentalOrderDiscriminants`. -/
theorem nonFundamentalOrderDiscriminants_def :
    nonFundamentalOrderDiscriminants = {12, 16, 27, 28} := rfl

/-- Membership characterization of `TauCeti.nonFundamentalOrderDiscriminants`. -/
@[simp, grind =]
theorem mem_nonFundamentalOrderDiscriminants {Δ : ℕ} :
    Δ ∈ nonFundamentalOrderDiscriminants ↔ Δ = 12 ∨ Δ = 16 ∨ Δ = 27 ∨ Δ = 28 := by
  simp [nonFundamentalOrderDiscriminants]

/-- `TauCeti.nonFundamentalOrderDiscriminants` has cardinality $4$. -/
@[simp]
theorem card_nonFundamentalOrderDiscriminants : #nonFundamentalOrderDiscriminants = 4 := by decide

/-- The fundamental Heegner discriminants and non-fundamental order discriminants are disjoint. -/
theorem disjoint_heegnerDiscriminants_nonFundamentalOrderDiscriminants :
    Disjoint heegnerDiscriminants nonFundamentalOrderDiscriminants := by
  rw [Finset.disjoint_left]
  intro x hx hnf
  simp only [mem_heegnerDiscriminants, mem_nonFundamentalOrderDiscriminants] at hx hnf
  omega

/-- `heegnerOrderDiscriminants` is the union of `heegnerDiscriminants` and
`nonFundamentalOrderDiscriminants`. -/
theorem heegnerDiscriminants_union_nonFundamentalOrderDiscriminants :
    heegnerDiscriminants ∪ nonFundamentalOrderDiscriminants = heegnerOrderDiscriminants := by
  ext x
  simp only [Finset.mem_union, mem_heegnerDiscriminants, mem_nonFundamentalOrderDiscriminants,
    mem_heegnerOrderDiscriminants]
  omega

/-- Removing the nine fundamental discriminants from `heegnerOrderDiscriminants` leaves precisely
`nonFundamentalOrderDiscriminants`. -/
theorem heegnerOrderDiscriminants_sdiff_heegnerDiscriminants :
    heegnerOrderDiscriminants \ heegnerDiscriminants = nonFundamentalOrderDiscriminants := by
  ext x
  simp only [Finset.mem_sdiff, mem_heegnerOrderDiscriminants, mem_heegnerDiscriminants,
    mem_nonFundamentalOrderDiscriminants]
  omega

/-- Every $\Delta \in \mathrm{heegnerOrderDiscriminants}$ satisfies $(-\Delta) \equiv 0 \text{ or }
1 \pmod 4$. -/
theorem neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants {Δ : ℕ}
    (hΔ : Δ ∈ heegnerOrderDiscriminants) : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1 := by
  rw [mem_heegnerOrderDiscriminants] at hΔ
  omega

/-- None of $-12, -16, -27, -28$ is a fundamental discriminant. -/
theorem not_isFundamentalDiscr_neg_of_mem_nonFundamentalOrderDiscriminants {Δ : ℕ}
    (hΔ : Δ ∈ nonFundamentalOrderDiscriminants) : ¬ Int.IsFundamentalDiscr (-Δ) := by
  rw [mem_nonFundamentalOrderDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl
  · exact fun h ↦ (h.2.1 (-3) (by norm_num)).2 (by norm_num)
  · exact fun h ↦ (h.2.1 (-4) (by norm_num)).1 (by norm_num)
  · exact fun h ↦ h.2.2 3 Nat.prime_three (by decide) ⟨-3, by norm_num⟩
  · exact fun h ↦ (h.2.1 (-7) (by norm_num)).2 (by norm_num)

/-- For $\Delta \in \mathrm{heegnerOrderDiscriminants}$, $-\Delta$ is a fundamental discriminant if
and only if $\Delta \in \mathrm{heegnerDiscriminants}$. -/
theorem isFundamentalDiscr_neg_iff_of_mem_heegnerOrderDiscriminants
    {Δ : ℕ} (hΔ : Δ ∈ heegnerOrderDiscriminants) :
    Int.IsFundamentalDiscr (-Δ) ↔ Δ ∈ heegnerDiscriminants := by
  refine ⟨fun hfund ↦ ?_, isFundamentalDiscr_neg_of_mem_heegnerDiscriminants⟩
  rw [← heegnerDiscriminants_union_nonFundamentalOrderDiscriminants, Finset.mem_union] at hΔ
  rcases hΔ with h | h
  · exact h
  · exact absurd hfund (not_isFundamentalDiscr_neg_of_mem_nonFundamentalOrderDiscriminants h)

/-- Explicit conductor-square factorizations of the four non-fundamental order discriminants
$-12 = 2^2 (-3)$, $-16 = 2^2 (-4)$, $-27 = 3^2 (-3)$, and $-28 = 2^2 (-7)$. -/
theorem nonFundamentalOrderDiscriminants_factorizations :
    (-12 : ℤ) = 2 ^ 2 * (-3) ∧ (-16 : ℤ) = 2 ^ 2 * (-4) ∧
      (-27 : ℤ) = 3 ^ 2 * (-3) ∧ (-28 : ℤ) = 2 ^ 2 * (-7) := by
  norm_num

/-- Every $\Delta \in \mathrm{nonFundamentalOrderDiscriminants}$ factors as $\Delta = f^2 n$ with
conductor $f \in \{2, 3\}$ and fundamental discriminant $-n$ ($n \in \{3, 4, 7\} \subseteq
\mathrm{heegnerDiscriminants}$). -/
theorem exists_conductor_sq_mul_of_mem_nonFundamentalOrderDiscriminants {Δ : ℕ}
    (hΔ : Δ ∈ nonFundamentalOrderDiscriminants) :
    ∃ f ∈ ({2, 3} : Finset ℕ), ∃ n ∈ heegnerDiscriminants,
      Int.IsFundamentalDiscr (-n) ∧ (-Δ : ℤ) = (f : ℤ) ^ 2 * (-n : ℤ) := by
  rw [mem_nonFundamentalOrderDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, 3, by simp,
      isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp), by norm_num⟩
  · exact ⟨2, by decide, 4, by simp,
      isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp), by norm_num⟩
  · exact ⟨3, by decide, 3, by simp,
      isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp), by norm_num⟩
  · exact ⟨2, by decide, 7, by simp,
      isFundamentalDiscr_neg_of_mem_heegnerDiscriminants (by simp), by norm_num⟩

/-- **Soundness of the thirteen order discriminants (form count)**: every $\Delta \in
\mathrm{heegnerOrderDiscriminants}$ has exactly one primitive reduced form of discriminant
$-\Delta$. -/
theorem card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants {Δ : ℕ}
    (hΔ : Δ ∈ heegnerOrderDiscriminants) : #(primitiveReducedForms Δ) = 1 := by
  rw [mem_heegnerOrderDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- **Soundness of the thirteen order discriminants (unique principal form)**: for every $\Delta \in
\mathrm{heegnerOrderDiscriminants}$, `primitiveReducedForms Δ` is the singleton of the principal
form of discriminant $-\Delta$. -/
theorem primitiveReducedForms_eq_singleton_principalForm_of_mem_heegnerOrderDiscriminants
    {Δ : ℕ} (hΔ : Δ ∈ heegnerOrderDiscriminants) :
    primitiveReducedForms Δ = {BinaryQuadraticForm.principalForm (-Δ)} := by
  have : NeZero Δ := ⟨by have := mem_heegnerOrderDiscriminants.mp hΔ; omega⟩
  exact (card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm
    (neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants hΔ)).mp
    (card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants hΔ)

/-- **Soundness of the thirteen order discriminants (Picard number one)**: for every $\Delta \in
\mathrm{heegnerOrderDiscriminants}$, the quadratic order of discriminant $-\Delta$ has Picard
number $1$. -/
theorem card_pic_eq_one_of_mem_heegnerOrderDiscriminants {Δ : ℕ} [NeZero Δ]
    (hmem : Δ ∈ heegnerOrderDiscriminants)
    (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 := by
  rw [BinaryQuadraticForm.nat_card_pic,
    card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants hmem]

/-- Non-tautology witness: $15$ does not belong to `heegnerOrderDiscriminants`. -/
theorem not_mem_heegnerOrderDiscriminants_fifteen : 15 ∉ heegnerOrderDiscriminants := by decide

/-- Non-tautology witness: discriminant $-15$ has $2$ primitive reduced forms. -/
theorem card_primitiveReducedForms_fifteen : #(primitiveReducedForms 15) = 2 := by decide +kernel

/-- Non-tautology witness: $20$ does not belong to `heegnerOrderDiscriminants`. -/
theorem not_mem_heegnerOrderDiscriminants_twenty : 20 ∉ heegnerOrderDiscriminants := by decide

/-- Non-tautology witness: discriminant $-20$ has $2$ primitive reduced forms. -/
theorem card_primitiveReducedForms_twenty : #(primitiveReducedForms 20) = 2 := by decide +kernel

/-- **Small-discriminant completeness (reduced forms)**: for $0 < \Delta < 51$, there is a single
primitive reduced form of discriminant $-\Delta$ if and only if $\Delta \in
\mathrm{heegnerOrderDiscriminants}$. -/
theorem card_primitiveReducedForms_eq_one_iff_of_lt_fifty_one {Δ : ℕ} [NeZero Δ]
    (h51 : Δ < 51) : #(primitiveReducedForms Δ) = 1 ↔ Δ ∈ heegnerOrderDiscriminants := by
  have key : ∀ m < 51, 0 < m →
      (#(primitiveReducedForms m) = 1 ↔ m ∈ heegnerOrderDiscriminants) := by
    simp only [mem_heegnerOrderDiscriminants]
    decide +kernel
  exact key Δ h51 (NeZero.pos Δ)

/-- **Small-discriminant completeness (Picard group)**: for $0 < \Delta < 51$ with $(-\Delta) \equiv
0 \text{ or } 1 \pmod 4$, the quadratic order $\mathcal{O}_{-\Delta}$ has Picard number $1$ if and
only if $\Delta \in \mathrm{heegnerOrderDiscriminants}$. -/
theorem card_pic_eq_one_iff_mem_heegnerOrderDiscriminants_of_lt_fifty_one {Δ : ℕ} [NeZero Δ]
    (h51 : Δ < 51) (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      Δ ∈ heegnerOrderDiscriminants := by
  rw [BinaryQuadraticForm.nat_card_pic, card_primitiveReducedForms_eq_one_iff_of_lt_fifty_one h51]

/-- **Small-discriminant explicit eleven-element classification**: for $0 < \Delta < 51$ with
$(-\Delta) \equiv 0 \text{ or } 1 \pmod 4$, the quadratic order $\mathcal{O}_{-\Delta}$ has Picard
number $1$ if and only if $\Delta \in \{3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43\}$. -/
theorem card_pic_eq_one_iff_mem_small_set_of_lt_fifty_one {Δ : ℕ} [NeZero Δ]
    (h51 : Δ < 51) (hΔ : (-Δ : ℤ) % 4 = 0 ∨ (-Δ : ℤ) % 4 = 1) :
    Nat.card (GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-Δ) hΔ)) = 1 ↔
      Δ ∈ ({3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43} : Finset ℕ) := by
  rw [card_pic_eq_one_iff_mem_heegnerOrderDiscriminants_of_lt_fifty_one h51 hΔ,
    mem_heegnerOrderDiscriminants]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma fund_of_sq_mul_mem_heegnerOrderDiscriminants {f n : ℕ} [NeZero f]
    (hfund : Int.IsFundamentalDiscr (-n)) (hord : f ^ 2 * n ∈ heegnerOrderDiscriminants) :
    n ∈ heegnerDiscriminants := by
  have hn3 : 3 ≤ n := by
    have h4 := hfund.emod_four_eq_zero_or_one
    have hne := hfund.ne_zero
    omega
  have hf_pos : 0 < f := NeZero.pos f
  have hf7 : f ≤ 7 := by
    have h1 : f ^ 2 * 3 ≤ f ^ 2 * n := Nat.mul_le_mul_left _ hn3
    have h2 : f ^ 2 * n ≤ 163 := by
      have := mem_heegnerOrderDiscriminants.mp hord
      omega
    nlinarith
  interval_cases f
  · rw [one_pow, one_mul] at hord
    exact (isFundamentalDiscr_neg_iff_of_mem_heegnerOrderDiscriminants
      hord).mp hfund
  all_goals
    simp only [Nat.reducePow, mem_heegnerOrderDiscriminants] at hord
    rw [mem_heegnerDiscriminants]
    omega

private lemma conductor_cond_iff_mem_heegnerOrderDiscriminants {n f : ℕ} [NeZero f]
    (hmem : n ∈ heegnerDiscriminants) :
    (f = 1 ∨ (f = 2 ∧ (-n : ℤ) % 8 = 1) ∨
      ((-n : ℤ) = -3 ∧ (f = 2 ∨ f = 3)) ∨ ((-n : ℤ) = -4 ∧ f = 2)) ↔
      f ^ 2 * n ∈ heegnerOrderDiscriminants := by
  have hf_pos : 0 < f := NeZero.pos f
  rw [mem_heegnerDiscriminants] at hmem
  by_cases hf8 : f ≤ 7
  · interval_cases f <;> simp only [Nat.reducePow, one_mul, mem_heegnerOrderDiscriminants] <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨fun h ↦ ?_, fun hord ↦ ?_⟩
    · rcases h with rfl | ⟨rfl, -⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> omega
    · exfalso
      have h1 : 64 * 3 ≤ f ^ 2 * n := by
        have hfn : 3 ≤ n := by omega
        nlinarith
      have h2 : f ^ 2 * n ≤ 163 := by
        have := mem_heegnerOrderDiscriminants.mp hord
        omega
      omega

namespace GlobalNumberFields.NumberFieldOrder

/-- **Conductor classification of Picard-number-one orders in Heegner fields**: let $K$ be a
quadratic number field whose discriminant $\mathrm{disc}(K) = -n$ belongs to
$-\mathrm{heegnerDiscriminants}$, and let $f \ge 1$ be a positive integer. Then the order
$\mathbb{Z} + f \mathcal{O}_K$ of conductor $f$ has Picard number $1$ if and only if
$f^2 n \in \mathrm{heegnerOrderDiscriminants}$. -/
theorem card_pic_intAddMulOrder_eq_one_iff_mem_heegnerOrderDiscriminants
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {n : ℕ} (hn : NumberField.discr K = -n) (hmem : n ∈ heegnerDiscriminants)
    (f : ℕ) [NeZero f] :
    Nat.card (Pic (intAddMulOrder K f)) = 1 ↔ f ^ 2 * n ∈ heegnerOrderDiscriminants := by
  have hn_pos : 0 < n := by
    have := mem_heegnerDiscriminants.mp hmem
    omega
  have : NumberField.IsTotallyComplex K :=
    NumberField.IsTotallyComplex.of_discr_lt_zero (by omega) hK
  have hcl : Nat.card (ClassGroup (𝓞 K)) = 1 := by
    rw [Nat.card_eq_fintype_card, ← NumberField.classNumber]
    exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK hn hmem
  rw [card_pic_intAddMulOrder_eq_one_iff hK f, and_iff_right hcl, hn]
  exact conductor_cond_iff_mem_heegnerOrderDiscriminants hmem

/-- Every order $\mathbb{Z} + f \mathcal{O}_K$ ($f \ge 1$) of Picard number $1$ in an imaginary
quadratic field $K$ ($\mathrm{disc}(K) < 0$) has conductor $f \in \{1, 2, 3\}$. -/
theorem mem_conductor_set_of_card_pic_intAddMulOrder_eq_one
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) {f : ℕ} [NeZero f]
    (hpic : Nat.card (Pic (intAddMulOrder K f)) = 1) :
    f ∈ ({1, 2, 3} : Finset ℕ) := by
  have : NumberField.IsTotallyComplex K := NumberField.IsTotallyComplex.of_discr_lt_zero hneg hK
  obtain ⟨-, hcases⟩ := (card_pic_intAddMulOrder_eq_one_iff hK f).mp hpic
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hcases with rfl | ⟨rfl, -⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- **Conditional global classification of imaginary quadratic orders of Picard number one**: if a
quadratic field $K$ of negative discriminant $-n$ satisfies
`NumberField.classNumber K = 1 → n ∈ heegnerDiscriminants`, then for every conductor $f \ge 1$,
$\mathbb{Z} + f \mathcal{O}_K$ has Picard number $1$ if and only if
$f^2 n \in \mathrm{heegnerOrderDiscriminants}$. -/
theorem card_pic_intAddMulOrder_eq_one_iff_of_classNumber_eq_one_imp
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {n : ℕ} [NeZero n] (hn : NumberField.discr K = -n)
    (himp : NumberField.classNumber K = 1 → n ∈ heegnerDiscriminants)
    (f : ℕ) [NeZero f] :
    Nat.card (Pic (intAddMulOrder K f)) = 1 ↔ f ^ 2 * n ∈ heegnerOrderDiscriminants := by
  have hn_pos : 0 < n := NeZero.pos n
  have : NumberField.IsTotallyComplex K :=
    NumberField.IsTotallyComplex.of_discr_lt_zero (by omega) hK
  constructor
  · intro hpic
    have hcl1 : Nat.card (ClassGroup (𝓞 K)) = 1 :=
      ((card_pic_intAddMulOrder_eq_one_iff hK f).mp hpic).1
    have hcl : NumberField.classNumber K = 1 := by
      rwa [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact (card_pic_intAddMulOrder_eq_one_iff_mem_heegnerOrderDiscriminants
      hK hn (himp hcl) f).mp hpic
  · intro hord
    have hfund : Int.IsFundamentalDiscr (-n) :=
      hn ▸ @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
    have hmem : n ∈ heegnerDiscriminants :=
      fund_of_sq_mul_mem_heegnerOrderDiscriminants hfund hord
    exact (card_pic_intAddMulOrder_eq_one_iff_mem_heegnerOrderDiscriminants
      hK hn hmem f).mpr hord

end GlobalNumberFields.NumberFieldOrder

/-! ### 4. Heegner–Stark End-to-End Bridge -/

namespace BinaryQuadraticForm

/-- **Heegner–Stark singular-value uniqueness and pair classification**: for $n \ge 3$ with
$(-n) \equiv 1 \pmod 4$ and principal root $\tau_n = \mathrm{principalRoot}\,n\,(\mathrm{Or.inr}\,
hn_4)$, if an integer cubic $X^3 + a X^2 + b X + c$ has fourth-power Tschirnhaus transform
$X^3 - \gamma_2(\tau_n) X - 16$ over $\mathbb{C}$, then there exists a unique integer
$v \in \{0, -32, -96, -960, -5280, -640320\}$ such that $\gamma_2(\tau_n) = v$, $j(\tau_n) = v^3$,
and $(n, v) \in \{(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)\}$. -/
theorem existsUnique_gammaTwo_principalRoot_of_tschirnhausPolynomial_X_pow_four_eq
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn4 : (-n : ℤ) % 4 = 1) {a b c : ℤ}
    (htsch : Polynomial.tschirnhausPolynomial
        (X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C (c : ℂ)) (X ^ 4) =
      X ^ 3 - C (ModularForm.gammaTwo (principalRoot n (Or.inr hn4))) * X - 16) :
    ∃! v : ℤ, v ∈ ({0, -32, -96, -960, -5280, -640320} : Finset ℤ) ∧
      ModularForm.gammaTwo (principalRoot n (Or.inr hn4)) = (v : ℂ) ∧
      ModularForm.j (principalRoot n (Or.inr hn4)) = (v : ℂ) ^ 3 ∧
      (n, v) ∈ ({(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)} :
        Finset (ℕ × ℤ)) := by
  let τ := principalRoot n (Or.inr hn4)
  obtain ⟨v, hv_set, hv_eq⟩ := mem_image_intCast_of_tschirnhausPolynomial_X_pow_four_eq htsch
  have hv_fin : v ∈ ({0, -32, -96, -960, -5280, -640320} : Finset ℤ) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton] using hv_set
  have hj : ModularForm.j τ = (v : ℂ) ^ 3 := by
    rw [← ModularForm.gammaTwo_pow_three τ, ← hv_eq]
  have hpair : (n, v) ∈ ({(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)} :
      Finset (ℕ × ℤ)) :=
    ModularForm.mk_mem_of_j_eq_intCast_pow_three hn3 (im_principalRoot n (Or.inr hn4)) hv_fin hj
  refine ⟨v, ⟨hv_fin, hv_eq.symm, hj, hpair⟩, fun w hw ↦ ?_⟩
  exact Int.cast_injective (hw.2.1.symm.trans hv_eq.symm)

/-- **Heegner–Stark end-to-end bridge for integer $\gamma_2$-cubics**: if $n \ge 3$ satisfies
$(-n) \equiv 1 \pmod 4$ and an integer cubic $X^3 + a X^2 + b X + c$ has fourth-power Tschirnhaus
transform $X^3 - \gamma_2(\tau_n) X - 16$ at the principal root $\tau_n$, then
$n \in \{3, 11, 19, 43, 67, 163\} \subseteq \mathrm{heegnerDiscriminants} \cap
\mathrm{heegnerNumbers}$, $\mathbb{Q}(\sqrt{-n})$ has class number $1$, the Euler–Rabinowitsch
polynomial $e_{-n}(k)$ assumes prime values for all $0 \le k \le \frac{1 + n}{4} - 2$, and the
Hilbert class polynomial of discriminant $-n$ is $H_{-n}(X) = X - v^3$ for the corresponding
Weber integer $v$. -/
theorem heegner_stark_bridge_of_tschirnhausPolynomial_X_pow_four_eq
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn4 : (-n : ℤ) % 4 = 1) {a b c : ℤ}
    (htsch : Polynomial.tschirnhausPolynomial
        (X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C (c : ℂ)) (X ^ 4) =
      X ^ 3 - C (ModularForm.gammaTwo (principalRoot n (Or.inr hn4))) * X - 16) :
    n ∈ ({3, 11, 19, 43, 67, 163} : Finset ℕ) ∧
      n ∈ heegnerDiscriminants ∧
      n ∈ heegnerNumbers ∧
      NumberField.classNumber (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = 1 ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ (1 + (n : ℤ)) / 4 - 2 →
        Prime (Zsqrtd.eulerRabinowitschPoly (-n) k)) ∧
      ∃ v ∈ ({0, -32, -96, -960, -5280, -640320} : Finset ℤ),
        (n, v) ∈ ({(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)} :
          Finset (ℕ × ℤ)) ∧
        hilbertClassPolynomial n = X - C ((v : ℂ) ^ 3) := by
  obtain ⟨v, ⟨hv_fin, -, hj, hpair⟩, -⟩ :=
    existsUnique_gammaTwo_principalRoot_of_tschirnhausPolynomial_X_pow_four_eq hn3 hn4 htsch
  have hn6 : n ∈ ({3, 11, 19, 43, 67, 163} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair ⊢
    omega
  have hn_disc : n ∈ heegnerDiscriminants := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn6
    rw [mem_heegnerDiscriminants]
    omega
  have hn_num : n ∈ heegnerNumbers := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn6
    rw [mem_heegnerNumbers]
    omega
  have hcl : NumberField.classNumber (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = 1 :=
    classNumber_neg_eq_one_of_mem_heegnerDiscriminants hn_disc
  have hrab : ∀ k : ℤ, 0 ≤ k → k ≤ (1 + (n : ℤ)) / 4 - 2 →
      Prime (Zsqrtd.eulerRabinowitschPoly (-n) k) :=
    fun k hk0 hkm ↦ Zsqrtd.prime_eulerRabinowitschPoly_neg_of_mem_heegnerNumbers hn_num hn4 hk0 hkm
  have hhcp : hilbertClassPolynomial n = X - C ((v : ℂ) ^ 3) := by
    have h1 : Nat.card (GlobalNumberFields.Pic
        (QuadraticOrder.numberFieldOrder (-n) (Or.inr hn4))) = 1 := by
      rw [nat_card_pic, card_primitiveReducedForms_eq_one_of_mem_heegnerDiscriminants hn_disc]
    rw [(card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C n (Or.inr hn4)).mp h1, hj]
  exact ⟨hn6, hn_disc, hn_num, hcl, hrab, v, hv_fin, hpair, hhcp⟩

end BinaryQuadraticForm

end TauCeti
