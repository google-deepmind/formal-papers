module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexGammaPair
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonContour
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonRectangle
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonResidues
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# Complex de Branges--Wilson Integral

This module defines the complex de Branges--Wilson integrand and closed-form gamma-pair
evaluation, proves the complex de Branges--Wilson integral evaluation
(`Complex.deBrangesWilson_integral`) following Sarkissian--Spiridonov (2020) and
Andrews--Askey--Roy (1999) unconditionally under standard Lean axioms, and establishes
symmetries, integrability away from integer imaginary-part poles, joint non-vacuity, and
sharpness of the balancing condition.

## Main declarations

* `Complex.deBrangesWilsonIntegrand`, `Complex.deBrangesWilsonIntegrand_def`,
  `Complex.deBrangesWilsonIntegrand_apply`: kernel
  `(((z : ℂ) ^ 2 + (y : ℂ) ^ 2) * ∏ i, complexPairGamma (a i + z) (u i + y) *
    complexPairGamma (a i - z) (u i - y)) / (8 * Real.pi)`.
* `Complex.deBrangesWilsonRHS`, `Complex.deBrangesWilsonRHS_def`,
  `Complex.deBrangesWilsonRHS_apply`: closed-form product ratio
  `(∏ i, ∏ j ∈ Finset.Ioi i, complexPairGamma (a i + a j) (u i + u j)) /
    complexPairGamma (∑ i, a i) (∑ i, u i)`.
* `Complex.deBrangesWilsonIntegrand_neg_neg`, `Complex.deBrangesWilsonIntegrand_zero_neg`,
  `Complex.deBrangesWilsonIntegrand_zero_left_neg`,
  `Complex.exists_deBrangesWilsonIntegrand_neg_ne`, `Complex.deBrangesWilsonIntegrand_conj`,
  `Complex.deBrangesWilsonRHS_conj`, `Complex.deBrangesWilsonIntegrand_comp_equiv`:
  reflection, conjugation, and permutation symmetries under standard Lean axioms.
* `Complex.deBrangesWilson_integral`: unconditional proof of the complex de Branges--Wilson
  integral evaluation under standard Lean axioms via rectangle contour residue summation,
  Dougall's non-terminating `₅F₄(1)` formula, a four-term sine identity, one-dimensional
  analytic continuation, and discrete shift induction.
* `Complex.exists_deBrangesWilson_hypotheses`: joint non-vacuity witness at
  `a = fun _ ↦ -(1 / 4 : ℂ) * I`, `u = fun _ ↦ 0`.
* `Complex.integrable_deBrangesWilsonIntegrand_of_im_not_int`: unconditional integrability of
  `z ↦ deBrangesWilsonIntegrand a u y z` whenever `-2 < ∑ i, (a i).im` and `(a i).im ∉ ℤ`, via
  vertical Stirling asymptotics.
* `Complex.deBrangesWilsonRHS_neg_I_two`, `Complex.norm_deBrangesWilsonIntegrand_neg_I_two`,
  `Complex.not_deBrangesWilson_of_sum_im_le_neg_two`: exact evaluation at `(-I, 2)` and sharpness
  counterexample refuting the integral identity when `-2 < ∑ i, (a i).im` is dropped.

## Source correspondence

* Sarkissian & Spiridonov (2020), "The Endless Beta Integrals", *SIGMA* 16, 074, Section 5,
  and Andrews, Askey & Roy (1999), *Special Functions*, Cambridge Univ. Press.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open scoped BigOperators

/-! ### Definitions and Unfolding API -/

/-- The integrand of the complex de Branges--Wilson integral at parameters `a : Fin 4 → ℂ`,
discrete weights `u : Fin 4 → ℤ`, discrete summation variable `y : ℤ`, and real integration
variable `z : ℝ`. -/
noncomputable def deBrangesWilsonIntegrand (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℝ) : ℂ :=
  (((z : ℂ) ^ 2 + (y : ℂ) ^ 2) *
    ∏ i : Fin 4,
      complexPairGamma (a i + (z : ℂ)) (u i + y) *
        complexPairGamma (a i - (z : ℂ)) (u i - y)) / (8 * Real.pi)

/-- Definitional unfolding of `Complex.deBrangesWilsonIntegrand`. -/
theorem deBrangesWilsonIntegrand_def :
    deBrangesWilsonIntegrand = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ) ↦
      (((z : ℂ) ^ 2 + (y : ℂ) ^ 2) *
        ∏ i : Fin 4,
          complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y)) / (8 * Real.pi) := by
  rfl

/-- Pointwise evaluation of `Complex.deBrangesWilsonIntegrand`. -/
@[simp, grind =]
theorem deBrangesWilsonIntegrand_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ) :
    deBrangesWilsonIntegrand a u y z =
      (((z : ℂ) ^ 2 + (y : ℂ) ^ 2) *
        ∏ i : Fin 4,
          complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y)) / (8 * Real.pi) := by
  rfl

/-- The closed-form gamma-pair evaluation of the complex de Branges--Wilson integral for
parameters `a : Fin 4 → ℂ` and discrete weights `u : Fin 4 → ℤ`. -/
noncomputable def deBrangesWilsonRHS (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : ℂ :=
  (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGamma (a i + a j) (u i + u j)) /
    complexPairGamma (∑ i : Fin 4, a i) (∑ i : Fin 4, u i)

/-- Definitional unfolding of `Complex.deBrangesWilsonRHS`. -/
theorem deBrangesWilsonRHS_def :
    deBrangesWilsonRHS = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) ↦
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGamma (a i + a j) (u i + u j)) /
        complexPairGamma (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) := by
  rfl

/-- Pointwise evaluation of `Complex.deBrangesWilsonRHS`. -/
@[simp, grind =]
theorem deBrangesWilsonRHS_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    deBrangesWilsonRHS a u =
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGamma (a i + a j) (u i + u j)) /
        complexPairGamma (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) := by
  rfl

/-! ### Unconditional Symmetries -/

/-- Simultaneous inversion `(y, z) ↦ (-y, -z)` leaves `deBrangesWilsonIntegrand` invariant. -/
theorem deBrangesWilsonIntegrand_neg_neg (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ) :
    deBrangesWilsonIntegrand a u (-y) (-z) = deBrangesWilsonIntegrand a u y z := by
  simp only [deBrangesWilsonIntegrand_apply, Int.cast_neg, ofReal_neg, neg_sq,
    sub_neg_eq_add, ← sub_eq_add_neg]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- At `y = 0`, `deBrangesWilsonIntegrand` is unconditionally even in `z`. -/
theorem deBrangesWilsonIntegrand_zero_neg (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (z : ℝ) :
    deBrangesWilsonIntegrand a u 0 (-z) = deBrangesWilsonIntegrand a u 0 z := by
  simpa using deBrangesWilsonIntegrand_neg_neg a u 0 z

/-- For zero discrete weights `u = 0` and away from integer poles of `(y + I * (a i ± z)) / 2`,
`deBrangesWilsonIntegrand` is even in `z`. -/
theorem deBrangesWilsonIntegrand_zero_left_neg {a : Fin 4 → ℂ} {y : ℤ} {z : ℝ}
    (hz : ∀ i : Fin 4, ∀ k : ℤ,
      ((y : ℂ) + I * (a i + (z : ℂ))) / 2 ≠ (k : ℂ) ∧
      ((y : ℂ) + I * (a i - (z : ℂ))) / 2 ≠ (k : ℂ)) :
    deBrangesWilsonIntegrand a 0 y (-z) = deBrangesWilsonIntegrand a 0 y z := by
  simp only [deBrangesWilsonIntegrand_apply, Pi.zero_apply, zero_add, zero_sub, ofReal_neg,
    neg_sq, sub_neg_eq_add]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← sub_eq_add_neg, complexPairGamma_neg_right (fun k ↦ (hz i k).1),
    complexPairGamma_neg_right (fun k ↦ (hz i k).2)]
  ring

/-- Counterexample showing `deBrangesWilsonIntegrand a u y` is not even in `z` alone for general
`(u, y)`. -/
theorem exists_deBrangesWilsonIntegrand_neg_ne :
    ∃ (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ),
      deBrangesWilsonIntegrand a u y (-z) ≠ deBrangesWilsonIntegrand a u y z := by
  refine ⟨fun _ ↦ -I, fun i ↦ if i = 0 then 1 else 0, 1, 1, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0_pos : complexPairGamma (-I + 1) 2 * complexPairGamma (-I - 1) 0 = I := by
    have ha1 : (((2 : ℤ) : ℂ) + I * (-I + 1)) / 2 = 1 / 2 + I / 2 + 1 := by
      calc (((2 : ℤ) : ℂ) + I * (-I + 1)) / 2
          = (2 - (I * I) + I) / 2 := by push_cast; ring
        _ = 1 / 2 + I / 2 + 1 := by rw [I_mul_I]; ring
    have ha2 : 1 + (((2 : ℤ) : ℂ) - I * (-I + 1)) / 2 = 1 / 2 - I / 2 + 1 := by
      calc 1 + (((2 : ℤ) : ℂ) - I * (-I + 1)) / 2
          = 1 + (2 + (I * I) - I) / 2 := by push_cast; ring
        _ = 1 / 2 - I / 2 + 1 := by rw [I_mul_I]; ring
    have hb1 : (((0 : ℤ) : ℂ) + I * (-I - 1)) / 2 = 1 / 2 - I / 2 := by
      calc (((0 : ℤ) : ℂ) + I * (-I - 1)) / 2
          = (-(I * I) - I) / 2 := by push_cast; ring
        _ = 1 / 2 - I / 2 := by rw [I_mul_I]; ring
    have hb2 : 1 + (((0 : ℤ) : ℂ) - I * (-I - 1)) / 2 = 1 / 2 + I / 2 := by
      calc 1 + (((0 : ℤ) : ℂ) - I * (-I - 1)) / 2
          = 1 + ((I * I) + I) / 2 := by push_cast; ring
        _ = 1 / 2 + I / 2 := by rw [I_mul_I]; ring
    have hw1 : (1 / 2 + I / 2 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hw2 : (1 / 2 - I / 2 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have h1mI : (1 - I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hG1 : Gamma (1 / 2 + I / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    have hG2 : Gamma (1 / 2 - I / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    rw [complexPairGamma_apply, complexPairGamma_apply, ha1, ha2, hb1, hb2,
      Gamma_add_one _ hw1, Gamma_add_one _ hw2]
    have hnum : (1 / 2 + I / 2) * Gamma (1 / 2 + I / 2) /
          ((1 / 2 - I / 2) * Gamma (1 / 2 - I / 2)) *
        (Gamma (1 / 2 - I / 2) / Gamma (1 / 2 + I / 2)) =
        (1 / 2 + I / 2) / (1 / 2 - I / 2) := by
      have hg : (1 / 2 - I / 2) * Gamma (1 / 2 - I / 2) ≠ 0 := mul_ne_zero hw2 hG2
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hg hG1) hw2]
      ring
    rw [hnum, div_eq_iff hw2]
    linear_combination (1 / 2 : ℂ) * I_mul_I
  have h0_neg : complexPairGamma (-I - 1) 2 * complexPairGamma (-I + 1) 0 = -I := by
    have hconj := congrArg (starRingEnd ℂ) h0_pos
    rw [map_mul, complexPairGamma_conj, complexPairGamma_conj, conj_I] at hconj
    have hs1 : -starRingEnd ℂ (-I + 1) = -I - 1 := by
      simp [map_add, conj_I]; ring
    have hs2 : -starRingEnd ℂ (-I - 1) = -I + 1 := by
      simp [map_sub, conj_I]; ring
    rwa [hs1, hs2] at hconj
  have hrest : ∀ k : ℤ, (((1 : ℤ) : ℂ) + I * (-I + 1)) / 2 ≠ (k : ℂ) ∧
      (((1 : ℤ) : ℂ) + I * (-I - 1)) / 2 ≠ (k : ℂ) := by
    intro k
    have h1 : (((1 : ℤ) : ℂ) + I * (-I + 1)) / 2 = 1 + I / 2 := by
      calc (((1 : ℤ) : ℂ) + I * (-I + 1)) / 2
          = (1 - (I * I) + I) / 2 := by push_cast; ring
        _ = 1 + I / 2 := by rw [I_mul_I]; ring
    have h2 : (((1 : ℤ) : ℂ) + I * (-I - 1)) / 2 = 1 - I / 2 := by
      calc (((1 : ℤ) : ℂ) + I * (-I - 1)) / 2
          = (1 - (I * I) - I) / 2 := by push_cast; ring
        _ = 1 - I / 2 := by rw [I_mul_I]; ring
    constructor <;> intro hk
    · rw [h1] at hk; have := congrArg Complex.im hk; norm_num at this
    · rw [h2] at hk; have := congrArg Complex.im hk; norm_num at this
  have h_eq : complexPairGamma (-I - 1) 1 * complexPairGamma (-I + 1) (-1) =
      complexPairGamma (-I + 1) 1 * complexPairGamma (-I - 1) (-1) := by
    rw [complexPairGamma_neg_right (fun k ↦ (hrest k).1),
      complexPairGamma_neg_right (fun k ↦ (hrest k).2)]
    ring
  have h_ne_zero : complexPairGamma (-I + 1) 1 * complexPairGamma (-I - 1) (-1) ≠ 0 := by
    refine mul_ne_zero (complexPairGamma_ne_zero_of_forall_ne_int fun k ↦ (hrest k).1) ?_
    rw [complexPairGamma_neg_right (fun k ↦ (hrest k).2)]
    exact mul_ne_zero (zpow_ne_zero 1 (by norm_num))
      (complexPairGamma_ne_zero_of_forall_ne_int fun k ↦ (hrest k).2)
  simp only [deBrangesWilsonIntegrand_apply, Fin.prod_univ_four, ite_true, Fin.isValue,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, zero_add, zero_sub, ofReal_neg, ofReal_one,
    neg_sq, Int.cast_one, one_pow]
  simp only [show (-I + -(1 : ℂ)) = -I - 1 by ring, show (-I - -(1 : ℂ)) = -I + 1 by ring,
    show (1 + 1 : ℤ) = 2 by rfl, show (1 - 1 : ℤ) = 0 by rfl]
  rw [h0_neg, h0_pos, ← h_eq]
  intro heq
  have hmul := congrArg (fun w ↦ w * (8 * (Real.pi : ℂ))) heq
  have h8pi : (8 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  simp only [div_mul_cancel₀ _ h8pi] at hmul
  have h2 : ((1 : ℂ) + 1) ≠ 0 := by norm_num
  have hc := mul_left_cancel₀ h2 hmul
  set p := complexPairGamma (-I - 1) 1 * complexPairGamma (-I + 1) (-1)
  have hp : p ≠ 0 := by rw [h_eq]; exact h_ne_zero
  have hp3 : p * (p * p) ≠ 0 := mul_ne_zero hp (mul_ne_zero hp hp)
  have hc' : (-I) * (p * (p * p)) = I * (p * (p * p)) := by
    linear_combination hc
  have hI := mul_right_cancel₀ hp3 hc'
  have him := congrArg Complex.im hI
  norm_num at him

/-- Complex conjugation symmetry of `deBrangesWilsonIntegrand`. -/
theorem deBrangesWilsonIntegrand_conj (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ) :
    starRingEnd ℂ (deBrangesWilsonIntegrand a u y z) =
      deBrangesWilsonIntegrand (fun i ↦ -starRingEnd ℂ (a i)) u (-y) z := by
  simp only [deBrangesWilsonIntegrand_apply, map_div₀, map_mul, map_add, map_sub, map_pow,
    map_prod, conj_ofReal, map_intCast, map_ofNat, complexPairGamma_conj, Int.cast_neg, neg_sq]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show -((starRingEnd ℂ) (a i) + (z : ℂ)) = -(starRingEnd ℂ) (a i) - (z : ℂ) by ring,
    show -((starRingEnd ℂ) (a i) - (z : ℂ)) = -(starRingEnd ℂ) (a i) + (z : ℂ) by ring]
  simp only [← sub_eq_add_neg, sub_neg_eq_add]
  exact mul_comm _ _

/-- Complex conjugation symmetry of `deBrangesWilsonRHS`. -/
theorem deBrangesWilsonRHS_conj (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    starRingEnd ℂ (deBrangesWilsonRHS a u) =
      deBrangesWilsonRHS (fun i ↦ -starRingEnd ℂ (a i)) u := by
  simp only [deBrangesWilsonRHS_apply, map_div₀, map_prod, map_sum, complexPairGamma_conj]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_add, neg_add]
  · rw [Finset.sum_neg_distrib]

/-- Permutation invariance of `deBrangesWilsonIntegrand` in `(a, u)`. -/
theorem deBrangesWilsonIntegrand_comp_equiv (σ : Equiv.Perm (Fin 4))
    (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℝ) :
    deBrangesWilsonIntegrand (a ∘ σ) (u ∘ σ) y z = deBrangesWilsonIntegrand a u y z := by
  simp only [deBrangesWilsonIntegrand_apply, Function.comp_apply]
  congr 2
  exact Equiv.prod_comp σ fun i ↦
    complexPairGamma (a i + (z : ℂ)) (u i + y) *
      complexPairGamma (a i - (z : ℂ)) (u i - y)

/-! ### Complex de Branges--Wilson Integral -/

/-- **Complex de Branges--Wilson integral** (Sarkissian & Spiridonov 2020, *SIGMA* 16, 074,
Section 5; Andrews, Askey & Roy 1999, *Special Functions*): for `a : Fin 4 → ℂ` with
`(a i).im < 0`, balancing `-2 < ∑ i, (a i).im`, and integer shifts `u : Fin 4 → ℤ` avoiding
poles of the right-hand gamma factors,
`∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrand a u y z = deBrangesWilsonRHS a u`. -/
theorem deBrangesWilson_integral
    {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0)
    (hbal : -2 < ∑ i : Fin 4, (a i).im)
    (hden_pair : ∀ i j : Fin 4, i < j →
      Gamma (1 + (((u i + u j : ℤ) : ℂ) - I * (a i + a j)) / 2) ≠ 0)
    (_hden_sum₁ :
      Gamma (((((∑ i : Fin 4, u i : ℤ) : ℂ) + I * ∑ i : Fin 4, a i) / 2)) ≠ 0)
    (hden_sum₂ :
      Gamma (1 + ((((∑ i : Fin 4, u i : ℤ) : ℂ) - I * ∑ i : Fin 4, a i) / 2)) ≠ 0) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrand a u y z) = deBrangesWilsonRHS a u := by
  rw [deBrangesWilsonRHS_apply, deBrangesWilsonRHS_eq_pos ha hden_pair hden_sum₂]
  calc (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrand a u y z)
      = ∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ) := by
        refine tsum_congr fun y ↦ ?_
        simpa [deBrangesWilsonIntegrand_apply] using integral_deBrangesWilsonIntegrand_eq_pos a u y
    _ = deBrangesWilsonRHSPos a u :=
        deBrangesWilsonPos_eq_rhsPos_of_tendsto_poles
          (fun _ _ y hc ↦ tendsto_sum_wilsonPoleTerm_eq_integral y hc) ha hbal

/-! ### Integrability Away from Integer Imaginary-Part Poles -/

section Integrability

private lemma continuous_complexPairGamma_add_of_im_not_int (a : ℂ) (n : ℤ)
    (him : ∀ k : ℤ, a.im ≠ (k : ℝ)) :
    Continuous fun z : ℝ ↦ complexPairGamma (a + (z : ℂ)) n := by
  have hnum_ne : ∀ z : ℝ, ∀ m : ℕ, ((n : ℂ) + I * (a + (z : ℂ))) / 2 ≠ -(m : ℂ) := by
    intro z m hm
    have hre0 := congrArg Complex.re hm
    have hre_eval : (((n : ℂ) + I * (a + (z : ℂ))) / 2).re = ((n : ℝ) - a.im) / 2 := by
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_eval, Complex.neg_re, Complex.natCast_re] at hre0
    refine him (n + 2 * (m : ℤ)) ?_
    push_cast
    linarith
  have hden_ne : ∀ z : ℝ, ∀ m : ℕ, 1 + ((n : ℂ) - I * (a + (z : ℂ))) / 2 ≠ -(m : ℂ) := by
    intro z m hm
    have hre0 := congrArg Complex.re hm
    have hre_eval : (1 + ((n : ℂ) - I * (a + (z : ℂ))) / 2).re =
        1 + ((n : ℝ) + a.im) / 2 := by
      simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
    rw [hre_eval, Complex.neg_re, Complex.natCast_re] at hre0
    refine him (-(2 + n + 2 * (m : ℤ))) ?_
    push_cast
    linarith
  have hf₁ : Continuous fun z : ℝ ↦ ((n : ℂ) + I * (a + (z : ℂ))) / 2 := by fun_prop
  have hf₂ : Continuous fun z : ℝ ↦ 1 + ((n : ℂ) - I * (a + (z : ℂ))) / 2 := by fun_prop
  have hG₁ : Continuous fun z : ℝ ↦ Gamma (((n : ℂ) + I * (a + (z : ℂ))) / 2) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ContinuousAt.comp (g := Gamma) (continuousAt_Gamma _ (hnum_ne z)) hf₁.continuousAt
  have hG₂ : Continuous fun z : ℝ ↦ Gamma (1 + ((n : ℂ) - I * (a + (z : ℂ))) / 2) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ContinuousAt.comp (g := Gamma) (continuousAt_Gamma _ (hden_ne z)) hf₂.continuousAt
  have hG₂_ne : ∀ z : ℝ, Gamma (1 + ((n : ℂ) - I * (a + (z : ℂ))) / 2) ≠ 0 :=
    fun z ↦ Gamma_ne_zero (hden_ne z)
  simp_rw [complexPairGamma_apply]
  exact hG₁.div hG₂ hG₂_ne

private lemma exists_vertical_Gamma_div_sub_upper (a₁ a₂ : ℝ) :
    ∃ c₂ > 0, ∀ b : ℝ, 1 ≤ |b| →
      ‖Gamma ((a₁ : ℂ) + (b : ℂ) * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ ≤
        c₂ * |b| ^ (a₁ - a₂) := by
  obtain ⟨C, T, hst⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le (min a₁ a₂) (max a₁ a₂)
  set T₁ : ℝ := max 1 T
  have hT₁ : 1 ≤ T₁ := le_max_left _ _
  have hcont_on : ContinuousOn
      (fun b : ℝ ↦ ‖Gamma ((a₁ : ℂ) + (b : ℂ) * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ /
        |b| ^ (a₁ - a₂))
      (Set.Icc (-T₁) (-1) ∪ Set.Icc 1 T₁) := by
    intro b hb
    have hb0 : b ≠ 0 := by
      rcases hb with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
    have hne1 : ∀ m : ℕ, (a₁ : ℂ) + (b : ℂ) * I ≠ -(m : ℂ) := fun m hm ↦
      hb0 (by simpa using congrArg Complex.im hm)
    have hne2 : ∀ m : ℕ, (a₂ : ℂ) - (b : ℂ) * I ≠ -(m : ℂ) := fun m hm ↦
      hb0 (by simpa using congrArg Complex.im hm)
    have hG1 : ContinuousAt (fun t : ℝ ↦ Gamma ((a₁ : ℂ) + (t : ℂ) * I)) b :=
      ContinuousAt.comp (g :=
        Gamma) (continuousAt_Gamma _ hne1) (by fun_prop : Continuous fun t : ℝ ↦
        (a₁ : ℂ) + (t : ℂ) * I).continuousAt
    have hG2 : ContinuousAt (fun t : ℝ ↦ Gamma ((a₂ : ℂ) - (t : ℂ) * I)) b :=
      ContinuousAt.comp (g :=
        Gamma) (continuousAt_Gamma _ hne2) (by fun_prop : Continuous fun t : ℝ ↦
        (a₂ : ℂ) - (t : ℂ) * I).continuousAt
    have hpow : ContinuousAt (fun t : ℝ ↦ |t| ^ (a₁ - a₂)) b :=
      (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hb0)))
    exact ((hG1.div hG2 (Gamma_ne_zero hne2)).norm.div hpow
      (Real.rpow_pos_of_pos (abs_pos.mpr hb0) _).ne').continuousWithinAt
  have hcomp : IsCompact (Set.Icc (-T₁) (-1) ∪ Set.Icc 1 T₁) :=
    isCompact_Icc.union isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_on
  refine ⟨max (Real.exp (2 * |C|)) (max M 1),
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), fun b hb ↦ ?_⟩
  have hb_pos : 0 < |b| := lt_of_lt_of_le zero_lt_one hb
  by_cases hT : T₁ ≤ |b|
  · have hbT : T ≤ |b| := le_trans (le_max_right _ _) hT
    have hs1 := hst ((a₁ : ℂ) + (b : ℂ) * I) (by simp) (by simpa using hbT)
    have hs2 := hst ((a₂ : ℂ) - (b : ℂ) * I) (by simp) (by simpa [abs_neg] using hbT)
    simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_zero, add_im, sub_im, mul_im, zero_add, zero_sub, abs_neg] at hs1 hs2
    have hne1 : ∀ m : ℕ, (a₁ : ℂ) + (b : ℂ) * I ≠ -(m : ℂ) := fun m hm ↦
      (abs_pos.mp hb_pos) (by simpa using congrArg Complex.im hm)
    have hne2 : ∀ m : ℕ, (a₂ : ℂ) - (b : ℂ) * I ≠ -(m : ℂ) := fun m hm ↦
      (abs_pos.mp hb_pos) (by simpa using congrArg Complex.im hm)
    have hn1 : 0 < ‖Gamma ((a₁ : ℂ) + (b : ℂ) * I)‖ := norm_pos_iff.mpr (Gamma_ne_zero hne1)
    have hn2 : 0 < ‖Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ := norm_pos_iff.mpr (Gamma_ne_zero hne2)
    have hC_div : C / |b| ≤ |C| := by
      calc C / |b| ≤ |C| / |b| := div_le_div_of_nonneg_right (le_abs_self C) hb_pos.le
        _ ≤ |C| := div_le_self (abs_nonneg C) hb
    have hlog : Real.log ‖Gamma ((a₁ : ℂ) + (b : ℂ) * I)‖ -
        Real.log ‖Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ ≤ 2 * |C| + (a₁ - a₂) * Real.log |b| := by
      have h1 := (abs_le.mp hs1).2
      have h2 := (abs_le.mp hs2).1
      linarith
    have hnorm : ‖Gamma ((a₁ : ℂ) + (b : ℂ) * I) / Gamma ((a₂ : ℂ) - (b : ℂ) * I)‖ ≤
        Real.exp (2 * |C|) * |b| ^ (a₁ - a₂) := by
      rw [norm_div, ← Real.exp_log hn1, ← Real.exp_log hn2, ← Real.exp_sub,
        Real.rpow_def_of_pos hb_pos, ← Real.exp_add, mul_comm (Real.log |b|)]
      exact Real.exp_le_exp.mpr hlog
    exact le_trans hnorm (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hb_pos.le _))
  · push Not at hT
    have hmem : b ∈ Set.Icc (-T₁) (-1) ∪ Set.Icc 1 T₁ := by
      rcases le_or_gt 0 b with h0 | h0
      · exact Or.inr ⟨by rwa [abs_of_nonneg h0] at hb, by rw [abs_of_nonneg h0] at hT; exact hT.le⟩
      · exact Or.inl ⟨by rw [abs_of_neg h0] at hT; linarith,
          by rw [abs_of_neg h0] at hb; linarith⟩
    have hbd := hM b hmem
    have hpow_pos : 0 < |b| ^ (a₁ - a₂) := Real.rpow_pos_of_pos hb_pos _
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpow_pos.le),
      div_le_iff₀ hpow_pos] at hbd
    exact le_trans hbd (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left M 1) (le_max_right _ _)) hpow_pos.le)

private lemma exists_norm_complexPairGamma_add_le (a : ℂ) (n : ℤ) :
    ∃ C > 0, ∀ z : ℝ, 2 * |a.re| + 4 ≤ |z| →
      ‖complexPairGamma (a + (z : ℂ)) n‖ ≤ C * |z| ^ (-1 - a.im) := by
  set a₁ : ℝ := ((n : ℝ) - a.im) / 2
  set a₂ : ℝ := 1 + ((n : ℝ) + a.im) / 2
  obtain ⟨c₂, hc₂, hbound⟩ := exists_vertical_Gamma_div_sub_upper a₁ a₂
  refine ⟨c₂ * max ((4 : ℝ) ^ (1 + a.im)) 1,
    mul_pos hc₂ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun z hz ↦ ?_⟩
  set b : ℝ := (a.re + z) / 2
  have ha_nonneg : 0 ≤ |a.re| := abs_nonneg a.re
  have hhalf : |z| / 4 ≤ |b| := by
    have htri : |z| - |a.re| ≤ |a.re + z| := by
      have := abs_sub_abs_le_abs_sub z (-a.re)
      simpa [sub_neg_eq_add, add_comm] using this
    have hdiv : (|z| - |a.re|) / 2 ≤ |b| := by
      dsimp [b]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hb_ge_one : 1 ≤ |b| := by linarith
  have hb_le_z : |b| ≤ |z| := by
    dsimp [b]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le a.re z
    linarith
  have harg₁ : (((n : ℂ) + I * (a + (z : ℂ))) / 2) = (a₁ : ℂ) + (b : ℂ) * I := by
    apply Complex.ext
    · simp [a₁, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp [a₁, b, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have harg₂ : 1 + (((n : ℂ) - I * (a + (z : ℂ))) / 2) = (a₂ : ℂ) - (b : ℂ) * I := by
    apply Complex.ext
    · simp [a₂, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
    · simp [a₂, b, Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hpair_le : ‖complexPairGamma (a + (z : ℂ)) n‖ ≤ c₂ * |b| ^ (a₁ - a₂) := by
    rw [complexPairGamma_apply, harg₁, harg₂]
    exact hbound b hb_ge_one
  have hexp : a₁ - a₂ = -1 - a.im := by dsimp [a₁, a₂]; ring
  rw [hexp] at hpair_le
  have hz_pos : 0 < |z| := by linarith
  have hrpow_le : |b| ^ (-1 - a.im) ≤ max ((4 : ℝ) ^ (1 + a.im)) 1 * |z| ^ (-1 - a.im) := by
    by_cases hneg : -1 - a.im ≤ 0
    · have hpow : |b| ^ (-1 - a.im) ≤ (|z| / 4) ^ (-1 - a.im) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hneg
      have hsplit : (|z| / 4) ^ (-1 - a.im) = (4 : ℝ) ^ (1 + a.im) * |z| ^ (-1 - a.im) := by
        rw [Real.div_rpow (le_of_lt hz_pos) (by norm_num : (0 : ℝ) ≤ 4),
          show -1 - a.im = -(1 + a.im) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
      rw [hsplit] at hpow
      exact le_trans hpow
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hz_pos) _))
    · have hpos : 0 ≤ -1 - a.im := le_of_not_ge hneg
      have hpow : |b| ^ (-1 - a.im) ≤ |z| ^ (-1 - a.im) :=
        Real.rpow_le_rpow (abs_nonneg b) hb_le_z hpos
      calc |b| ^ (-1 - a.im)
          ≤ 1 * |z| ^ (-1 - a.im) := by simpa using hpow
        _ ≤ max ((4 : ℝ) ^ (1 + a.im)) 1 * |z| ^ (-1 - a.im) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hz_pos) _)
  calc ‖complexPairGamma (a + (z : ℂ)) n‖
      ≤ c₂ * |b| ^ (-1 - a.im) := hpair_le
    _ ≤ c₂ * (max ((4 : ℝ) ^ (1 + a.im)) 1 * |z| ^ (-1 - a.im)) :=
        mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hc₂)
    _ = c₂ * max ((4 : ℝ) ^ (1 + a.im)) 1 * |z| ^ (-1 - a.im) := by ring

end Integrability

/-- Unconditional integrability of `z ↦ deBrangesWilsonIntegrand a u y z` under the standing
hypotheses `-2 < ∑ i, (a i).im` and `(a i).im ∉ ℤ`. -/
theorem integrable_deBrangesWilsonIntegrand_of_im_not_int
    {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} (y : ℤ)
    (hbal : -2 < ∑ i : Fin 4, (a i).im)
    (him : ∀ i : Fin 4, ∀ k : ℤ, (a i).im ≠ (k : ℝ)) :
    MeasureTheory.Integrable (fun z : ℝ ↦ deBrangesWilsonIntegrand a u y z) := by
  have hcont : Continuous (fun z : ℝ ↦ deBrangesWilsonIntegrand a u y z) := by
    have hfactor_cont : ∀ i : Fin 4,
        Continuous fun z : ℝ ↦
          complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y) := by
      intro i
      refine Continuous.mul ?_ ?_
      · exact continuous_complexPairGamma_add_of_im_not_int (a i) (u i + y) (him i)
      · have hsub : (fun z : ℝ ↦ complexPairGamma (a i - (z : ℂ)) (u i - y)) =
            (fun z : ℝ ↦ complexPairGamma (a i + ((-z : ℝ) : ℂ)) (u i - y)) := by
          ext z; simp [sub_eq_add_neg]
        rw [hsub]
        exact (continuous_complexPairGamma_add_of_im_not_int (a i) (u i - y) (him i)).comp
          continuous_neg
    simp only [deBrangesWilsonIntegrand_def, Fin.prod_univ_four]
    exact ((by fun_prop : Continuous fun z : ℝ ↦ (z : ℂ) ^ 2 + (y : ℂ) ^ 2).mul
      ((((hfactor_cont 0).mul (hfactor_cont 1)).mul (hfactor_cont 2)).mul
        (hfactor_cont 3))).div_const _
  have hplus : ∀ i : Fin 4, ∃ C > 0, ∀ z : ℝ, 2 * |(a i).re| + 4 ≤ |z| →
      ‖complexPairGamma (a i + (z : ℂ)) (u i + y)‖ ≤ C * |z| ^ (-1 - (a i).im) :=
    fun i ↦ exists_norm_complexPairGamma_add_le (a i) (u i + y)
  have hminus : ∀ i : Fin 4, ∃ C > 0, ∀ z : ℝ, 2 * |(a i).re| + 4 ≤ |z| →
      ‖complexPairGamma (a i - (z : ℂ)) (u i - y)‖ ≤ C * |z| ^ (-1 - (a i).im) := by
    intro i
    obtain ⟨C, hC, hb⟩ := exists_norm_complexPairGamma_add_le (a i) (u i - y)
    refine ⟨C, hC, fun z hz ↦ ?_⟩
    simpa [sub_eq_add_neg, abs_neg] using hb (-z) (by simpa [abs_neg] using hz)
  choose Cp hCp_pos hCp using hplus
  choose Cm hCm_pos hCm using hminus
  set R : ℝ := 4 + |(y : ℝ)| + ∑ i : Fin 4, 2 * |(a i).re|
  have hR_ge_one : 1 ≤ R := by
    have hsum : 0 ≤ ∑ i : Fin 4, 2 * |(a i).re| :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hya : 0 ≤ |(y : ℝ)| := abs_nonneg _
    dsimp [R]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  set M₀ : ℝ := max M 0
  set Cprod : ℝ := ∏ i : Fin 4, Cp i * Cm i
  have hCprod_pos : 0 < Cprod :=
    Finset.prod_pos fun i _ ↦ mul_pos (hCp_pos i) (hCm_pos i)
  set Ctail : ℝ := (2 * Cprod) / (8 * Real.pi)
  set K : ℝ := max (M₀ * (1 + R ^ 2)) (2 * Ctail)
  have hbound : ∀ z : ℝ, ‖deBrangesWilsonIntegrand a u y z‖ ≤ K * (1 + z ^ 2)⁻¹ := by
    intro z
    have hinv_pos : 0 < 1 + z ^ 2 := by positivity
    by_cases hzR : |z| ≤ R
    · have hz_mem : z ∈ Set.Icc (-R) R := abs_le.mp hzR
      have hnorm : ‖deBrangesWilsonIntegrand a u y z‖ ≤ M₀ :=
        le_trans (hM z hz_mem) (le_max_left _ _)
      have hzsq : 1 + z ^ 2 ≤ 1 + R ^ 2 := by
        nlinarith [sq_abs z, sq_abs R, abs_nonneg z]
      have h1 : 1 ≤ (1 + R ^ 2) * (1 + z ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hinv_pos]
        exact hzsq
      calc ‖deBrangesWilsonIntegrand a u y z‖
          ≤ M₀ * 1 := by simpa using hnorm
        _ ≤ M₀ * ((1 + R ^ 2) * (1 + z ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
        _ = (M₀ * (1 + R ^ 2)) * (1 + z ^ 2)⁻¹ := by ring
        _ ≤ K * (1 + z ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (le_of_lt hinv_pos))
    · have hRz : R ≤ |z| := le_of_not_ge hzR
      have hz_ge_one : 1 ≤ |z| := le_trans hR_ge_one hRz
      have hz_pos : 0 < |z| := lt_of_lt_of_le zero_lt_one hz_ge_one
      have hfactor : ∀ i : Fin 4,
          ‖complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y)‖ ≤
          (Cp i * Cm i) * (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im)) := by
        intro i
        have hia : 2 * |(a i).re| + 4 ≤ R := by
          have hmem : 2 * |(a i).re| ≤ ∑ j : Fin 4, 2 * |(a j).re| :=
            Finset.single_le_sum (f := fun j : Fin 4 ↦ 2 * |(a j).re|)
              (fun j _ ↦ by positivity) (Finset.mem_univ i)
          have := abs_nonneg (y : ℝ)
          dsimp [R]; linarith
        have hzi : 2 * |(a i).re| + 4 ≤ |z| := le_trans hia hRz
        rw [norm_mul]
        calc ‖complexPairGamma (a i + (z : ℂ)) (u i + y)‖ *
              ‖complexPairGamma (a i - (z : ℂ)) (u i - y)‖
            ≤ (Cp i * |z| ^ (-1 - (a i).im)) * (Cm i * |z| ^ (-1 - (a i).im)) :=
              mul_le_mul (hCp i z hzi) (hCm i z hzi) (norm_nonneg _)
                (mul_nonneg (le_of_lt (hCp_pos i)) (Real.rpow_nonneg (le_of_lt hz_pos) _))
          _ = (Cp i * Cm i) * (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im)) := by ring
      have hprod : ‖∏ i : Fin 4, complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y)‖ ≤
          Cprod * ∏ i : Fin 4, (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im)) := by
        calc ‖∏ i : Fin 4, complexPairGamma (a i + (z : ℂ)) (u i + y) *
                complexPairGamma (a i - (z : ℂ)) (u i - y)‖
            ≤ ∏ i : Fin 4, ‖complexPairGamma (a i + (z : ℂ)) (u i + y) *
                complexPairGamma (a i - (z : ℂ)) (u i - y)‖ :=
              Finset.norm_prod_le Finset.univ _
          _ ≤ ∏ i : Fin 4, (Cp i * Cm i) * (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hfactor i)
          _ = Cprod * ∏ i : Fin 4, (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im)) := by
              rw [Finset.prod_mul_distrib]
      have hrpow_prod : (∏ i : Fin 4, (|z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im))) =
          |z| ^ (-8 - 2 * ∑ i : Fin 4, (a i).im) := by
        have hstep : ∀ i : Fin 4,
            |z| ^ (-1 - (a i).im) * |z| ^ (-1 - (a i).im) = |z| ^ (-2 - 2 * (a i).im) := by
          intro i
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        simp_rw [hstep]
        rw [← Real.rpow_sum_of_pos hz_pos]
        congr 1
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hprod' : ‖∏ i : Fin 4, complexPairGamma (a i + (z : ℂ)) (u i + y) *
            complexPairGamma (a i - (z : ℂ)) (u i - y)‖ ≤
          Cprod * |z| ^ (-8 - 2 * ∑ i : Fin 4, (a i).im) := by
        rwa [hrpow_prod] at hprod
      have hpoly : ‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖ ≤ 2 * |z| ^ (2 : ℝ) := by
        have hre : ((z : ℂ) ^ 2 + (y : ℂ) ^ 2) = ((z ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hyz : (y : ℝ) ^ 2 ≤ z ^ 2 := by
          have hya : |(y : ℝ)| ≤ |z| := by
            have := Finset.sum_nonneg (s := Finset.univ)
              (f := fun i : Fin 4 ↦ 2 * |(a i).re|) (fun i _ ↦ by positivity)
            dsimp [R] at hRz; linarith
          exact sq_le_sq.mpr hya
        rw [Real.rpow_two, sq_abs]
        linarith
      have hden_norm : ‖(8 * (Real.pi : ℂ))‖ = 8 * Real.pi := by
        have : (8 * (Real.pi : ℂ)) = ((8 * Real.pi : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp_lt : -6 - 2 * ∑ i : Fin 4, (a i).im ≤ -2 := by linarith
      have hrpow_cmp : |z| ^ (2 : ℝ) * |z| ^ (-8 - 2 * ∑ i : Fin 4, (a i).im) ≤ (z ^ 2)⁻¹ := by
        rw [← Real.rpow_add hz_pos]
        have hadd :
            (2 : ℝ) + (-8 - 2 * ∑ i : Fin 4, (a i).im) = -6 - 2 * ∑ i : Fin 4, (a i).im := by
          ring
        rw [hadd]
        calc |z| ^ (-6 - 2 * ∑ i : Fin 4, (a i).im)
            ≤ |z| ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz_ge_one hexp_lt
          _ = (z ^ 2)⁻¹ := by rw [Real.rpow_neg (le_of_lt hz_pos), Real.rpow_two, sq_abs]
      have hz2_inv : (z ^ 2)⁻¹ ≤ 2 * (1 + z ^ 2)⁻¹ := by
        have hz2_ge_one : 1 ≤ z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
        have hz2_pos : 0 < z ^ 2 := by linarith
        rw [inv_le_iff_one_le_mul₀ hz2_pos, mul_assoc, inv_mul_eq_div,
          ← mul_div_assoc, one_le_div hinv_pos]
        linarith
      rw [deBrangesWilsonIntegrand_apply, norm_div, norm_mul, hden_norm]
      calc (‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖ *
              ‖∏ i : Fin 4, complexPairGamma (a i + (z : ℂ)) (u i + y) *
                complexPairGamma (a i - (z : ℂ)) (u i - y)‖) / (8 * Real.pi)
          ≤ ((2 * |z| ^ (2 : ℝ)) * (Cprod * |z| ^ (-8 - 2 * ∑ i : Fin 4, (a i).im))) /
              (8 * Real.pi) := by
            gcongr
        _ = Ctail * (|z| ^ (2 : ℝ) * |z| ^ (-8 - 2 * ∑ i : Fin 4, (a i).im)) := by
            dsimp [Ctail]; ring
        _ ≤ Ctail * (z ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)
        _ ≤ Ctail * (2 * (1 + z ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hz2_inv (by positivity)
        _ = (2 * Ctail) * (1 + z ^ 2)⁻¹ := by ring
        _ ≤ K * (1 + z ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (le_of_lt hinv_pos))
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  exact hbound z

/-! ### Joint Non-Vacuity, Exact Evaluations, and Sharpness Witnesses -/

/-- **Joint non-vacuity witness**: `a = fun _ ↦ -(1 / 4 : ℂ) * I`, `u = fun _ ↦ 0`
simultaneously satisfy every hypothesis of `Complex.deBrangesWilson_integral`. -/
theorem exists_deBrangesWilson_hypotheses :
    ∃ (a : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      (∀ i : Fin 4, (a i).im < 0) ∧
      (-2 < ∑ i : Fin 4, (a i).im) ∧
      (∀ i j : Fin 4, i < j →
        Gamma (1 + (((u i + u j : ℤ) : ℂ) - I * (a i + a j)) / 2) ≠ 0) ∧
      Gamma (((((∑ i : Fin 4, u i : ℤ) : ℂ) + I * ∑ i : Fin 4, a i) / 2)) ≠ 0 ∧
      Gamma (1 + ((((∑ i : Fin 4, u i : ℤ) : ℂ) - I * ∑ i : Fin 4, a i) / 2)) ≠ 0 := by
  refine ⟨fun _ ↦ -(1 / 4 : ℂ) * I, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; norm_num
  · norm_num [Finset.sum_const]
  · intro i j _
    refine Gamma_ne_zero_of_re_pos ?_
    have : 1 + (((0 + 0 : ℤ) : ℂ) - I * (-(1 / 4 : ℂ) * I + -(1 / 4 : ℂ) * I)) / 2 = 3 / 4 := by
      calc 1 + (((0 + 0 : ℤ) : ℂ) - I * (-(1 / 4 : ℂ) * I + -(1 / 4 : ℂ) * I)) / 2
          = 1 + (I * I) / 4 := by push_cast; ring
        _ = 3 / 4 := by rw [I_mul_I]; norm_num
    rw [this]; norm_num
  · refine Gamma_ne_zero_of_re_pos ?_
    have : ((((∑ _i : Fin 4, (0 : ℤ) : ℤ) : ℂ) + I * ∑ _i : Fin 4, -(1 / 4 : ℂ) * I) / 2) =
        1 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring_nf
      rw [I_sq]
      norm_num
    rw [this]; norm_num
  · refine Gamma_ne_zero_of_re_pos ?_
    have : 1 + ((((∑ _i : Fin 4, (0 : ℤ) : ℤ) : ℂ) - I * ∑ _i : Fin 4, -(1 / 4 : ℂ) * I) / 2) =
        1 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring_nf
      rw [I_sq]
      norm_num
    rw [this]; norm_num

/-- **Exact closed-form evaluation at `(-I, 2)`**: at `a = fun _ ↦ -I` and `u = fun _ ↦ 2`,
`deBrangesWilsonRHS (fun _ ↦ -I) (fun _ ↦ 2) = 16 / 15`. -/
theorem deBrangesWilsonRHS_neg_I_two :
    deBrangesWilsonRHS (fun _ ↦ -I) (fun _ ↦ 2) = 16 / 15 := by
  have hpair : complexPairGamma (-I + -I) ((2 : ℤ) + 2) = 2 := by
    rw [show (-I + -I : ℂ) = -2 * I by ring, show (2 + 2 : ℤ) = 4 by rfl]
    exact complexPairGamma_neg_two_I_four
  have hsum : complexPairGamma (∑ _i : Fin 4, (-I : ℂ)) (∑ _i : Fin 4, (2 : ℤ)) = 60 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((4 : ℕ) : ℂ) * -I = -4 * I by push_cast; ring,
      show ((4 : ℕ) : ℤ) * 2 = 8 by rfl]
    exact complexPairGamma_neg_four_I_eight
  rw [deBrangesWilsonRHS_apply, hsum]
  simp only [hpair, Fin.prod_univ_four, Fin.isValue]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  norm_num

/-- **Pointwise integrand modulus at `(-I, 2)`**: at `a = fun _ ↦ -I` and `u = fun _ ↦ 2`,
for all `y : ℤ` and `z ≠ 0`,
`‖deBrangesWilsonIntegrand (fun _ ↦ -I) (fun _ ↦ 2) y z‖ =
  (z ^ 2 + (y : ℝ) ^ 2) / (8 * Real.pi)`. -/
theorem norm_deBrangesWilsonIntegrand_neg_I_two (y : ℤ) {z : ℝ} (hz : z ≠ 0) :
    ‖deBrangesWilsonIntegrand (fun _ ↦ -I) (fun _ ↦ 2) y z‖ =
      (z ^ 2 + (y : ℝ) ^ 2) / (8 * Real.pi) := by
  have h1 : ‖complexPairGamma (-I + (z : ℂ)) (2 + y)‖ = 1 :=
    complexPairGamma_norm_of_im_eq_neg_one (Or.inl hz)
  have h2 : ‖complexPairGamma (-I - (z : ℂ)) (2 - y)‖ = 1 := by
    rw [sub_eq_add_neg, show -(z : ℂ) = ((-z : ℝ) : ℂ) by push_cast; ring,
      show (2 - y : ℤ) = 2 + -y by ring]
    exact complexPairGamma_norm_of_im_eq_neg_one (Or.inl (neg_ne_zero.mpr hz))
  have hnum : ‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖ = z ^ 2 + (y : ℝ) ^ 2 := by
    have : ((z : ℂ) ^ 2 + (y : ℂ) ^ 2) = ((z ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden : ‖(8 * (Real.pi : ℂ))‖ = 8 * Real.pi := by
    have : (8 * (Real.pi : ℂ)) = ((8 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod : ‖∏ i : Fin 4,
      complexPairGamma (-I + (z : ℂ)) (2 + y) *
        complexPairGamma (-I - (z : ℂ)) (2 - y)‖ = 1 := by
    simp only [Fin.prod_univ_four, norm_mul, h1, h2, mul_one]
  rw [deBrangesWilsonIntegrand_apply, norm_div, norm_mul, hprod, hnum, hden, mul_one]

/-- **Sharpness counterexample**: when the balancing condition `-2 < ∑ i, (a i).im`
is dropped while `(a i).im < 0` and all gamma denominator guards still hold (`a = fun _ ↦ -I`,
`u = fun _ ↦ 2`), every vertical slice `z ↦ deBrangesWilsonIntegrand a u y z` fails to be
integrable and the totalized sum-integral disagrees with `deBrangesWilsonRHS a u`. -/
theorem not_deBrangesWilson_of_sum_im_le_neg_two :
    ∃ (a : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      (∀ i : Fin 4, (a i).im < 0) ∧
      ¬ (-2 < ∑ i : Fin 4, (a i).im) ∧
      (∀ i j : Fin 4, i < j →
        Gamma (1 + (((u i + u j : ℤ) : ℂ) - I * (a i + a j)) / 2) ≠ 0) ∧
      Gamma (((((∑ i : Fin 4, u i : ℤ) : ℂ) + I * ∑ i : Fin 4, a i) / 2)) ≠ 0 ∧
      Gamma (1 + ((((∑ i : Fin 4, u i : ℤ) : ℂ) - I * ∑ i : Fin 4, a i) / 2)) ≠ 0 ∧
      (∀ y : ℤ, ¬ MeasureTheory.Integrable (fun z : ℝ ↦ deBrangesWilsonIntegrand a u y z)) ∧
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrand a u y z) ≠ deBrangesWilsonRHS a u := by
  have hnotint : ∀ y : ℤ,
      ¬ MeasureTheory.Integrable
        (fun z : ℝ ↦ deBrangesWilsonIntegrand (fun _ ↦ -I) (fun _ ↦ 2) y z) := by
    intro y hint
    have hon : MeasureTheory.IntegrableOn
        (fun z : ℝ ↦ deBrangesWilsonIntegrand (fun _ ↦ -I) (fun _ ↦ 2) y z)
        (Set.Ici (1 : ℝ)) := hint.integrableOn
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) / (8 * Real.pi))
        (Set.Ici (1 : ℝ)) := by
      rw [MeasureTheory.IntegrableOn] at hon ⊢
      refine MeasureTheory.Integrable.mono' hon.norm MeasureTheory.aestronglyMeasurable_const ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with z hz
      have hz_ne : z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hz)
      rw [norm_deBrangesWilsonIntegrand_neg_I_two y hz_ne, Real.norm_of_nonneg (by positivity)]
      have hz1 : (1 : ℝ) ≤ z := hz
      have hsq : 1 ≤ z ^ 2 + (y : ℝ) ^ 2 := by
        have h1 : 1 ≤ z ^ 2 := by nlinarith
        have h2 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
        linarith
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hne : ((1 : ℝ) / (8 * Real.pi)) ≠ 0 :=
      div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    have hvol : MeasureTheory.volume (Set.Ici (1 : ℝ)) < ⊤ := by
      have hiff := MeasureTheory.integrableOn_const_iff
        (C := ((1 : ℝ) / (8 * Real.pi))) (s := Set.Ici (1 : ℝ))
        (μ := MeasureTheory.volume)
      exact (hiff.mp hconst).resolve_left (eNorm_eq_zero.not.mpr hne)
    rw [Real.volume_Ici] at hvol
    exact lt_irrefl ⊤ hvol
  refine ⟨fun _ ↦ -I, fun _ ↦ 2, ?_, ?_, ?_, ?_, ?_, hnotint, ?_⟩
  · intro i; norm_num
  · norm_num [Finset.sum_const]
  · intro i j _
    refine Gamma_ne_zero_of_re_pos ?_
    have : 1 + (((2 + 2 : ℤ) : ℂ) - I * (-I + -I)) / 2 = 2 := by
      calc 1 + (((2 + 2 : ℤ) : ℂ) - I * (-I + -I)) / 2
          = 1 + (4 + 2 * (I * I)) / 2 := by push_cast; ring
        _ = 2 := by rw [I_mul_I]; norm_num
    rw [this]; norm_num
  · refine Gamma_ne_zero_of_re_pos ?_
    have : ((((∑ _i : Fin 4, (2 : ℤ) : ℤ) : ℂ) + I * ∑ _i : Fin 4, (-I : ℂ)) / 2) = 6 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring_nf
      rw [I_sq]
      norm_num
    rw [this]; norm_num
  · refine Gamma_ne_zero_of_re_pos ?_
    have : 1 + ((((∑ _i : Fin 4, (2 : ℤ) : ℤ) : ℂ) - I * ∑ _i : Fin 4, (-I : ℂ)) / 2) = 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring_nf
      rw [I_sq]
      norm_num
    rw [this]; norm_num
  · have hlhs :
        (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrand (fun _ ↦ -I) (fun _ ↦ 2) y z) = 0 := by
      simp_rw [MeasureTheory.integral_undef (hnotint _), tsum_zero]
    rw [hlhs, deBrangesWilsonRHS_neg_I_two]
    norm_num

end Complex
