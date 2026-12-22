module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.Fourier.KontorovichLebedev.MellinBarnes
import PaperLib.Analysis.MellinTransform.Plancherel
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Vertical-Line Gamma-Product Integrals and Pochhammer-Shifted Evaluations

This module establishes Lebesgue integrability and exact closed-form evaluations for vertical-line
products of the complex Euler Gamma function, their real modulus-squared specialization, and their
rational Pochhammer-shifted generalizations, proved under standard Lean axioms.

1. **Dual-parameter vertical Gamma-product evaluation**:
   for `a, b : ℂ` with `0 < a.re` and `0 < b.re`, the function
   `x ↦ Γ(a + i x) * Γ(b - i x)` is Lebesgue integrable on `ℝ` and satisfies
   $$\int_{-\infty}^{\infty} \Gamma(a + i x)\,\Gamma(b - i x)\,dx
     = \frac{2\pi\,\Gamma(a + b)}{2^{a + b}}.$$
   The proof applies dual-line Mellin--Parseval duality
   (`MeasureTheory.integral_cpow_mul_eq_mellin_parseval`) to the exponential kernel
   `t ↦ exp (-t)` at abscissa `σ = a.re` and dual weight `w = a + b`, followed by a vertical
   shift `y ↦ y + a.im`.
2. **Real modulus-squared specialization**:
   for `σ : ℝ` with `0 < σ`, `x ↦ ‖Γ(σ + i x)‖ ^ 2` is Lebesgue integrable on `ℝ` with integral
   `π * Real.Gamma (2 * σ) / 2 ^ (2 * σ - 1)`.
3. **Pochhammer-shifted vertical Gamma-product integrals**:
   via the backward-shift identity
   `Γ(a + z) / (1 - a - z)_k = (-1) ^ k * Γ(a - k + z)` valid whenever `a + z - (j + 1) ≠ 0`
   for all `j < k`, we obtain integrability and exact evaluation of
   `x ↦ Γ(a + i x) * Γ(b - i x) / ((1 - a - i x)_k * (1 - b + i x)_l)` whenever `(k : ℝ) < a.re`
   and `(l : ℝ) < b.re`.
4. **Special values and boundary non-integrability**:
   explicit evaluations at `a = b = 1 / 2` (`π`), `σ = 1` (`π / 2`), and `a = b = 2, k = l = 1`
   (`π / 2`), together with boundary non-integrability results at `a = 0, b = 1`, `σ = 0`, and
   `k = a = 1`.

## Main declarations

* `Complex.integrable_Gamma_add_I_mul_Gamma_sub_I`,
  `Complex.integral_Gamma_add_I_mul_Gamma_sub_I`: vertical Gamma-product integrability and
  evaluation for `0 < a.re` and `0 < b.re`.
* `Real.integrable_normSq_Gamma_add_I`, `Real.integral_normSq_Gamma_add_I`: real
  modulus-squared specialization for `0 < σ`.
* `Complex.Gamma_div_ascPochhammer_one_sub`: Gamma-Pochhammer shift identity.
* `Complex.integrable_Gamma_mul_Gamma_div_ascPochhammer`,
  `Complex.integral_Gamma_mul_Gamma_div_ascPochhammer`: integrability and evaluation of
  Pochhammer-divided vertical Gamma products for `(k : ℝ) < a.re` and `(l : ℝ) < b.re`.
* `Complex.integral_Gamma_one_half_add_I_mul_Gamma_one_half_sub_I`,
  `Real.integral_normSq_Gamma_one_add_I`,
  `Complex.integral_Gamma_mul_Gamma_div_ascPochhammer_two_two`,
  `Complex.not_integrable_Gamma_mul_Gamma_one_sub_I`,
  `Real.not_integrable_normSq_Gamma_mul_I`,
  `Complex.not_integrable_Gamma_one_mul_Gamma_one_div_ascPochhammer`:
  special values and boundary non-integrability results.

## References

* Luc Vinet, Alexei Zhedanov, *Morse momentum wavefunctions and rational functions*,
  arXiv:2606.24401 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

section PrivateHelpers

private lemma sinh_le_mul_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) :
    Real.sinh u ≤ ((Real.exp Real.pi + 1) / 2) * u := by
  let C : ℝ := (Real.exp Real.pi + 1) / 2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sinh) (f' := Real.cosh) (C := C)
    (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.cosh_pos t).le, Real.cosh_eq]
      have h1 : Real.exp t ≤ Real.exp Real.pi := Real.exp_le_exp.mpr ht.2
      have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      dsimp only [C]; linarith)
    (convex_Icc 0 Real.pi) ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, huπ⟩
  rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr hu0),
    Real.norm_of_nonneg hu0] at hmv
  exact hmv

private lemma not_integrableOn_inv_Ioo_zero_one :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := by
  intro hint
  have hioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint
  have hintv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hioc
  rw [intervalIntegrable_inv_iff] at hintv
  rcases hintv with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

end PrivateHelpers

namespace Complex

section ParsevalVerticalProduct

private lemma mellinConvergent_exp_neg {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
  refine (GammaIntegral_convergent hs).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, mul_comm]

private lemma mellin_exp_neg_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Gamma s := by
  rw [Gamma_eq_integral hs, GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma memLp_two_mellinMeasure_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1 / 2) • (Real.exp (-t) : ℂ)) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const (σ - 1 / 2)).aestronglyMeasurable.smul (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2 * σ) (r := 2)
    (by positivity) two_pos).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ht.le, ← Real.exp_natCast_mul]
  congr 2 <;> ring

private lemma mellin_exp_neg_shift_eq (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) (x : ℝ) :
    mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) ((a.re : ℂ) + ((x + a.im : ℝ) : ℂ) * I) *
        mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ))
          ((a + b) - ((a.re : ℂ) + ((x + a.im : ℝ) : ℂ) * I)) =
      Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) := by
  have h1 : (a.re : ℂ) + ((x + a.im : ℝ) : ℂ) * I = a + (x : ℂ) * I := by
    apply Complex.ext <;> simp [add_comm]
  rw [h1, show a + b - (a + (x : ℂ) * I) = b - (x : ℂ) * I by ring,
    mellin_exp_neg_eq_Gamma (by simpa using ha),
    mellin_exp_neg_eq_Gamma (by simpa using hb)]

/-- Vertical-line Lebesgue integrability of the Gamma product
`x ↦ Gamma (a + x * I) * Gamma (b - x * I)` for all `a, b : ℂ` with `0 < a.re` and `0 < b.re`.
-/
theorem integrable_Gamma_add_I_mul_Gamma_sub_I {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Integrable (fun x : ℝ ↦ Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I)) := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hf₁ : MellinConvergent f (a.re : ℂ) := mellinConvergent_exp_neg (by simpa using ha)
  have hf₂ : MemLp f 2 (mellinMeasure a.re) := memLp_two_mellinMeasure_exp_neg ha
  have hg₁ : MellinConvergent f (((a + b).re : ℂ) - (a.re : ℂ)) :=
    mellinConvergent_exp_neg (by simp [hb])
  have hg₂ : MemLp f 2 (mellinMeasure ((a + b).re - a.re)) :=
    memLp_two_mellinMeasure_exp_neg (by simp [hb])
  have hint := (integrable_mellin_mul_mellin_sub (w := a + b) (σ := a.re)
    hf₁ hf₂ hg₁ hg₂).comp_add_right a.im
  refine hint.congr (.of_forall fun x ↦ ?_)
  exact mellin_exp_neg_shift_eq a b ha hb x

/-- Exact vertical-line evaluation of the dual-parameter Gamma product: for all `a, b : ℂ` with
`0 < a.re` and `0 < b.re`,
`∫ x : ℝ, Gamma (a + x * I) * Gamma (b - x * I) = (2 * Real.pi : ℂ) * Gamma (a + b) / 2 ^ (a + b)`.
-/
theorem integral_Gamma_add_I_mul_Gamma_sub_I {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ x : ℝ, Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) =
      (2 * Real.pi : ℂ) * Gamma (a + b) / (2 : ℂ) ^ (a + b) := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hf₁ : MellinConvergent f (a.re : ℂ) := mellinConvergent_exp_neg (by simpa using ha)
  have hf₂ : MemLp f 2 (mellinMeasure a.re) := memLp_two_mellinMeasure_exp_neg ha
  have hg₁ : MellinConvergent f (((a + b).re : ℂ) - (a.re : ℂ)) :=
    mellinConvergent_exp_neg (by simp [hb])
  have hg₂ : MemLp f 2 (mellinMeasure ((a + b).re - a.re)) :=
    memLp_two_mellinMeasure_exp_neg (by simp [hb])
  have hparseval := integral_cpow_mul_eq_mellin_parseval (f := f) (g := f)
    (w := a + b) (σ := a.re) hf₁ hf₂ hg₁ hg₂
  have hlhs : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a + b - 1) * f t * f t) =
      Gamma (a + b) / (2 : ℂ) ^ (a + b) := by
    have heq : (fun t : ℝ ↦ (t : ℂ) ^ (a + b - 1) * f t * f t) =
        fun t : ℝ ↦ (t : ℂ) ^ (a + b - 1) * exp (-(((2 : ℝ) : ℂ) * (t : ℂ))) := by
      ext t
      dsimp only [f]
      rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, ofReal_exp]
      congr 2
      push_cast
      ring
    have harg : (2 : ℂ).arg ≠ Real.pi := by
      rw [← ofReal_ofNat 2, arg_ofReal_of_nonneg zero_le_two]
      exact Real.pi_ne_zero.symm
    have hi := integral_cpow_mul_exp_neg_mul_Ioi (a := a + b) (r := 2) (by simp; linarith) two_pos
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun heq t, ofReal_ofNat]
    rw [ofReal_ofNat] at hi
    rw [hi, one_div, inv_cpow _ _ harg, mul_comm, div_eq_mul_inv]
  have hrhs : (∫ y : ℝ,
      mellin f ((a.re : ℂ) + (y : ℂ) * I) * mellin f ((a + b) - ((a.re : ℂ) + (y : ℂ) * I))) =
      ∫ x : ℝ, Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ ↦ mellin f ((a.re : ℂ) + (y : ℂ) * I) *
        mellin f ((a + b) - ((a.re : ℂ) + (y : ℂ) * I))) a.im]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact mellin_exp_neg_shift_eq a b ha hb x
  rw [hlhs, hrhs] at hparseval
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hparseval
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, mul_div_assoc'] at hmul
  exact hmul.symm

end ParsevalVerticalProduct

end Complex

namespace Real

section RealNormSq

private lemma gamma_mul_gamma_conj_eq_normSq (σ x : ℝ) :
    Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I) *
        Complex.Gamma ((σ : ℂ) - (x : ℂ) * Complex.I) =
      ((‖Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : (σ : ℂ) - (x : ℂ) * Complex.I = conj ((σ : ℂ) + (x : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Vertical-line Lebesgue integrability of `x ↦ ‖Complex.Gamma (σ + x * I)‖ ^ 2` for every
`σ > 0`. -/
theorem integrable_normSq_Gamma_add_I {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : ℝ ↦ ‖Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2) := by
  have hc := Complex.integrable_Gamma_add_I_mul_Gamma_sub_I (a := (σ : ℂ)) (b := (σ : ℂ))
    (by simpa using hσ) (by simpa using hσ)
  have hre := Complex.reCLM.integrable_comp hc
  refine hre.congr (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [gamma_mul_gamma_conj_eq_normSq, Complex.ofReal_re]

/-- Exact evaluation of the squared modulus of `Complex.Gamma` along a vertical line `Re s = σ > 0`:
`∫ x : ℝ, ‖Complex.Gamma (σ + x * I)‖ ^ 2 = π * Real.Gamma (2 * σ) / 2 ^ (2 * σ - 1)`. -/
theorem integral_normSq_Gamma_add_I {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, ‖Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * Real.Gamma (2 * σ) / (2 : ℝ) ^ (2 * σ - 1) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have heq : (fun x : ℝ ↦ ((‖Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ ↦ Complex.Gamma ((σ : ℂ) + (x : ℂ) * Complex.I) *
        Complex.Gamma ((σ : ℂ) - (x : ℂ) * Complex.I) := by
    ext x; exact (gamma_mul_gamma_conj_eq_normSq σ x).symm
  rw [heq, Complex.integral_Gamma_add_I_mul_Gamma_sub_I (by simpa using hσ) (by simpa using hσ)]
  have h2pow : (2 : ℝ) ^ (2 * σ) = (2 : ℝ) * (2 : ℝ) ^ (2 * σ - 1) := by
    conv_lhs =>
      rw [show (2 * σ : ℝ) = 1 + (2 * σ - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have h2pow_c : (2 : ℂ) ^ ((2 * σ : ℝ) : ℂ) = (((2 : ℝ) ^ (2 * σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow zero_le_two, Complex.ofReal_ofNat]
  rw [show (σ : ℂ) + (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, h2pow_c, h2pow]
  push_cast
  have h2rpow : (((2 : ℝ) ^ (2 * σ - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [h2rpow]

end RealNormSq

end Real

namespace Complex

section PochhammerShift

/-- Backward Gamma-shift identity in terms of the ascending Pochhammer symbol: whenever
`a + z - (j + 1) ≠ 0` for all `j < k`,
`Gamma (a + z) / (ascPochhammer ℂ k).eval (1 - a - z) = (-1) ^ k * Gamma (a - k + z)`. -/
theorem Gamma_div_ascPochhammer_one_sub {a z : ℂ} {k : ℕ}
    (hk : ∀ j < k, a + z - (j + 1 : ℕ) ≠ 0) :
    Gamma (a + z) / (ascPochhammer ℂ k).eval (1 - a - z) = (-1 : ℂ) ^ k * Gamma (a - k + z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : ∀ j < k, a + z - (j + 1 : ℕ) ≠ 0 :=
      fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hk_step : a + z - ((k + 1 : ℕ) : ℂ) ≠ 0 := hk k (Nat.lt_succ_self k)
    have hfactor : 1 - a - z + (k : ℂ) = -(a + z - ((k + 1 : ℕ) : ℂ)) := by
      push_cast; ring
    have hne : 1 - a - z + (k : ℂ) ≠ 0 := by rw [hfactor]; exact neg_ne_zero.mpr hk_step
    have hshift : a - (k : ℂ) + z = (a - ((k + 1 : ℕ) : ℂ) + z) + 1 := by
      push_cast; ring
    have hne' : a - ((k + 1 : ℕ) : ℂ) + z ≠ 0 := by
      rw [show a - ((k + 1 : ℕ) : ℂ) + z = a + z - ((k + 1 : ℕ) : ℂ) by ring]
      exact hk_step
    have hGamma : Gamma (a - (k : ℂ) + z) =
        (a + z - ((k + 1 : ℕ) : ℂ)) * Gamma (a - ((k + 1 : ℕ) : ℂ) + z) := by
      rw [hshift, Gamma_add_one _ hne']
      congr 1; ring
    rw [ascPochhammer_succ_eval, ← div_div, ih hk_lt, hGamma]
    have hneg : a + z - ((k + 1 : ℕ) : ℂ) = -(1 - a - z + (k : ℂ)) := by push_cast; ring
    rw [hneg, mul_comm (-(1 - a - z + (k : ℂ))), ← mul_assoc, mul_div_assoc, neg_div_self hne,
      mul_neg_one, pow_succ]
    ring

private lemma Gamma_mul_Gamma_div_ascPochhammer_eq {a b : ℂ} {k l : ℕ}
    (hk : (k : ℝ) < a.re) (hl : (l : ℝ) < b.re) (x : ℝ) :
    Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) /
        ((ascPochhammer ℂ k).eval (1 - a - (x : ℂ) * I) *
          (ascPochhammer ℂ l).eval (1 - b + (x : ℂ) * I)) =
      (-1 : ℂ) ^ (k + l) *
        (Gamma ((a - k) + (x : ℂ) * I) * Gamma ((b - l) - (x : ℂ) * I)) := by
  have hk_ne : ∀ j < k, a + (x : ℂ) * I - (j + 1 : ℕ) ≠ 0 := by
    intro j hj h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, natCast_re, zero_re] at hre
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    linarith
  have hl_ne : ∀ j < l, b + (-(x : ℂ) * I) - (j + 1 : ℕ) ≠ 0 := by
    intro j hj h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, add_re, neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_zero, neg_zero, add_zero, natCast_re, zero_re] at hre
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hj
    linarith
  have h1 := Gamma_div_ascPochhammer_one_sub (a := a) (z := (x : ℂ) * I) hk_ne
  have h2 := Gamma_div_ascPochhammer_one_sub (a := b) (z := -(x : ℂ) * I) hl_ne
  rw [show b + -(x : ℂ) * I = b - (x : ℂ) * I by ring,
    show 1 - b - -(x : ℂ) * I = 1 - b + (x : ℂ) * I by ring,
    show b - (l : ℂ) + -(x : ℂ) * I = (b - (l : ℂ)) - (x : ℂ) * I by ring] at h2
  rw [← div_mul_div_comm, h1, h2, pow_add]
  ring

/-- Lebesgue integrability of the Pochhammer-shifted vertical Gamma product whenever
`(k : ℝ) < a.re` and `(l : ℝ) < b.re`. -/
theorem integrable_Gamma_mul_Gamma_div_ascPochhammer {a b : ℂ} {k l : ℕ}
    (hk : (k : ℝ) < a.re) (hl : (l : ℝ) < b.re) :
    Integrable (fun x : ℝ ↦
      Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) /
        ((ascPochhammer ℂ k).eval (1 - a - (x : ℂ) * I) *
          (ascPochhammer ℂ l).eval (1 - b + (x : ℂ) * I))) := by
  have heq : (fun x : ℝ ↦
      Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) /
        ((ascPochhammer ℂ k).eval (1 - a - (x : ℂ) * I) *
          (ascPochhammer ℂ l).eval (1 - b + (x : ℂ) * I))) =
      fun x : ℝ ↦ (-1 : ℂ) ^ (k + l) *
        (Gamma ((a - k) + (x : ℂ) * I) * Gamma ((b - l) - (x : ℂ) * I)) :=
    funext (Gamma_mul_Gamma_div_ascPochhammer_eq hk hl)
  rw [heq]
  exact (integrable_Gamma_add_I_mul_Gamma_sub_I (a := a - k) (b := b - l)
    (by simp [hk]) (by simp [hl])).const_mul _

/-- Exact evaluation of the Pochhammer-shifted vertical Gamma product whenever `(k : ℝ) < a.re`
and `(l : ℝ) < b.re`:
`∫ x : ℝ, Gamma (a + x * I) * Gamma (b - x * I) / ((1 - a - x * I)_k * (1 - b + x * I)_l)`
`= (-1) ^ (k + l) * (2 * π) * Gamma (a + b - k - l) / 2 ^ (a + b - k - l)`. -/
theorem integral_Gamma_mul_Gamma_div_ascPochhammer {a b : ℂ} {k l : ℕ}
    (hk : (k : ℝ) < a.re) (hl : (l : ℝ) < b.re) :
    ∫ x : ℝ,
        Gamma (a + (x : ℂ) * I) * Gamma (b - (x : ℂ) * I) /
          ((ascPochhammer ℂ k).eval (1 - a - (x : ℂ) * I) *
            (ascPochhammer ℂ l).eval (1 - b + (x : ℂ) * I)) =
      (-1 : ℂ) ^ (k + l) * (2 * Real.pi : ℂ) * Gamma (a + b - k - l) /
        (2 : ℂ) ^ (a + b - k - l) := by
  simp_rw [Gamma_mul_Gamma_div_ascPochhammer_eq hk hl]
  rw [integral_const_mul,
    integral_Gamma_add_I_mul_Gamma_sub_I (a := a - k) (b := b - l)
      (by simp [hk]) (by simp [hl]),
    show (a - k) + (b - l) = a + b - k - l by ring]
  ring

end PochhammerShift

section SpecialValues

/-- Special value at `a = b = 1 / 2`:
`∫ x : ℝ, Gamma (1 / 2 + x * I) * Gamma (1 / 2 - x * I) = π`. -/
theorem integral_Gamma_one_half_add_I_mul_Gamma_one_half_sub_I :
    ∫ x : ℝ, Gamma (1 / 2 + (x : ℂ) * I) * Gamma (1 / 2 - (x : ℂ) * I) = (Real.pi : ℂ) := by
  have h := integral_Gamma_add_I_mul_Gamma_sub_I (a := (1 / 2 : ℂ)) (b := (1 / 2 : ℂ))
    (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, Gamma_one, cpow_one, mul_one] at h
  rw [h, mul_div_cancel_left₀ _ two_ne_zero]

/-- Special value of the Pochhammer-shifted vertical Gamma-product integral at `a = b = 2` and
`k = l = 1`, evaluating to `π / 2`. -/
theorem integral_Gamma_mul_Gamma_div_ascPochhammer_two_two :
    ∫ x : ℝ,
        Gamma (2 + (x : ℂ) * I) * Gamma (2 - (x : ℂ) * I) /
          ((ascPochhammer ℂ 1).eval (1 - 2 - (x : ℂ) * I) *
            (ascPochhammer ℂ 1).eval (1 - 2 + (x : ℂ) * I)) =
      (Real.pi : ℂ) / 2 := by
  have h := integral_Gamma_mul_Gamma_div_ascPochhammer (a := (2 : ℂ)) (b := (2 : ℂ))
    (k := 1) (l := 1) (by norm_num) (by norm_num)
  rw [show (2 : ℂ) + 2 - (1 : ℕ) - (1 : ℕ) = 2 by norm_num,
    show Gamma (2 : ℂ) = 1 by simp,
    show (2 : ℂ) ^ (2 : ℂ) = 4 by norm_num] at h
  rw [h]
  norm_num
  ring

private lemma not_integrableOn_Gamma_mul_Gamma_one_sub_I_Ioo :
    ¬ IntegrableOn (fun x : ℝ ↦ ‖Gamma ((x : ℂ) * I) * Gamma (1 - (x : ℂ) * I)‖) (Ioo 0 1) := by
  intro hint
  let C : ℝ := (Real.exp Real.pi + 1) / 2
  have hC : 0 < C := by positivity
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (ContinuousOn.inv₀ (continuousOn_id (s := Ioo (0 : ℝ) 1))
      (fun _ hx ↦ hx.1.ne')).aestronglyMeasurable measurableSet_Ioo
  refine not_integrableOn_inv_Ioo_zero_one ((hint.const_mul C).mono' hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hπx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
  have hsinh_pos : 0 < Real.sinh (Real.pi * x) := Real.sinh_pos_iff.mpr hπx_pos
  have hsinh_le : Real.sinh (Real.pi * x) ≤ C * (Real.pi * x) :=
    sinh_le_mul_of_mem_Icc hπx_pos.le (mul_le_of_le_one_right Real.pi_pos.le hx.2.le)
  have hnorm : ‖Gamma ((x : ℂ) * I) * Gamma (1 - (x : ℂ) * I)‖ =
      Real.pi / Real.sinh (Real.pi * x) := by
    rw [norm_Gamma_mul_I_mul_Gamma_one_sub hx0, abs_of_pos hx.1]
  rw [Real.norm_of_nonneg (inv_pos.mpr hx.1).le, hnorm]
  calc x⁻¹ = Real.pi / (Real.pi * x) := by field_simp [Real.pi_ne_zero]
    _ = C * (Real.pi / (C * (Real.pi * x))) := by field_simp [hC.ne']
    _ ≤ C * (Real.pi / Real.sinh (Real.pi * x)) := by gcongr

/-- Boundary non-integrability at `a = 0, b = 1`: the hypothesis `0 < a.re` cannot be relaxed to
`0 ≤ a.re`, as `x ↦ Gamma (x * I) * Gamma (1 - x * I)` has a `1 / x` singularity at `x = 0` and
is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_Gamma_mul_Gamma_one_sub_I :
    ¬ Integrable (fun x : ℝ ↦ Gamma ((x : ℂ) * I) * Gamma (1 - (x : ℂ) * I)) :=
  fun h ↦ not_integrableOn_Gamma_mul_Gamma_one_sub_I_Ioo h.norm.integrableOn

/-- Boundary non-integrability at `a = 1, b = 1, k = 1, l = 0`: the strict inequality
`(k : ℝ) < a.re` cannot be relaxed to `(k : ℝ) ≤ a.re`. -/
theorem not_integrable_Gamma_one_mul_Gamma_one_div_ascPochhammer :
    ¬ Integrable (fun x : ℝ ↦
      Gamma (1 + (x : ℂ) * I) * Gamma (1 - (x : ℂ) * I) /
        ((ascPochhammer ℂ 1).eval (1 - 1 - (x : ℂ) * I) *
          (ascPochhammer ℂ 0).eval (1 - 1 + (x : ℂ) * I))) := by
  intro hint
  refine not_integrableOn_Gamma_mul_Gamma_one_sub_I_Ioo (hint.norm.integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioo)
  have hx0 : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx.1.ne') I_ne_zero
  have heq :
      Gamma (1 + (x : ℂ) * I) * Gamma (1 - (x : ℂ) * I) /
          ((ascPochhammer ℂ 1).eval (1 - 1 - (x : ℂ) * I) *
            (ascPochhammer ℂ 0).eval (1 - 1 + (x : ℂ) * I)) =
        -(Gamma ((x : ℂ) * I) * Gamma (1 - (x : ℂ) * I)) := by
    rw [ascPochhammer_one, ascPochhammer_zero, Polynomial.eval_X, Polynomial.eval_one, mul_one,
      show (1 : ℂ) - 1 - (x : ℂ) * I = -((x : ℂ) * I) by ring,
      show (1 : ℂ) + (x : ℂ) * I = (x : ℂ) * I + 1 by ring, Gamma_add_one _ hx0]
    field_simp [hx.1.ne', I_ne_zero]
  dsimp only
  rw [heq, norm_neg]

end SpecialValues

end Complex

namespace Real

/-- Special value of the real modulus-squared vertical Gamma integral at `σ = 1`:
`∫ x : ℝ, ‖Complex.Gamma (1 + x * I)‖ ^ 2 = π / 2`. -/
theorem integral_normSq_Gamma_one_add_I :
    ∫ x : ℝ, ‖Complex.Gamma (1 + (x : ℂ) * Complex.I)‖ ^ 2 = Real.pi / 2 := by
  have h := integral_normSq_Gamma_add_I (σ := 1) one_pos
  rw [Complex.ofReal_one] at h
  rw [h, mul_one]
  norm_num [show Real.Gamma 2 = 1 by simp]

/-- Boundary non-integrability at `σ = 0` for `Real.integrable_normSq_Gamma_add_I`:
`x ↦ ‖Complex.Gamma (x * I)‖ ^ 2` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_normSq_Gamma_mul_I :
    ¬ Integrable (fun x : ℝ ↦ ‖Complex.Gamma ((x : ℂ) * Complex.I)‖ ^ 2) := by
  intro hint
  let C : ℝ := (Real.exp Real.pi + 1) / 2
  have hC : 0 < C := by positivity
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (ContinuousOn.inv₀ (continuousOn_id (s := Ioo (0 : ℝ) 1))
      (fun _ hx ↦ hx.1.ne')).aestronglyMeasurable measurableSet_Ioo
  refine not_integrableOn_inv_Ioo_zero_one ((hint.integrableOn.const_mul C).mono' hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hπx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
  have hsinh_pos : 0 < Real.sinh (Real.pi * x) := Real.sinh_pos_iff.mpr hπx_pos
  have hsinh_le : Real.sinh (Real.pi * x) ≤ C * (Real.pi * x) :=
    sinh_le_mul_of_mem_Icc hπx_pos.le (mul_le_of_le_one_right Real.pi_pos.le hx.2.le)
  have hsq : ‖Complex.Gamma ((x : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (x * Real.sinh (Real.pi * x)) := by
    rw [Complex.norm_Gamma_mul_I_sq hx0, abs_of_pos hx.1]
  have hden : x * Real.sinh (Real.pi * x) ≤ C * Real.pi * x := by
    have h1 : x * Real.sinh (Real.pi * x) ≤ x * (C * (Real.pi * x)) :=
      mul_le_mul_of_nonneg_left hsinh_le hx.1.le
    have h2 : x * (C * (Real.pi * x)) ≤ 1 * (C * (Real.pi * x)) :=
      mul_le_mul_of_nonneg_right hx.2.le (by positivity)
    linarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), hsq]
  calc x⁻¹ = C * (Real.pi / (C * Real.pi * x)) := by field_simp [hC.ne', Real.pi_ne_zero]
    _ ≤ C * (Real.pi / (x * Real.sinh (Real.pi * x))) := by
      gcongr
      exact mul_pos hx.1 hsinh_pos

end Real

end
